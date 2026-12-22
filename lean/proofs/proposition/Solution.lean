import Mathlib
import Target

open scoped BigOperators Matrix ComplexOrder
open Matrix

theorem UniformPOVM.frequency_zero (i j : Fin 4) : agFrequency i j = 0 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

theorem UniformPOVM.frequency_all (d : Fin 13) : ∃ i j : Fin 4, agFrequency i j = d.val := by
  fin_cases d <;> decide

theorem UniformPOVM.frequency_unique (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l)
    (h : agFrequency i j = agFrequency k l) : i = k ∧ j = l := by
  have checked : ∀ (a b c d : Fin 4), a ≠ b → c ≠ d →
      agFrequency a b = agFrequency c d → a = c ∧ b = d := by decide
  exact checked i j k l hij hkl h

theorem UniformPOVM.root_primitive : IsPrimitiveRoot agRoot 13 :=
  Complex.isPrimitiveRoot_exp 13 (by decide)

theorem UniformPOVM.root_norm : ‖agRoot‖ = 1 := by
  have he : (2 * Real.pi * Complex.I / 13 : ℂ) =
      ((2 * Real.pi / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [agRoot, he, Complex.norm_exp_ofReal_mul_I]

theorem UniformPOVM.vector_normSq (b : Fin 13) (i : Fin 4) :
    Complex.normSq (agVector b i) = 1 / 4 := by
  rw [agVector, Complex.normSq_div]
  norm_num [Complex.normSq_eq_norm_sq, norm_pow, UniformPOVM.root_norm]

theorem UniformPOVM.vector_norm (b : Fin 13) :
    ∑ i, Complex.normSq (agVector b i) = 1 := by
  simp only [UniformPOVM.vector_normSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem UniformPOVM.root_star : star agRoot = agRoot ^ 12 := by
  have h₀ : agRoot ≠ 0 := by
    intro h
    simpa [h] using UniformPOVM.root_primitive.pow_eq_one
  apply mul_left_cancel₀ h₀
  have h : agRoot * star agRoot = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, UniformPOVM.root_norm]
    norm_num
  rw [h, ← pow_succ']
  exact UniformPOVM.root_primitive.pow_eq_one.symm

theorem UniformPOVM.pow_mod (x : ℕ) : agRoot ^ (x % 13) = agRoot ^ x := by
  conv_rhs => rw [← Nat.mod_add_div x 13, pow_add, pow_mul, UniformPOVM.root_primitive.pow_eq_one]
  simp

theorem UniformPOVM.bob_entry (b : Fin 13) (i j : Fin 4) :
    agBob b i j = (1 / 13 : ℂ) * agRoot ^ (b.val * agFrequency i j) := by
  simp only [agBob, agRank, agVector, Complex.ofReal_div, Complex.ofReal_ofNat,
    star_div₀, star_pow, star_ofNat, UniformPOVM.root_star, ← pow_mul]
  have hexpand :
      agRoot ^ (b.val * agFrequency i j) =
        agRoot ^ (b.val * (agExponent i + 12 * agExponent j)) := by
    unfold agFrequency
    rw [Nat.mul_comm b.val, pow_mul, UniformPOVM.pow_mod, ← pow_mul, Nat.mul_comm]
  rw [hexpand, Nat.mul_add]
  have hexp :
      b.val * (12 * agExponent j) = 12 * (b.val * agExponent j) := by ac_rfl
  rw [hexp, pow_add]
  ring

theorem UniformPOVM.geometric (d : ℕ) :
    (∑ b : Fin 13, agRoot ^ (b.val * d)) = if 13 ∣ d then 13 else 0 := by
  classical
  have he : (∑ b : Fin 13, agRoot ^ (b.val * d)) = ∑ b ∈ Finset.range 13, (agRoot ^ d) ^ b := by
    simp only [← pow_mul, Nat.mul_comm d]
    exact Fin.sum_univ_eq_sum_range (fun b => agRoot ^ (b * d)) 13
  rw [he]
  by_cases h : 13 ∣ d
  · simp [h, (UniformPOVM.root_primitive.pow_eq_one_iff_dvd d).mpr h]
  · have hne : agRoot ^ d - 1 ≠ 0 := sub_ne_zero.mpr fun hh =>
      h ((UniformPOVM.root_primitive.pow_eq_one_iff_dvd d).mp hh)
    have hzero : (∑ b ∈ Finset.range 13, (agRoot ^ d) ^ b) * (agRoot ^ d - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, Nat.mul_comm d, pow_mul, UniformPOVM.root_primitive.pow_eq_one]
      simp
    rw [ite_eq_right h]
    exact (mul_eq_zero.mp hzero).resolve_right hne

theorem UniformPOVM.bob_sum : (∑ b, agBob b) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [UniformPOVM.bob_entry]
  rw [← Finset.mul_sum, UniformPOVM.geometric]
  have hd : agFrequency i j < 13 := Nat.mod_lt _ (by decide)
  have divisible : 13 ∣ agFrequency i j ↔ i = j :=
    ⟨fun h => (UniformPOVM.frequency_zero i j).mp (Nat.eq_zero_of_dvd_of_lt h hd),
      fun h => by rw [(UniformPOVM.frequency_zero i j).mpr h]; exact dvd_zero _⟩
  by_cases heq : i = j
  · rw [ite_eq_left (divisible.mpr heq)]
    subst j
    norm_num
  · rw [ite_eq_right (fun hh => heq (divisible.mp hh))]
    simp [heq]

theorem UniformPOVM.bob_independent : LinearIndependent ℂ agBob := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  let p := Polynomial.ofFn 13 c
  have eval_zero (d : Fin 13) : p.eval (agRoot ^ d.val) = 0 := by
    obtain ⟨i, j, hij⟩ := UniformPOVM.frequency_all d
    have h := congrArg (fun M : AGMat => M i j) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      UniformPOVM.bob_entry, hij] at h
    have hfactor : (1 / 13 : ℂ) * (∑ l : Fin 13, c l * agRoot ^ (l.val * d.val)) = 0 := by
      rw [Finset.mul_sum]
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hz := (mul_eq_zero.mp hfactor).resolve_left (by norm_num)
    simp only [p, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, ← pow_mul, Nat.mul_comm d.val]
    exact hz
  have hinj : Function.Injective (fun d : Fin 13 => agRoot ^ d.val) := by
    intro a b h
    exact Fin.ext (UniformPOVM.root_primitive.pow_inj a.isLt b.isLt h)
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj eval_zero
    (by simpa [p] using Polynomial.ofFn_natDegree_lt (by decide : 1 ≤ 13) c)
  simpa [p] using congrArg (fun f : Polynomial ℂ => f.coeff b.val) hzero

theorem UniformPOVM.bob_symmetric_entry (b : Fin 13) (i j : Fin 4) :
    agBobSymmetric b i j = (1 / 13 : ℂ) * agRoot ^ (b.val * (agExponent i + agExponent j)) := by
  simp only [agBobSymmetric, agVector, Nat.mul_add, pow_add]
  ring

theorem UniformPOVM.bob_symmetric_dependent : ¬ LinearIndependent ℂ agBobSymmetric := by
  intro h
  let weight (b : Fin 13) : ℂ := agRoot ^ (b.val * 2)
  have rel : ∑ b : Fin 13, weight b • agBobSymmetric b = 0 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      UniformPOVM.bob_symmetric_entry]
    calc
      _ = (1 / 13 : ℂ) * (∑ b : Fin 13, agRoot ^ (b.val * (2 + agExponent i + agExponent j))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [weight, Nat.mul_add, pow_add]
        ring
      _ = 0 := by
        rw [UniformPOVM.geometric, ite_eq_right]
        · simp
        · fin_cases i <;> fin_cases j <;> decide
  have hzero := (Fintype.linearIndependent_iff.mp h) weight rel (0 : Fin 13)
  norm_num [weight] at hzero

theorem UniformPOVM.rank_eq_smul (s : ℝ) (v : Fin 4 → ℂ) :
    agRank s v = s • Matrix.vecMulVec v (star v) := by
  ext i j
  change (s : ℂ) * v i * star (v j) = (s : ℂ) * (v i * star (v j))
  ring

theorem UniformPOVM.rank_pos (s : ℝ) (v : Fin 4 → ℂ) (hs : 0 ≤ s) :
    (agRank s v).PosSemidef := by
  rw [UniformPOVM.rank_eq_smul]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul hs

theorem UniformPOVM.rank_mulVec_zero (s : ℝ) (v x : Fin 4 → ℂ)
    (hx : star v ⬝ᵥ x = 0) : agRank s v *ᵥ x = 0 := by
  rw [UniformPOVM.rank_eq_smul, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hx]
  simp

theorem UniformPOVM.rank_support {A B : AGMat} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (s : ℝ) (v : Fin 4 → ℂ) (hs : s ≠ 0) (p : Fin 4) (hp : v p ≠ 0)
    (hab : A + B = (2 : ℂ) • agRank s v) : ∃ c : ℂ, A = c • agRank s v := by
  have kill (x : Fin 4 → ℂ) (hx : star v ⬝ᵥ x = 0) : A *ᵥ x = 0 := by
    have q : star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hab, Matrix.smul_mulVec,
        UniformPOVM.rank_mulVec_zero s v x hx]
      simp
    exact hA.dotProduct_mulVec_zero_iff.mp
      ((add_eq_zero_iff_of_nonneg (hA.dotProduct_mulVec_nonneg x)
        (hB.dotProduct_mulVec_nonneg x)).mp q).1
  have hp' : star (v p) ≠ 0 := by simpa using hp
  have columns (i j : Fin 4) : A i j = (star (v j) / star (v p)) * A i p := by
    let x : Fin 4 → ℂ := Pi.single j 1 - Pi.single p (star (v j) / star (v p))
    have hx : star v ⬝ᵥ x = 0 := by
      dsimp [x]
      rw [dotProduct_sub, dotProduct_single, dotProduct_single]
      change star (v j) * 1 - star (v p) * (star (v j) / star (v p)) = 0
      field_simp
      ring
    have hzero := congrFun (kill x hx) i
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_one] at hzero
    rw [sub_eq_zero] at hzero
    exact hzero.trans (mul_comm _ _)
  have herm (i j : Fin 4) : star (A j i) = A i j := hA.isHermitian.apply _ _
  have col_p (i : Fin 4) : A i p = (v i / v p) * A p p := by
    rw [← herm i p, columns p i, star_mul, star_div₀, star_star, star_star, herm p p]
    ring
  let c : ℂ := A p p / ((s : ℂ) * v p * star (v p))
  refine ⟨c, ?_⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  ext i j
  rw [columns i j, col_p, Matrix.smul_apply]
  change (star (v j) / star (v p)) * (v i / v p * A p p) =
    (A p p / ((s : ℂ) * v p * star (v p))) * ((s : ℂ) * v i * star (v j))
  field_simp

theorem UniformPOVM.extreme_of_rank {m : ℕ} (s : ℝ) (v : Fin m → Fin 4 → ℂ)
    (p : Fin m → Fin 4) (hs : s ≠ 0) (hp : ∀ i, v i (p i) ≠ 0)
    (measure : agMeasurement (fun i => agRank s (v i)))
    (independent : LinearIndependent ℂ (fun i => agRank s (v i))) :
    agExtremal (fun i => agRank s (v i)) := by
  intro A B hA hB hab
  have identify (X : Fin m → AGMat) (hX : agMeasurement X)
      (hc : ∀ i, ∃ c : ℂ, X i = c • agRank s (v i)) :
      X = fun i => agRank s (v i) := by
    choose c hc using hc
    have hz : ∑ i, (c i - 1) • agRank s (v i) = 0 := by
      simp_rw [sub_smul, one_smul, ← hc]
      rw [Finset.sum_sub_distrib, hX.2, measure.2, sub_self]
    have hone (i : Fin m) : c i = 1 :=
      sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp independent) _ hz i)
    funext i
    rw [hc, hone, one_smul]
  exact ⟨identify A hA fun i =>
      UniformPOVM.rank_support (hA.1 i) (hB.1 i) s (v i) hs (p i) (hp i) (hab i),
    identify B hB fun i =>
      UniformPOVM.rank_support (hB.1 i) (hA.1 i) s (v i) hs (p i) (hp i)
        ((add_comm (B i) (A i)).trans (hab i))⟩

theorem UniformPOVM.alice_single (a : Fin 4) : agAlice a = Matrix.single a a 1 := by
  ext i j
  by_cases hi : a = i <;> by_cases hj : a = j <;>
    simp [agAlice, agRank, agBasis, Matrix.single, hi, hj]

theorem UniformPOVM.alice_sum : (∑ a, agAlice a) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [UniformPOVM.alice_single]
  by_cases h : i = j
  · subst j
    simp [Matrix.single]
  · have hz (a : Fin 4) : Matrix.single a a (1 : ℂ) i j = 0 := by
      by_cases hi : a = i
      · subst a
        simp [Matrix.single, h]
      · simp [Matrix.single, hi]
    simp [hz, h]

theorem UniformPOVM.alice_measurement : agMeasurement agAlice :=
  ⟨fun a => UniformPOVM.rank_pos 1 (agBasis a) zero_le_one, UniformPOVM.alice_sum⟩

theorem UniformPOVM.bob_measurement : agMeasurement agBob :=
  ⟨fun b => UniformPOVM.rank_pos (4 / 13) (agVector b) (by norm_num), UniformPOVM.bob_sum⟩

theorem UniformPOVM.alice_independent : LinearIndependent ℂ agAlice := by
  rw [Fintype.linearIndependent_iff]
  intro g h a
  have ha := congrArg (fun M : AGMat => M a a) h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    UniformPOVM.alice_single] at ha
  simpa [Matrix.single, eq_comm (a := a)] using ha

theorem UniformPOVM.alice_symmetric : agAliceSymmetric = agAlice := by
  funext a
  ext i j
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [agAliceSymmetric, agAlice, agRank, agBasis, hi, hj]

theorem UniformPOVM.alice_extreme : agExtremal agAlice :=
  UniformPOVM.extreme_of_rank 1 agBasis id one_ne_zero
    (fun i => by simp [agBasis]) UniformPOVM.alice_measurement UniformPOVM.alice_independent

theorem UniformPOVM.bob_extreme : agExtremal agBob :=
  UniformPOVM.extreme_of_rank (4 / 13) agVector (fun _ => 0) (by norm_num)
    (fun i => by norm_num [agVector, agExponent]) UniformPOVM.bob_measurement UniformPOVM.bob_independent

theorem UniformPOVM.joint (a : Fin 4) (b : Fin 13) : agJoint a b = 1 / 52 := by
  rw [agJoint, UniformPOVM.alice_single, Matrix.trace_single_mul]
  simp [UniformPOVM.bob_entry, (UniformPOVM.frequency_zero a a).mpr rfl]
  ring

theorem UniformPOVM.entropy :
    -Real.log (1 / 52) / Real.log 2 = 2 + Real.log 13 / Real.log 2 := by
  rw [one_div, Real.log_inv, neg_neg]
  have h : (52 : ℝ) = 2 ^ 2 * 13 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, add_div]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  push_cast
  ring

theorem wishpool_solution : wishpool_target_prop :=
  ⟨UniformPOVM.frequency_zero, UniformPOVM.frequency_all, UniformPOVM.frequency_unique,
    UniformPOVM.vector_norm, UniformPOVM.alice_measurement, UniformPOVM.bob_measurement,
    UniformPOVM.alice_independent, UniformPOVM.bob_independent, UniformPOVM.alice_extreme,
    UniformPOVM.bob_extreme, UniformPOVM.alice_symmetric.symm ▸ UniformPOVM.alice_independent,
    UniformPOVM.bob_symmetric_dependent, UniformPOVM.joint, UniformPOVM.entropy⟩
