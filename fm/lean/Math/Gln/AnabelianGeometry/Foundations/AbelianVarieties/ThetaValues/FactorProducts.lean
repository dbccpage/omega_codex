import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ThetaAsValueDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem prod_unitsChar_eq_unitsChar_sum {Ω : Type} [Field Ω] {A : Type} [AddCommGroup A] (e : A →+ Additive Ωˣ) {n : ℕ}
    (x : Fin n → A) : ∏ t, ((Additive.toMul (e (x t)) : Ωˣ) : Ω) = ((Additive.toMul (e (∑ t, x t)) : Ωˣ) : Ω) := by
  rw [map_sum, toMul_sum, Units.coe_prod]

theorem sum_support_filter_lt_eq_finsupp_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (Z : C.Dv) (V : C.CurvePlace₂) :
    (∑ W ∈ Z.support with Φ.lt W V, Z W) = Z.sum fun W m => if Φ.lt W V then m else 0 := by
  rw [Finset.sum_filter]; rfl

theorem sg_add_divisor {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (Z Z' : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ (Z + Z') V = Cv.sg Φ Z V * Cv.sg Φ Z' V := by
  unfold Cv.sg
  rw [sum_support_filter_lt_eq_finsupp_sum, sum_support_filter_lt_eq_finsupp_sum, sum_support_filter_lt_eq_finsupp_sum,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  exact zpow_add₀ (neg_ne_zero.2 one_ne_zero) _ _

theorem sg_zero_divisor {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (V : C.CurvePlace₂) : Cv.sg Φ (0 : C.Dv) V = 1 := by
  unfold Cv.sg; simp

theorem prod_frameSign_eq_frameSign_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    {n : ℕ} (Z : Fin n → C.Dv) (V : C.CurvePlace₂) : ∏ t, Cv.sg Φ (Z t) V = Cv.sg Φ (∑ t, Z t) V := by
  have key : ∀ s : Finset (Fin n), ∏ t ∈ s, Cv.sg Φ (Z t) V = Cv.sg Φ (∑ t ∈ s, Z t) V := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sg_zero_divisor]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sg_add_divisor]
  exact key Finset.univ

theorem sg_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (Z : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ Z V ≠ 0 := by
  unfold Cv.sg; exact zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

theorem prod_thetaFactors_eq_of_sum_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (T : ThetaVarietyData K Ω)
    (Φ : C.Frm) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (X : T.M)
    (Z₀ : C.Dv) (V : C.CurvePlace₂) {n : ℕ} (D D' : Fin n → T.M) (hs : ∑ t, D t = ∑ t, D' t) :
    ∏ t, (((Additive.toMul (e (i (X + D t))) : Ωˣ) : Ω) * Cv.sg Φ (Z₀ + (i (D t) : C.Dv)) V) =
      ∏ t, (((Additive.toMul (e (i (X + D' t))) : Ωˣ) : Ω) * Cv.sg Φ (Z₀ + (i (D' t) : C.Dv)) V) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_unitsChar_eq_unitsChar_sum, prod_unitsChar_eq_unitsChar_sum,
    prod_frameSign_eq_frameSign_sum, prod_frameSign_eq_frameSign_sum]
  have h1 : ∑ t, i (X + D t) = ∑ t, i (X + D' t) := by
    simp only [map_add, Finset.sum_add_distrib, ← map_sum, hs]
  have h2 : ∑ t, (Z₀ + (i (D t) : C.Dv)) = ∑ t, (Z₀ + (i (D' t) : C.Dv)) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    have := congrArg (fun y : ↥(B.DegreeZeroDivisors Ω C.F) => (y : C.Dv)) (congrArg i hs)
    simpa [map_sum] using this
  rw [h1, h2]

theorem prod_thetaFactors_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (T : ThetaVarietyData K Ω)
    (Φ : C.Frm) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (X : T.M)
    (Z₀ : C.Dv) (V : C.CurvePlace₂) {n : ℕ} (D : Fin n → T.M) :
    ∏ t, (((Additive.toMul (e (i (X + D t))) : Ωˣ) : Ω) * Cv.sg Φ (Z₀ + (i (D t) : C.Dv)) V) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero (Units.ne_zero _) (sg_ne_zero Φ _ V)

theorem sg_zsmul_divisor {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Φ : C.Frm)
    (Z : C.Dv) (V : C.CurvePlace₂) (n : ℤ) : Cv.sg Φ (n • Z) V = Cv.sg Φ Z V ^ n := by
  unfold Cv.sg
  rw [sum_support_filter_lt_eq_finsupp_sum, sum_support_filter_lt_eq_finsupp_sum, Finsupp.sum_smul_index' (fun _ => by simp), ← zpow_mul]
  congr 1
  have : ∀ W, (if Φ.lt W V then n • Z W else 0) = (if Φ.lt W V then Z W else 0) * n := by
    intro W; split_ifs <;> simp [mul_comm]
  simp only [Finsupp.sum, this, ← Finset.sum_mul]

theorem prod_character_zpow_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (T : ThetaVarietyData K Ω)
    (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (X : T.M) {m : ℕ}
    (n : Fin m → ℤ) (D : Fin m → T.M) (hn : ∑ k, n k = 0) (hD : ∑ k, n k • D k = 0) :
    ∏ k, ((Additive.toMul (e (i (X + D k))) : Ωˣ) : Ω) ^ n k = 1 := by
  have h1 : ∏ k, (Additive.toMul (e (i (X + D k))) : Ωˣ) ^ n k = 1 := by
    have e1 : ∏ k, (Additive.toMul (e (i (X + D k))) : Ωˣ) ^ n k =
        Additive.toMul (e (i (∑ k, n k • (X + D k)))) := by
      rw [map_sum, map_sum, toMul_sum]
      exact Finset.prod_congr rfl fun k _ => by rw [map_zsmul, map_zsmul, toMul_zsmul]
    have e2 : ∑ k, n k • (X + D k) = 0 := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hn, zero_smul, hD, add_zero]
    rw [e1, e2, map_zero, map_zero, toMul_zero]
  have h2 := congrArg (fun u : Ωˣ => (u : Ω)) h1
  simpa [Units.val_zpow_eq_zpow_val] using h2

theorem prod_localFactor_zpow_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (T : ThetaVarietyData K Ω)
    (Φ : C.Frm) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (Z₀ : C.Dv) (V : C.CurvePlace₂) {m : ℕ}
    (n : Fin m → ℤ) (D : Fin m → T.M) (hn : ∑ k, n k = 0) (hD : ∑ k, n k • D k = 0) :
    ∏ k, Cv.sg Φ (Z₀ + (i (D k) : C.Dv)) V ^ n k = 1 := by
  simp only [← sg_zsmul_divisor]
  rw [prod_frameSign_eq_frameSign_sum]
  have e1 : ∑ k, n k • (Z₀ + (i (D k) : C.Dv)) = ((i (∑ k, n k • D k)) : C.Dv) + (∑ k, n k) • Z₀ := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, map_sum, map_zsmul]
    rw [add_comm]
    congr 1
    norm_cast
  rw [e1, hD, hn, map_zero, zero_smul, add_zero]
  exact sg_zero_divisor Φ V

end PadicSections.G.Mv
