import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Defs

noncomputable section

namespace PadicSections.G.IntegerCombinationIdentity

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_i1 (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 1) → ℤ) (X X₀ : T.M) (B : Fin r → T.M) :
    T.intLinearCombination (i1 v) (Fin.cons X (Fin.cons X₀ B)) = T.intLinearCombination v (Fin.cons X B) := by
  simp [ThetaVarietyData.intLinearCombination, i1, Fin.sum_univ_succ, Fin.tail]

theorem intLinearCombination_i2 (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 1) → ℤ) (X X₀ : T.M) (B : Fin r → T.M) :
    T.intLinearCombination (i2 v) (Fin.cons X (Fin.cons X₀ B)) = T.intLinearCombination v (Fin.cons X₀ B) := by
  simp [ThetaVarietyData.intLinearCombination, i2, Fin.sum_univ_succ]

theorem intLinearCombination_add (T : ThetaVarietyData K Ω) {n : ℕ} (v w : Fin n → ℤ) (Y : Fin n → T.M) :
    T.intLinearCombination (v + w) Y = T.intLinearCombination v Y + T.intLinearCombination w Y := by
  simp [ThetaVarietyData.intLinearCombination, add_smul, Finset.sum_add_distrib]

theorem isQuadraticUnitsFunction_comp_intLinearCombination (T : ThetaVarietyData K Ω) {n : ℕ} (Y : Fin n → T.M) (Q : T.M → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) :
    IsQuadraticUnitsFunction (fun w : Fin n → ℤ => Q (T.intLinearCombination w Y)) := by
  intro x a b c
  simp only [intLinearCombination_add]
  exact hQ _ _ _ _

theorem quadratic_prod_eq_of_lift (hQz : QuadraticProductRelation) {r : ℕ} (Q : (Fin (r + 2) → ℤ) → Ωˣ) (hQ : IsQuadraticUnitsFunction Q)
    (ν : (Fin (r + 1) → ℤ) →₀ ℤ) (hK : K2 (lift ν)) :
    (ν.prod fun v n => (Q (i1 v) : Ω) ^ n) = ν.prod fun v n => (Q (i2 v) : Ω) ^ n := by
  have h := hQz Ω (r + 2) Q hQ (lift ν) hK
  unfold lift at h
  rw [sub_eq_add_neg, Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_neg_index (fun _ => zpow_zero _)] at h
  simp only [zpow_neg] at h
  rw [Finsupp.prod_inv] at h
  rw [Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)] at h
  have h2 := mul_inv_eq_one.1 h
  have h3 := congrArg (fun u : Ωˣ => (u : Ω)) h2
  simpa [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val] using h3

theorem ident {ι : Type} (ν : ι →₀ ℤ) (a b : ι → Ω) (q q' : ι → Ω) (hq : ∀ i, q i ≠ 0)
    (hq' : ∀ i, q' i ≠ 0)
    (hQ : (ν.prod fun v n => q v ^ n) = ν.prod fun v n => q' v ^ n)
    (hb : (ν.prod fun v n => b v ^ n) ≠ 0) :
    (ν.prod fun v n => a v ^ n) = (ν.prod fun v n => (a v / q v) ^ n) *
      (ν.prod fun v n => (b v / q' v) ^ n)⁻¹ * ν.prod fun v n => b v ^ n := by
  have e1 : (ν.prod fun v n => a v ^ n) =
      (ν.prod fun v n => (a v / q v) ^ n) * ν.prod fun v n => q v ^ n := by
    rw [← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun v _ => ?_
    rw [← mul_zpow, div_mul_cancel₀ _ (hq v)]
  have e2 : (ν.prod fun v n => b v ^ n) =
      (ν.prod fun v n => (b v / q' v) ^ n) * ν.prod fun v n => q' v ^ n := by
    rw [← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun v _ => ?_
    rw [← mul_zpow, div_mul_cancel₀ _ (hq' v)]
  have hP : (ν.prod fun v n => (b v / q' v) ^ n) ≠ 0 := by
    intro h0; rw [e2, h0, zero_mul] at hb; exact hb rfl
  rw [e1, hQ, e2]
  field_simp

end PadicSections.G.IntegerCombinationIdentity
