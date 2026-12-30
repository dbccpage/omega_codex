import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.ProductsOfLinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.SubfieldDescent

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

theorem aeval_mem_adjoin_range {R L : Type} [Field R] [Field L] [Algebra R L] {n : ℕ} (θ : Fin n → L)
    (f : MvPolynomial (Fin n) R) : aeval θ f ∈ IntermediateField.adjoin R (Set.range θ) := by
  apply IntermediateField.algebra_adjoin_le_adjoin R (Set.range θ)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨f, rfl⟩

theorem dvd_rename_inl {R : Type} [Field R] {n : ℕ} (e : MvPolynomial (Fin n ⊕ Fin n) R)
    (d : MvPolynomial (Fin n) R) (hd : d ≠ 0) (h : e ∣ rename Sum.inl d) :
    ∃ f : MvPolynomial (Fin n) R, e = rename Sum.inl f := by
  obtain ⟨g, hg⟩ := h
  have h1 := congrArg iteratedPolynomialEquiv hg
  rw [E_rename_inl, map_mul] at h1
  have hC : (C d : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ≠ 0 := by
    rwa [Ne, C_eq_zero]
  have he : iteratedPolynomialEquiv e ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact hC h1
  have hg0 : iteratedPolynomialEquiv g ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact hC h1
  have hdeg := totalDegree_mul_of_isDomain he hg0
  rw [← h1, totalDegree_C] at hdeg
  have h2 : (iteratedPolynomialEquiv e).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨coeff 0 (iteratedPolynomialEquiv e), iteratedPolynomialEquiv.injective ?_⟩
  rw [E_rename_inl]; exact h2

theorem chowForm_dvd_of_vanishes {R CC : Type} [Field R] [Field CC] [IsAlgClosed CC] [Algebra R CC] {n δ : ℕ}
    (θ : Fin n → CC) (hθ : AlgebraicIndependent R θ) (Y : Fin δ → Fin n → CC) (hY : ∀ i, Y i ≠ 0)
    (hd : ∀ (i i' : Fin δ) (la : CC), Y i = la • Y i' → i = i') (c : CC) (hc : c ≠ 0)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i))
    (hprim : ∀ f : MvPolynomial (Fin n) R, rename Sum.inl f ∣ Ch → IsUnit f)
    (G : MvPolynomial (Fin n ⊕ Fin n) R)
    (hG : ∀ i, ∀ w : Fin n → CC, ∑ j, w j * Y i j = 0 → eval w (substFirstVars G θ) = 0) : Ch ∣ G := by
  obtain ⟨Q, hQ⟩ := prod_lin_dvd Y hY hd (substFirstVars G θ) hG
  have hGR : substFirstVars G θ = substFirstVars Ch θ * (C c⁻¹ * Q) := by
    have h1 : (C c : MvPolynomial (Fin n) CC) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    rw [hCh, hQ]
    calc (∏ i, pointLinearForm (Y i)) * Q = (∏ i, pointLinearForm (Y i)) * Q * (C c * C c⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  have hB0 : substFirstVars Ch θ ≠ 0 := by
    rw [hCh]; exact mul_ne_zero (by rwa [Ne, C_eq_zero]) (prod_lin_ne_zero Y hY)
  have hK := coeff_quotient_mem_subfield (IntermediateField.adjoin R (Set.range θ)).toSubfield _ _ _
    (fun m => by rw [coeff_substFirstVars]; exact aeval_mem_adjoin_range θ _)
    (fun m => by rw [coeff_substFirstVars]; exact aeval_mem_adjoin_range θ _) hB0 hGR
  obtain ⟨d, hd0, H, hH⟩ := exists_denominator_mul_eq_substFirstVars θ (C c⁻¹ * Q) hK
  have hdn : d ≠ 0 := by rintro rfl; exact hd0 (map_zero _)
  have hEq : rename Sum.inl d * G = Ch * H := by
    apply substFirstVars_injective hθ
    simp only
    rw [show substFirstVars (rename Sum.inl d * G) θ = substFirstVars (rename Sum.inl d) θ * substFirstVars G θ by simp [substFirstVars],
      show substFirstVars (Ch * H) θ = substFirstVars Ch θ * substFirstVars H θ by simp [substFirstVars], at_rename_inl, hGR, ← hH]
    ring
  have hrel : IsRelPrime Ch (rename Sum.inl d) := by
    intro e he1 he2
    obtain ⟨f, rfl⟩ := dvd_rename_inl e d hdn he2
    exact (hprim f he1).map _
  exact hrel.dvd_of_dvd_mul_left ⟨H, hEq⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
