import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.ExistenceSymmetryUniqueness

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_symmetric_isChowForm (hSP : PointsSpecialisationsForms.CurveSpecialisationProperties p) {CC : Type} [Field CC] [IsAlgClosed CC] [Algebra ℂ_[p] CC] {n δ : ℕ}
    (θ : Fin n → CC) (Y : Fin δ → Fin n → CC) (V : (Fin n → CC) → Prop) (hCrv : PointsSpecialisationsForms.IsGenericHyperplaneSection p θ Y)
    (hV : ∀ y, V y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : CC), y = la • Y i) :
    ∃ (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : CC), c ≠ 0 ∧ substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i) ∧
      (∀ f : MvPolynomial (Fin n) ℂ_[p], rename Sum.inl f ∣ Ch → IsUnit f) ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ rename Sum.swap Ch = C c0 * Ch) ∧ PointsSpecialisationsForms.IsChowForm p θ V δ Ch := by
  obtain ⟨hθ, hYi, hYd, Ch0, c, hc, hCh0⟩ := hCrv
  have hY : ∀ i, Y i ≠ 0 := fun i => (hYi i).1
  obtain ⟨Ch, c', hc', hCh, hprim⟩ := exists_primitive_form_eq_prod θ hθ Y hY _ Ch0 c rfl hc hCh0
  have hS := fun i => (hSP CC n (Y i) (hY i) (hYi i).2.2).1 θ Ch hθ (hYi i).2.1
    (fun w hw => chowForm_vanishes_on_hyperplane θ Y Ch c' hCh (Y i) (hY i) i 1 (one_smul _ _).symm w hw)
  obtain ⟨c0, hc0, hsw⟩ := rename_swap_eq_C_mul_chowForm θ hθ Y hY hYd c' hc' Ch hCh hprim (fun i w hw => by
    rw [eval_substFirstVars, aeval_swap]
    exact hS i CC (Y i) w θ (hY i) (specialisation_refl _) hw (hYi i).2.1)
  have h2 := hom_w2 hθ Ch δ (by rw [hCh]; exact isHomogeneous_prod_pointLinearForm c' Y)
  have hs2 : IsWeightedHomogeneous (secondVarsWeight n) (rename Sum.swap Ch) δ := by
    rw [hsw]; exact h2.C_mul c0
  have hb := isWeightedHomogeneous_bidegree Ch δ (hom_w1 Ch δ hs2) h2
  refine ⟨Ch, c', hc', hCh, hprim, ⟨c0, hc0, hsw⟩, hb, hprim, c', Y, hc',
    fun i => (hV _).mpr ⟨hY i, i, 1, (one_smul _ _).symm⟩, fun y' hy' => ?_, hCh⟩
  obtain ⟨hy0, i, la, rfl⟩ := (hV y').mp hy'
  have hla : la ≠ 0 := by rintro rfl; rw [zero_smul] at hy0; exact hy0 rfl
  refine ⟨i, ⟨la, rfl⟩, fun i' ⟨la', h'⟩ => ?_⟩
  refine (hYd i i' (la⁻¹ * la') ?_).symm
  rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ hla, one_smul]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
