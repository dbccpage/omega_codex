import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.SemilinearReduction

noncomputable section
namespace PadicSections
namespace G
namespace SemilinearMapComposition

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs PadicSections.G.SemilinearBasisMap PadicSections.G.SemilinearMapReduction

lemma stable_symm {D : Type} [Group D] {α : D ≃* D} {U : Subgroup D} (hS : Stable α U) :
    Stable α.symm U := by
  intro u
  have := hS (α.symm u)
  rw [MulEquiv.apply_symm_apply] at this
  exact this.symm

lemma qAut_symm_left {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal]
    (hS : Stable α U) (q : D ⧸ U) : qAut α.symm U (stable_symm hS) (qAut α U hS q) = q := by
  induction q using QuotientGroup.induction_on with
  | H g => simp

lemma qAut_symm_right {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal]
    (hS : Stable α U) (q : D ⧸ U) : qAut α U hS (qAut α.symm U (stable_symm hS) q) = q := by
  induction q using QuotientGroup.induction_on with
  | H g => simp

lemma comp_semi {R Q ι : Type} [CommRing R] [Group Q] [Fintype Q] [Fintype ι] (a b : Q ≃* Q)
    (hab : ∀ q, b (a q) = q) (w w' : ι → Q × ι → R) (q : Q) :
    (sLin b w' ∘ₗ sLin a w) ∘ₗ leftTranslationProdRep R Q ι q = leftTranslationProdRep R Q ι q ∘ₗ (sLin b w' ∘ₗ sLin a w) := by
  rw [LinearMap.comp_assoc, sLin_semi, ← LinearMap.comp_assoc, sLin_semi, LinearMap.comp_assoc, hab]

theorem semilinearAutomorphism_holds : PadicSections.G.SemidirectIntRepresentation.StC := by
  intro l _ D _ _ _ _ d x hx U _ hU Dc hDc α hα hα' hS
  classical
  have : Finite (D ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : Fintype (D ⧸ U) := Fintype.ofFinite _
  have hs := semilinearMap_universalCocycle hx Dc hDc α hα hS
  have ht := semilinearMap_universalCocycle hx Dc hDc α.symm hα' (stable_symm hS)
  have hts : sLin (qAut α.symm U (stable_symm hS)) (fun i => Dc (α.symm (x i))) ∘ₗ
      sLin (qAut α U hS) (fun i => Dc (α (x i))) = LinearMap.id := by
    apply eq_id
    · exact comp_semi _ _ (qAut_symm_left α U hS) _ _
    · intro i
      rw [LinearMap.comp_apply, ← hDc.2.1 i, hs, ht, MulEquiv.symm_apply_apply]
  have hst : sLin (qAut α U hS) (fun i => Dc (α (x i))) ∘ₗ
      sLin (qAut α.symm U (stable_symm hS)) (fun i => Dc (α.symm (x i))) = LinearMap.id := by
    apply eq_id
    · exact comp_semi _ _ (qAut_symm_right α U hS) _ _
    · intro i
      rw [LinearMap.comp_apply, ← hDc.2.1 i, ht, hs, MulEquiv.apply_symm_apply]
  refine ⟨LinearEquiv.ofLinearMap _ _ hst hts, ?_, ?_⟩
  · intro q
    exact sLin_semi _ _ q
  · intro g
    exact hs g

end SemilinearMapComposition
end G
end PadicSections
