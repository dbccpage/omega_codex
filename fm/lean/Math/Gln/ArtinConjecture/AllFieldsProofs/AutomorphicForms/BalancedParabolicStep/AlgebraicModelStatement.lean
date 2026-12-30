import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulComplexDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology KosQ

def ModEx : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (κ : Type) [Fintype κ] [LinearOrder κ]
    (U : (κ → ℝ) → Matrix l.δ l.δ ℂ) (W' : GLq E a × GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ),
    LeviExplicitStructureOfWeight l U W' →
    ∀ i : ℕ, ∃ (δ'' : Type) (_ : Fintype δ'') (_ : DecidableEq δ'') (W'' : GLq E a × GLq E b →* Matrix δ'' δ'' ℂ)
      (z : (Finset κ × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)), Model U W' i W'' z ∧
      ArtinGalois.RCt.IsAlgebraicRepresentationGL (W''.comp (MonoidHom.inl _ _)) ∧ ArtinGalois.RCt.IsAlgebraicRepresentationGL (W''.comp (MonoidHom.inr _ _))

end ArtinAllFieldsProofs.P3_11
