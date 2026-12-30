import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulComplexDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology AutomorphicCohomology.ParabolicLevelStatements

def LeviStructureExists : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (σ' : Finset ℕ) (m : AdelicSymplecticBasics.Pl E → ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (W : GLq E (a + b) →* Matrix l.δ l.δ ℂ) (ι : RefinedParabolic E a b σ' →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a)
    (pj : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b),
    {v : AdelicSymplecticBasics.Pl E | m v ≠ 0}.Finite →
    (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
    (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → IsLeviProjection a b pj →
    ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : RefinedParabolic E a b σ' →* GLq E a × standardParabolic E b σ')
      (sec : GLq E a × standardParabolic E b σ' →* RefinedParabolic E a b σ') (ad : GLq E a × standardParabolic E b σ' →* Matrix κ κ ℝ)
      (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
      (W' : GLq E a × GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ),
      AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) π sec pj (ParabolicPrincipalLevel₂ E a b m)
        (W.comp (RefinedParabolic E a b σ').subtype) ad u U ∧
      (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype) x =
        Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (RefinedParabolic E a b σ').subtype (sec x))) ∧
      ArtinGalois.RCt.IsAlgebraicRepresentationGL (W'.comp (MonoidHom.inl _ _)) ∧ ArtinGalois.RCt.IsAlgebraicRepresentationGL (W'.comp (MonoidHom.inr _ _)) ∧ LeviExplicitStructureOfWeight l U W'

end ArtinAllFieldsProofs.P3_11
