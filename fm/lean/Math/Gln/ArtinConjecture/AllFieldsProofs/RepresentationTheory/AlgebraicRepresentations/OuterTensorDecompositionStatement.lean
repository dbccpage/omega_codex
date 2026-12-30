import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology

def AlgRepSumOuterTensor : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
    (W : GLq E a × GLq E b →* Matrix δ δ ℂ),
    ArtinGalois.RCt.IsAlgebraicRepresentationGL (W.comp (MonoidHom.inl _ _)) → ArtinGalois.RCt.IsAlgebraicRepresentationGL (W.comp (MonoidHom.inr _ _)) →
    ∃ (r : ℕ) (l₁ : Fin r → ArtinGalois.RCt.WeightWithModels E a) (l₂ : Fin r → ArtinGalois.RCt.WeightWithModels E b)
      (p : ∀ j, Matrix ((l₁ j).δ × (l₂ j).δ) δ ℂ) (s : ∀ j, Matrix δ ((l₁ j).δ × (l₂ j).δ) ℂ),
      ∑ j, s j * p j = 1 ∧ (∀ j, p j * s j = 1) ∧
      ∀ j (g : GLq E a × GLq E b),
        p j * W g = Matrix.kroneckerMap (· * ·)
          (Matrix.of ((l₁ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of ((l₂ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) * p j ∧
        W g * s j = s j * Matrix.kroneckerMap (· * ·)
          (Matrix.of ((l₁ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
          (Matrix.of ((l₂ j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2))

end ArtinAllFieldsProofs.P3_11
