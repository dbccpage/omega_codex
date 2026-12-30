import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnipotentDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

def ConjPreservesMeasureEmbedding : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  ∀ x₁ x₃ : AdelicUpperUnipotent k r, ∃ T : ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) → ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)),
    MeasurePreserving T (bM g N r) (bM g N r) ∧ MeasurableEmbedding T ∧
    ∀ b, ubA g N r (T b) = (dg N r (x₁ : RamanujanSelberg.G k r) x₃)⁻¹ * ubA g N r b * dg N r (x₁ : RamanujanSelberg.G k r) x₃
end ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding
