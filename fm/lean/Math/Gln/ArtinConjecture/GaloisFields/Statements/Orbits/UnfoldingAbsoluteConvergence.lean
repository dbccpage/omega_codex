import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnipotentDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

def StabiliserUnfoldingENNReal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  (∀ x, g.c (g.c x) = x) → ∀ D : Set (RamanujanSelberg.Ad k), IsAddFundamentalDomain (kA k) D g.μ →
  ∀ φ : RamanujanSelberg.G k N → ℂ, (∀ h, StA g N r h → ∀ y, φ (h * y) = φ y) →
    (∀ q : UnipotentSliceQuotient k N r, AEStronglyMeasurable (fun c => φ (gQ q.out.1 * yfull N r c)) (fundamentalBoxMeasure g N r D)) →
    ∫⁻ c, ∑' q : UnipotentSliceQuotient k N r, ‖φ (gQ q.out.1 * yfull N r c)‖ₑ ∂(fundamentalBoxMeasure g N r D) ≠ ⊤ →
    Integrable (fun b => φ (ubA g N r b)) (bM g N r) ∧
      ∫ c, ∑' q : UnipotentSliceQuotient k N r, φ (gQ q.out.1 * yfull N r c) ∂(fundamentalBoxMeasure g N r D) = ∫ b, φ (ubA g N r b) ∂(bM g N r)
end ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂
