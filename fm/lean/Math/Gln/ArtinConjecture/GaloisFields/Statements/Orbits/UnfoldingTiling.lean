import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingAbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.RationalUnipotent
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral

abbrev UnipotentSlicePoints (k : Fld) [NumberField k] [IsCMField k] (N r : ℕ) : Type := {y : Matrix (Fin N) (Fin N) k // IsUnipotentSliceElement N r y}
abbrev MiddleBlockStabiliser (k : Fld) [NumberField k] [IsCMField k] (N r : ℕ) : Type :=
  {w : Matrix (Fin N) (Fin N) k // IsInUnipotentStabiliser (cmComplexConjugation k) N r w}
def νX {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) : Measure (YCo k N r) :=
  (Measure.pi fun _ => g.μ).prod (Measure.pi fun _ => g.μ)

def UnfoldingBoxTiling : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  ∀ D : Set (RamanujanSelberg.Ad k), IsAddFundamentalDomain (kA k) D g.μ →
  ∃ T : UnipotentSlicePoints k N r → YCo k N r ≃ᵐ YCo k N r, (∀ γ c, yfull N r (T γ c) = gQ γ.1 * yfull N r c) ∧
    (∀ γ, MeasurePreserving (T γ) (νX g N r) (νX g N r)) ∧
    νX g N r = Measure.sum fun γ => (fundamentalBoxMeasure g N r D).map (T γ)

def MidHaar : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (m : ℕ), 1 ≤ m →
  (∀ x, g.c (g.c x) = x) →
  ∃ (e : FixedAdelicUnipotent g m × ((QL.InertMiddleCoordinates m 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex m 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k m) (ν : Measure (FixedAdelicUnipotent g m)) (Dm : Set (FixedAdelicUnipotent g m)),
    IsCoord g m e ∧ UnipotentProductMeasure g m e ν ∧ IsFundamentalDomain ((FixedRationalUnipotent g m).subgroupOf (FixedAdelicUnipotent g m)) Dm ν ∧ ν Dm = 1 ∧
    (g.Z m).μU.map (fun u : AdelicUpperUnipotent k m => (u : RamanujanSelberg.G k m)) = (νX g m 0).map (yfull m 0)

def UnfoldingStabilizerDomain : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), 1 ≤ r → 2 * r < N →
  (∀ x, g.c (g.c x) = x) →
  ∀ (e : FixedAdelicUnipotent g (N - 2 * r) × ((QL.InertMiddleCoordinates (N - 2 * r) 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (N - 2 * r) 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (ν : Measure (FixedAdelicUnipotent g (N - 2 * r))) (Dm : Set (FixedAdelicUnipotent g (N - 2 * r))),
    IsCoord g (N - 2 * r) e → UnipotentProductMeasure g (N - 2 * r) e ν →
    IsFundamentalDomain ((FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r))) Dm ν → ν Dm = 1 →
    (g.Z (N - 2 * r)).μU.map (fun u : AdelicUpperUnipotent k (N - 2 * r) => (u : RamanujanSelberg.G k (N - 2 * r))) =
      (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0) →
  ∃ E : Set (RamanujanSelberg.G k N), NullMeasurableSet (yfull N r ⁻¹' E) (νX g N r) ∧
    (∀ᵐ c ∂(νX g N r), ∑' w : MiddleBlockStabiliser k N r, E.indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * yfull N r c) = 1) ∧
    ∀ φ : RamanujanSelberg.G k N → ℝ≥0∞, (∀ h, StA g N r h → ∀ y, φ (h * y) = φ y) →
      AEMeasurable (fun c => φ (yfull N r c)) (νX g N r) →
      AEMeasurable (fun b => φ (ubA g N r b)) (bM g N r) ∧
        ∫⁻ c, E.indicator φ (yfull N r c) ∂(νX g N r) = ∫⁻ b, φ (ubA g N r b) ∂(bM g N r)

def UnfoldingOfTilingHaarFibre : Prop := UnfoldingBoxTiling → MidHaar → UnfoldingStabilizerDomain → StabiliserUnfoldingENNReal
end ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces
