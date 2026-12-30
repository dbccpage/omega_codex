import Gln.ArtinConjecture.GaloisFields.Statements.Periods.ProductMeasureFubini
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

def OnlyAt (v : (places k).V) (h : RamanujanSelberg.G k m) : Prop :=
  (∀ w, cI w h = 1) ∧ ∀ w : RamanujanSelberg.Pl k, w ≠ v.1 → w ≠ conjOf v.1 → cpt w h = 1

structure LocCut (v : (places k).V) (β : RamanujanSelberg.G k m → ℝ) : Prop where
  loc : LocalAt v β
  nonneg : ∀ y, 0 ≤ β y
  cont : Continuous β
  proper : ∀ C : Set (RamanujanSelberg.G k m), IsCompact C → ∀ w : RamanujanSelberg.Pl k, w = v.1 ∨ w = conjOf v.1 →
    ∃ C', IsCompact C' ∧ ∀ h ∈ FixedTimesCentreSubgroup g m, ∀ x ∈ C, β (h * x) ≠ 0 → cpt w (h * x) ∈ C'
  mean : ∃ ν : Measure (RamanujanSelberg.G k m), SFinite ν ∧ (∀ᵐ t ∂ν, t ∈ FixedTimesCentreSubgroup g m ∧ OnlyAt v t) ∧
    ∀ y, ∫⁻ t, .ofReal (β (t * y)) ∂ν = 1 ∧ ∫⁻ t, .ofReal (β (t⁻¹ * y)) ∂ν = 1

end ArtinSoluble.X.A12.Loc
