import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.MinimalSlice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanCoordinate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DecayReduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD

def abF {k : Fld} [NumberField k] {r : ℕ} (a : RamanujanSelberg.G k r) : ℝ := ∏ᶠ w, localAbsDet a w

def FinitePartLocallyConstant : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ),
  (∀ t : ValuationSlice k, IsClopen {a : RamanujanSelberg.G k r | cnd t a}) ∧ Continuous (fun a : RamanujanSelberg.G k r => abF a)

def CoordinatesContinuous : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ), r ≤ N →
  Continuous (fun a : RamanujanSelberg.G k r => mm N a) ∧ Continuous (uu g N r) ∧
  ∀ f : SliceIntegrationDomain g N r → ℂ, Continuous f → AEStronglyMeasurable f (meas g N r)

end ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity
