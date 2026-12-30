import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.NoncontributingOrbit
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OBd
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St
def StabUni : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (s₀ : g.RationalSymmetricSpaceModCenter N),
  ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (H : Subgroup (AdelicUpperUnipotent k N)) [MeasurableSpace H] [BorelSpace H] (ν : Measure H),
  (∀ h : AdelicUpperUnipotent k N, h ∈ H ↔ g.act s₀.out.1.1 h.1 = s₀.out.1.1) → ν.IsHaarMeasure → ν.IsInvInvariant
def OrbitVanishingOfUnimodular₂ : Prop := StabUni → ArtinGalois.AutomorphicHeckeAnalysis.OBad.NoncontributingOrbitVanishing₂
end ArtinGalois.AutomorphicHeckeAnalysis.OBd
