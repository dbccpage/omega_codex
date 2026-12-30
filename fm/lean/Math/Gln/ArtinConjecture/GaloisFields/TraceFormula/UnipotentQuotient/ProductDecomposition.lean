import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.Coordinates
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut
variable {k : Fld} [NumberField k] [IsCMField k]
def IsSigmaFiniteHaarProduct (g : GlobalChoices k) (N : ℕ) (e : ConjFixedAdelicUnipotent g N × ((QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N)
    (ν : Measure (ConjFixedAdelicUnipotent g N)) : Prop :=
  SigmaFinite ν ∧ SigmaFinite (μY g N 0) ∧ (g.Z N).μU = (ν.prod (μY g N 0)).map e
def UnipotentHaarProduct : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e, IsCoord g N e → ∃ ν, IsSigmaFiniteHaarProduct g N e ν
def UnipotentFundamentalDomainExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e ν, IsCoord g N e → IsSigmaFiniteHaarProduct g N e ν →
  ∃ D, IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) D ν
def UnipotentQuotientVolumeOne : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) e ν D, IsCoord g N e → IsSigmaFiniteHaarProduct g N e ν →
  IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) D ν → ν D = 1
end ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
theorem unipotentHaarCovolumeOne_of (h1 : UnipotentHaarProduct) (h2 : UnipotentFundamentalDomainExists) (h3 : UnipotentQuotientVolumeOne) : UnipotentHaarCovolumeOne := by
  intro k _ _ g N e he
  obtain ⟨ν, hP⟩ := h1 k g N e he
  obtain ⟨D, hD⟩ := h2 k g N e ν he hP
  exact ⟨ν, D, hP.1, hP.2.1, hD, h3 k g N e ν D he hP hD, hP.2.2⟩
theorem orbitSum_of_haarProduct_of_volumeOne (ha : UnipotentFundamentalDomainIntegral) (he : UnipotentMeasurableCoordinates) (h1 : UnipotentHaarProduct) (h2 : UnipotentFundamentalDomainExists) (h3 : UnipotentQuotientVolumeOne) : ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumOrbitSumOfInputs :=
  orbitSum_of_haarCovolumeOne ha he (unipotentHaarCovolumeOne_of h1 h2 h3)
end ArtinGaloisProofs.OrbitalDecomposition
