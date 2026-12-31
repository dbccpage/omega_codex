import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

def SplitComponentSurjective : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (v : (places k).V), (places k).split v →
  ∀ y : GL (Fin N) (v.1.adicCompletion k), ∃ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s ∧ cpt v.1 s = y

def SplitWeightOfSurjectivity : Prop := SplitComponentSurjective → SplitWeightOfDistributionFormula
end ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
