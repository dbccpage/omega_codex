import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ArchimedeanFactorTransitivity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def T2 : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Wi : ArF k (2 * n + 1)) Wf' Wf,
    IsVectorOfMember τ φ' → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ' → φ' ≠ 0 → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' → WhittakerFactorsOverFinitePlaces g φ' Wi Wf' →
    InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf

def T3 : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i' (τ' : ArtinGalois.PW.Mem Tw i') (φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Wi : ArF k (2 * n + 1)) Wf',
    IsVectorOfMember τ' φ' → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ' → φ' ≠ 0 → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ' Wf' → WhittakerFactorsOverFinitePlaces g φ' Wi Wf' →
    ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ φ Wf, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ φ ≠ 0 ∧
      InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf

def ArchimedeanFactorsAssembly : Prop := T2 → T3 → ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.TransY

end ArtinGalois.AutomorphicHeckeAnalysis.ArchimedeanFactorTransitivity
