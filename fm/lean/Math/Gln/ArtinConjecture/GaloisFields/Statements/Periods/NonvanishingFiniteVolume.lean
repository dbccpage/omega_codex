import Gln.ArtinConjecture.GaloisFields.Statements.Periods.NonvanishingVector
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.FlickerGoodVectors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodNonvanishingInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo

def FinVolFd : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (d : UnfoldingMeasureData g N), d.IsAdmissibleMeasureData →
  d.μF (d.DF ∩ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂) < ⊤

def TensorProductClauses {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (V : Submodule ℂ (ArF k (2 * n + 1))) : Prop := ∀ i (τ : ArtinGalois.PW.Mem Tw i),
  (∀ Wi ∈ V, ∀ Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
  (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Ws : Fin m → ArF k (2 * n + 1)) (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
    φ = ∑ j, φs j ∧ ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ (Wfs j) ∧
      WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
  (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
  (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
  (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))

def PerId {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (d : UnfoldingMeasureData g (2 * n + 1)) (c : ArF k (2 * n + 1) → ℂ) : Prop :=
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
    globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf

def ArchimedeanConstantNeZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ (V : Submodule ℂ (ArF k (2 * n + 1))) (c : ArF k (2 * n + 1) → ℂ), TensorProductClauses S V → PerId S d c →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π → ∃ Wi ∈ V, c Wi ≠ 0

def PartialAsaiValueNeZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 ≠ 0

def VectorPeriodNeZeroOfAsai : Prop := FinVolFd → Per2Y → TensorY → ArchimedeanConstantNeZero → PartialAsaiValueNeZero → ArtinGalois.AutomorphicHeckeAnalysis.FlickerGoodVectorPremises.PeriodNeZero → ArtinGalois.AutomorphicHeckeAnalysis.NonzeroPeriodVector.ExistsVectorPeriodNeZero

end ArtinGalois.AutomorphicHeckeAnalysis.PeriodNonvanishingInputs
