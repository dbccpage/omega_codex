import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo

def GlobalPeriodNonvanishing : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π → ∃ φ Wi Wf, IsVectorOfMember τ φ ∧
      IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf ∧ InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf ∧ globalPeriod d φ ≠ 0

def TrLoc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (E₀ : Finset (places k).V)
  {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi : ArF k (2 * n + 1))
  (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (v : (places k).V) (h : ¬ (places k).split v)
  (a : (g.Qi v h).y.G (2 * n + 1)), IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    ∃ y ∈ ConjugationFixedSubgroup g (2 * n + 1), IsVectorOfMember τ (rt φ y) ∧ WhittakerFactorsOverFinitePlaces g (rt φ y) Wi
      (Function.update Wf (g.Qi v h).w ((g.Qi v h).tr (Matrix.GeneralLinearGroup.map (g.Qi v h).e.f a) (Wf (g.Qi v h).w)))

def RepLoc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (E₀ : Finset (places k).V)
  {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi : ArF k (2 * n + 1))
  (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (v : (places k).V) (h : ¬ (places k).split v)
  (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)) (W' : (g.Qi v h).x.G (2 * n + 1) → ℂ),
  v ∈ E₀ → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf → IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc (g.Qi v h).w φ₀ σ →
    W' ∈ σ.Wh (g.Qi v h).Dx.ψ → ∃ φ', IsVectorOfMember τ φ' ∧ IsKFiniteUnramifiedOff E₀ φ' ∧ WhittakerFactorsOverFinitePlaces g φ' Wi (Function.update Wf (g.Qi v h).w W')

def InertWhittakerModelsAgree : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw}
  (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V) (h : ¬ (places k).split v) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ)
  (σ σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → IsFormOfMember τ φ' →
    ArtinGalois.Aut.Loc (g.Qi v h).w φ' σ' → σ'.Wh (g.Qi v h).Dx.ψ = σ.Wh (g.Qi v h).Dx.ψ

def PerInvV2 : Prop := Per2Y → GlobalPeriodNonvanishing → RepLoc → TrLoc → InertWhittakerModelsAgree → ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.PerInvV
end ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises
