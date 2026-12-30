import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Mt
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

section defs
variable {k : Fld} [NumberField k] [IsCMField k]

def IsSplitRepresentingWhittakerPair (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (h : (places k).split v)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1))
    (Wb₁ Wb₂ : (g.Qs v h).x.G (2 * n + 1) → ℂ) : Prop :=
  Wb₁ ∈ σ₁.Wh (g.Qs v h).D.ψ ∧ Wb₂ ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹ ∧
  ∀ W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ, ∀ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹,
    kirD (g.Qs v h).D Wb₁ W₁ * kirD (g.Qs v h).D Wb₂ W₂ =
      (g.Qs v h).haarIntegralModCenter fun s => Φv s * conj ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂ s)
def IsInertRepresentingWhittakerVector (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (h : ¬ (places k).split v)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1))
    (Wb : (g.Qi v h).x.G (2 * n + 1) → ℂ) : Prop :=
  Wb ∈ σ.Wh (g.Qi v h).Dx.ψ ∧ ∀ W ∈ σ.Wh (g.Qi v h).Dx.ψ,
    (g.Qi v h).kirillovProduct₂ Wb W = ∫ s, Φv s * conj ((g.Qi v h).InertTestFunctionOfWhittaker W s) ∂nμ (g.Qi v h) (2 * n)

def locInt (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then
    (g.Qs v h).haarIntegralModCenter fun s => Φs v h s * conj ((g.Qs v h).SplitTestFunctionOfWhittaker (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf) s)
  else ∫ s, Φi v h s * conj ((g.Qi v h).InertTestFunctionOfWhittaker (Wf (g.Qi v h).w) s) ∂nμ (g.Qi v h) (2 * n)

def CarriesBesselWhittakerWitnesses {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (g : GlobalChoices k)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i)
    (Sg : Finset (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  SphOff Sg Wf ∧ ∀ v ∈ Sg,
    (∀ h : (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂ ∧ IsSplitRepresentingWhittakerPair g v h (Φs v h) σ₁ σ₂ (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf)) ∧
    (∀ h : ¬ (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ ∧ IsInertRepresentingWhittakerVector g v h (Φi v h) σ (Wf (g.Qi v h).w))
end defs

def IsZeroOrIsotypic {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i)
    (ψ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop := ψ = 0 ∨ Iso τ ψ

def IsotypicProjectionAllowingZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i, ∃ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, IsZeroOrIsotypic τ (ψ τ)) ∧
    (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) ∧
    ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2

def GlobalIdentityAllowingZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ∃ a : ℂ, ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, IsZeroOrIsotypic τ (ψ τ)) → (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) →
    ∀ τ (π : Form k), Match T gc Tw n i τ π →
      (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * (((W0 T Tw n gc).Res π : ℝ) : ℂ) = a * AsC (W0 T Tw n gc) 1 π 0 * wtP (T := T) (gc := gc) g Φs τ

def TensorFactorisationAllowingZero : Prop := GlobalUnfoldingIdentity → Per → Norm → Arch → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O,
  ∃ (c : ℂ) (E : Finset (places k).V), ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, IsZeroOrIsotypic τ (ψ τ)) → (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) →
    ∀ Sg, Large T Tw n gc g i f Φs Φi E Sg → ∀ τ (π : Form k), Match T gc Tw n i τ π →
      (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * (PartialRankinSelbergResidue (base T) Sg π : ℂ) = c * PartialAsaiContinuation (base T) Sg 1 π 0 * ∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v

def Orth : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i (ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ), (∀ τ, IsZeroOrIsotypic τ (ψ τ)) →
    (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) → ∀ τ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), Iso τ φ →
      peterssonProduct g (ψ τ) φ = peterssonProduct g (g.θ (S.Φ i 0)) φ

def Loc2 : Prop := GlobalUnfoldingIdentity → Per → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) (Sg : Finset (places k).V), ∃ (C : ℂ)
    (I : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ),
  ∀ i f Φs Φi, LocData S i f Φs Φi → Large T Tw n gc g i f Φs Φi ∅ Sg →
    ∀ τ (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → Iso τ φ → IsArchimedeanKFinite φ → WhittakerFactorsOverPlaces g φ Wi Wf → SphOff Sg Wf →
      peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) Sg 1 π 0) * I Wi * ∏ v ∈ Sg, locInt g v Φs Φi Wf

def Riesz : Prop := Orth → Loc2 → GlobalUnfoldingIdentity → Per → Norm → Arch → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O,
  ∃ (C : ℂ) (W0i : InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) (E : Finset (places k).V),
  ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, IsZeroOrIsotypic τ (ψ τ)) → (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) →
    ∀ Sg, Large T Tw n gc g i f Φs Φi E Sg → ∀ τ (π : Form k), Match T gc Tw n i τ π →
      ∃ (l : ℂ) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
        Iso τ φ ∧ WhittakerFactorsOverPlaces g φ W0i Wf ∧ CarriesBesselWhittakerWitnesses g Φs Φi τ Sg Wf ∧ ψ τ = l • φ ∧
        l * (PartialRankinSelbergResidue (base T) Sg π : ℂ) = C * PartialAsaiContinuation (base T) Sg 1 π 0

def Prod : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ∃ E : Finset (places k).V, ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ Sg, Large T Tw n gc g i f Φs Φi E Sg → ∀ (τ : ArtinGalois.PW.Mem Tw i) Wf, CarriesBesselWhittakerWitnesses g Φs Φi τ Sg Wf →
      ∏ᶠ w : RamanujanSelberg.Pl k, Wf w 1 = ∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v

def FinVol : Prop := Hyps → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
  (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤

def HeckeOrth : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ τ' : ArtinGalois.PW.Mem Tw i) (ψ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), τ' ≠ τ → Iso τ' ψ → Iso τ φ → peterssonProduct g ψ φ = 0

def LocalValueUnique : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i),
  (∀ (v : (places k).V) (h : (places k).split v) (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ σ₁' σ₂' : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) (b b' : ℂ),
    IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → (g.Qs v h).Bv Φv σ₁ σ₂ b →
    IsFormOfMember τ φ' → ArtinGalois.Aut.Loc (g.Qs v h).w φ' σ₁' → σ₁'.IsDual σ₂' → (g.Qs v h).Bv Φv σ₁' σ₂' b' → b = b') ∧
  ∀ (v : (places k).V) (h : ¬ (places k).split v) (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)) (b b' : ℂ),
    IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) Φv σ b →
    IsFormOfMember τ φ' → ArtinGalois.Aut.Loc (g.Qi v h).w φ' σ' → (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) Φv σ' b' → b = b'

def J : Prop := ResId → ResPos → MassUniq → IsotypicProjectionAllowingZero → AtS → GlobalUnfoldingIdentity → Per → Norm → Arch → Unr → Loc2 → Riesz → FinVol →
  HeckeOrth → LocalValueUnique → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.YId
def GlobalMassOfPieces : Prop := Per → Norm → GlobalUnfoldingIdentity → Arch → Unr → Loc2 → Riesz → FinVol → HeckeOrth → LocalValueUnique → ArtinGalois.BaseChangeLemmaOfInputs.GlobalIdentityOfResiduePositive
def XLoc2 : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → FinVol → Loc2
def XRiesz : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → FinVol → Orth → Loc2 → Riesz
def FiniteVolumeHeckeOrthogonality : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → FinVol ∧ HeckeOrth
def LocalValueUniqueClaim : Prop := LocalValueUnique
def OrthogonalityOfHeckeOrthogonality : Prop := FinVol → HeckeOrth → Orth
def XProj0 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaTranslateAdmissible → ArtinGalois.AutomorphicHeckeAnalysis.Sp.CuspFormFiniteEigenSum → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaComponentMemFamily → IsotypicProjectionAllowingZero
end ArtinGalois.AutomorphicHeckeAnalysis.Mt
