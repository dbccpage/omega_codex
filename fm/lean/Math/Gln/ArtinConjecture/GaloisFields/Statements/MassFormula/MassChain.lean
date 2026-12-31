import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Mz
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9

section defs
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev ArF (k : Fld) [NumberField k] (N : ℕ) : Type := (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ

def IsVectorOfMember {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ f ∧ φ ∈ ArtinGalois.Aut.SatakeSpan f

def IsKFiniteUnramifiedOff {N : ℕ} (E₀ : Finset (places k).V) (φ : RamanujanSelberg.G k N → ℂ) : Prop :=
  IsArchimedeanKFinite φ ∧
  (∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E₀, w ≠ v.1 ∧ w ≠ conjOf v.1) → ∀ x ∈ RamanujanSelberg.KO w N, ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ y) ∧
  ∀ v ∈ E₀, ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∃ U : Subgroup (GL (Fin N) (w.adicCompletion k)),
    IsOpen (U : Set (GL (Fin N) (w.adicCompletion k))) ∧ ∀ x ∈ U, ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ y

def WhittakerFactorsOverFinitePlaces (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (Wi : ArF k N)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ x, (g.Z N).WhittakerCoefficientAt φ x = Wi (fun w => cI w x) * ∏ᶠ w : RamanujanSelberg.Pl k, Wf w (cpt w x)

def InMod (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (E₀ : Finset (places k).V) (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  SphOff E₀ Wf ∧ ∀ v ∈ E₀,
    (∀ (h : (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → Wf (g.Qs v h).w ∈ σ₁.Wh (g.Qs v h).D.ψ ∧
      ConjugateWhittakerFunction (g.Qs v h).w Wf ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹) ∧
    (∀ (h : ¬ (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → Wf (g.Qi v h).w ∈ σ.Wh (g.Qi v h).Dx.ψ)

def TrK {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  ∃ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (y : RamanujanSelberg.G k (2 * n + 1)), IsVectorOfMember τ φ₀ ∧ IsArchimedeanKFinite φ₀ ∧ φ = fun x => φ₀ (x * y)

def localKirillovProductSameMeasure (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then kirD (g.Qs v h).D (Wf (g.Qs v h).w) (Wf' (g.Qs v h).w) *
    kirD (g.Qs v h).D (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ConjugateWhittakerFunction (g.Qs v h).w Wf')
  else (g.Qi v h).kirillovProduct₂ (Wf (g.Qi v h).w) (Wf' (g.Qi v h).w)
end defs

def MassChainProjection : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i, ∃ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ,
    (∀ τ, IsVectorOfMember τ (ψ τ) ∧ IsKFiniteUnramifiedOff (E0 S) (ψ τ)) ∧ (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) ∧
    ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2

def HeckeOrth2 : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ τ' : ArtinGalois.PW.Mem Tw i) (ψ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), τ' ≠ τ → IsVectorOfMember τ' ψ → IsVectorOfMember τ φ → peterssonProduct g ψ φ = 0

def Tensor : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∃ V : Submodule ℂ (ArF k (2 * n + 1)), ∀ i (τ : ArtinGalois.PW.Mem Tw i),
    (∀ Wi ∈ V, ∀ Wf, InMod g (E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ) (Ws : Fin m → ArF k (2 * n + 1))
      (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), φ = ∑ j, φs j ∧
      ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod g (E0 S) τ (Wfs j) ∧ WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
    (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
    (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))

def EventualUnfoldingIdentity : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData ∧ ∃ c : ℂ, ∃ κ₀ : ℕ,
  ∀ κ ≥ κ₀, ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i (τ : ArtinGalois.PW.Mem Tw i)
    (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → peterssonProduct g (g.θ (S.Φ i 0)) φ = c * unfoldedIntegral d (S.Φ i 0) φ

def MassChainPeriod : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData → ∃ c : ArF k (2 * n + 1) → ℂ,
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (E0 S) τ Wf → globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) (E0 S) 1 π 0 * ∏ v ∈ E0 S, locPer g v Wf

def MassChainNorm : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∃ c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ,
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf', Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
    TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (E0 S) τ Wf → InMod g (E0 S) τ Wf' →
    peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (E0 S) π : ℂ) * ∏ v ∈ E0 S, localKirillovProductSameMeasure g v Wf Wf'

def MassChainLocalIdentity : Prop := EventualUnfoldingIdentity → MassChainPeriod → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, SysW S → ∃ (C : ℂ) (I : ArF k (2 * n + 1) → ℂ),
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (E0 S) τ Wf →
    peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) (E0 S) 1 π 0) * I Wi *
      ∏ v ∈ E0 S, locInt g v (DsW S i 0).Φs (DsW S i 0).Φi Wf

def ArchimedeanFunctionalRepresented : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ (V : Submodule ℂ (ArF k (2 * n + 1))) (c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ)
    (C : ℂ) (I : ArF k (2 * n + 1) → ℂ),
    (∀ i (τ : ArtinGalois.PW.Mem Tw i),
      (∀ Wi ∈ V, ∀ Wf, InMod g (E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
        (Ws : Fin m → ArF k (2 * n + 1)) (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
        φ = ∑ j, φs j ∧ ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod g (E0 S) τ (Wfs j) ∧
          WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
      (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))) →
    (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf', Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (E0 S) τ Wf → InMod g (E0 S) τ Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (E0 S) π : ℂ) * ∏ v ∈ E0 S, localKirillovProductSameMeasure g v Wf Wf') →
    (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ →
      WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (E0 S) τ Wf →
      peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) (E0 S) 1 π 0) * I Wi *
        ∏ v ∈ E0 S, locInt g v (DsW S i 0).Φs (DsW S i 0).Φi Wf) →
    (∃ W₀ ∈ V, ∀ Wi ∈ V, c W₀ Wi = I Wi) ∨
      ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ → peterssonProduct g (g.θ (S.Φ i 0)) φ = 0

def KirillovWitnessesExist : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ Wf, CarriesBesselWhittakerWitnesses g (DsW S i 0).Φs (DsW S i 0).Φi τ (E0 S) Wf ∧
    InMod g (E0 S) τ Wf

def MassChainUnramifiedUpToFactor : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∃ (c : ℂ) (C : ℝ), 0 < C ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ 0 < PartialRankinSelbergResidue (base T) (E0 S) π ∧
      PartialAsaiContinuation (base T) (E0 S) 1 π 0 * (∏ v ∈ E0 S \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g (DsW S i 0).Φs (DsW S i 0).Φi τ v) *
        (((W0 T Tw n gc).Res π : ℝ) : ℂ) = c * ρ * AsC (W0 T Tw n gc) 1 π 0 * (PartialRankinSelbergResidue (base T) (E0 S) π : ℂ)

def AsRe : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    conj (PartialAsaiContinuation (base T) (E0 S) 1 π 0) = PartialAsaiContinuation (base T) (E0 S) 1 π 0

def MassChainOrthogonality : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i (ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ), (∀ τ, IsVectorOfMember τ (ψ τ)) →
    (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) → ∀ τ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ →
      peterssonProduct g (ψ τ) φ = peterssonProduct g (g.θ (S.Φ i 0)) φ

section bs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def BPart2 {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} (g : GlobalChoices k) (i : ArtinGalois.PW.Fam Tw)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (B : ℝ) : Prop :=
  ∃ b : (W0 T Tw n gc).S → ℝ, (∀ v : (W0 T Tw n gc).S, ∃ (h : (places k).split v.1) (E : SplitWhittakerFamily (g.Qs v.1 h) (2 * n) (Φs v.1 h))
      (o : E.Ω), Φs v.1 h = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ (g.Qs v.1 h).Bv (Φs v.1 h) (E.τ₁ o) (E.τ₂ o) (b v) ∧
      (E.τ₁ o).IsDual (E.τ₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
        Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v.1 h).w φ (E.τ₁ o)) ∧
    B = ∏ v : (W0 T Tw n gc).S, b v

def IsTiedLocalFactorProduct {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (B : ℝ) : Prop :=
  ∃ (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
    LocData S i f Φs Φi ∧ BPart2 (T := T) (gc := gc) g i Φs B
end bs

def TiedLocalFactorProductBound : Prop := SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank →
  FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, let W := W0 T Tw n gc
      (∀ i, ∃ B, IsTiedLocalFactorProduct S i B) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i B, IsTiedLocalFactorProduct S i B →
        C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ B ∧ B ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ))

def MassChainBesselValuesAtS : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i (B : ℝ), IsTiedLocalFactorProduct S i B → ∀ τ : ArtinGalois.PW.Mem Tw i,
    wtP (T := T) (gc := gc) g (DsW S i 0).Φs τ = B

def J9 : Prop := ResId → ResPos → MassUniq → MassChainProjection → MassChainBesselValuesAtS → TiedLocalFactorProductBound → Lift' → EventualUnfoldingIdentity → MassChainPeriod → MassChainNorm → Tensor → MassChainLocalIdentity → ArchimedeanFunctionalRepresented →
  KirillovWitnessesExist → MassChainUnramifiedUpToFactor → AsRe → FinVol → HeckeOrth2 → LocalValueUnique →
  AsPos' → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → SysCen → SpanLoc → SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar →
  In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation → MassN3

def MassChainProjectionOfAdmissible : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaTranslateAdmissible → ArtinGalois.AutomorphicHeckeAnalysis.Sp.SpectralFinitenessCM → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaComponentMemFamily → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → MassChainProjection
def MassChainBesselValuesOfElliptic : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → MassChainBesselValuesAtS
def XBv : Prop := ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → TiedLocalFactorProductBound
def UnfoldingOfWeilFormula : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality → ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → FinVol → EventualUnfoldingIdentity
def MassChainPeriodOfWeilFormula : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → MassChainPeriod
def MassChainNormOfWeilFormula : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → MassChainNorm
def XTensor : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol → Tensor
def MassChainLocalOfWeilFormula : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → FinVol → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → MassChainLocalIdentity
def XArchR : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol → HeckeOrth2 → MassChainProjection → ArchimedeanFunctionalRepresented
def KirillovWitnessesOfWeylFormula : Prop := ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → KirillovWitnessesExist ∧ MassChainUnramifiedUpToFactor
def MassChainVolumeHeckeOrthogonality : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol ∧ HeckeOrth2
def XAsRe : Prop := AsRe
end ArtinGalois.AutomorphicHeckeAnalysis.Mz
