import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces

section defs
variable {k : Fld} [NumberField k] [IsCMField k]

def ConjugationFixedSubgroup (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  (Matrix.GeneralLinearGroup.map g.c.toRingHom).eqLocus (MonoidHom.id _)
def RationalScalarSubgroup (N : ℕ) : Subgroup (RamanujanSelberg.G k N) := Subgroup.closure
  {x | ∃ z : kˣ, x = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z)}
def determinantSlab₂ {N : ℕ} : Set (RamanujanSelberg.G k N) := {x | 1 ≤ ab x ∧ ab x ≤ 2}

structure UnfoldingMeasureData (g : GlobalChoices k) (N : ℕ) where
  μF : Measure (RamanujanSelberg.G k N)
  DF : Set (RamanujanSelberg.G k N)
  DK : Set (RamanujanSelberg.G k N)
def UnfoldingMeasureData.IsAdmissibleMeasureData {g : GlobalChoices k} {N : ℕ} (d : UnfoldingMeasureData g N) : Prop :=
  d.μF ≠ 0 ∧ IsFiniteMeasureOnCompacts d.μF ∧ d.μF ((ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N))ᶜ) = 0 ∧
  (∀ h ∈ ConjugationFixedSubgroup g N, d.μF.map (fun x => h * x) = d.μF ∧ d.μF.map (fun x => x * h) = d.μF) ∧
  IsFundamentalDomain (↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N)) d.DF d.μF ∧
  IsFundamentalDomain (↥((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N)) d.DK (g.Z N).μ

def globalPeriod {g : GlobalChoices k} {N : ℕ} (d : UnfoldingMeasureData g N) (φ : RamanujanSelberg.G k N → ℂ) : ℂ := ∫ x in d.DF ∩ determinantSlab₂, φ x ∂d.μF
def peterssonProduct (g : GlobalChoices k) {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ) : ℂ := ∫ x in (g.Z N).D ∩ determinantSlab₂, φ x * conj (ψ x) ∂(g.Z N).μ
def unfoldedIntegral {g : GlobalChoices k} {N : ℕ} (d : UnfoldingMeasureData g N) (Φ φ : RamanujanSelberg.G k N → ℂ) : ℂ :=
  ∫ x in d.DK ∩ determinantSlab₂, Φ (g.act 1 x) * conj (φ x) ∂(g.Z N).μ

def WhittakerFactorsOverPlaces (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (Wi : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ x, (g.Z N).WhittakerCoefficientAt φ x = (∏ w, Wi w (cI w x)) * ∏ᶠ w : RamanujanSelberg.Pl k, Wf w (cpt w x)
def SphOff {N : ℕ} (Sg : Finset (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ Sg, w ≠ v.1 ∧ w ≠ conjOf v.1) → Wf w 1 = 1 ∧ ∀ x ∈ RamanujanSelberg.KO w N, ∀ y, Wf w (y * x) = Wf w y

def cjE (w w' : RamanujanSelberg.Pl k) : Option (w'.adicCompletion k ≃+* w.adicCompletion k) :=
  if h : ∃ e : w'.adicCompletion k ≃+* w.adicCompletion k, Continuous e ∧
      ∀ x : k, e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) then some h.choose else none
def ConjugateWhittakerFunction {N : ℕ} (w : RamanujanSelberg.Pl k) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ)
    (y : GL (Fin N) (w.adicCompletion k)) : ℂ :=
  match cjE w (conjOf w) with
  | some e => Wf (conjOf w) (Matrix.GeneralLinearGroup.map e.symm.toRingHom y)
  | none => 0

def locPer (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then (g.Qs v h).per (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf)
  else (g.Qi v h).per (Wf (g.Qi v h).w)
def localKirillovProduct (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then kirD (g.Qs v h).D (Wf (g.Qs v h).w) (Wf' (g.Qs v h).w) *
    kirD (g.Qs v h).Dm (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ConjugateWhittakerFunction (g.Qs v h).w Wf')
  else (g.Qi v h).kirillovProduct₂ (Wf (g.Qi v h).w) (Wf' (g.Qi v h).w)
def IsArchimedeanKFinite {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) : Prop := ∀ w : InfinitePlace k,
  FiniteDimensional ℂ (Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
    (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ (x * complexPlaceInclusion₂ w u)})

def nμ {G : Glob (maximalRealSubfield k) k} (Q : QL G) (m : ℕ) : Measure (Q.BorelMatrixSpace (m + 1)) :=
  if h : ∃ μ : Measure (Q.BorelMatrixSpace (m + 1)), Q.SMeas μ ∧ μ {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1 then h.choose else 0
def wtI {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) : ℂ :=
  if hb : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ ∧ (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) Φv σ b then hb.choose else 0
end defs

section parts
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def weightAtPlace (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {i : ArtinGalois.PW.Fam Tw}
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V) : ℂ :=
  if h : (places k).split v then wtS g v h (Φs v h) τ else if v ∈ (W0 T Tw n gc).S then 0 else wtI g v h (Φi v h) τ
def PartialAsaiContinuation (B : Base) (Sg : Finset B.V) (c : ℤˣ) (π : B.Form) : ℂ → ℂ :=
  if h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} ∧
      ∀ u : ℂ, 1 / 2 < u.re → G u = u * Apm c (sh (off Sg (B.dat π)) u) then h.choose else 0
def PartialRankinSelbergResidue (B : Base) (Sg : Finset B.V) (π : B.Form) : ℝ := ‖DDc B Sg π π 0‖
def Large (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (i : ArtinGalois.PW.Fam Tw)
    (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (E Sg : Finset (places k).V) : Prop :=
  (W0 T Tw n gc).S ⊆ Sg ∧ E ⊆ Sg ∧ ∀ v ∉ Sg, f v = 1 ∧ ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
    (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1
end parts

def GlobalUnfoldingIdentity : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData ∧ ∃ c : ℂ, ∀ κ (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), Iso τ φ →
    peterssonProduct g (g.θ (S.Φ i 0)) φ = c * unfoldedIntegral d (S.Φ i 0) φ

def Per : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ Sg : Finset (places k).V, ∃ c : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ,
  ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf,
    Match T gc Tw n i τ π → Iso τ φ → WhittakerFactorsOverPlaces g φ Wi Wf → SphOff Sg Wf →
    globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) Sg 1 π 0 * ∏ v ∈ Sg, locPer g v Wf

def Norm : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∀ Sg : Finset (places k).V, ∃ c : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) →
    (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ,
  ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf',
    Match T gc Tw n i τ π → Iso τ φ → Iso τ φ' → WhittakerFactorsOverPlaces g φ Wi Wf → WhittakerFactorsOverPlaces g φ' Wi' Wf' → SphOff Sg Wf → SphOff Sg Wf' →
    peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) Sg π : ℂ) * ∏ v ∈ Sg, localKirillovProduct g v Wf Wf'

def Arch : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∃ V : Set (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ), ∀ i (τ : ArtinGalois.PW.Mem Tw i),
    {Wi | ∃ φ Wf, Iso τ φ ∧ φ ≠ 0 ∧ IsArchimedeanKFinite φ ∧ WhittakerFactorsOverPlaces g φ Wi Wf} = V

def Tens : Prop := GlobalUnfoldingIdentity → Per → Norm → Arch → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O,
  ∃ (c : ℂ) (E : Finset (places k).V), ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, Iso τ (ψ τ)) → (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) →
    ∀ Sg, Large T Tw n gc g i f Φs Φi E Sg → ∀ τ (π : Form k), Match T gc Tw n i τ π →
      (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * (PartialRankinSelbergResidue (base T) Sg π : ℂ) = c * PartialAsaiContinuation (base T) Sg 1 π 0 * ∏ v ∈ Sg, weightAtPlace T Tw n gc g Φs Φi τ v

def Unr : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O,
  ∃ (c : ℂ) (E : Finset (places k).V), ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ Sg, Large T Tw n gc g i f Φs Φi E Sg → ∀ τ (π : Form k), Match T gc Tw n i τ π →
      0 < PartialRankinSelbergResidue (base T) Sg π ∧
      PartialAsaiContinuation (base T) Sg 1 π 0 * (∏ v ∈ Sg \ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v) * (((W0 T Tw n gc).Res π : ℝ) : ℂ) =
        c * AsC (W0 T Tw n gc) 1 π 0 * (PartialRankinSelbergResidue (base T) Sg π : ℂ)

def UnfoldingPeriodClaim : Prop := Per
def UnfoldingNormClaim : Prop := Norm
def UnfoldingOfThetaBounds : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality → GlobalUnfoldingIdentity
def UnfoldingArchimedeanClaim : Prop := Arch
def UnfoldingUnramifiedClaim : Prop := Unr
def J : Prop := Per → Norm → GlobalUnfoldingIdentity → Arch → Unr → ArtinGalois.BaseChangeLemmaOfInputs.GlobalIdentityOfResiduePositive
end ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
