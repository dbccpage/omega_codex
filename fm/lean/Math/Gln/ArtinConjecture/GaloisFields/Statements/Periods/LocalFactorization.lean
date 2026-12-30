import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.UnfoldedFubini
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo

local instance inst_measurableSpace_gl_adicCompletion {k : Fld} [NumberField k] (N : ℕ) (w : RamanujanSelberg.Pl k) :
    MeasurableSpace (GL (Fin N) (w.adicCompletion k)) := borel _
local instance inst_borelSpace_gl_adicCompletion {k : Fld} [NumberField k] (N : ℕ) (w : RamanujanSelberg.Pl k) : BorelSpace (GL (Fin N) (w.adicCompletion k)) := ⟨rfl⟩
local instance instMMat (N : ℕ) : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _

section defs
variable {k : Fld} [NumberField k] [IsCMField k]

def FixedTimesCentreSubgroup (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) := ConjugationFixedSubgroup g N ⊔ Subgroup.center (RamanujanSelberg.G k N)
def IsHaarOnFixedTimesCentre (g : GlobalChoices k) {N : ℕ} (νH : Measure (RamanujanSelberg.G k N)) : Prop :=
  νH ≠ 0 ∧ IsFiniteMeasureOnCompacts νH ∧ νH ((FixedTimesCentreSubgroup g N : Set (RamanujanSelberg.G k N))ᶜ) = 0 ∧
    ∀ h ∈ FixedTimesCentreSubgroup g N, νH.map (fun x => h * x) = νH ∧ νH.map (fun x => x * h) = νH
def IntegralOffPlacesIndicator (E : Finset (places k).V) {N : ℕ} (y : RamanujanSelberg.G k N) : ℝ :=
  if ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w N then 1 else 0
def LocalAt (v : (places k).V) {N : ℕ} {α : Type} (f : RamanujanSelberg.G k N → α) : Prop :=
  ∀ y y' : RamanujanSelberg.G k N, cpt v.1 y = cpt v.1 y' → cpt (conjOf v.1) y = cpt (conjOf v.1) y' → f y = f y'
def integralAbovePlace {N : ℕ} (μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin N) (w.adicCompletion k))) (v : (places k).V)
    (f : RamanujanSelberg.G k N → ℂ) : ℂ :=
  if (places k).split v then ∫ a, ∫ b, f (RamanujanSelberg.finitePlaceEmbedding v.1 a * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) b) ∂μw (conjOf v.1) ∂μw v.1
  else ∫ a, f (RamanujanSelberg.finitePlaceEmbedding v.1 a) ∂μw v.1
def LocHaar {N : ℕ} (μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin N) (w.adicCompletion k))) : Prop :=
  ∀ w : RamanujanSelberg.Pl k, (μw w).IsHaarMeasure ∧ μw w (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion k))) = 1
def locPhi (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split v then (g.Qs v h).SplitTestFunctionOfWhittaker (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf) (cpt (g.Qs v h).w s).val
  else (g.Qi v h).InertTestFunctionOfWhittaker (Wf (g.Qi v h).w) (cpt (g.Qi v h).w s).val
end defs

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
def locΦ (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split v then (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h (cpt (g.Qs v h).w s).val
  else (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h (cpt (g.Qi v h).w s).val
def PeriodIntegrand (S : Sys T Tw n gc g κ O) (d : UnfoldingMeasureData g (2 * n + 1)) (i : ArtinGalois.PW.Fam Tw) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (y : RamanujanSelberg.G k (2 * n + 1)) : ℂ := S.Φ i 0 (g.act 1 y) * conj (globalPeriod d (rt φ y))
def IsCutoffOnTestSupport (S : Sys T Tw n gc g κ O) (νH : Measure (RamanujanSelberg.G k (2 * n + 1))) (β : RamanujanSelberg.G k (2 * n + 1) → ℝ) : Prop :=
  (∀ y, 0 ≤ β y) ∧ Measurable β ∧
  (∀ C : Set (RamanujanSelberg.G k (2 * n + 1)), IsCompact C →
    IsCompact (closure {y | β y ≠ 0 ∧ ∃ h ∈ FixedTimesCentreSubgroup g (2 * n + 1), ∃ x ∈ C, y = h * x})) ∧
  ∀ i y, S.Φ i 0 (g.act 1 y) ≠ 0 → ∫ h, β (h * y) ∂νH = 1
end sys

def W : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB → SysCen → ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∃ νH : Measure (RamanujanSelberg.G k (2 * n + 1)), IsHaarOnFixedTimesCentre g νH ∧ ∃ CW : ℂ, ∀ β, IsCutoffOnTestSupport S νH β →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) φ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    unfoldedIntegral d (S.Φ i 0) φ = CW * ∫ y, (β y : ℂ) * PeriodIntegrand S d i φ y ∂(g.Z (2 * n + 1)).μ

def GeneralLinearAdelicFubini : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
  ∃ μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin N) (w.adicCompletion k)), LocHaar μw ∧
  ∀ E : Finset (places k).V, ∃ (κ : ℂ) (μI : Measure (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ)),
  ∀ (F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ) (f : (places k).V → RamanujanSelberg.G k N → ℂ), (∀ v ∈ E, LocalAt v (f v)) →
    ∫ y, F (fun w => cI w y) * (∏ v ∈ E, f v y) * (IntegralOffPlacesIndicator E y : ℂ) ∂(g.Z N).μ =
      κ * (∫ m, F m ∂μI) * ∏ v ∈ E, integralAbovePlace μw v (f v)

def Hilbert90Cutoff : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → SysCen → ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ νH : Measure (RamanujanSelberg.G k (2 * n + 1)), IsHaarOnFixedTimesCentre g νH →
  ∀ μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin (2 * n + 1)) (w.adicCompletion k)), LocHaar μw →
  ∃ (βI : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) → ℝ)
    (βv : (places k).V → RamanujanSelberg.G k (2 * n + 1) → ℝ) (κv : (places k).V → ℂ),
    (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, LocalAt v (βv v)) ∧
    IsCutoffOnTestSupport S νH (fun y => βI (fun w => cI w y) * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, βv v y) * IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y) ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) Wf, InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
      integralAbovePlace μw v (fun y => (βv v y : ℂ) * locΦ S i v (g.act 1 y) * conj (locPhi g v Wf (g.act 1 y))) =
        κv v * locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi Wf

def PhiFac : Prop := ConjStd → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S →
  ∃ ΦI : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) → ℂ, ∀ i y,
    IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y = 1 →
    S.Φ i 0 (g.act 1 y) = ΦI (fun w => cI w y) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locΦ S i v (g.act 1 y)

def BarLoc : Prop := ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (w : RamanujanSelberg.Pl k)
  (y y' : RamanujanSelberg.G k N), cpt (conjOf w) y = cpt (conjOf w) y' → cpt w (g.bar y) = cpt w (g.bar y')

def PerInv : Prop := ConjStd → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ c : ArF k (2 * n + 1) → ℂ, (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ →
    TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
    globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf) →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∀ y, IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y = 1 →
    c (shI Wi y) * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v (shF Wf y) =
      c (shI Wi y) * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPhi g v Wf (g.act 1 y)
end ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
