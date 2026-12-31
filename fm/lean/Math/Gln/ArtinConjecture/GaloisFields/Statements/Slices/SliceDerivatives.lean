import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SD
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

abbrev SliceIntegrationDomain (g : GlobalChoices k) (N r : ℕ) : Type := (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)

def meas (g : GlobalChoices k) (N r : ℕ) : Measure (SliceIntegrationDomain g N r) :=
  (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)

def uu (g : GlobalChoices k) (N r : ℕ) (b : SliceIntegrationDomain g N r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0)

def mm (N : ℕ) {r : ℕ} (a : RamanujanSelberg.G k r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0)

def sP (g : GlobalChoices k) (N r : ℕ) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) : RamanujanSelberg.G k N :=
  g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (mm N a * uu g N r b)

def cnd {r : ℕ} (t : ValuationSlice k) (a : RamanujanSelberg.G k r) : Prop := ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)

def SliceIntegrand (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) : ℂ :=
  (if cnd t a then (ab a : ℂ) ^ (((N : ℂ) - r - 1) / 2) * (ab a : ℂ) ^ (M : ℂ) else 0) *
    (Φ (sP g N r a b) * ((g.Z N).χ (uu g N r b))⁻¹)

def ArchimedeanRowSize (g : GlobalChoices k) (N r : ℕ) (b : SliceIntegrationDomain g N r) : ℝ :=
  ∑ w : InfinitePlace k, ∑ i : Fin N, ∑ c : Fin N, if i.val < r then ‖cI w (uu g N r b) i c‖ else 0

def IntegrandDerivativeMajorant (g : GlobalChoices k) (N r : ℕ) (Φf : RamanujanSelberg.G k N → ℂ) (M κ : ℝ) (j : ℕ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) : ℝ :=
  (if cnd t a then ab a ^ (((N : ℝ) - r - 1) / 2 + M) else 0) * (1 + ArchimedeanRowSize g N r b) ^ j *
    (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) ^ (-κ)) * ‖Φf (sP g N r a b)‖

def eT {r : ℕ} (a : RamanujanSelberg.G k r) (x : LieAlgebraBasisIndex k r) (s : ℝ) : RamanujanSelberg.G k r :=
  a * complexPlaceInclusion₂ x.1 (Matrix.isUnit_exp ((s : ℂ) • x.X)).unit

end ArtinGalois.AutomorphicHeckeAnalysis.SD
namespace ArtinGalois.AutomorphicHeckeAnalysis.SD
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

def DifferentiationUnderIntegral₂ : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (β : Type) [MeasurableSpace β] (μ : Measure β)
  (G : RamanujanSelberg.G k r → β → ℂ) (j : ℕ),
  (∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, AEStronglyMeasurable (fun b => der d (fun a' => G a' b) a) μ) →
  (∀ d : List (LieAlgebraBasisIndex k r), d.length < j → ∀ (x : LieAlgebraBasisIndex k r) (a : RamanujanSelberg.G k r) (b : β),
    DifferentiableAt ℝ (fun s : ℝ => der d (fun a' => G a' b) (eT a x s)) 0) →
  (∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, ∃ Bd : β → ℝ, Integrable Bd μ ∧
    ∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → ∀ b, ‖der d (fun a' => G a' b) (eT a x s)‖ ≤ Bd b) →
  ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, der d (fun a' => ∫ b, G a' b ∂μ) a = ∫ b, der d (fun a' => G a' b) a ∂μ

def IntegrandPointwiseDifferentiable : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (l : (k →+* ℂ) → Multiset ℤ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa →
  ∀ (M : ℝ) (j : ℕ), ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (d : List (LieAlgebraBasisIndex k r)), d.length ≤ j →
      (∀ a b, ‖der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) a‖ ≤
        C * IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ d.length t a b) ∧
      (∀ a, AEStronglyMeasurable (fun b => der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) a)
        (meas g (2 * n + 1) r)) ∧
      (d.length < j → ∀ (x : LieAlgebraBasisIndex k r) a b,
        DifferentiableAt ℝ (fun s : ℝ => der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) (eT a x s)) 0)

def MajorantIntegralBound : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∀ K : ℝ,
  ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ,
  ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
      ∃ Bd : SliceIntegrationDomain g (2 * n + 1) r → ℝ, Integrable Bd (meas g (2 * n + 1) r) ∧
        (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → ∀ b, IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ j t (eT a x s) b ≤ Bd b) ∧
        ∫ b, Bd b ∂(meas g (2 * n + 1) r) ≤ C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a

def MajorantIntegralOfFubini : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → MajorantIntegralBound
def PointwiseIntegrandStatement : Prop := IntegrandPointwiseDifferentiable
def J : Prop := IntegrandPointwiseDifferentiable → MajorantIntegralBound → ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDecayOfArchimedeanRegularity
def DifferentiationUnderIntegralClaim : Prop := DifferentiationUnderIntegral₂
def SliceDerivativeOfDomination : Prop := DifferentiationUnderIntegral₂ → IntegrandPointwiseDifferentiable → MajorantIntegralBound → ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDerivativeConjunction
end ArtinGalois.AutomorphicHeckeAnalysis.SD
