import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.LocalDataGlobalProperties

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def GaugeTorusIntegralConverges : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (e : Fin m → ℝ), (∀ i, 1 < e i) → ∃ N : ℕ, ∀ M, ∫⁻ t : Fin m → (Ad k)ˣ,
  ENNReal.ofReal (∏ i, gz N M (rt t i).val * Real.exp (e i * ln (rt t i))) ∂(Measure.pi fun _ => Measure.haar) < ⊤
def St_L1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : G k m → ℂ), IsGaugeDominated A → ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, ∀ C : ℝ,
  ∫⁻ h, (⨆ o ∈ (BoundedEntriesSet₂ C : Set (G k m)), ‖A (h * o)‖ₑ) * ENNReal.ofReal (Real.exp (σ * lnd h)) ∂qm k m 0 < ⊤
abbrev RationalUnipotentCosets (k : Type) [Field k] (m : ℕ) : Type := Quotient (QuotientGroup.rightRel (Subgroup.closure {y : GL (Fin m) k | Uni y}))
def UnfoldingNonnegative : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ), Countable (RationalUnipotentCosets k m) ∧ ∀ f : G k m → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow 0 f →
  ∫⁻ g, f g ∂qm k m 0 = ∫⁻ g, ∑' γ : RationalUnipotentCosets k m, f (rat γ.out * g) ∂qm k m m
def UnfoldingIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (B : G k m → ℂ), Measurable B → IsInvariantRationalUnipotentFromRow 0 B → Integrable B (qm k m 0) →
  Integrable (sumOverUnipotentCosets B) (qm k m m) ∧ ∫ g, sumOverUnipotentCosets B g ∂qm k m m = ∫ g, B g ∂qm k m 0
def St_sum : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A : G k m → ℂ), IsGaugeDominated A → IsUnipotentEquivariant₃ c A → Continuous (sumOverUnipotentCosets A) ∧ IsInvariantRationalUnipotentFromRow m (sumOverUnipotentCosets A)
def UnipotentCosetIntegralAveraging : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m p : ℕ) (F : G k m → ℂ), p < m → Measurable F → IsInvariantRationalUnipotentFromRow 0 F → IsInvariantUnipotentTrivialColumns (p + 1) F → Integrable F (qm k m 0) →
  ∫ g, F g ∂qm k m 0 = ∫ g, avg (fun x : Fin p → Ad k => F (col p x * g)) ∂qm k m 0
def WhittakerReplacementInIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m), Measurable A → IsUnipotentEquivariant₃ c A → IsInvariantRationalUnipotentFromRow m φ →
  Integrable A (qm k m 0) → ∫ g, A g * φ g ∂qm k m 0 = ∫ g, A g * co (-c) 0 φ g ∂qm k m 0
def GaugeDominatedZetaHalfPlane : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (A : G k m → ℂ), IsGaugeDominated A → IsUnipotentEquivariant₃ c A → ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ ≤ s.re →
  Integrable (fun g => sumOverUnipotentCosets A g * exp (s * lnd g)) (qm k m m) ∧ ∀ φ : AdelicBoundedContinuous k m, IsInvariantRationalUnipotentFromRow m φ →
    ∫ g, sumOverUnipotentCosets A g * φ g * exp (s * lnd g) ∂qm k m m = zt (-c) A φ s
def EntireBoundedOffStripIsConstant : Prop := ∀ (E : ℂ → ℂ) (σ C : ℝ), IsEntireFiniteOrderInStrips E → (∀ s : ℂ, σ ≤ |s.re| → ‖E s‖ ≤ C) → ∃ c, ∀ s, E s = c
def FourierLaplaceUniqueness : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (w : X → ℂ) (σ a b : ℝ), Measurable l →
  Integrable (fun x => w x * exp (σ * l x)) μ → (∀ t : ℝ, ∫ x, w x * exp ((σ + t * I) * l x) ∂μ = 0) →
  ∫ x in {x | l x ∈ Set.Icc a b}, w x ∂μ = 0
def MellinInversionIdentity : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (u v : X → ℂ) (E : ℂ → ℂ) (σ a b : ℝ), Measurable l →
  IsEntireFiniteOrderInStrips E → (∀ s : ℂ, σ < s.re → Integrable (fun x => u x * exp (s * l x)) μ ∧ Integrable (fun x => v x * exp (-s * l x)) μ ∧
    ∫ x, u x * exp (s * l x) ∂μ = E s ∧ ∫ x, v x * exp (-s * l x) ∂μ = E (-s)) → ∫ x in {x | l x ∈ Set.Icc a b}, (u x - v x) ∂μ = 0
def RankinSelbergSumInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (c : k) (a : G k m → ℂ), IsWhittakerTypeWeight T c a → ∃ M, IsModulus₂ T M ∧
  ∀ (W : G k (m + 1) → ℂ) p, Fam T c W → IsUnipotentFromRow m p → Cong T M (rat p) → sumOverUnipotentCosets (rs (fun g => W (g * rat p)) a) 1 = sumOverUnipotentCosets (rs W a) 1

def FiniteOrderInStripsRules : Prop := (∀ E E', IsEntireFiniteOrderInStrips E → IsEntireFiniteOrderInStrips E' → IsEntireFiniteOrderInStrips (E * E')) ∧ (∀ E c, IsEntireFiniteOrderInStrips E → IsEntireFiniteOrderInStrips fun s => E (s + c)) ∧ (∀ c, IsEntireFiniteOrderInStrips fun _ => c) ∧
  (∀ μ, Differentiable ℂ (rg μ) ∧ ∀ s, analyticOrderAt (rg μ) s = (μ.filter fun p => ∃ j : ℕ, s + p = -j).card) ∧
  ∀ (f g h : ℂ → ℂ) (σ : ℝ), Differentiable ℂ h → h ≠ 0 → ContinuousOn f {s | σ < s.re} → ContinuousOn g {s | σ < s.re} →
    (∀ s : ℂ, σ < s.re → f s * h s = g s * h s) → ∀ s : ℂ, σ < s.re → f s = g s

end GeneralLinearForms.ConverseTheoremPreliminaries
