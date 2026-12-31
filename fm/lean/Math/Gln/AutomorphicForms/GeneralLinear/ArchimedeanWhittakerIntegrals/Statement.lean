import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Defs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.WeakEquations

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
def uk (k : 𝕜ˣ → ℂ) (t : 𝕜) : ℂ := if h : t = 0 then 0 else k (Units.mk0 t h)
def cj (j : ℕ) (t : 𝕜) (z : Fin j → 𝕜) : GL (Fin n) 𝕜 := gm fun a b =>
  if b.val = 0 then (if a.val = 0 then t else if h : a.val - 1 < j then z ⟨a.val - 1, h⟩ else 0) else if a = b then 1 else 0
def uj (j : ℕ) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : GL (Fin n) 𝕜 := gm fun a b =>
  if a.val = 0 then (if b.val = 0 then t else if h : j + 2 ≤ b.val then y ⟨b.val - (j + 2), by have := b.isLt; omega⟩ else 0) else if a = b then 1 else 0
def lw (b : Tri r → 𝕜) : GL (Fin r) 𝕜 := gm fun a c => tri b c a
def eps (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : 𝕜ˣ := (-1) ^ (n - 1)
def L3 (W : GL (Fin n) 𝕜 → ℂ) (kL : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜) (j : ℕ) (p : 𝕜 × (Fin j → 𝕜)) : ℂ :=
  W (cj j p.1 p.2 * g) * uk (fun t => kL (a * t)) p.1 * (md p.1 ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ)
def R3 (W : GL (Fin n) 𝕜 → ℂ) (kR : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜) (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) : ℂ :=
  W (sg n * uj j p.1 p.2 * g) * uk (fun t => kR (eps 𝕜 n * a * t)) p.1 * (md p.1 ^ (-((n : ℝ) - 1) / 2 + j - 1) : ℝ)
def L4 (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (kL : Fin r → 𝕜ˣ → ℂ) (a : Fin r → 𝕜ˣ) (g : GL (Fin n) 𝕜) (b : Tri r → 𝕜) : ℂ :=
  W (up h (lw b) * g) * ∏ i : Fin r, uk (fun t => kL i (a i * t)) (b (dgT i)) * (md (b (dgT i)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ)
def R4 (W : GL (Fin n) 𝕜 → ℂ) (kR : Fin r → 𝕜ˣ → ℂ) (a : Fin r → 𝕜ˣ) (g : GL (Fin n) 𝕜) (p : (Tri r → 𝕜) × (Fin r → Fin (n - r - 1) → 𝕜)) : ℂ :=
  W (sg n ^ r * hY (lw p.1) p.2 * g) * ∏ i : Fin r, uk (fun t => kR i (eps 𝕜 n * a i * t)) (p.1 (dgT i)) * (md (p.1 (dgT i)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ)
def IsLowerTriangularBlockSum (X : GL (Fin n) 𝕜) : Prop := (∀ a b, a < b → X.val a b = 0) ∧ ∃ q : Fin n, (∀ a, X.val a q = if a = q then 1 else 0) ∧
  (∀ b, X.val q b = if q = b then 1 else 0) ∧ ∀ a b, b < q → q < a → X.val a b = 0

def St_dec : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ), IsWhittakerTypeWithGauges c W → ∀ N : ℕ, ∃ (M : ℕ) (C : ℝ), ∀ (g X : GL (Fin n) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g →
  IsLowerTriangularBlockSum X → ‖W (X * g)‖ * (1 + ‖(fun a b => X.val a b : Mx n 𝕜)‖) ^ N ≤ C * (R * ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹) ^ M
def St_P3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (W : GL (Fin n) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  FEk μ (MonoidHom.id _) kL kR W → ∀ j, j + 2 ≤ n → ∀ (a : 𝕜ˣ) (g : GL (Fin n) 𝕜), Integrable (L3 W kL a g j) (μ.prod (Measure.pi fun _ => μ)) ∧
    Integrable (R3 W kR a g j) (μ.prod (Measure.pi fun _ => μ)) ∧ ∫ p, L3 W kL a g j p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g j p ∂μ.prod (Measure.pi fun _ => μ)
def St_P4 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (h : r < n) (W : GL (Fin n) 𝕜 → ℂ) (kL kR : Fin r → 𝕜ˣ → ℂ), IsWhittakerTypeWithGauges 1 W →
  (∀ i, IsRapidDecayAtZeroAndInfinity (kL i) ∧ IsRapidDecayAtZeroAndInfinity (kR i) ∧ FEk μ (MonoidHom.id _) (kL i) (kR i) W) → ∀ (a : Fin r → 𝕜ˣ) (g : GL (Fin n) 𝕜), Integrable (L4 h.le W kL a g) (Measure.pi fun _ => μ) ∧
    Integrable (R4 W kR a g) ((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))) ∧
    ∫ b, L4 h.le W kL a g b ∂Measure.pi (fun _ => μ) = ∫ p, R4 W kR a g p ∂(Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))

end GeneralLinearForms.ArchimedeanWhittakerIntegrals
