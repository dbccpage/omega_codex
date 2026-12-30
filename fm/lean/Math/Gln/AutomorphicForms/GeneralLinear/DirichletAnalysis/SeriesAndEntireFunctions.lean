import Gln.AutomorphicForms.GeneralLinear.Background.Statement

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Classical

noncomputable section
namespace GeneralLinearForms.DirichletAnalysis
open GeneralLinearForms.SatakeSystemBackground

def PoleOn {ι : Type} (Q : ι → ℝ) (I : Set ℝ) (f : ι → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ x ∈ I, AnalyticAt ℂ g (x : ℂ)) ∧
    ∀ᶠ x : ℝ in atTop, HasSum (fun p => f p * ((Q p ^ (-x) : ℝ) : ℂ)) (g x + a / (x - 1))
def ul (u : ℕ → ℝ≥0∞) : ℝ≥0∞ := ((hyperfilter ℕ).map u).lim
def mean {ι : Type} (Q : ι → ℝ) (f : ι → ℝ≥0) : ℝ≥0∞ :=
  ul fun n => ((n : ℝ≥0∞) + 1)⁻¹ * ∑' p, (f p : ℝ≥0∞) * ENNReal.ofReal (Q p ^ (-(1 + 1 / ((n : ℝ) + 1))))
def Z (A : ℂ → ℂ) (ρ : ℂ) : ℕ := analyticOrderNatAt A ρ

def UltrafilterLimitRules : Prop := (∀ u, Tendsto u (hyperfilter ℕ) (𝓝 (ul u))) ∧ (∀ u c, Tendsto u (hyperfilter ℕ) (𝓝 c) → ul u = c) ∧
  (∀ (a : ℝ≥0) u u', ul (fun n => a * u n + u' n) = a * ul u + ul u') ∧
  ∀ u, ul u < ⊤ → ∀ᶠ n in hyperfilter ℕ, u n < ⊤

def DirichletMeanRules : Prop := ∀ (ι : Type) (Q : ι → ℝ), (∀ p, 1 < Q p) →
  (∀ (a : ℝ≥0) (f f' : ι → ℝ≥0), mean Q (fun p => a * f p + f' p) = a * mean Q f + mean Q f') ∧
  ∀ (f : ι → ℝ≥0) (η : ℝ), 0 < η → mean Q f < ⊤ → mean Q (fun p => (Q p ^ (-η)).toNNReal * f p) = 0

def St_landau : Prop := ∀ (ι : Type) (Q f : ι → ℝ) (g : ℂ → ℂ) (σ : ℝ), (∀ p, 1 < Q p) → (∀ p, 0 ≤ f p) →
  (∀ x : ℝ, σ < x → AnalyticAt ℂ g x) → (∀ᶠ x : ℝ in atTop, HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)) →
  ∀ x : ℝ, σ < x → HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)

def St_mean : Prop := ∀ (ι : Type) (Q : ι → ℝ) (f : ι → ℝ≥0) (a : ℂ), (∀ p, 1 < Q p) →
  PoleOn Q (Ici 1) (fun p => ((f p : ℝ) : ℂ)) a → ∃ r : ℝ≥0, ((r : ℝ) : ℂ) = a ∧ mean Q f = r

structure DirichletSeriesPoleRules {ι : Type} (Q : ι → ℝ) : Prop where
  add : ∀ I f f' a a', PoleOn Q I f a → PoleOn Q I f' a' → PoleOn Q I (fun p => f p + f' p) (a + a')
  smul : ∀ I f a (c : ℂ), PoleOn Q I f a → PoleOn Q I (fun p => c * f p) (c * a)
  sum : ∀ (κ : Type) (m : Multiset κ) I (f : κ → ι → ℂ) (a : κ → ℂ), (∀ i ∈ m, PoleOn Q I (f i) (a i)) →
    PoleOn Q I (fun p => (m.map fun i => f i p).sum) (m.map a).sum
  mono : ∀ I I' f a, I' ⊆ I → PoleOn Q I f a → PoleOn Q I' f a
  down : ∀ f a (η : ℝ), 0 < η → PoleOn Q (Ici 1) f a → PoleOn Q (Ici 1) (fun p => ((Q p ^ (-η) : ℝ) : ℂ) * f p) 0
  shift : ∀ f (σ y : ℝ), PoleOn Q (Ioi σ) f 0 → PoleOn Q (Ioi (σ + y)) (fun p => ((Q p ^ y : ℝ) : ℂ) * f p) 0
  uniq : ∀ f a a', PoleOn Q (Ici 1) f a → PoleOn Q (Ici 1) f a' → a = a'
  conv : ∀ (f : ι → ℂ) (σ : ℝ), (∀ x : ℝ, σ < x → Summable fun p => ‖f p‖ * Q p ^ (-x)) → PoleOn Q (Ioi σ) f 0
def St_pole : Prop := ∀ (ι : Type) (Q : ι → ℝ), (∀ p, 1 < Q p) → DirichletSeriesPoleRules Q

def St_cnt : Prop := ∀ κ : ℝ, 0 ≤ κ → ∃ C : ℝ, ∀ (P : ℂ → ℂ) (c : ℂ) (M : ℝ), 0 ≤ M → Differentiable ℂ P →
  (∀ s, ‖P s‖ ≤ Real.exp (M * (1 + ‖s - c‖) ^ κ)) → Real.exp (-M) ≤ ‖P c‖ →
  ∀ (r : ℝ) (T : Finset ℂ), 0 ≤ r → (∀ ρ ∈ T, ‖ρ - c‖ ≤ r) → ∑ ρ ∈ T, (Z P ρ : ℝ) ≤ C * M * (1 + r) ^ κ

def GammaRealUpperBound : Prop := ∃ C : ℝ, ∀ s : ℂ, 1 ≤ s.re → ‖Gammaℝ s‖ ≤ Real.exp (C * (1 + s.re) ^ 2)
def GammaRealInverseBound : Prop := ∃ C : ℝ, ∀ s : ℂ, ‖(Gammaℝ s)⁻¹‖ ≤ Real.exp (C * (1 + ‖s‖) ^ 2)

end GeneralLinearForms.DirichletAnalysis
