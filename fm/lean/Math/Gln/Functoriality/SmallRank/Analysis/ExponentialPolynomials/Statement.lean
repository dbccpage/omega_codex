import Mathlib

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set

noncomputable def polyShift {B : Type*} [AddCommGroup B] [Module ℂ B] (Q : Polynomial ℂ) (α : ℝ)
    (υ : ℝ → B) : ℝ → B := fun x => ∑ k ∈ Q.support, Q.coeff k • υ (x + k * α)

noncomputable def expPoly : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ (k : ℕ) (z : ℂ), f = fun x : ℝ => (x : ℂ) ^ k * cexp (z * x)}

def ExponentialPolynomialOfTwoRecurrences : Prop :=
  ∀ (α β : ℝ) (Q Q' : Polynomial ℂ), Irrational (α / β) → Q.eval 0 ≠ 0 → Q'.eval 0 ≠ 0 →
    ∃ E : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ E ∧ E ≤ expPoly ∧
      (∀ f ∈ E, ∀ t : ℝ, (fun x => f (x + t)) ∈ E) ∧
      ∃ (m : ℕ) (e : Fin m → ℝ → ℂ) (pt : Fin m → ℝ), (∀ i, e i ∈ E) ∧
        ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (υ : ℝ → B),
          Continuous υ → polyShift Q α υ = 0 → polyShift Q' β υ = 0 →
            ∀ x, υ x = ∑ i, e i x • υ (pt i)

noncomputable def inverseMellinIntegral (σ : ℝ) (G : ℂ → ℂ) (u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, (u : ℂ) ^ ((σ : ℂ) + y * I) * G (σ + y * I)

noncomputable def mellinIntegrand (c : ℝ → ℂ) (s : ℂ) (u : ℝ) : ℂ := c u * (u : ℂ) ^ (-s) / u

noncomputable def mellinTransform (c : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), mellinIntegrand c s u

def Rapid (G : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ * (1 + |s.im|) ^ N ≤ K

def MellinStep : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A : ℝ → V) (Φ : Set (Module.Dual ℂ V)) (ς s₀ : ℝ),
    (∀ φ ∈ Φ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ a b, Rapid G a b) ∧ G s₀ = 0 ∧
      ∀ u > 0, φ (A u) = inverseMellinIntegral ς G u) →
    ∀ ev ∈ Submodule.span ℂ Φ, ContinuousOn (fun u => ev (A u)) (Ioi 0) ∧
      IntegrableOn (mellinIntegrand (fun u => ev (A u)) s₀) (Ioi 0) ∧ mellinTransform (fun u => ev (A u)) s₀ = 0

def ThreeGrowthBounds {ι : Type} (τ : ι → ℝ) (A B : ι → ℝ → ℂ) (ϱ : ι → ℂ) (c : ℝ → ℂ) (C ς : ℝ) : Prop :=
  (∃ Λ : ℝ, ∀ u ≥ 1, ∃ T, u ≤ τ T ∧ τ T ≤ Λ * u) ∧ (∀ T, 1 ≤ ‖ϱ T‖) ∧
  (∀ T, ∀ u > 0, A T u = B T u) ∧
  ∃ K : ℝ, ∀ T, ∀ u > 0, ‖A T u - ϱ T * c u‖ ≤ K * (u ^ ς * τ T ^ (C - 2 * ς)) ∧
    ‖B T u‖ ≤ K * (u ^ (-ς) * τ T ^ C) ∧ ‖c u‖ ≤ K * u ^ ς

def MellinHolomorphyFromBounds : Prop :=
  ∀ (ι : Type) (τ : ι → ℝ) (A B : ι → ℝ → ℂ) (ϱ : ι → ℂ) (c : ℝ → ℂ) (C ς s₀ : ℝ),
    C + 1 < ς → 1 < ς → 0 ≤ s₀ → s₀ < 1 / 2 → ThreeGrowthBounds τ A B ϱ c C ς →
    ContinuousOn c (Ioi 0) → (∀ T, ContinuousOn (A T) (Ioi 0)) → (∀ T, mellinTransform (A T) s₀ = 0) →
    (∃ K' : ℝ, ∀ u ≥ 1, ‖c u‖ ≤ K' * u ^ (C - ς)) ∧
    (∀ s : ℂ, C - ς < s.re → s.re < ς → IntegrableOn (mellinIntegrand c s) (Ioi 0)) ∧
    DifferentiableOn ℂ (mellinTransform c) {s | C - ς < s.re ∧ s.re < ς} ∧ mellinTransform c s₀ = 0

def MellinFactorisationData (P Lf U : ℂ → ℂ) (c : ℝ → ℂ) (ς s₀ : ℝ) : Prop :=
  DifferentiableOn ℂ P {s | -1 / 2 < s.re} ∧ P s₀ ≠ 0 ∧ (∀ a > 0, Rapid P a ς) ∧
  DifferentiableOn ℂ Lf {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → Lf s ≠ 0) ∧
  (∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ ς → ‖Lf s‖ ≤ K) ∧
  (s₀ = 0 → MeromorphicAt Lf 0 ∧ meromorphicOrderAt Lf 0 ≤ 0) ∧
  ContinuousOn U {s | |s.re| ≤ ς} ∧ DifferentiableOn ℂ U {s | |s.re| < ς} ∧
  (∃ K : ℝ, ∀ s : ℂ, |s.re| ≤ ς → ‖U s‖ ≤ K) ∧
  ∀ u > 0, c u = inverseMellinIntegral ς (fun s => P s * Lf s * U s) u

def MellinFactorVanishing : Prop :=
  ∀ (P Lf U : ℂ → ℂ) (c : ℝ → ℂ) (ς s₀ : ℝ), 1 < ς → 0 ≤ s₀ → s₀ < 1 / 2 →
    MellinFactorisationData P Lf U c ς s₀ → ContinuousAt (mellinTransform c) s₀ → mellinTransform c s₀ = 0 →
    (∀ s : ℂ, 0 < s.re → s.re < ς → mellinTransform c s = P s * Lf s * U s) ∧ U s₀ = 0

def VanishingAtShiftedPoint : Prop :=
  ∀ (ι : Type) (τ : ι → ℝ) (A B : ι → ℝ → ℂ) (ϱ : ι → ℂ) (c : ℝ → ℂ) (C ς s₀ : ℝ)
    (P Lf U : ℂ → ℂ), C + 1 < ς → 1 < ς → 0 ≤ s₀ → s₀ < 1 / 2 → ThreeGrowthBounds τ A B ϱ c C ς →
    (∀ T, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (𝒜 : ℝ → V)
      (Φ : Set (Module.Dual ℂ V)) (ev : Module.Dual ℂ V), ev ∈ Submodule.span ℂ Φ ∧
      (∀ u > 0, A T u = ev (𝒜 u)) ∧
      ∀ φ ∈ Φ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ a b, Rapid G a b) ∧ G s₀ = 0 ∧
        ∀ u > 0, φ (𝒜 u) = inverseMellinIntegral ς G u) →
    MellinFactorisationData P Lf U c ς s₀ → U s₀ = 0

end CellEstimates.ExpPolynomialsAndLatticeHeights
