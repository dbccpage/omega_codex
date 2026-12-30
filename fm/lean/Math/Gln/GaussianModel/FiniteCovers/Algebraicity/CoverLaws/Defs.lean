import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.RootsStatement
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags Filter Real Av

@[simps] def gate {Ω A : Type} [AddCommGroup A] (f : Ω → A) : Ω × A ≃ Ω × A where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv _ := by simp
  right_inv _ := by simp

variable {G : Type} [Group G]

structure Marked.Gates (W : Marked G) (Good : ℕ → Prop) (A : Finset ℕ) (Ω₀ Ω₁ A' : Type) [AddCommGroup A'] where
  F : ℕ × G → W.Flag Ω₁
  L : ℕ × G → W.Flag A'
  f : ℕ × G → Ω₁ → A'
  m : ℕ × G → Ω₀ → A'
  γ : Ω₀ → Ω₁ ≃ Ω₁
  Δ : ℝ
  Δ_pos : 0 < Δ
  marked : MarkedAt W.Split Good A fun v => (F v, L v, f v, m v)
  chart_F (v) : IsChartFlag W.toSystem (F v)
  chart_L (v) : IsChartFlag W.toSystem (L v)
  plain (v v') : Function.IsFixedPt (W.move (gate (f v))) (W.oplus (F v') 0)
  plain' (v v') : Function.IsFixedPt (W.move (gate fun x : Ω₀ × Ω₁ => f v (γ x.1 x.2))) (W.oplus (W.oplus 0 (F v')) 0)
  graded (v) : Function.IsFixedPt (W.move (gate (f v))) (W.oplus (W.whole Ω₁ Δ) (L v))
  graded' (v) : Function.IsFixedPt (W.move (gate fun x : Ω₀ × Ω₁ => f v (γ x.1 x.2) - m v x.1))
    (W.oplus (W.oplus 0 (W.whole Ω₁ Δ)) (L v))

def Marked.gated (W : Marked G) {Ω A' : Type} [AddCommGroup A'] (L : ℕ × G → W.Flag A') (f : ℕ × G → Ω → A') (v : ℕ × G) :
    W.Flag (Ω × A') := W.move (gate (f v)) (W.oplus 0 (L v))

def Marked.Gates.Lifts {W : Marked G} {Good : ℕ → Prop} {A : Finset ℕ} {Ω₀ Ω₁ A' : Type} [AddCommGroup A']
    (X : W.Gates Good A Ω₀ Ω₁ A') (s η : ℝ) : Prop := ∃ ψ : Ω₁ → A', (mass fun v =>
  dist (W.move (gate (X.f v)) (W.oplus ((s : ℝ) • X.F v) (X.L v))) (W.move (gate ψ) (W.oplus ((s : ℝ) • X.F v) (X.L v)))) ≤ η

structure Rules (W : Marked G) where
  Good : ℕ → Prop
  prime {p} : Good p → p.Prime
  eventually_good : ∀ᶠ p in atTop, p.Prime → Good p
  good_of_split {p} : W.Split p → Good p
  share : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, open Classical in c * (window L).card ≤ {p ∈ window L | W.Split p}.card
  fans : Fan.HasFans W
  fibre : ℕ × G → System
  exact (v) : (fibre v).Exact
  red (v) : W.toSystem.Hom (fibre v)
  J_le {Ω : Type} [Finite Ω] [Nonempty Ω] {v : ℕ × G} (y : W.Flag Ω) {m : W.Flag Ω} {ε : ℝ} : Good v.1 → Neutral m → 0 < ε →
    ∃ (S : System) (_ : S.Exact) (r : W.toSystem.Hom S), J v y m ≤ GaussianFoundations.Flag.pair (r.flag y) (r.flag m) + ε
  norm_translateAverage {Ω : Type} [Finite Ω] [Nonempty Ω] {A} {C : ℕ × G → W.Flag Ω} {s : ℝ} (σ : G) : MarkedAt W.Split Good A C →
    (∀ v, Neutral (C v)) → 0 < s → ‖translateAverage C s σ‖ = ‖av C‖
  pair_translateAverage {Ω : Type} [Finite Ω] [Nonempty Ω] {A} {C : ℕ × G → W.Flag Ω} {s : ℝ} (σ : G) {z : W.Flag Ω} :
    MarkedAt W.Split Good A C → (∀ v, Neutral (C v)) → 0 < s → Neutral z → GaussianFoundations.Flag.pair (translateAverage C s σ) z = GaussianFoundations.Flag.pair (av C) z
  cross {v : ℕ × G} : Good v.1 → ∃ φ : Equiv.Perm G, (W.Split v.1 → φ = 1) ∧
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {A} {C : ℕ × G → W.Flag Ω} {s : ℝ} (σ : G), MarkedAt W.Split Good A C →
    (∀ v, Neutral (C v)) → v.1 ∉ A → 0 < s → (red v).flag (translateAverage C (v.1 * s) (φ σ)) = (red v).flag (translateAverage C s σ)
  depth : ∃ K : ℝ, ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {A} {C : ℕ × G → W.Flag Ω} {y : W.Flag Ω} {v : ℕ × G} (γ : Ω ≃ Ω)
    {c η T s : ℝ} (σ : G), MarkedAt W.Split Good A C → (∀ v, IsChartFlag W.toSystem (C v)) → IsChartFlag W.toSystem y →
    Good v.1 → v.1 ∉ A → 1 ≤ T → 0 < s →
    1 + log v.1 + ∑ q ∈ A, log q + log (2 + (mass fun v => ‖C v‖) / ‖y‖) ≤ c →
    (∀ s > 0, ∀ σ, (W.Split v.1 → σ = 1) →
      dist ((red v).flag (translateAverage C s σ)) ((red v).flag (W.move γ (translateAverage C s σ))) ≤ η) →
    |J (v.1, v.2 * σ) (translateAverage C s σ) ((s : ℝ) • y) - J (v.1, v.2 * σ) (W.move γ (translateAverage C s σ)) ((s : ℝ) • y)| ≤
      K * s * ‖y‖ * (T * η + T ^ 2 * ‖y‖ * c / log v.1 +
        dist (translateAverage C s σ) (W.move γ (translateAverage C s σ)) * exp (-T ^ 2 / 8))
  seesaw {p : ℕ} : Good p → ∃ (K : ℝ) (κ : ℕ), ∀ {Ω₀ Ω₁ A' : Type} [Finite Ω₀] [Nonempty Ω₀] [Finite Ω₁] [Nonempty Ω₁]
    [Finite A'] [AddCommGroup A'] {A} (X : W.Gates Good A Ω₀ Ω₁ A') {z : W.Flag A'} {ε D c η : ℝ},
    p ∉ A → 0 < ε → ε ≤ 1 → 0 < η → c * η ≤ ε ^ κ * D →
    1 + ∑ q ∈ A, log q + log (2 + (mass fun v => ‖X.F v‖) / η) ≤ c →
    (∀ s ∈ Set.Icc (1 : ℝ) 2, X.Lifts s η) →
    (∀ s > 0, ∀ σ, dist ((red (p, 1)).flag (W.oplus (0 : W.Flag Ω₀) (translateAverage X.F s σ)))
      ((red (p, 1)).flag (W.move (.prodCongrRight X.γ) (W.oplus 0 (translateAverage X.F s σ)))) ≤ η) →
    height z ≠ ⊤ → GaussianFoundations.Flag.mean z = 0 → dist z (av X.L) ≤ D →
    GaussianFoundations.Flag.pair z (av X.L) - (loc (W.gated X.L X.f) (W.oplus 0 z) - (height z).toReal) ≤ ε * D ^ 2 →
    ‖av X.L‖ ^ 2 - K * ε * D ^ 2 ≤ ‖av (W.gated X.L X.m)‖ ^ 2

structure Laws (W : Ground G) extends Rules W.toMarked where
  slices (v) : Slices (fibre v)
  J_le_slices {Ω : Type} [Finite Ω] [Nonempty Ω] {v : ℕ × G} (y : W.Flag Ω) {m : W.Flag Ω} {ε : ℝ} : Good v.1 → Neutral m →
    0 < ε → ∃ (S : System) (_ : S.Exact) (_ : Slices S) (r : W.toSystem.Hom S), J v y m ≤ GaussianFoundations.Flag.pair (r.flag y) (r.flag m) + ε

end FiniteCoverTheory.DivisibilityMarkings
