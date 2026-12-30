import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def indexDivisibilityThreeLogs : Prop :=
  ∀ (HH : Type) [Group HH] (W : Type) [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
    (L : HH →* Multiplicative W) (h : Fin 3 → HH),
    (∀ a b : W, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
    LinearIndependent ℚ_[p] (fun i => Multiplicative.toAdd (L (h i))) →
    ∃ C : ℕ, ∀ (M : ℕ) (S : Subgroup HH),
      (∀ s ∈ S, ‖Multiplicative.toAdd (L s)‖ ≤ (p : ℝ) ^ (-(M : ℤ))) →
      p ^ (3 * M - C) ∣ S.index

def padicLogSeries (u : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * (u - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])

def padicLogNormEq : Prop :=
  ∀ u : ℂ_[p], ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) → ‖padicLogSeries p u‖ = ‖u - 1‖

def padicLogMul : Prop :=
  ∀ u v : ℂ_[p], ‖u - 1‖ < 1 → ‖v - 1‖ < 1 → padicLogSeries p (u * v) = padicLogSeries p u + padicLogSeries p v

def normSubOneCancel : Prop :=
  ∀ (K : Type) [NormedField K] (u a : K) (N c : ℤ),
    ‖(u - 1) * a‖ ≤ (p : ℝ) ^ (-N) → (p : ℝ) ^ (-c) ≤ ‖a‖ → ‖u - 1‖ ≤ (p : ℝ) ^ (c - N)

example : NormedSpace ℚ_[p] (ℚ_[p] × ℂ_[p]) := inferInstance

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
