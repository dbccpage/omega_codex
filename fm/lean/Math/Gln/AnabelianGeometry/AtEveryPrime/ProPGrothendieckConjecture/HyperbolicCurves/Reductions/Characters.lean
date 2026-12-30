import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters


noncomputable section

namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix

def TTAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (padicAbsGaloisGroup p)) (b : ℂ_[p]), 2 ≤ p → (∀ i : ℤ, (∀ σ ∈ U, σ • b = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ i * b) → i ≠ 0 → b = 0) ∧
  ∀ a : PadicAlgCl p, (∀ σ ∈ U, ∀ e : ℤ_[p], ‖e‖ < (p : ℝ)⁻¹ → exp (zC p e) = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) → σ • b - b = a * zC p e) → a = 0

end ProPGrothendieck.HyperbolicCurves
