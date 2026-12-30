import Mathlib

noncomputable section
namespace MumfordTateTateForms.LG
variable {F : Type} [NormedField F] {n : ℕ}

def HasPolynomialGrowthCoeff (f : MvPowerSeries (Fin n) F) : Prop := ∃ (B : ℝ) (C : ℕ), ∀ d : Fin n →₀ ℕ, ‖MvPowerSeries.coeff d f‖ ≤ B * (d.degree + 2) ^ C
def sm (x : Fin n → F) (f : MvPowerSeries (Fin n) F) : F := ∑' d : Fin n →₀ ℕ, MvPowerSeries.coeff d f * ∏ i, x i ^ d i

end MumfordTateTateForms.LG
