import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Defs

noncomputable section
namespace MumfordTateTateForms.LU
def differentialPairing {σ : Type} [Fintype σ] [DecidableEq σ] (F : (σ → ℂ) → ℂ) (P : MvPolynomial σ ℤ) : ℂ :=
  ∑ d ∈ P.support, P.coeff d • ((∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d (tc F))
end MumfordTateTateForms.LU
