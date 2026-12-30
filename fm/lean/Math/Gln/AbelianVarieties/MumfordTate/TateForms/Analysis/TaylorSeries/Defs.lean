import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex

namespace MumfordTateTateForms
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def partialDerivAt (k : σ) (F : (σ → ℂ) → ℂ) (z : σ → ℂ) : ℂ := fderiv ℂ F z (Pi.single k 1)
noncomputable def tc (F : (σ → ℂ) → ℂ) : MvPowerSeries σ ℂ :=
  fun d => (d.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((d k).factorial : ℂ)
def SerRec {κ : Type} [Fintype κ] (c : σ → κ → κ → κ → ℂ) (W : κ → MvPowerSeries σ ℂ) : Prop :=
  ∀ k a (d : σ →₀ ℕ), ((d k : ℂ) + 1) * MvPowerSeries.coeff (d + Finsupp.single k 1) (W a) =
    ∑ p, ∑ q, c k a p q * MvPowerSeries.coeff d (W p * W q)

end MumfordTateTateForms
