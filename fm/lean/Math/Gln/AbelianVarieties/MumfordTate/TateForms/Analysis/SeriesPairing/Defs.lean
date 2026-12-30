import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.SplitVariables
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ τ R : Type} [Fintype σ] [CommRing R]
def pr (P : MvPolynomial σ R) (S : MvPowerSeries σ R) : R := ∑ d ∈ P.support, P.coeff d * ((∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d S)
def idm {F : Type} {s N : ℕ} [NeZero N] (ζ : R) (B : Matrix (Fin s) (Fin s) (ZMod N)) (a : (Fin s → ZMod N) → F → F) (x : Fin s → ZMod N) : Matrix F F R :=
  ∑ μ, ζ ^ (-(x ⬝ᵥ B *ᵥ μ)).val • MumfordTateTateForms.N.mx R (a μ)

end MumfordTateTateForms.LU
