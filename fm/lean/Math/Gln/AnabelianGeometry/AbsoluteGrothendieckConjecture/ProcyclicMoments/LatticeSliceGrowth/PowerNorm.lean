import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.PowerNormStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PrincipalUnits.Basic

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem normOneAddPowPowSubOne_holds : NormOneAddPowPowSubOne p := by
  intro k d hk
  have hn : ‖((p : ℤ_[p]) ^ k)‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_pow, PadicInt.norm_p, inv_pow, zpow_neg, zpow_natCast]
  have hu : (1 + (p : ℤ_[p]) ^ k) ∈ U2 p := by
    show ‖(1 + (p : ℤ_[p]) ^ k) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
    rw [add_sub_cancel_left, hn]
    exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
  rw [AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p) _ hu d, add_sub_cancel_left, hn]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
