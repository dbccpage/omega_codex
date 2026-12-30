import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.RestrictionDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ}

theorem th_iter (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (ζ : Fin h → ℂ_[p]) (hz : ∀ i, ‖ζ i - 1‖ < 1)
    (hPD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F))
    (hPadd : ∀ f g, Hol β f → Hol β g → Hol β (f + g)) (hPmul : ∀ f g, Hol β f → Hol β g → Hol β (f * g))
    (hPC : ∀ c, Hol β (PowerSeries.C c))
    (hadd : ∀ f g, Hol β f → Hol β g → val β ψ (f + g) = val β ψ f + val β ψ g)
    (hmul : ∀ f g, Hol β f → Hol β g → val β ψ (f * g) = val β ψ f * val β ψ g)
    (hC : ∀ c, val β ψ (PowerSeries.C c) = c)
    (hHol : ∀ g : padicComplexPowerSeries p h, Tate g → Hol β (onS io β g))
    (hv0 : ∀ g : padicComplexPowerSeries p h, Tate g → val β ψ (onS io β g) = io (MvPowerSeries.constantCoeff (shift p ζ g))) :
    ∀ (n : ℕ) (g : padicComplexPowerSeries p h), Tate g → val β ψ ((PowerSeries.derivative (R := CC))^[n] (onS io β g)) =
      PowerSeries.constantCoeff ((PowerSeries.derivative (R := CC))^[n] (onS io β (shift p ζ g))) := by
  classical
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [Function.iterate_zero, id]
    rw [hv0 g hg, AbsoluteGrothendieck.W71.Sn.onS_const]
  | succ n ih =>
    intro g hg
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D_onS, D_onS, iterate_derivative_sum_C_mul, iterate_derivative_sum_C_mul,
      (pred_and_value_sum_C_mul (Hol β) (val β ψ) hPadd hPmul hPC hadd hmul hC Finset.univ _ _
        (fun i => iter_hol hPD (hHol _ (th_tate i hg)) n)).2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, PowerSeries.constantCoeff_C, ih _ (th_tate i hg), shift_th hz hg i]

theorem th_eq (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h)
    (hi : ∀ n : ℕ, val β ψ ((PowerSeries.derivative (R := CC))^[n] (onS io β f)) =
      PowerSeries.constantCoeff ((PowerSeries.derivative (R := CC))^[n] (onS io β (shift p ζ f)))) :
    tuG (val β ψ) (onS io β f) = onS io β (shift p ζ f) := by
  ext n
  rw [coeff_valueTaylorSeries, hi n, PowerSeries.constantCoeff_iterate_derivative]
  have h3 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mul_div_cancel_left₀ _ h3]

end
end AbsoluteGrothendieck.W72.TorsionTranslation
