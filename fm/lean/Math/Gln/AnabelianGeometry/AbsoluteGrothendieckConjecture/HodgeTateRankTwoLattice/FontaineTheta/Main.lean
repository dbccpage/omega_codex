import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.NormOfPeriod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.Defs

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.MultivariableSenOperator.Inst WittVector

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂

variable {p : ℕ} [hp : Fact p.Prime]

theorem normThetaTiltLogEpsilon_holds (hp3 : 3 ≤ p) : normThetaTiltLogEpsilon p :=
  normL_of p hp3 (teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt (1 : ℤ_[p])))

theorem thetaTiltLogEpsilon_ne (hp3 : 3 ≤ p) : thetaTiltLogEpsilon p ≠ 0 := by
  intro h
  have hn := normThetaTiltLogEpsilon_holds hp3
  rw [normThetaTiltLogEpsilon, h, norm_zero] at hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  exact (Real.rpow_pos_of_pos hp0 _).ne' hn.symm

theorem kummerExtPeriod_eq_inv (hp3 : 3 ≤ p) : kummerExtPeriod p hp3 = ((p : ℂ_[p]) * thetaTiltLogEpsilon p)⁻¹ :=
  kummerCoboundarySolutionUnique_holds p hp3 _ _ (kummerExtPeriod_spec p hp3) (inv_period_solves_coboundary_of_ne_zero (thetaTiltLogEpsilon_ne hp3))

theorem kummerExtPeriodNormEq_holds : kummerExtPeriodNormEq := by
  intro p _ hp3
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  rw [kummerExtPeriod_eq_inv hp3, norm_inv, norm_mul, padicComplex_norm_prime₄, normThetaTiltLogEpsilon_holds hp3,
    show ((p : ℝ))⁻¹ = (p : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
    ← Real.rpow_add hp0, ← Real.rpow_neg hp0.le]
  congr 1
  field_simp
  ring

theorem existsRankTwoHodgeTateLattice_holds : AbsoluteGrothendieck.HodgeTateRankTwoLattice.Stmt.ExistsRankTwoHodgeTateLattice := fun p _ hp5 => exists_hodgeTate_avoidsOmegaPowers kummerExtPeriodNormEq_holds p hp5

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂
