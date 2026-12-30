import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.RankBoundMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.Gram

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem radicalRank_of_koszul_of_powerStep_of_generic (hLv : varyingFactorKoszulLemma p) (hPw : RadicalRankSecondStep p) (hGen : Gen_Cut p) : R_Cut p := by
  intro A act U N T s hG hP
  obtain ⟨M, g, a, n1, c, ha, hg, hM2, hM3⟩ := hPw A act U N T s hG hP
  have hkz : A.kz 1 ≤ A.kg := (hGen A hG.1).1 1 ⟨0, fun i => by simp⟩
  set σ := 1 + A.kg - A.kz 1 with hσ
  set n := Set.ncard {k | s k ≠ 0}
  have hle : A.h ≤ (n + 2) * σ := by
    by_cases hs : σ < A.h
    · have h1 := hLv A.h σ a n1 c M g hs hg hM2 fun k hk ζ hζ => hM3 k hk ζ hζ
      exact h1.trans (Nat.mul_le_mul_right _ ha)
    · rw [not_lt] at hs
      exact hs.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h2 : (n + 2) * (1 + A.kg) = (n + 2) * σ + (n + 2) * A.kz 1 := by
    rw [← mul_add, hσ, Nat.sub_add_cancel (by omega)]
  omega

theorem radicalRank_of_powerStep (hPw : RadicalRankSecondStep p) (hGen : Gen_Cut p) : R_Cut p := radicalRank_of_koszul_of_powerStep_of_generic p (varyingFactorKoszulLemma_holds p) hPw hGen

theorem radicalRank_of_localisedRelation_of_generic (_hGb : GroupBasisCoefficientBound p) (hPt : Pt_Cut p) (hR1 : R1_Cut p) (hGen : Gen_Cut p) : R_Cut p :=
  radicalRank_of_powerStep p (radicalRankPowerStep_of_rank_bounds p hPt hR1 (Cons.co_cons p) SplittingAssembly.as_gram (Bd.bd_Bd p)) hGen

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
