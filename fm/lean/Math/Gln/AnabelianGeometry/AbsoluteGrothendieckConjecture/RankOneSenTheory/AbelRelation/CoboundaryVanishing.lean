import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.Main

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem hom_eq_zero_of_coboundary_holds : homEqZeroOfCoboundary p :=
  fun H g v hopen hcont hadd hv => padicInt_hom_eq_zero_of_coboundary H g v hopen hcont hadd hv

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
