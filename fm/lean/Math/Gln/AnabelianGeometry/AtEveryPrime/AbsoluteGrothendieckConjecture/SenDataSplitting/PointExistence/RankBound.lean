import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RankBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements


namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rank_bound_holds_atEveryPrime : Rk_Cut_atEveryPrime p := by
  intro X M
  obtain ⟨g', m, α', β', y, hMS, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x
    X.hyp.1.2.2.1 X.hyp.2.1 M.V M.ex.1 ⟨0, X.hyp.2.1.1⟩
  obtain ⟨t1, t2, z1, z2, l1, l2, e1, e2, e3⟩ := exists_independent_homs_zmod p α' β' y hMS
  exact two_le_rank_of_independent_homs p M.V M.R M.b M.ex.2.1 t1 t2 z1 z2 l1 l2 e1 e2 e3

end

end AbsoluteGrothendieck.W71.Ex
