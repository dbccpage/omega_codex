import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Statement

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

def cocycleSplittingOnSubgroupUniform : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (r0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      S.F.natDegree = N → ‖S.de‖ = r0 → cocycleSplittingOnSubgroupAt S (Nat.log p N) C

def HyodoSplittingOfSubgroupUniform : Prop := cocycleSplittingOnSubgroupUniform → HyodoCocycleSplittingUniform.{0}

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
