import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Semiperfect

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

theorem unitBallRingProperties_holds (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] (p : ℕ) [Fact p.Prime] : unitBallRingProperties K p := by
  intro hp0 hp1
  refine ⟨ultrametricClosedUnitBallSubring_adic hp0 hp1, ?_⟩
  intro _ _
  have hpK : (p : K) ≠ 0 := norm_pos_iff.mp hp0
  exact ⟨⟨ultrametricClosedUnitBallSubring_noPTorsion hpK, isSemiperfectModP_closedUnitBall, af1_isDomain_tilt⟩, ultrametricClosedUnitBallSubring_exists_eps hp0,
    fun ε hε hε1 => af1_omega_facts hp0 hp1 ε hε hε1⟩

end AbsoluteGrothendieck.GaussFields.H1
