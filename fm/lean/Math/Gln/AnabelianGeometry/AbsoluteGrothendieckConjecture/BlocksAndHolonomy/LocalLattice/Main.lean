import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.SimpleFactors

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower
noncomputable section

theorem blockLatticeExists_holds₂ (p : ℕ) [Fact p.Prime] : BlockLatticeExists p := by
  intro hOC hP CC _ _ _ _ io h R f n b L r Q wt c hLin hw hN
  obtain ⟨O, O', red, E⟩ := la_env hOC io L r Q hLin hw
  refine ⟨localLatticeSubspace E c, coe_localLatticeSubspace E c, stable_localLatticeSubspace E hN c, smul_mem_localLatticeSubspace E c, bdd_cap_localLattice_finrank E hN c, iso_mem_localLatticeSubspace_iff E c,
    Matrix.of fun i j => -red (ik (L.T j i)), fun i j => ?_,
    fun tn ac hA y hy => occurs_reduced_of_occurs_localLattice hP E hN hw c tn ac hA y hy⟩
  rw [Matrix.of_apply, map_neg, E.hlred _ (hN.T_hol j i)]

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
