import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.GaloisHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase

namespace AbsoluteGrothendieck.PadicGaloisTowers.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

theorem leafBundleDecomposes_of_lattice_bound {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p)
    (hTB : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneBase (galoisDataOfUnramifiedDiscrete T2)))
    (L : LeafData (rankOneBase (galoisDataOfUnramifiedDiscrete T2))) (Y : leafFunctionData _ L)
    (N : leafBundle _ L Y) : leafBundleDecomposes N := by
  obtain ⟨hN, hT, -, -⟩ := witness_main T2 hp3 1 le_rfl
  exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p ℂ_[p] (padicInertiaSubgroup p) _ hN (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top.rankOneBase_sDom _) hT L Y hTB N

theorem exists_rank_two_leafBundleDecomposes_of_bound {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p)
    (hTB : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneBase (galoisDataOfUnramifiedDiscrete T2))) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L)
      (N : leafBundle S L Y), N.B.m = 2 ∧ leafBundleDecomposes N := by
  obtain ⟨-, -, -, N, hm, -⟩ := witness_main T2 hp3 1 le_rfl
  exact ⟨_, _, _, N, hm, leafBundleDecomposes_of_lattice_bound T2 hp3 hTB _ _ N⟩

end AbsoluteGrothendieck.PadicGaloisTowers.Top
