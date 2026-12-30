import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.ConsistencyWeakBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem exists_rank_two_leafBundleDecomposes {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p)
    (hD : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.AxAndTateNormalizedTraces (galoisDataOfUnramifiedDiscrete T2)) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L)
      (N : leafBundle S L Y), N.B.m = 2 ∧ leafBundleDecomposes N := by
  obtain ⟨S, L, Y, hN, hD', hT, hTB, -, N, hm⟩ := exists_rank_two_leafBundle_latticeTateCondition T2 hp3 hD
  exact ⟨S, L, Y, N, hm, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p ℂ_[p] (padicInertiaSubgroup p) S hN hD' hT L Y hTB N⟩

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top
