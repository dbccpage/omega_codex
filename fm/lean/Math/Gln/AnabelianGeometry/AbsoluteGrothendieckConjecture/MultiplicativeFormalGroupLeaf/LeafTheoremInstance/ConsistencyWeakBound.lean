import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.Consistency
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.TateBound.NormalizedTraces

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

theorem exists_rank_two_leafBundle_latticeTateCondition {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p)
    (hD : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.AxAndTateNormalizedTraces (galoisDataOfUnramifiedDiscrete T2)) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L),
      W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S ∧ S.h = 1 ∧
      ∃ N : leafBundle S L Y, N.B.m = 2 := by
  obtain ⟨hN, hT, hh, N, hm, -⟩ := witness_main T2 hp3 1 le_rfl
  exact ⟨_, _, _, hN, rankOneBase_sDom _, hT, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.latticeTateCondition_of_axAndNormalizedTraces _ hD, hh, N, hm⟩

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top
