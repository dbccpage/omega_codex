import analysis.mutually_unbiased.mixed_semantics.Nodes20
import analysis.mutually_unbiased.mixed_semantics.Rules
import analysis.mutually_unbiased.mixed_semantics.Permutations

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem zero1329 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    mixedMoment B node1329 node1329Labels = 0 := by
  exact mixedMoment_alpha B hF node1329 node1329Labels 2 permutation152
    (by decide +kernel)

theorem zero1331 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    mixedMoment B node1331 node1331Labels = 0 := by
  exact mixedMoment_alpha B hF node1331 node1331Labels 2 permutation152
    (by decide +kernel)

end MUB6.Certificate.MixedSemantics

end OAI
