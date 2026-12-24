import OaiMub_MixedSemantics_Nodes5
import OaiMub_MixedSemantics_Rules
import OaiMub_MixedSemantics_Permutations

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem zero375 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    mixedMoment B node375 node375Labels = 0 := by
  exact mixedMoment_alpha B hF node375 node375Labels 1 permutation203
    (by decide +kernel)

end MUB6.Certificate.MixedSemantics

end OAI
