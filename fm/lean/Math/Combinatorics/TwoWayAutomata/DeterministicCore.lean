import combinatorics.two_way_automata.Model

namespace OAI

namespace TwoWayComplementation

/-- At most one next-state/move pair at every state and scanned symbol. -/
def TwoNFA.Deterministic {Sigma Q : Type*} (A : TwoNFA Sigma Q) : Prop :=
  ∀ q symbol, (A.transition q symbol).Subsingleton

end TwoWayComplementation

end OAI
