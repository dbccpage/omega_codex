import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.CompactDecisions
import combinatorics.ramsey.cycle_clique.CompactLabels
import combinatorics.ramsey.cycle_clique.EdgeBits
import combinatorics.ramsey.cycle_clique.EdgeDecisions
import combinatorics.ramsey.cycle_clique.FiniteGraphs
import combinatorics.ramsey.cycle_clique.LabelDecisions
import combinatorics.ramsey.cycle_clique.MatrixBits
import combinatorics.ramsey.cycle_clique.PathSystems

namespace OAI

namespace CycleClique
open scoped SimpleGraph

instance : Std.Commutative Nat.lor := ⟨Nat.lor_comm⟩
instance : Std.Associative Nat.lor := ⟨Nat.lor_assoc⟩
def qBits (q : Finset ℕ) : ℕ := q.fold Nat.lor 0 (fun i => 2^i)
theorem qBits_spec (q : Finset ℕ) (i : ℕ) : (qBits q).testBit i = true ↔ i ∈ q := by
  induction q using Finset.induction_on with
  | empty => simp [qBits]
  | @insert a s ha ih =>
    simp only [qBits, Finset.fold_insert ha]
    change ((2^a ||| qBits s).testBit i = true) ↔ _
    simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, Finset.mem_insert]
    tauto

end CycleClique

end OAI
