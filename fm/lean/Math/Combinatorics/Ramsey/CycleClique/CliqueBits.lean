import Mathlib
import Combinatorics.Ramsey.CycleClique.BallPacking
import Combinatorics.Ramsey.CycleClique.CertificateDecisions
import Combinatorics.Ramsey.CycleClique.CertificateModel
import Combinatorics.Ramsey.CycleClique.CompactDecisions
import Combinatorics.Ramsey.CycleClique.CompactLabels
import Combinatorics.Ramsey.CycleClique.EdgeBits
import Combinatorics.Ramsey.CycleClique.EdgeDecisions
import Combinatorics.Ramsey.CycleClique.FiniteGraphs
import Combinatorics.Ramsey.CycleClique.LabelDecisions
import Combinatorics.Ramsey.CycleClique.MatrixBits
import Combinatorics.Ramsey.CycleClique.PathSystems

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
