import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.Basic
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.CliqueBits
import combinatorics.ramsey.cycle_clique.CompactDecisions
import combinatorics.ramsey.cycle_clique.CompactLabels
import combinatorics.ramsey.cycle_clique.EdgeBits
import combinatorics.ramsey.cycle_clique.EdgeDecisions
import combinatorics.ramsey.cycle_clique.Exceptional
import combinatorics.ramsey.cycle_clique.FiniteGraphs
import combinatorics.ramsey.cycle_clique.FiniteRange
import combinatorics.ramsey.cycle_clique.LabelDecisions
import combinatorics.ramsey.cycle_clique.MatrixBits

namespace OAI

namespace CycleClique
open scoped SimpleGraph

theorem thm_main :
    (∀ m n : ℤ, n ≤ m → 3 ≤ n → (m, n) ≠ (3, 3) →
      (cycleCliqueRamsey m.toNat n.toNat : ℤ) = (m - 1) * (n - 1) + 1) ∧
    cycleCliqueRamsey 3 3 = 6 := by
  constructor
  · intro m n hmn hn hne
    have hmnN : n.toNat ≤ m.toNat := by omega
    have hnN : 3 ≤ n.toNat := by omega
    have hneN : (m.toNat, n.toNat) ≠ (3, 3) := by
      intro he
      have hm3 := congrArg Prod.fst he
      have hn3 := congrArg Prod.snd he
      have hm3' : m = 3 := by omega
      have hn3' : n = 3 := by omega
      exact hne (by simp [hm3', hn3'])
    have h := main m.toNat n.toNat hmnN hnN hneN
    have hmcast : ((m.toNat - 1 : ℕ) : ℤ) = m - 1 := by omega
    have hncast : ((n.toNat - 1 : ℕ) : ℤ) = n - 1 := by omega
    have hcast := congrArg (fun a : ℕ => (a : ℤ)) h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hmcast, hncast] using hcast
  · exact exceptional

end CycleClique

end OAI
