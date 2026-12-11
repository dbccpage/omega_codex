import Aleph.«0.4.1.12.2.CycleQuotient»

/-!
# Disjoint-support edge decomposition

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
Lemma S3 and `gs002_l003_04_edge_decomposition`. The paper inducts on a
`Finset`. This module inducts on the initial segment of `Fin n`.

If extending the kept prefix by the next edge splits the diagnostic into that
edge's singleton plus the previous prefix, then the full diagnostic is the
sum of the singleton contributions. The sum is `sumFirst`.

AuthorityEffect: None.

Terms: the diagnostic `J` and the split rule are supplied. The zero cochain
is the constant `0`.
-/

namespace Aleph.EdgeDecomposition

open Aleph.CycleQuotient

def takePrefix {n : Nat} (k : Nat) (ω : Fin n → Int) : Fin n → Int :=
  fun e => if e.val < k then ω e else 0

def sumFirst {n : Nat} (J : (Fin n → Int) → Int) (ω : Fin n → Int) :
    (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk =>
    let hk' : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    sumFirst J ω k (Nat.le_of_lt hk') + J (singleEdge ⟨k, hk'⟩ (ω ⟨k, hk'⟩))

theorem takePrefix_zero_fn {n : Nat} (ω : Fin n → Int) :
    takePrefix 0 ω = fun _ => (0 : Int) := by
  funext e
  simp [takePrefix]

theorem edge_split_induction {n : Nat}
    (J : (Fin n → Int) → Int)
    (hzero : J (fun _ => 0) = 0)
    (hsplit : ∀ k (hk : k < n) (ω : Fin n → Int),
      J (takePrefix (k + 1) ω) =
        J (takePrefix k ω) + J (singleEdge ⟨k, hk⟩ (ω ⟨k, hk⟩)))
    (k : Nat) (hk : k ≤ n) (ω : Fin n → Int) :
    J (takePrefix k ω) = sumFirst J ω k hk := by
  induction k with
  | zero =>
    rw [takePrefix_zero_fn, hzero]
    rfl
  | succ k ih =>
    let hk' : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    rw [hsplit k hk' ω, ih (Nat.le_of_lt hk')]
    rfl

theorem takePrefix_full {n : Nat} (ω : Fin n → Int) : takePrefix n ω = ω := by
  funext e
  simp [takePrefix, e.isLt]

theorem separable_of_prefix_split {n : Nat}
    (J : (Fin n → Int) → Int)
    (hzero : J (fun _ => 0) = 0)
    (hsplit : ∀ k (hk : k < n) (ω : Fin n → Int),
      J (takePrefix (k + 1) ω) =
        J (takePrefix k ω) + J (singleEdge ⟨k, hk⟩ (ω ⟨k, hk⟩)))
    (ω : Fin n → Int) :
    J ω = sumFirst J ω n (Nat.le_refl n) := by
  have hJ := edge_split_induction J hzero hsplit n (Nat.le_refl n) ω
  rw [takePrefix_full] at hJ
  exact hJ

#print axioms edge_split_induction
#print axioms separable_of_prefix_split

end Aleph.EdgeDecomposition
