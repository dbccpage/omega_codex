/-!
# Top-Dimension Vanishing of Cochains on Finite Simplicial Complexes

Pairs the dimension indicator `num_k_simplices` (`if k ≤ D then 1 else 0`) with
a finite simplicial-list theorem `complex_simplices_empty_above_top`: any finite
list `K` whose simplices all have at most `D + 1` vertices (dimension `≤ D`)
contains `0` simplices of dimension `k > D`.
-/

namespace GR002.TopDimensionVanishing

def num_k_simplices (D : Nat) (k : Nat) : Nat :=
  if k ≤ D then 1 else 0

theorem cochain_dim_zero_above_top (D k : Nat) (hk : k > D) :
    num_k_simplices D k = 0 := by
  dsimp [num_k_simplices]
  split
  · next h => omega
  · rfl

theorem dim_3_cochains_vanish_on_2_complex :
    num_k_simplices 2 3 = 0 := by
  exact cochain_dim_zero_above_top 2 3 (by decide)

theorem complex_simplices_empty_above_top (D k : Nat) (hk : k > D)
    (K : List (List Nat)) (hK : ∀ s ∈ K, s.length ≤ D + 1) :
    (K.filter (fun s => s.length == k + 1)).length = 0 := by
  induction K with
  | nil => rfl
  | cons s rest ih =>
    have hs : s.length ≤ D + 1 := hK s List.mem_cons_self
    have hrest : ∀ t ∈ rest, t.length ≤ D + 1 :=
      fun t ht => hK t (List.mem_cons_of_mem _ ht)
    have hne : (s.length == k + 1) = false := by
      cases h : (s.length == k + 1)
      · rfl
      · have heq : s.length = k + 1 := beq_iff_eq.mp h
        omega
    simp only [List.filter_cons, hne]
    exact ih hrest

end GR002.TopDimensionVanishing
