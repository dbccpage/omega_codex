import Std

namespace ComputationReview.ReversalCosts

def vertexCount {n : Nat} (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter f).length

def cutSize {n : Nat} (edges : List (Fin n × Fin n)) (f : Fin n → Bool) : Nat :=
  (edges.filter fun uv => f uv.1 != f uv.2).length

def petersenEdges : List (Fin 10 × Fin 10) :=
  [ (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9) ]

private def coloring (a b c d e f g h i j : Bool) (v : Fin 10) : Bool :=
  match v with
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
  | ⟨5, _⟩ => f | ⟨6, _⟩ => g | ⟨7, _⟩ => h | ⟨8, _⟩ => i | ⟨9, _⟩ => j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem four_bits : ∀ a b c d e f g h i j : Bool,
    let side := coloring a b c d e f g h i j
    vertexCount side = 4 → 6 ≤ cutSize petersenEdges side := by decide +kernel

theorem four_vertex_cut (f : Fin 10 → Bool) (h : vertexCount f = 4) :
    6 ≤ cutSize petersenEdges f := by
  have ext : coloring (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) = f := by
    funext v
    match v with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  have bound := four_bits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
  change vertexCount _ = 4 → 6 ≤ cutSize _ _ at bound
  rw [ext] at bound
  exact bound h

def order : List (Fin 10) := [0, 1, 2, 3, 4, 5, 7, 6, 8, 9]

def sideAt (t : Nat) (v : Fin 10) : Bool := (order.take t).contains v

theorem vertex_route :
    (∀ v, sideAt 0 v = false ∧ sideAt 10 v = true) ∧
    (∀ t : Fin 10, ∃ v : Fin 10, sideAt (t.val + 1) v ≠ sideAt t.val v ∧
      ∀ w : Fin 10, w ≠ v → sideAt (t.val + 1) w = sideAt t.val w) ∧
    (List.range 11).map (fun t => cutSize petersenEdges (sideAt t)) =
      [0, 3, 4, 5, 6, 5, 6, 5, 6, 3, 0] := by decide +kernel

-- A marked state may carry additional private ports. A path's cut lower bound
-- needs both reachability of a four-vertex state and the local cost inequality.
theorem path_lower_bound {State : Type} (side : State → Fin 10 → Bool) (cost : State → Nat)
    (path : List State) (hits : ∃ s ∈ path, vertexCount (side s) = 4)
    (crossing : ∀ s ∈ path, cutSize petersenEdges (side s) ≤ cost s) :
    ∃ s ∈ path, 6 ≤ cost s := by
  obtain ⟨s, hs, hfour⟩ := hits
  exact ⟨s, hs, Nat.le_trans (four_vertex_cut _ hfour) (crossing s hs)⟩

-- For independently chosen private bits the fiber sizes multiply across edges.
theorem minimum_filling_count (ends : List (Bool × Bool)) :
    (ends.map (fun e => if e.1 != e.2 then 15 else 1)).prod =
      15 ^ (ends.filter (fun e => e.1 != e.2)).length := by
  induction ends with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
    cases (e.1 != e.2) <;> simp [Nat.pow_succ, Nat.mul_comm]

def rootIdx {α : Type} [DecidableEq α] : α → List α → Nat
  | _, [] => 0
  | x, y :: ys => if x = y then 0 else rootIdx x ys + 1

theorem missing_root_index {α : Type} [DecidableEq α] (x : α) (roots : List α)
    (h : x ∉ roots) : rootIdx x roots = roots.length := by
  induction roots with
  | nil => rfl
  | cons y ys ih =>
    have hne : x ≠ y := fun e => h (e ▸ List.mem_cons_self ..)
    have htail : x ∉ ys := fun hm => h (List.mem_cons_of_mem y hm)
    simp [rootIdx, hne, ih htail]

end ComputationReview.ReversalCosts
