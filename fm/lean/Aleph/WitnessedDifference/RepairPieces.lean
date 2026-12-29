/-
Linear pieces of the least L1 repair cost (DER-11030).

Core only, no imports. Source: the Omega Engine synthesis of 2026-11-16, document 02,
section 4.2 (there called G3) and the row "cactus with k cycles" of its table. Nothing is
copied from a legacy repository.

Two parts.

1. For every list `h` of integers, the sum of absolute values is the largest value of
   `s · h` over the `2^k` sign lists `s` of the same length, and no sign list can be left
   out: on the load `s` itself, the piece `s` is strictly above every other piece. Read with
   DER-114, which gives least cost `|h|` on one cycle, this is the piece count `2^k` of a
   graph whose cost is a sum of `k` cycle costs. That reading is not a Lean statement here.

2. On five declared graphs, the count of edge labellings `y` with entries in `{-1, 0, 1}`
   that are conserved at every vertex and whose zero edges contain no cycle: one cycle 2,
   three parallel edges 6, two triangles on a shared edge 6, two triangles on a shared vertex
   4, the complete graph on four vertices 14. Each is closed by `decide`.

Not stated here: that these labellings are exactly the linear pieces of the least cost on an
arbitrary graph. That is the content of G3 and stays open as OWE-9030.

Minimum: task, write `sumAbs h` as a maximum of linear forms in `h`; comparison class, families
of sign lists; cost measure, the number of forms; value `2^k`, and only irredundancy inside
the family of sign lists is carried.
-/

namespace WitnessedDifference.RepairPieces

/-! ## Part 1: a sum of absolute values as a maximum over sign lists -/

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def sumAbs : List Int → Int
  | [] => 0
  | a :: as => (a.natAbs : Int) + sumAbs as

/-- Every entry is `1` or `-1`. -/
def IsSign : List Int → Prop
  | [] => True
  | x :: xs => (x = 1 ∨ x = -1) ∧ IsSign xs

/-- All sign lists of length `k`. -/
def signs : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => (signs k).map (fun s => 1 :: s) ++ (signs k).map (fun s => -1 :: s)

theorem signs_length (k : Nat) : (signs k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show ((signs k).map (fun s => 1 :: s) ++ (signs k).map (fun s => -1 :: s)).length = 2 ^ (k + 1)
      rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
      omega

/-- A sign list of length `k` is listed in `signs k`. -/
theorem mem_signs (s : List Int) (hs : IsSign s) : s ∈ signs s.length := by
  induction s with
  | nil => exact List.mem_singleton.mpr rfl
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := hs
      show x :: xs ∈ (signs xs.length).map (fun s => 1 :: s) ++ (signs xs.length).map (fun s => -1 :: s)
      rcases hx with hx | hx
      · subst hx
        exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, ih hxs, rfl⟩)
      · subst hx
        exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, ih hxs, rfl⟩)

/-- Every listed member of `signs k` is a sign list of length `k`. -/
theorem signs_sound (k : Nat) : ∀ s, s ∈ signs k → IsSign s ∧ s.length = k := by
  induction k with
  | zero =>
      intro s hs
      have : s = [] := List.mem_singleton.mp hs
      subst this
      exact ⟨True.intro, rfl⟩
  | succ k ih =>
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact ⟨⟨Or.inl rfl, (ih t ht).1⟩, by rw [List.length_cons, (ih t ht).2]⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact ⟨⟨Or.inr rfl, (ih t ht).1⟩, by rw [List.length_cons, (ih t ht).2]⟩

/-- No sign piece exceeds the sum of absolute values. -/
theorem dot_le_sumAbs : ∀ (s h : List Int), IsSign s → dot s h ≤ sumAbs h
  | [], [], _ => Int.le_refl 0
  | [], b :: bs, _ => by
      show (0 : Int) ≤ (b.natAbs : Int) + sumAbs bs
      have := dot_le_sumAbs [] bs True.intro
      have h0 : dot [] bs = 0 := by cases bs <;> rfl
      omega
  | _ :: _, [], _ => Int.le_refl 0
  | x :: xs, b :: bs, hs => by
      obtain ⟨hx, hxs⟩ := hs
      have ih := dot_le_sumAbs xs bs hxs
      show x * b + dot xs bs ≤ (b.natAbs : Int) + sumAbs bs
      rcases hx with hx | hx
      · subst hx
        omega
      · subst hx
        omega

/-- The sign list that follows the signs of `h`, with `1` on a zero entry. -/
def signOf : List Int → List Int
  | [] => []
  | a :: as => (if 0 ≤ a then 1 else -1) :: signOf as

theorem signOf_length : ∀ h : List Int, (signOf h).length = h.length
  | [] => rfl
  | _ :: as => by
      show (signOf as).length + 1 = as.length + 1
      rw [signOf_length as]

theorem signOf_isSign : ∀ h : List Int, IsSign (signOf h)
  | [] => True.intro
  | a :: as => by
      refine ⟨?_, signOf_isSign as⟩
      by_cases ha : 0 ≤ a
      · exact Or.inl (if_pos ha)
      · exact Or.inr (if_neg ha)

/-- The sign piece that follows `h` reaches the sum of absolute values. -/
theorem dot_signOf : ∀ h : List Int, dot (signOf h) h = sumAbs h
  | [] => rfl
  | a :: as => by
      have ih := dot_signOf as
      show (if 0 ≤ a then (1 : Int) else -1) * a + dot (signOf as) as = (a.natAbs : Int) + sumAbs as
      by_cases ha : 0 ≤ a
      · rw [if_pos ha]
        omega
      · rw [if_neg ha]
        omega

/-- A sign list paired with itself gives its length. -/
theorem dot_self : ∀ s : List Int, IsSign s → dot s s = s.length
  | [], _ => rfl
  | x :: xs, hs => by
      obtain ⟨hx, hxs⟩ := hs
      have ih := dot_self xs hxs
      show x * x + dot xs xs = ((xs.length + 1 : Nat) : Int)
      rcases hx with hx | hx
      · subst hx
        omega
      · subst hx
        omega

/-- Two sign lists of one length pair to at most that length. -/
theorem dot_le_length : ∀ t s : List Int, IsSign t → IsSign s → t.length = s.length →
    dot t s ≤ s.length
  | [], [], _, _, _ => Int.le_refl 0
  | [], _ :: _, _, _, hl => by cases hl
  | _ :: _, [], _, _, hl => by cases hl
  | y :: ys, x :: xs, ht, hs, hl => by
      obtain ⟨hy, hys⟩ := ht
      obtain ⟨hx, hxs⟩ := hs
      have hl' : ys.length = xs.length := by
        have : ys.length + 1 = xs.length + 1 := hl
        omega
      have ih := dot_le_length ys xs hys hxs hl'
      show y * x + dot ys xs ≤ ((xs.length + 1 : Nat) : Int)
      rcases hy with hy | hy <;> rcases hx with hx | hx <;> subst hy <;> subst hx <;> omega

/-- On the load `s`, every other sign piece is strictly below the piece `s`. -/
theorem piece_strict : ∀ t s : List Int, IsSign t → IsSign s → t.length = s.length → t ≠ s →
    dot t s < dot s s
  | [], [], _, _, _, hne => absurd rfl hne
  | [], _ :: _, _, _, hl, _ => by cases hl
  | _ :: _, [], _, _, hl, _ => by cases hl
  | y :: ys, x :: xs, ht, hs, hl, hne => by
      obtain ⟨hy, hys⟩ := ht
      obtain ⟨hx, hxs⟩ := hs
      have hl' : ys.length = xs.length := by
        have : ys.length + 1 = xs.length + 1 := hl
        omega
      have hself := dot_self xs hxs
      have hweak := dot_le_length ys xs hys hxs hl'
      show y * x + dot ys xs < x * x + dot xs xs
      by_cases hyx : y = x
      · subst hyx
        have hne' : ys ≠ xs := fun h => hne (by rw [h])
        have ih := piece_strict ys xs hys hxs hl' hne'
        omega
      · rcases hy with hy | hy <;> rcases hx with hx | hx <;> subst hy <;> subst hx
        · exact absurd rfl hyx
        · omega
        · omega
        · exact absurd rfl hyx

/-- The sum of absolute values of `h` is the maximum of the sign pieces of its length: every
piece is below it and one listed piece reaches it. -/
theorem sumAbs_is_max_of_sign_pieces (h : List Int) :
    (∀ s, s ∈ signs h.length → dot s h ≤ sumAbs h) ∧
      ∃ s, s ∈ signs h.length ∧ dot s h = sumAbs h := by
  refine ⟨fun s hs => dot_le_sumAbs s h (signs_sound h.length s hs).1, signOf h, ?_, dot_signOf h⟩
  have := mem_signs (signOf h) (signOf_isSign h)
  rw [signOf_length] at this
  exact this

/-- No listed sign piece can be left out: on the load `s`, the piece `s` takes the value `k`
and every other listed piece is strictly below it. -/
theorem sign_piece_needed (k : Nat) (s : List Int) (hs : s ∈ signs k) :
    dot s s = k ∧ ∀ t, t ∈ signs k → t ≠ s → dot t s < dot s s := by
  obtain ⟨hsS, hsL⟩ := signs_sound k s hs
  refine ⟨by rw [dot_self s hsS, hsL], fun t ht hne => ?_⟩
  obtain ⟨htS, htL⟩ := signs_sound k t ht
  exact piece_strict t s htS hsS (by rw [htL, hsL]) hne

/-! ## Part 2: conserved labellings with acyclic zero set on five declared graphs -/

/-- All lists of length `k` with entries in `{-1, 0, 1}`. -/
def tern : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => (tern k).map (fun s => -1 :: s) ++ (tern k).map (fun s => 0 :: s) ++
      (tern k).map (fun s => 1 :: s)

def at' (y : List Int) (i : Nat) : Int := y.getD i 0

/-- Net flow at vertex `v` of the labelling `y` on the directed edge list `es`. -/
def net (es : List (Nat × Nat)) (y : List Int) (v : Nat) : Int :=
  ((List.range es.length).map fun i =>
    let e := es.getD i (0, 0)
    (if e.2 = v then at' y i else 0) - (if e.1 = v then at' y i else 0)).foldr (· + ·) 0

/-- Conserved at every vertex `0..n`. -/
def conserved (n : Nat) (es : List (Nat × Nat)) (y : List Int) : Bool :=
  (List.range n).all fun v => net es y v == 0

/-- The zero edges of `y` contain none of the listed cycles, each given by its edge indices. -/
def zeroAcyclic (cycles : List (List Nat)) (y : List Int) : Bool :=
  cycles.all fun c => c.any fun i => at' y i != 0

/-- Conserved labellings whose zero edges contain none of the listed cycles. -/
def pieces (n : Nat) (es : List (Nat × Nat)) (cycles : List (List Nat)) : List (List Int) :=
  (tern es.length).filter fun y => conserved n es y && zeroAcyclic cycles y

/-- The 3-cycle `0 → 1 → 2 → 0`; its one cycle uses all three edges. -/
def triEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]
def triCycles : List (List Nat) := [[0, 1, 2]]

/-- Three parallel edges `0 → 1`; every two of them form a cycle. -/
def thetaEdges : List (Nat × Nat) := [(0, 1), (0, 1), (0, 1)]
def thetaCycles : List (List Nat) := [[0, 1], [0, 2], [1, 2]]

/-- Two triangles on the shared edge `0 → 1`: edges `0→1, 1→2, 2→0, 1→3, 3→0`. Cycles: the two
triangles and the outer 4-cycle. -/
def diamondEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)]
def diamondCycles : List (List Nat) := [[0, 1, 2], [0, 3, 4], [1, 2, 3, 4]]

/-- Two triangles on the shared vertex `0`: `0→1, 1→2, 2→0, 0→3, 3→4, 4→0`. -/
def eightEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
def eightCycles : List (List Nat) := [[0, 1, 2], [3, 4, 5]]

/-- The complete graph on four vertices: `0→1, 0→2, 0→3, 1→2, 1→3, 2→3`. Cycles: four triangles
and three 4-cycles. -/
def k4Edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def k4Cycles : List (List Nat) :=
  [[0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5], [0, 3, 5, 2], [0, 4, 5, 1], [1, 3, 4, 2]]

theorem tri_pieces : pieces 3 triEdges triCycles = [[-1, -1, -1], [1, 1, 1]] := by decide

theorem theta_pieces : (pieces 2 thetaEdges thetaCycles).length = 6 := by decide

set_option maxRecDepth 100000 in
theorem diamond_pieces : (pieces 4 diamondEdges diamondCycles).length = 6 := by decide

set_option maxRecDepth 100000 in
theorem eight_pieces : (pieces 5 eightEdges eightCycles).length = 4 := by decide

set_option maxRecDepth 100000 in
theorem k4_pieces : (pieces 4 k4Edges k4Cycles).length = 14 := by decide

/-- Three parallel edges and two triangles on a shared vertex both have two independent
cycles and different counts, so the count is not a function of the number of independent
cycles. -/
theorem count_not_a_function_of_cycle_rank :
    (pieces 2 thetaEdges thetaCycles).length ≠ (pieces 5 eightEdges eightCycles).length := by
  rw [theta_pieces, eight_pieces]
  decide

end WitnessedDifference.RepairPieces
