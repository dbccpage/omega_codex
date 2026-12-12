import Aleph.«0.4.2.0.0.FiniteGenesisExamples»

/-! Finite boundary, covering, address and edge-replay examples. -/
set_option autoImplicit false

namespace Anomalon.FiniteGeometry

-- Each edge uses its own coloring; agreement on shared vertices is not assumed.
theorem edgewise_colorings_need_not_combine :
    (∃ c : Fin 3 → Bool, c 0 ≠ c 1) ∧
    (∃ c : Fin 3 → Bool, c 1 ≠ c 2) ∧
    (∃ c : Fin 3 → Bool, c 2 ≠ c 0) ∧
    ¬ ∃ c : Fin 3 → Bool, c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨⟨fun i => decide (i.val = 1), by decide⟩,
    ⟨fun i => decide (i.val = 2), by decide⟩,
    ⟨fun i => decide (i.val = 0), by decide⟩, ?_⟩
  rintro ⟨c, h01, h12, h20⟩
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    simp [h0, h1, h2] at h01 h12 h20

structure Triangle where
  e01 : Bool
  e02 : Bool
  e12 : Bool
  face : Bool

def complete (t : Triangle) : Prop := t.e01 = true ∧ t.e02 = true ∧ t.e12 = true
def hollow : Triangle := ⟨true, true, true, false⟩
def filled : Triangle := ⟨true, true, true, true⟩

theorem boundary_does_not_determine_filling :
    (hollow.e01, hollow.e02, hollow.e12) = (filled.e01, filled.e02, filled.e12) ∧
    hollow.face ≠ filled.face ∧ ¬ (∀ t : Triangle, complete t → t.face = true) := by
  refine ⟨rfl, by decide, ?_⟩
  intro h; exact Bool.noConfusion (h hollow ⟨rfl, rfl, rfl⟩)

-- These boundary maps and integer coefficients are supplied structure.
abbrev Chain := Int × Int × Int
def d1 (e : Chain) : Chain := (-(e.1 + e.2.1), e.1 - e.2.2, e.2.1 + e.2.2)
def d2 (t : Int) : Chain := (t, -t, t)

theorem boundary_squared_zero (t : Int) : d1 (d2 t) = (0, 0, 0) := by
  simp [d1, d2]; constructor <;> omega

/-- Alternating sums for the supplied K₄, tetrahedron boundary and filled face counts. -/
theorem tetrahedron_euler_counts :
    (4 - 6 : Int) = -2 ∧ (4 - 6 + 4 : Int) = 2 ∧ (4 - 6 + 4 - 1 : Int) = 1 := by
  decide

theorem covering_bound (N : Nat) (width eps L : Int)
    (cell : width ≤ 2 * eps) (cover : L ≤ (N : Int) * width) :
    L ≤ (N : Int) * (2 * eps) :=
  Int.le_trans cover (Int.mul_le_mul_of_nonneg_left cell (Int.natCast_nonneg N))

abbrev Address := List Bool
def down (a : Address) (side : Bool) : Address := a ++ [side]
def parent : Address → Option Address
  | [] => none
  | a@(_ :: _) => some a.dropLast

theorem address_control :
    down [false] true = [false, true] ∧
    parent [false, true] = some [false] ∧ parent [] = none := by decide

end Anomalon.FiniteGeometry

namespace Anomalon.EdgeReplay

abbrev Edge := Bool × Bool
abbrev rename := Aleph.FiniteGenesisExamples.swap01
abbrev edge := Aleph.FiniteGenesisExamples.arbEdge
def reverse : Edge := (true, false)
-- Counts occurrences; appending a duplicate also costs one.
def cost (edges : List Edge) : Nat := 2 + edges.length

theorem replay_control :
    rename edge = reverse ∧ reverse ∉ [edge] ∧ rename (rename edge) = edge ∧
    cost [edge] = 3 ∧ cost [edge, reverse] = 4 ∧
    cost [edge] = cost [rename edge] ∧ edge ≠ rename edge := by
  unfold rename edge reverse cost; decide

theorem append_commutes (edges : List Edge) (a : Edge) :
    (edges ++ [a]).map rename = edges.map rename ++ [rename a] := by simp

theorem append_cost (edges : List Edge) (a : Edge) :
    cost (edges ++ [a]) = cost edges + 1 := by simp [cost, Nat.add_assoc]

theorem rename_preserves_cost (edges : List Edge) :
    cost (edges.map rename) = cost edges :=
  congrArg (2 + ·) (Aleph.FiniteGenesisExamples.der9304_size_unchanged_under_swap edges)

end Anomalon.EdgeReplay
