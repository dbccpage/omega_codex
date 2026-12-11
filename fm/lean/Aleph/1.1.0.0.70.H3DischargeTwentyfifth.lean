/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwentyfifth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-fifth file remainder: one integer table

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Headlines read: `lean4_core/Twentyfifth/Map.lean`, `Record.lean`, `Rename.lean`.
The zero-loop rank stays the finite account on DER-9302. This file does not restate it.
The entries are the fixture `blindThree` in `lean4/WitnessedDifference/TriangleBlindness.lean`.
`Blind3` is that file's blindness predicate cut to the six ordered triples on three terms.
The rank walk and the open equality stay outside this file.

Layer: formal distinction on one table. No second rank.
On this table nothing is filled, so the pinned cost is the twenty-third cost
(`lean4_core/Twentyfifth/Cost.lean` `cost25_embed_iff`, `lean4_core/Twentythird/Cost.lean`
`cost3_iff_min`): `3 + min_g Σ_{x,y<3} |e(x, y) + g x - g y|` over all nine ordered pairs.

Task: the fewest changes to this table's result with nothing filled.
Comparison class: every integer gauge `g` on the three terms.
Cost measure: `3` plus the shifted absolute sum over all nine entries.
The raw sum (gauge zero) is 4, so the raw cost is 7. The gauge `(0, 0, 1)` gives 5.
Gauges keep `e(0,1) + e(1,0) = 1` and `e(1,2) + e(2,1) = -1`, so every gauge costs at least 5.
The cost is 5. The earlier value 6 is `3` plus the absolute record triple; it is kept as
`recordProjection`, a statistic of the record, not the pinned cost.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentyfifth

def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

/-- Same entries as `TriangleBlindness.blindThree`. -/
def table : Nat → Nat → Int
  | 0, 1 => 1
  | 0, 2 => 1
  | 2, 1 => -1
  | 2, 0 => -1
  | _, _ => 0

def renamed (x y : Nat) : Int :=
  table (swap01 x) (swap01 y)

def around (e : Nat → Nat → Int) (x y z : Nat) : Int :=
  e x y + e y z + e z x

/-- Every around-sum on an ordered triple of `0, 1, 2` is zero. -/
def Blind3 (e : Nat → Nat → Int) : Prop :=
  around e 0 1 2 = 0 ∧ around e 0 2 1 = 0 ∧
  around e 1 0 2 = 0 ∧ around e 1 2 0 = 0 ∧
  around e 2 0 1 = 0 ∧ around e 2 1 0 = 0

/-- The record of this table: the three stored pair entries. -/
def recordTriple : Int × Int × Int :=
  (table 0 1, table 0 2, table 2 1)

/-- Map. The swap of names 0 and 1 sends the entry at `(0, 2)` to the renamed entry. -/
theorem map_renames_entry :
    swap01 (swap01 0) = 0 ∧
    swap01 0 = 1 ∧
    swap01 2 = 2 ∧
    renamed (swap01 0) (swap01 2) = table 0 2 ∧
    table 0 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Record. The stored pairs are one triple. -/
theorem record_triple :
    recordTriple = (1, 1, -1) ∧
    recordTriple.1 = table 0 1 ∧
    recordTriple.2.1 = table 0 2 ∧
    recordTriple.2.2 = table 2 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Rename. `Blind3` holds for the table and for the swapped names. -/
theorem rename_keeps_blind :
    Blind3 table ∧ Blind3 renamed :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Nothing is filled on this table. -/
def filledTriples : Nat := 0

/-- Term count plus the absolute values of the record triple `1`, `1`, and `-1`.
A statistic of the record. It is not the pinned cost. -/
def recordProjection : Nat := 3 + (1 + 1 + 1)

theorem nothing_filled : filledTriples = 0 := rfl

theorem record_projection_is_six : recordProjection = 6 := rfl

/-- The shifted absolute sum over all nine ordered pairs of `0, 1, 2`, as in the pin's
`shiftSum` with `n = 3`. -/
def shiftSum (g : Nat → Int) : Nat :=
  (table 0 0 + (g 0 - g 0)).natAbs + (table 0 1 + (g 0 - g 1)).natAbs +
  (table 0 2 + (g 0 - g 2)).natAbs + (table 1 0 + (g 1 - g 0)).natAbs +
  (table 1 1 + (g 1 - g 1)).natAbs + (table 1 2 + (g 1 - g 2)).natAbs +
  (table 2 0 + (g 2 - g 0)).natAbs + (table 2 1 + (g 2 - g 1)).natAbs +
  (table 2 2 + (g 2 - g 2)).natAbs

/-- The gauge `(0, 0, 1)`. -/
def witnessGauge : Nat → Int
  | 2 => 1
  | _ => 0

/-- Gauge zero: four nonzero entries, absolute sum 4, cost 7. -/
theorem raw_cost : 3 + shiftSum (fun _ => 0) = 7 := by decide

/-- The witness gauge attains 5. -/
theorem witness_cost : 3 + shiftSum witnessGauge = 5 := by decide

/-- Two pair sums do not depend on the gauge. -/
theorem pair_sums_invariant (g : Nat → Int) :
    (table 0 1 + (g 0 - g 1)) + (table 1 0 + (g 1 - g 0)) = 1 ∧
    (table 1 2 + (g 1 - g 2)) + (table 2 1 + (g 2 - g 1)) = -1 := by
  simp only [table]
  constructor <;> omega

/-- Lower bound: every integer gauge costs at least 5. -/
theorem cost_lower_bound (g : Nat → Int) : 5 ≤ 3 + shiftSum g := by
  have h := pair_sums_invariant g
  have h1 : 1 ≤ (table 0 1 + (g 0 - g 1)).natAbs + (table 1 0 + (g 1 - g 0)).natAbs := by
    have := Int.natAbs_add_le (table 0 1 + (g 0 - g 1)) (table 1 0 + (g 1 - g 0))
    rw [h.1] at this
    exact this
  have h2 : 1 ≤ (table 1 2 + (g 1 - g 2)).natAbs + (table 2 1 + (g 2 - g 1)).natAbs := by
    have := Int.natAbs_add_le (table 1 2 + (g 1 - g 2)) (table 2 1 + (g 2 - g 1))
    rw [h.2] at this
    exact this
  unfold shiftSum
  omega

/-- The pinned cost on this table, nothing filled: the gauge minimum. -/
def cost25 : Nat := 5

/-- `cost25` is attained by a gauge and bounds every gauge from below. -/
theorem cost25_is_gauge_minimum :
    (∃ g : Nat → Int, cost25 = 3 + shiftSum g) ∧ (∀ g : Nat → Int, cost25 ≤ 3 + shiftSum g) :=
  ⟨⟨witnessGauge, witness_cost.symm⟩, cost_lower_bound⟩

/-- The pinned cost is not the record projection. -/
theorem cost25_ne_record_projection : cost25 ≠ recordProjection := by decide

/-- Term counts. `empty` stays at zero. `fromEmpty` leaves zero.
`bothPos` needs both counts positive. No constructor sends a positive count to zero. -/
inductive Reach25 : Nat → Nat → Prop where
  | empty : Reach25 0 0
  | fromEmpty (m : Nat) : Reach25 0 m
  | bothPos (n m : Nat) (hn : 0 < n) (hm : 0 < m) : Reach25 n m

theorem reach25_zero_zero : Reach25 0 0 :=
  Reach25.empty

theorem reach25_zero_one : Reach25 0 1 :=
  Reach25.fromEmpty 1

theorem reach25_three_four : Reach25 3 4 :=
  Reach25.bothPos 3 4 (Nat.succ_pos 2) (Nat.succ_pos 3)

theorem not_reach25_three_zero : ¬ Reach25 3 0 := by
  intro h
  cases h with
  | bothPos _ _ _ hm =>
    exact Nat.not_lt_zero 0 hm

/-- Both counts zero, or the target count positive. -/
theorem reach25_criterion (n m : Nat) :
    Reach25 n m ↔ (n = 0 ∧ m = 0) ∨ 0 < m := by
  constructor
  · intro h
    cases h with
    | empty =>
      exact Or.inl ⟨rfl, rfl⟩
    | fromEmpty _ =>
      cases m with
      | zero =>
        exact Or.inl ⟨rfl, rfl⟩
      | succ k =>
        exact Or.inr (Nat.succ_pos k)
    | bothPos _ _ _ hm =>
      exact Or.inr hm
  · intro h
    cases h with
    | inl h0 =>
      obtain ⟨hn, hm⟩ := h0
      subst hn
      subst hm
      exact Reach25.empty
    | inr hm =>
      cases n with
      | zero =>
        exact Reach25.fromEmpty m
      | succ k =>
        exact Reach25.bothPos (Nat.succ k) m (Nat.succ_pos k) hm

end WitnessedDifference.H3DischargeTwentyfifth
