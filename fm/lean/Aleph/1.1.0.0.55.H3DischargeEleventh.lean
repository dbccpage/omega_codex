/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeEleventh.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Eleventh remainder: one collision, two swaps, one canonical writing

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Eleventh/Rename.lean` (exchange of the two relations),
`paper/eleventh/paper.md` (a coarser writing writes together every pair the
first writes together, and possibly more; a writing's class under renaming
letters is one canonical writing).

`lean4/WitnessedDifference/Descent.lean` does not name this seed and is not
imported. The earlier finite reading on this carrier is not restated.

Task: on one two-term state, separate an `r` collision from `s`, keep the
size under a swap of the two relations and under a swap of the two names,
and send two writings to one canonical writing.
Comparison class: that one table, its two swaps, and the writings `⟨1, 0⟩`
and `⟨0, 1⟩`.
Cost measure: the size, the term count plus the four stored multiplicities.
Both swaps leave that size unchanged. The quotient image is one writing.

The diagonals of this table are zero and are not stored.
A letter-renaming class is not the total collision: the two apart writings
land on `⟨0, 1⟩`, and the one-letter writing is a coarser writing of each.
No import. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeEleventh

structure Writing where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

structure Table where
  r01 : Nat
  r10 : Nat
  s01 : Nat
  s10 : Nat
  deriving DecidableEq, Repr

def Table.size (t : Table) : Nat := 2 + t.r01 + t.r10 + t.s01 + t.s10

def swapRel (t : Table) : Table := ⟨t.s01, t.s10, t.r01, t.r10⟩

def swapNames (t : Table) : Table := ⟨t.r10, t.r01, t.s10, t.s01⟩

/-- Two terms, `0 r 1` once, nothing with `s`. -/
def twoBetween : Table := ⟨1, 0, 0, 0⟩

/-- Both terms one letter. -/
def collide : Writing := ⟨0, 0⟩

/-- The two apart writings of the two terms. Letter order is the only difference. -/
def writingLeft : Writing := ⟨1, 0⟩

def writingRight : Writing := ⟨0, 1⟩

/-- Constant multiplicity on the one letter-pair rectangle when the letters agree.
    Apart letters make each rectangle a point, so the relation is determined. -/
def determinesR (t : Table) (w : Writing) : Prop :=
  w.a ≠ w.b ∨ (t.r01 = 0 ∧ t.r10 = 0)

def determinesS (t : Table) (w : Writing) : Prop :=
  w.a ≠ w.b ∨ (t.s01 = 0 ∧ t.s10 = 0)

/-- `c` writes together every pair `w` writes together. -/
def coarser (w c : Writing) : Prop :=
  w.a ≠ w.b ∨ c.a = c.b

/-- Letter renaming by first occurrence. Two writings in one class land here. -/
def canonical (w : Writing) : Writing :=
  if w.a == w.b then ⟨0, 0⟩ else ⟨0, 1⟩

theorem collision_r_not_s :
    ¬ determinesR twoBetween collide ∧ determinesS twoBetween collide := by
  unfold determinesR determinesS twoBetween collide
  constructor
  · intro h
    rcases h with h | ⟨h01, _h10⟩
    · exact h rfl
    · exact Nat.zero_ne_one h01.symm
  · exact Or.inr ⟨rfl, rfl⟩

theorem swaps_keep_the_size :
    (swapRel twoBetween).size = 3 ∧ (swapNames twoBetween).size = 3 ∧
      twoBetween.size = 3 :=
  ⟨rfl, rfl, rfl⟩

theorem swap_rel_moves_the_assertion :
    swapRel twoBetween = ⟨0, 0, 1, 0⟩ ∧ swapRel twoBetween ≠ twoBetween := by
  refine ⟨rfl, ?_⟩
  intro h
  have : (0 : Nat) = 1 := congrArg Table.r01 h
  exact Nat.zero_ne_one this

theorem swap_names_moves_the_assertion :
    swapNames twoBetween = ⟨0, 1, 0, 0⟩ ∧ swapNames twoBetween ≠ twoBetween := by
  refine ⟨rfl, ?_⟩
  intro h
  have : (0 : Nat) = 1 := congrArg Table.r01 h
  exact Nat.zero_ne_one this

theorem canonical_left : canonical writingLeft = ⟨0, 1⟩ := rfl

theorem canonical_right : canonical writingRight = ⟨0, 1⟩ := rfl

theorem writings_differ : writingLeft ≠ writingRight := by
  intro h
  have : (0 : Nat) = 1 := (congrArg Writing.a h).symm
  exact Nat.zero_ne_one this

theorem quotient_two_writings :
    canonical writingLeft = canonical writingRight ∧
      canonical writingLeft = ⟨0, 1⟩ ∧ writingLeft ≠ writingRight := by
  exact ⟨canonical_left.trans canonical_right.symm, canonical_left, writings_differ⟩

theorem collision_is_coarser :
    coarser writingLeft collide ∧ coarser writingRight collide ∧
      ¬ coarser collide writingRight := by
  unfold coarser writingLeft writingRight collide
  refine ⟨Or.inl (fun h => Nat.zero_ne_one h.symm), Or.inl Nat.zero_ne_one, ?_⟩
  intro h
  rcases h with h | h
  · exact h rfl
  · exact Nat.zero_ne_one h

theorem canonical_apart_not_collision : canonical writingRight ≠ collide := by
  intro h
  have : (0 : Nat) = 1 := (congrArg Writing.b h).symm
  exact Nat.zero_ne_one this

end WitnessedDifference.H3DischargeEleventh
