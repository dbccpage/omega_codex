/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/BoxSubdivision.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/

namespace WitnessedDifference.BoxSubdivision

/-- The cells of an axis-aligned grid in the unit box, represented by their
lower corner in grid units. At level n the unit of length is 1 / 2^n. -/
abbrev Cell (n : Nat) := Fin (2^n) × Fin (2^n) × Fin (2^n)
abbrev Octant := Fin 2 × Fin 2 × Fin 2

def splitAxis {n : Nat} (i : Fin (2^n)) (b : Fin 2) : Fin (2^(n+1)) :=
  ⟨2*i.val + b.val, by have := i.isLt; have := b.isLt; rw [Nat.pow_succ]; omega⟩

def parentAxis {n : Nat} (j : Fin (2^(n+1))) : Fin (2^n) :=
  ⟨j.val / 2, by have h : j.val < 2^n * 2 := j.isLt; omega⟩

def side {n : Nat} (j : Fin (2^(n+1))) : Fin 2 := ⟨j.val % 2, by omega⟩

def child {n} (p : Cell n) (b : Octant) : Cell (n+1) :=
  (splitAxis p.1 b.1, splitAxis p.2.1 b.2.1, splitAxis p.2.2 b.2.2)

def locate {n} (p : Cell (n+1)) : Cell n × Octant :=
  ((parentAxis p.1, parentAxis p.2.1, parentAxis p.2.2),
   (side p.1, side p.2.1, side p.2.2))

theorem locate_child {n} (p : Cell n) (b : Octant) : locate (child p b) = (p,b) := by
  ext <;> simp [locate, child, parentAxis, splitAxis, side, Nat.add_mod,
    Nat.mod_eq_of_lt] <;> omega

theorem child_locate {n} (q : Cell (n+1)) : child (locate q).1 (locate q).2 = q := by
  ext <;> simp [locate, child, parentAxis, splitAxis, side] <;> omega

/-- One cell occupies the reciprocal of this many unit-cube volume parts. -/
def volumeDenominator (n : Nat) := 8^n

theorem volume_conservation (n : Nat) :
    8 * volumeDenominator n = volumeDenominator (n+1) := by
  simp [volumeDenominator, Nat.pow_succ, Nat.mul_comm]

end WitnessedDifference.BoxSubdivision
