import Aleph.«0.0.0.0.0.Mark»
import Aleph.«0.1.1.1.0.TallyArithmetic»

/-!
# The signed-difference rung over the host

This file defines `Diff`, a retained pair of host counts read as `pos - neg`,
together with `toInt`, `same`, `add`, and `ofNat`. It restates the subtraction
obstruction on `Nat` and its removal by signed differences in `Int`.

AuthorityEffect: None.

Terms: the host types `Nat` and `Int`, their arithmetic and decidable equality,
and retained pairs of host counts read through `toInt`. No choice principle is
used.

Restates AnomalonCosmos/TheAleph/aleph.lean lines 597-632, with host `Nat`
counts standing in for `Tally`.
-/

namespace Aleph.Arithmetic.Signed

/-- A signed difference is a retained pair of host counts read as `pos - neg`. -/
structure Diff where
  pos : Nat
  neg : Nat
  deriving DecidableEq, Repr

namespace Diff

/-- The host reading of a retained pair. -/
def toInt (d : Diff) : Int := (d.pos : Int) - (d.neg : Int)

/-- Two retained pairs stand for one difference. -/
def same (d e : Diff) : Prop :=
  d.pos + e.neg = e.pos + d.neg

/-- The sum of two retained pairs is taken in each slot. -/
def add (d e : Diff) : Diff :=
  ⟨d.pos + e.pos, d.neg + e.neg⟩

/-- A host count carried into the signed rung. -/
def ofNat (n : Nat) : Diff :=
  ⟨n, 0⟩

end Diff

/-! ## The obstruction on `Nat` -/

/-- No host count sits one step below zero. -/
theorem nat_no_pred_of_zero : ¬ ∃ n : Nat, n + 1 = 0 :=
  fun h => h.elim fun n hn => Nat.succ_ne_zero n hn

/-- Truncated subtraction merges counts at or below the subtrahend. -/
theorem nat_sub_merges {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    a - c = b - c := by
  omega

/-- Zero and one differ, yet subtraction by one sends both to zero. -/
theorem nat_sub_witness : (0 : Nat) ≠ 1 ∧ 0 - 1 = 1 - 1 := by
  decide

/-- Truncated subtraction on the host does not cancel on the right. -/
theorem nat_sub_not_right_cancel :
    ¬ ∀ a b c : Nat, a - c = b - c → a = b :=
  fun h => Nat.succ_ne_zero 0 (h 1 0 1 (by decide))

/-! ## Removal by signed difference into `Int` -/

/-- Adding the subtrahend back restores an integer. -/
theorem int_sub_add_cancel (a b : Int) : a - b + b = a := by
  omega

/-- Integer subtraction cancels on the right. -/
theorem int_sub_right_cancel {a b c : Int} (h : a - c = b - c) :
    a = b := by
  omega

/-- Signed subtraction keeps the witnessed counts apart. -/
theorem int_sub_separates_witness :
    (0 : Int) - 1 ≠ (1 : Int) - 1 := by
  decide

/-! ## Retained pairs and their host readings -/

/-- The reading of a carried host count is that count. -/
theorem toInt_ofNat (n : Nat) :
    (Diff.ofNat n).toInt = (n : Int) := by
  unfold Diff.ofNat Diff.toInt
  simp only [Int.ofNat_zero, Int.sub_zero]

/-- The reading of a pairwise sum is the sum of the readings. -/
theorem toInt_add (d e : Diff) :
    (Diff.add d e).toInt = d.toInt + e.toInt := by
  unfold Diff.add Diff.toInt
  simp only [Int.natCast_add]
  omega

/-- Two retained pairs are the same exactly when their readings agree. -/
theorem same_iff_toInt (d e : Diff) :
    Diff.same d e ↔ d.toInt = e.toInt := by
  unfold Diff.same Diff.toInt
  constructor <;> intro h <;> omega

/-- The retained pairs for the witnessed counts have different readings. -/
theorem diff_separates_witness :
    (Diff.mk 0 1).toInt ≠ (Diff.mk 1 1).toInt := by
  decide

/-- Adding one to negative one gives the same retained difference as zero. -/
theorem subtraction_obstruction_removed :
    Diff.same (Diff.add ⟨0, 1⟩ (Diff.ofNat 1)) (Diff.ofNat 0) :=
  rfl

/-- The lifted pair and zero have the same host reading. -/
theorem subtraction_obstruction_removed_toInt :
    (Diff.add ⟨0, 1⟩ (Diff.ofNat 1)).toInt =
      (Diff.ofNat 0).toInt :=
  (same_iff_toInt _ _).mp subtraction_obstruction_removed

/-! ## The empty carrier -/

/-- On the empty carrier no pair stands in any relation. -/
theorem empty_carrier_no_separated_pair
    (r : Aleph.EmptyCarrier.Presentation → Aleph.EmptyCarrier.Presentation → Prop) :
    ¬ ∃ a b, r a b :=
  Aleph.EmptyCarrier.no_witness r

/-! ## Bridge from `Aleph.Arithmetic.Tally` -/

/-- Carry a tally into the signed-difference rung through its host count. -/
def Diff.ofTally (t : Aleph.Arithmetic.Tally) : Diff :=
  Diff.ofNat t.toNat

/-- The signed reading of a carried tally is its natural count. -/
theorem toInt_ofTally (t : Aleph.Arithmetic.Tally) :
    (Diff.ofTally t).toInt = (t.toNat : Int) :=
  toInt_ofNat t.toNat

/-- Tally addition carries to pairwise signed-difference addition. -/
theorem ofTally_add (a b : Aleph.Arithmetic.Tally) :
    Diff.ofTally (Aleph.Arithmetic.Tally.add a b) =
      Diff.add (Diff.ofTally a) (Diff.ofTally b) := by
  simp only [Diff.ofTally, Diff.ofNat, Diff.add, Aleph.Arithmetic.Tally.toNat_add, Nat.add_zero]

/-- The tally subtraction obstruction and its signed removal on the carried successor. -/
theorem tally_subtraction_obstruction_removed :
    (¬ ∃ x : Aleph.Arithmetic.Tally, Aleph.Arithmetic.Tally.add x (.next .zero) = .zero) ∧
      Diff.same (Diff.add ⟨0, 1⟩ (Diff.ofTally (.next .zero))) (Diff.ofTally .zero) :=
  ⟨Aleph.Arithmetic.Tally.subtraction_obstruction, rfl⟩

/-- Subtracting a carried tally on the right cancels in `Diff.toInt`. -/
theorem ofTally_right_cancel {a b c : Aleph.Arithmetic.Tally}
    (h : (Diff.add (Diff.ofTally a) ⟨0, c.toNat⟩).toInt =
      (Diff.add (Diff.ofTally b) ⟨0, c.toNat⟩).toInt) :
    a = b := by
  rw [toInt_add, toInt_add, toInt_ofTally, toInt_ofTally] at h
  have hdiff : (Diff.mk 0 c.toNat).toInt = -(c.toNat : Int) := by
    unfold Diff.toInt
    simp only [Int.ofNat_zero, Int.zero_sub]
  rw [hdiff] at h
  have hnat : a.toNat = b.toNat := by omega
  have hof := congrArg Aleph.Arithmetic.Tally.ofNat hnat
  simpa only [Aleph.Arithmetic.Tally.ofNat_toNat] using hof

end Aleph.Arithmetic.Signed
