import Aleph.«0.1.1.0.1.PairQuotient»
import Aleph.«0.0.0.0.1.Mark»
import Aleph.«0.1.1.1.0.TallyArithmetic»
import Aleph.«0.1.1.0.1.PairQuotient»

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

set_option autoImplicit false

namespace Aleph.Arithmetic.Signed

open Aleph.Arithmetic.PairQuotient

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

/-- Additive inverse on retained pairs (swaps positive and negative slots). -/
def opp (d : Diff) : Diff :=
  ⟨d.neg, d.pos⟩

/-- `Diff.same` is exactly `PairQuotient.pairRel natAddCCM`. -/
theorem same_iff_pairRel (d e : Diff) :
    same d e ↔
      Aleph.Arithmetic.PairQuotient.pairRel
        Aleph.Arithmetic.PairQuotient.natAddCCM (d.pos, d.neg) (e.pos, e.neg) := by
  change d.pos + e.neg = e.pos + d.neg ↔ d.pos + e.neg = d.neg + e.pos
  rw [Nat.add_comm e.pos d.neg]

/-- `Diff.same` is an equivalence relation. -/
theorem same_equivalence : Equivalence same where
  refl _ := rfl
  symm h := h.symm
  trans {a b c} hab hbc := by
    unfold same at hab hbc ⊢
    omega

/-- Pairwise addition respects `Diff.same`. -/
theorem add_respects_same {d₁ d₂ e₁ e₂ : Diff}
    (hd : same d₁ d₂) (he : same e₁ e₂) :
    same (add d₁ e₁) (add d₂ e₂) := by
  change d₁.pos + d₂.neg = d₂.pos + d₁.neg at hd
  change e₁.pos + e₂.neg = e₂.pos + e₁.neg at he
  change (d₁.pos + e₁.pos) + (d₂.neg + e₂.neg) = (d₂.pos + e₂.pos) + (d₁.neg + e₁.neg)
  omega

/-- General additive inverse law: every signed difference plus its negation matches zero. -/
theorem add_opp_same_zero (d : Diff) : same (add d d.opp) (ofNat 0) := by
  change (d.pos + d.neg) + 0 = 0 + (d.neg + d.pos)
  omega

end Diff

/-! ## The obstruction on `Nat` -/

/-- No host count sits one step below zero. -/
theorem nat_no_pred_of_zero : ¬ ∃ n : Nat, n + 1 = 0 := by
  rintro ⟨n, zero⟩
  exact nat_no_add_inverse ⟨n, (Nat.add_comm 1 n).trans zero⟩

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

/-- Send a retained representative to the canonical additive quotient. -/
def Diff.toBalance (d : Diff) : SignedBalance :=
  PairQuotient.mk natAddCCM d.pos d.neg

theorem same_iff_toBalance (d e : Diff) : d.same e ↔ d.toBalance = e.toBalance := by
  rw [Diff.toBalance, Diff.toBalance, mk_eq_mk_iff]
  change d.pos + e.neg = e.pos + d.neg ↔ d.pos + e.neg = d.neg + e.pos
  rw [Nat.add_comm d.neg e.pos]

theorem toBalance_add (d e : Diff) :
    (d.add e).toBalance = mul natAddCCM d.toBalance e.toBalance := rfl

theorem toBalance_ofNat (n : Nat) :
    (Diff.ofNat n).toBalance = embed natAddCCM n := rfl

/-- Host subtraction is a well-defined reading of a balance class. -/
def balanceToInt : SignedBalance → Int :=
  Quotient.lift (fun pair => (Diff.mk pair.1 pair.2).toInt) (by
    intro p q same
    apply (same_iff_toInt (Diff.mk p.1 p.2) (Diff.mk q.1 q.2)).mp
    change p.1 + q.2 = p.2 + q.1 at same
    exact same.trans (Nat.add_comm p.2 q.1))

theorem balanceToInt_toBalance (d : Diff) : balanceToInt d.toBalance = d.toInt := rfl

theorem balanceToInt_injective : Function.Injective balanceToInt := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  exact (same_iff_toBalance (Diff.mk p.1 p.2) (Diff.mk q.1 q.2)).mp
    ((same_iff_toInt (Diff.mk p.1 p.2) (Diff.mk q.1 q.2)).mpr h)

theorem balanceToInt_add (x y : SignedBalance) :
    balanceToInt (mul natAddCCM x y) = balanceToInt x + balanceToInt y := by
  refine Quotient.inductionOn₂ x y ?_
  intro p q
  exact toInt_add (Diff.mk p.1 p.2) (Diff.mk q.1 q.2)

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
    (¬ ∃ x : Aleph.Arithmetic.Tally, Aleph.Arithmetic.Tally.add x (.extend .empty) = .empty) ∧
      Diff.same (Diff.add ⟨0, 1⟩ (Diff.ofTally (.extend .empty))) (Diff.ofTally .empty) :=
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

#print axioms Diff.same_iff_pairRel
#print axioms Diff.same_equivalence
#print axioms Diff.add_respects_same
#print axioms Diff.add_opp_same_zero
#print axioms nat_no_pred_of_zero
#print axioms nat_sub_merges
#print axioms nat_sub_not_right_cancel
#print axioms int_sub_add_cancel
#print axioms int_sub_right_cancel
#print axioms toInt_ofNat
#print axioms toInt_add
#print axioms same_iff_toInt
#print axioms subtraction_obstruction_removed
#print axioms tally_subtraction_obstruction_removed
#print axioms ofTally_right_cancel

end Aleph.Arithmetic.Signed

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.Signed.balanceToInt_add
#print axioms Aleph.Arithmetic.Signed.balanceToInt_injective
#print axioms Aleph.Arithmetic.Signed.balanceToInt_toBalance
#print axioms Aleph.Arithmetic.Signed.diff_separates_witness
#print axioms Aleph.Arithmetic.Signed.empty_carrier_no_separated_pair
#print axioms Aleph.Arithmetic.Signed.int_sub_add_cancel
#print axioms Aleph.Arithmetic.Signed.int_sub_right_cancel
#print axioms Aleph.Arithmetic.Signed.int_sub_separates_witness
#print axioms Aleph.Arithmetic.Signed.nat_no_pred_of_zero
#print axioms Aleph.Arithmetic.Signed.nat_sub_merges
#print axioms Aleph.Arithmetic.Signed.nat_sub_not_right_cancel
#print axioms Aleph.Arithmetic.Signed.nat_sub_witness
#print axioms Aleph.Arithmetic.Signed.ofTally_add
#print axioms Aleph.Arithmetic.Signed.ofTally_right_cancel
#print axioms Aleph.Arithmetic.Signed.same_iff_toBalance
#print axioms Aleph.Arithmetic.Signed.same_iff_toInt
#print axioms Aleph.Arithmetic.Signed.subtraction_obstruction_removed
#print axioms Aleph.Arithmetic.Signed.subtraction_obstruction_removed_toInt
#print axioms Aleph.Arithmetic.Signed.tally_subtraction_obstruction_removed
#print axioms Aleph.Arithmetic.Signed.toBalance_add
#print axioms Aleph.Arithmetic.Signed.toBalance_ofNat
#print axioms Aleph.Arithmetic.Signed.toInt_add
#print axioms Aleph.Arithmetic.Signed.toInt_ofNat
#print axioms Aleph.Arithmetic.Signed.toInt_ofTally
