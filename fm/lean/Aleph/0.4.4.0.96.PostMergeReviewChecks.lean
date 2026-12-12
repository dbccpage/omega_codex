/-!
# Aleph.«0.4.4.0.96.PostMergeReviewChecks»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/PostMergeReviewChecks.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
# Post-merge review checks for the involution record (2026-11-11)

Research check file, not a registered DAG node.  Lean 4.33 core only, no imports.

`FINDINGS.md` section 3 says that a non-identity involution is obtained from `a ≠ b`
"plus DecidableEq" and that without it "the swap can't be defined".  The trial file proves
that decidable equality is sufficient (`wir_gives_invol`).  It does not prove that it is
needed, and for a particular carrier it is not: on `Nat → Bool` pointwise negation is a
fixed-point-free involution that exchanges the two constant sequences, and no instance of
`DecidableEq (Nat → Bool)` is used.  What decidable equality buys is the transposition,
the involution that exchanges `a` and `b` and fixes every other point, uniformly in the
carrier.  That core Lean has no such instance for `Nat → Bool` is metatheory and is not
proved here.
-/

namespace PostMergeReview

/-- Pointwise negation of a Boolean sequence. -/
def flip (x : Nat → Bool) : Nat → Bool := fun n => !(x n)

theorem not_not_bool : ∀ b : Bool, (!(!b)) = b := by decide

theorem not_ne_bool : ∀ b : Bool, (!b) ≠ b := by decide

/-- The involution law. -/
theorem flip_invol (x : Nat → Bool) : flip (flip x) = x :=
  funext fun n => not_not_bool (x n)

/-- It exchanges the two constant sequences. -/
theorem flip_exchanges :
    flip (fun _ => false) = (fun _ => true) ∧ flip (fun _ => true) = (fun _ => false) :=
  ⟨rfl, rfl⟩

/-- The two constant sequences differ. -/
theorem const_ne : (fun _ : Nat => false) ≠ (fun _ : Nat => true) :=
  fun e => Bool.noConfusion (congrFun e 0)

/-- No sequence is fixed, so the involution is not the identity at any point. -/
theorem flip_fixed_point_free (x : Nat → Bool) : flip x ≠ x :=
  fun e => not_ne_bool (x 0) (congrFun e 0)

/-- **A witnessed difference with a non-identity involution exchanging its two points,
with no decidable equality on the carrier assumed.** -/
theorem involution_without_decidable_eq :
    ∃ (a b : Nat → Bool) (s : (Nat → Bool) → (Nat → Bool)),
      a ≠ b ∧ (∀ x, s (s x) = x) ∧ s a = b ∧ s b = a ∧ ∀ x, s x ≠ x :=
  ⟨fun _ => false, fun _ => true, flip, const_ne, flip_invol, rfl, rfl, flip_fixed_point_free⟩

end PostMergeReview

#print axioms PostMergeReview.not_not_bool
#print axioms PostMergeReview.not_ne_bool
#print axioms PostMergeReview.flip_invol
#print axioms PostMergeReview.flip_exchanges
#print axioms PostMergeReview.const_ne
#print axioms PostMergeReview.flip_fixed_point_free
#print axioms PostMergeReview.involution_without_decidable_eq
