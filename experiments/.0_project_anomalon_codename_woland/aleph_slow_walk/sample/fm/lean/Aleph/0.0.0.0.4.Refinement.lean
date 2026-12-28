import Aleph.«0.0.0.0.3.Obstruction»

/-!
# Aleph.Refinement — joint report

AuthorityEffect: None.

`Joint pi need` pairs the reported value with the demanded answer at each
case. It does not search for the answer, and it assigns no cost.

The old report and the demand both factor through `Joint`. A report through
which both factor separates every pair that `Joint` separates, under those
factoring hypotheses. The comparison is about retained distinctions.

On `Occasion`, `rho` is the joint report of `pi` and `keepCase`. It separates
the two occasions and supplies `keepCase`. The constant demand `sameToken`
factors through the original one-valued report.

The reading address `0.0.0.0.4` is not a parent, not a value of S(n), and not
a dimension.

Terms: `pi` and `need` are supplied. No cost order is used.
-/

namespace Aleph.Refinement

universe u v w z

open Aleph.Report
open Aleph.Obstruction

/-- The report that keeps the old report and the demanded answer. -/
def Joint {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) : X → R × Q :=
  fun a => (pi a, need a)

/-- The old report and the demand both factor through `Joint`. -/
theorem joint_adequate {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) :
    (∃ p : R × Q → R, ∀ a, p (Joint pi need a) = pi a) ∧
      (∃ d : R × Q → Q, ∀ a, d (Joint pi need a) = need a) :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

/-- Agreement of the joint report is agreement of both coordinates. -/
theorem joint_eq_iff {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q)
    (a b : X) :
    Joint pi need a = Joint pi need b ↔ pi a = pi b ∧ need a = need b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

/-- A report that keeps both separates every pair `Joint` separates.
Boundary: this is the separation consequence of leastness. No
report-kernel preorder or universal-property interface is defined in
this file, so `joint_least` alone does not package "least" as an
order-theoretic statement. -/
theorem joint_least {X : Type u} {R : Type v} {Q : Type w} {R' : Type z} (pi : Report X R) (need : Demand X Q)
    (refined : X → R') (p : R' → R) (hp : ∀ a, p (refined a) = pi a)
    (d : R' → Q) (hd : ∀ a, d (refined a) = need a) {a b : X}
    (hne : Joint pi need a ≠ Joint pi need b) : refined a ≠ refined b := by
  intro heq
  apply hne
  exact (joint_eq_iff pi need a b).mpr
    ⟨(hp a).symm.trans ((congrArg p heq).trans (hp b)),
     (hd a).symm.trans ((congrArg d heq).trans (hd b))⟩

/-- An adequate report preserves every distinction the demand requires. -/
theorem adequate_preserves {X : Type u} {R : Type v} {Q : Type w} (rho : Report X R) (need : Demand X Q)
    (d : R → Q) (hd : ∀ a, d (rho a) = need a) {a b : X}
    (hne : need a ≠ need b) : rho a ≠ rho b :=
  fun heq => hne ((hd a).symm.trans ((congrArg d heq).trans (hd b)))

/-- Joint report of the one-valued occasion report and the case-keeping demand. -/
def rho : Occasion → Aleph.Mark.Presentation × Occasion := Joint pi keepCase

theorem paired_separates : rho .alpha ≠ rho .omega :=
  fun h => cases_distinct (congrArg Prod.snd h)

theorem paired_factors : Factors rho keepCase :=
  (joint_adequate pi keepCase).2

/-- Both occasions require the mark token. -/
def sameToken : Demand Occasion Aleph.Mark.Presentation := fun _ => Aleph.Mark.token

/-- Under that constant demand, the one-valued report supplies the answer. -/
theorem constant_need_factors : Factors pi sameToken :=
  ⟨fun _ => Aleph.Mark.token, fun _ => rfl⟩

#print axioms joint_adequate
#print axioms joint_eq_iff
#print axioms joint_least
#print axioms adequate_preserves
#print axioms paired_separates
#print axioms paired_factors
#print axioms constant_need_factors

end Aleph.Refinement
