import Aleph.«1.2.0.0.8.ObsDescent»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# A zero class as a report

A difference observer supplies its zero predicate and the laws making the
zero relation an equivalence. A zero class reports only this equivalence
class. Recovering the exact difference additionally requires constancy in both
arguments on pairs of classes.
-/

namespace Aleph.QuotientDescent

open DiffInterface ObsDescent Obstruction

variable {X R Y : Type}

/-- The canonical obstruction for a quotient report is a zero-related pair
with distinct required values. -/
theorem class_witness_iff (observer : DiffObs X R) (need : X → Y) (a b : X) :
    O (ObsQuotient.mk observer) need a b ↔ ZeroRel observer a b ∧ need a ≠ need b :=
  and_congr_left fun _ => obsQuotient_mk_eq_iff observer a b

/-- A quotient decoder is precisely the unary descent from the observer's
existing class-constancy theorem. -/
theorem factors_iff_class_constant (observer : DiffObs X R) (need : X → Y) :
    Factors (ObsQuotient.mk observer) need ↔ ClassConstant observer need :=
  descend_exists_iff observer need

/-- A nonconstant exact difference obstructs decoding from the pair of zero
classes at the actual two input pairs. -/
theorem pair_witness_iff (observer : DiffObs X R) (a a' b b' : X) :
    O (fun p : X × X => (ObsQuotient.mk observer p.1, ObsQuotient.mk observer p.2))
      (fun p => observer.delta p.1 p.2) (a, b) (a', b') ↔
    ZeroRel observer a a' ∧ ZeroRel observer b b' ∧ observer.delta a b ≠ observer.delta a' b' := by
  change (_ = _ ∧ _) ↔ _
  simp only [Prod.mk.injEq, obsQuotient_mk_eq_iff, and_assoc]

/-- The complete two-point zero relation in the original observer still has
an exact-difference obstruction on pairs. -/
theorem collapseAll_exact_witness :
    O (fun p : Bool × Bool =>
        (ObsQuotient.mk collapseAllObs p.1, ObsQuotient.mk collapseAllObs p.2))
      (fun p => collapseAllObs.delta p.1 p.2) (false, false) (true, false) :=
  (pair_witness_iff collapseAllObs false true false false).mpr
    ⟨collapseAllObs_all_zero _ _, collapseAllObs_all_zero _ _, by decide⟩

#print axioms class_witness_iff
#print axioms factors_iff_class_constant
#print axioms pair_witness_iff
#print axioms collapseAll_exact_witness

end Aleph.QuotientDescent
