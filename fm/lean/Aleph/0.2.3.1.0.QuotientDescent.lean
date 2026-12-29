import Aleph.«0.0.2.3.2.DiffInterface»
import Aleph.«0.0.2.1.1.ZeroEquivalence»
import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.2.1.3.2.ImageFactorBridge»

/-!
# A zero class as a report

AuthorityEffect: None.

A difference observer supplies its zero predicate and the laws making the
zero relation an equivalence. A zero class reports only this equivalence
class. Recovering the exact difference additionally requires constancy in both
arguments on pairs of classes.

Also houses the three `ObsQuotient` specialization lemmas relocated from
`0.2.1.3.2.ImageFactorBridge` (`class_constant_kernel_is_fiber`,
`factors_iff_class_constant_kernel_iff_realized`,
`kernel_quotient_decoder_not_ambient_total`). Uses `0.0.2.1.1.ZeroEquivalence`
and `0.0.2.3.2.DiffInterface` directly (zero upward-rung import of
`1.2.0.0.8.ObsDescent`).
-/

set_option autoImplicit false

namespace Aleph.QuotientDescent

open DiffInterface ObsDescent Aleph.Obstruction
open Aleph.ZeroEquivalence (nonconstantAllZero)

variable {X R V Y : Type}

/-- The canonical obstruction for a quotient report is a zero-related pair
with distinct required values. -/
theorem class_witness_iff (observer : DiffObs X R) (need : X → Y) (a b : X) :
    O (ObsQuotient.mk observer) need a b ↔ DiffInterface.ZeroRel observer a b ∧ need a ≠ need b :=
  and_congr_left fun _ => ⟨Quotient.exact, fun h => Quotient.sound (s := obsSetoid observer) h⟩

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
    DiffInterface.ZeroRel observer a a' ∧ DiffInterface.ZeroRel observer b b' ∧ observer.delta a b ≠ observer.delta a' b' := by
  change (_ = _ ∧ _) ↔ _
  simp only [Prod.mk.injEq, and_assoc]
  exact and_congr
    ⟨Quotient.exact, fun h => Quotient.sound (s := obsSetoid observer) h⟩
    (and_congr_left fun _ => ⟨Quotient.exact, fun h => Quotient.sound (s := obsSetoid observer) h⟩)

/-- The complete two-point zero relation (`nonconstantAllZero` from `0.0.2.1.1`)
still has an exact-difference obstruction on pairs. -/
theorem collapseAll_exact_witness :
    O (fun p : Bool × Bool =>
        (ObsQuotient.mk nonconstantAllZero p.1, ObsQuotient.mk nonconstantAllZero p.2))
      (fun p => nonconstantAllZero.delta p.1 p.2) (false, false) (true, false) :=
  (pair_witness_iff nonconstantAllZero false true false false).mpr
    ⟨trivial, trivial, Bool.false_ne_true⟩

/-- For `kernelObs view`, zero-class constancy is fiber constancy of `view`.
Relocated from `0.2.1.3.2.ImageFactorBridge`. -/
theorem class_constant_kernel_is_fiber
    (view : X → V) (need : X → Y) :
    ClassConstant (Aleph.ZeroEquivalence.kernelObs view) need ↔
      ∀ a b, view a = view b → need a = need b := by
  constructor
  · intro h a b hab
    exact h a b ((Aleph.ZeroEquivalence.kernel_zeroRel view a b).mpr hab)
  · intro h a b hz
    exact h a b ((Aleph.ZeroEquivalence.kernel_zeroRel view a b).mp hz)

/-- On `kernelObs view`, a decoder from `ObsQuotient` exists iff a decoder
from `RealizedReportFiber view` exists. Relocated from `0.2.1.3.2.ImageFactorBridge`. -/
theorem factors_iff_class_constant_kernel_iff_realized
    (view : X → V) (need : X → Y) :
    Factors (ObsQuotient.mk (Aleph.ZeroEquivalence.kernelObs view)) need ↔
      (∃ decode : RealizedReportFiber view → Y,
        ∀ a, decode (Quotient.mk (ReportKernel view) a) = need a) := by
  rw [factors_iff_class_constant, class_constant_kernel_is_fiber,
    realized_fiber_decode_iff]

/-- The observer-quotient decoder for `kernelObs emptyReport` exists, and
`Factors emptyReport emptyAnswer` does not. Relocated from `0.2.1.3.2.ImageFactorBridge`. -/
theorem kernel_quotient_decoder_not_ambient_total :
    Factors (ObsQuotient.mk (Aleph.ZeroEquivalence.kernelObs emptyReport)) emptyAnswer ∧
      ¬ Factors emptyReport emptyAnswer := by
  refine ⟨?_, empty_source_no_factors⟩
  exact ⟨fun q =>
    False.elim (Quotient.ind (motive := fun _ => False) (fun a => nomatch a) q),
    fun a => nomatch a⟩

#print axioms class_witness_iff
#print axioms factors_iff_class_constant
#print axioms pair_witness_iff
#print axioms collapseAll_exact_witness
#print axioms class_constant_kernel_is_fiber
#print axioms factors_iff_class_constant_kernel_iff_realized
#print axioms kernel_quotient_decoder_not_ambient_total

end Aleph.QuotientDescent
