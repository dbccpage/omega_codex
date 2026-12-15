import Aleph.«0.2.3.1.1.TransformationDescent»
import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
# Descent relation

AuthorityEffect: None.

`Adequate` is definitionally fiber constancy of one total step.
`induced_iff_factors` already states that `InducedTransition`, hence
`Descends`, is `Factors` of the transition demand. Those are not
`Stable`, and they are not the three-edge integer period.
-/

namespace Aleph.DescentRelation

open Aleph.Discovery.TransformationDescent
open InstitutionalReasoning

/-- One total step is adequate exactly when its demand is fiber-constant.
The two sides are definitionally equal. -/
theorem adequate_iff_fiberConstant {X R : Type} (p : X → R) (t : X → X) :
    Adequate p t ↔ FiberConstant p (p ∘ t) := Iff.rfl

/-- On this cochain, the loop sum is the integer 1, and the cochain is not exact.
The integer is not a cohomology group. -/
theorem twisted_period_is_one :
    Aleph.CyclePeriod.period Aleph.CyclePeriod.twistedOneCochain = 1 ∧
      ¬ Aleph.CyclePeriod.IsExact Aleph.CyclePeriod.twistedOneCochain := by
  exact ⟨by decide, Aleph.CyclePeriod.nonzero_period_not_exact.2⟩

end Aleph.DescentRelation
