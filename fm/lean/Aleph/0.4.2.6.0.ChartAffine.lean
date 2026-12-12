import Aleph.«0.4.1.5.0.ProjectionVisibility»

/-!
# Chart affinity and the vertical-kernel gap

Source: PO-000 Theorem 3.1 and Proposition 3.C. A chart sample is affine when
its first differences agree. A nonzero second difference blocks that form.
The vertical retraction gap is `fiberCoeff * (slope1 - slope0)`. A zero fiber
coefficient leaves the gap at zero while the graph slopes differ.

AuthorityEffect: None.

Terms: the chart map and the fiber coefficient are supplied.
-/

namespace Aleph.ChartAffine

open Aleph.ProjectionVisibility

def affineSample (b : Int → Int) : Prop :=
  ∀ n : Int, b n = b 0 + n * (b 1 - b 0)

theorem equal_steps_of_affine (b : Int → Int) (h : affineSample b) :
    b 2 - b 1 = b 1 - b 0 := by
  have h1 := h 1
  have h2 := h 2
  omega

theorem second_difference_blocks_affine (b : Int → Int)
    (h : b 1 - b 0 ≠ b 2 - b 1) : ¬ affineSample b := by
  intro ha
  exact h (equal_steps_of_affine b ha).symm

def sampleQuartic (n : Int) : Int :=
  -n + 2 * n ^ 4

theorem quartic_not_affine : ¬ affineSample sampleQuartic := by
  apply second_difference_blocks_affine
  decide

theorem vertical_kernel_gap (slope0 slope1 : Int) :
    chartSlopeGap 0 slope0 slope1 = 0 :=
  vertical_kernel_keeps_chart_slope slope0 slope1

#print axioms second_difference_blocks_affine
#print axioms quartic_not_affine

end Aleph.ChartAffine
