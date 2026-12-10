import Aleph.«0.0.0.0.4.Refinement»
import Init.Data.Rat.Lemmas
import Init.GrindInstances.Ring.Rat
import Init.Data.List.FinRange

/-!
# Rational calibration on nine labelled readings

The reference instrument reports one third on each of its nine anchors. A supplied bias
of one part in 2700 changes each reading. The checker compares the two supplied records
coordinate by coordinate. The companion rational tomography source identifies the nine equal readings of the
exotic and maximally mixed frame functions and their unequal values at the 111 ray.
The finite tables here evaluate those exact values.

`BornFinite.ContinuumShadow.decodeNineRayProfile` supplies the reconstructed coefficients.
`BornFinite.GaussianTomography.quadRay` supplies the normalized quadratic value. In the
scientific owner, `tomography_quadRay_error_le` bounds reconstructed values at a nonzero
Gaussian rational ray when all nine anchor errors are at most ε. Reading the underlying
function at every such ray uses its quadratic-class hypothesis. The nonnegative frame
witness in `exoticQi3_aliases_maximallyMixed_on_witness_111` supplies the family below.
-/

namespace Aleph.NineRayCalibration

abbrev Profile := Fin 9 → Rat

def reference : Profile := fun _ => 1 / 3

def budget : Rat := 1 / 2700

def bias (p : Profile) (offset : Rat) : Profile := fun i => p i + offset

def within (p q : Profile) (ε : Rat) : Bool :=
  (List.finRange 9).all fun i => decide ((p i - q i).abs ≤ ε)

/-- Acceptance checks every supplied anchor against the stated error budget. -/
theorem within_iff (p q : Profile) (ε : Rat) :
    within p q ε = true ↔ ∀ i, (p i - q i).abs ≤ ε := by
  constructor
  · intro h i
    exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_finRange i))
  · intro h
    exact List.all_eq_true.mpr fun i _ => decide_eq_true (h i)

def calibrated : Profile := bias reference budget

theorem replay : within reference calibrated budget = true ∧
    within reference calibrated 0 = false ∧ calibrated 0 = 901 / 2700 ∧
    27 * budget = 1 / 100 := by decide +kernel

/-- Specialize the nine-ray reconstruction to the real vector (1,1,1).
Its squared norm is three. Each real off-diagonal coefficient contributes twice. -/
def reconstructed111 (p : Profile) : Rat :=
  let re12 := p 3 - (p 0 + p 1) / 2
  let re13 := p 4 - (p 0 + p 2) / 2
  let re23 := p 5 - (p 1 + p 2) / 2
  (p 0 + p 1 + p 2 + 2 * re12 + 2 * re13 + 2 * re23) / 3

private theorem abs_le_iff (a e : Rat) : a.abs ≤ e ↔ -e ≤ a ∧ a ≤ e := by
  by_cases nonnegative : 0 ≤ a
  · rw [Rat.abs_of_nonneg nonnegative]
    grind
  · have nonpositive : a ≤ 0 := by grind
    rw [Rat.abs_of_nonpos nonpositive]
    grind

/-- At the 111 ray the six real coefficients give a three-times-error bound on arbitrary records. -/
theorem reconstruction_error (p q : Profile) (ε : Rat) (accepted : within p q ε = true) :
    (reconstructed111 p - reconstructed111 q).abs ≤ 3 * ε := by
  have every := (within_iff p q ε).mp accepted
  have bounded (i : Fin 9) := (abs_le_iff (p i - q i) ε).mp (every i)
  have h0 := bounded 0
  have h1 := bounded 1
  have h2 := bounded 2
  have h3 := bounded 3
  have h4 := bounded 4
  have h5 := bounded 5
  apply (abs_le_iff _ _).mpr
  unfold reconstructed111
  grind only

/-- Move the diagonal readings down and the three real pair readings up by the allowed bias. -/
def opposingErrors (i : Fin 9) : Rat :=
  if i.val < 3 then reference i - budget
  else if i.val < 6 then reference i + budget
  else reference i

/-- A raw instrument record attains the coefficient three. Its trace changes with the bias. -/
theorem coefficient_three_attained : within reference opposingErrors budget = true ∧
    (reconstructed111 reference - reconstructed111 opposingErrors).abs = 3 * budget ∧
    0 < budget := by decide +kernel

/-- The actual calibrated reconstruction differs by 1/2700, within the 1/100 budget. -/
theorem reconstructed_sample : reconstructed111 reference = 1 / 3 ∧
    reconstructed111 calibrated = 901 / 2700 ∧
    (reconstructed111 reference - reconstructed111 calibrated).abs = budget ∧
    (reconstructed111 reference - reconstructed111 calibrated).abs ≤ 27 * budget := by decide +kernel

/-- The two supplied rational frame functions in the historical nonnegative-frame witness. -/
inductive Preparation where
  | exotic
  | mixed
  deriving DecidableEq, Repr

/-- Both preparations have the same nine original readings. -/
def anchorReport (_ : Preparation) : Profile := reference

/-- Values at the additional 111 ray in the supplied family. -/
def ray111 : Preparation → Rat
  | .exotic => 2 / 3
  | .mixed => 1 / 3

/-- The reported profiles collide on the two preparations while the additional reading differs. -/
theorem family_obstruction : Aleph.Obstruction.O anchorReport ray111 .exotic .mixed :=
  ⟨rfl, by decide +kernel⟩

theorem family_no_anchor_decoder : ¬ Aleph.Obstruction.Factors anchorReport ray111 :=
  Aleph.Obstruction.O_blocks_factors anchorReport ray111 family_obstruction

/-- Restrict the promised family to its admitted quadratic member without adding an observation. -/
def quadraticMember (p : Preparation) : Prop := p = .mixed

theorem restricted_family_decodes : Aleph.Obstruction.Factors
    (fun p : {p // quadraticMember p} => anchorReport p.val)
    (fun p : {p // quadraticMember p} => ray111 p.val) := by
  refine ⟨fun _ => 1 / 3, ?_⟩
  intro p
  exact congrArg ray111 p.property.symm

/-- Query the additional ray on either offered preparation and retain the existing report. -/
theorem additional_query_decodes :
    Aleph.Obstruction.Factors (Aleph.Refinement.Joint anchorReport ray111) ray111 :=
  (Aleph.Refinement.joint_adequate anchorReport ray111).2

theorem query_preserves_anchors (p : Preparation) :
    (Aleph.Refinement.Joint anchorReport ray111 p).1 = anchorReport p := rfl

#print axioms replay
#print axioms reconstructed_sample
#print axioms reconstruction_error
#print axioms coefficient_three_attained
#print axioms family_no_anchor_decoder
#print axioms restricted_family_decodes
#print axioms additional_query_decodes

end Aleph.NineRayCalibration
