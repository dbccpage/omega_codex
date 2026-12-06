/-!
G28. Equal signed sums do not identify the three correlator tuples.
Numerators over the shared denominator 5.
The pairwise inequalities are different statements.
`(14 : Int) * 14 < 8 * 25` and `(14 : Int) > 2 * 5` are different statements
and are not these tuple comparisons.
-/
set_option autoImplicit false

namespace GrokCosmos

def q2Tuple : Int × Int × Int × Int := (3, 3, 4, -4)

def section1911Tuple : Int × Int × Int × Int := (4, 4, 4, -2)

def wignerTuple : Int × Int × Int × Int := (3, 4, 4, -3)

def numSum (t : Int × Int × Int × Int) : Int :=
  t.1 + t.2.1 + t.2.2.1 - t.2.2.2

theorem g28_q2_ne_section1911 : q2Tuple ≠ section1911Tuple := by
  decide

theorem g28_q2_ne_wigner : q2Tuple ≠ wignerTuple := by
  decide

theorem g28_section1911_ne_wigner : section1911Tuple ≠ wignerTuple := by
  decide

/-- The three numerator sums agree, so each signed sum is `14/5`. -/
theorem g28_sums_agree :
    numSum q2Tuple = 14 ∧ numSum section1911Tuple = 14 ∧ numSum wignerTuple = 14 := by
  decide

end GrokCosmos
