import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeSpectralDeterminantObstruction

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 315f24c23a1d6fd9bcaa583ba3a26ce3ce268531ea6604654dc8f8362c1c2c5b
-/

/-!
PDF p. 95 assigns complete spectral information to one determinant value.
These positive real matrices have equal determinants but different traces,
different shifted determinants, and different eigenvalue-one behavior.

This is an exact finite spectral-information witness using Mathlib matrices.
It is not a construction of the manuscript's differential operator, a
zeta-regularized determinant, or a quantum mass observable. A determinant
as a function of a spectral parameter contains more data than its value at
one parameter; the shifted determinant formulas exhibit that distinction.
-/
noncomputable section
namespace GaugeSpectralDeterminantObstruction

abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℝ

def first : MatrixTwo := Matrix.diagonal ![1, 4]
def second : MatrixTwo := Matrix.diagonal ![2, 2]

theorem positive_definite : first.PosDef ∧ second.PosDef := by
  constructor <;> simp [first, second, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]

theorem equal_determinants : first.det = second.det := by
  norm_num [first, second, Matrix.det_fin_two]

theorem unequal_traces : first.trace ≠ second.trace := by
  norm_num [first, second, Matrix.trace_fin_two]

theorem shifted_determinants (t : ℝ) :
    (first - t • (1 : MatrixTwo)).det = (1 - t) * (4 - t) ∧
    (second - t • (1 : MatrixTwo)).det = (2 - t) * (2 - t) := by
  constructor <;> simp [first, second, Matrix.det_fin_two]

theorem distinct_eigenvalue_one :
    first.mulVec ![1, 0] = ![1, 0] ∧
    ∀ v : Fin 2 → ℝ, second.mulVec v = v → v = 0 := by
  constructor
  · ext i
    fin_cases i <;> norm_num [first, Matrix.mulVec_diagonal]
  · intro v h
    ext i
    have hi := congrFun h i
    fin_cases i <;> simp [second, Matrix.mulVec_diagonal] at hi ⊢ <;> linarith

end GaugeSpectralDeterminantObstruction

#print axioms GaugeSpectralDeterminantObstruction.positive_definite
#print axioms GaugeSpectralDeterminantObstruction.equal_determinants
#print axioms GaugeSpectralDeterminantObstruction.unequal_traces
#print axioms GaugeSpectralDeterminantObstruction.shifted_determinants
#print axioms GaugeSpectralDeterminantObstruction.distinct_eigenvalue_one
