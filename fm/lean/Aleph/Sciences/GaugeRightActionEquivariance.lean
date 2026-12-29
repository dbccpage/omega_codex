import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeRightActionEquivariance

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: ca9aab5a30560f593411250c1fe0a3f0ce9635b9e3f2d8a1411080512db91396
-/

noncomputable section

/-!
Exact matrix obstruction to the inverse-adjoint formula in Proposition 2,
PDF p. 50. For the right action on GL(2,R), the fundamental tangent vector
at g is g*xi, and right translation sends a tangent matrix X at I to X*g.
The printed formula would therefore require g*xi=(g^-1*xi*g)*g.

The matrix identities below are kernel checked. The bridge from matrix
curves to their derivatives is stated here, not formalized in this module.
This is an exact real-matrix witness, not a finite approximation to GL(2,R).
-/
namespace GaugeRightActionEquivariance

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def g : M := !![2, 0; 0, 1]
def gInv : M := !![1 / 2, 0; 0, 1]
def xi : M := !![0, 1; 0, 0]

theorem inverse_products : g * gInv = 1 ∧ gInv * g = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [g, gInv, Matrix.mul_apply, Fin.sum_univ_two]

def invertibleWitness : Mˣ :=
  ⟨g, gInv, inverse_products.1, inverse_products.2⟩

theorem printed_inverse_adjoint_fails :
    g * xi ≠ (gInv * xi * g) * g := by
  intro h
  have h01 := congrArg (fun A : M => A 0 1) h
  norm_num [g, gInv, xi, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem corrected_adjoint_identity :
    g * xi = (g * xi * gInv) * g := by
  rw [mul_assoc (g * xi) gInv g, inverse_products.2, mul_one]

end GaugeRightActionEquivariance

#print axioms GaugeRightActionEquivariance.inverse_products
#print axioms GaugeRightActionEquivariance.printed_inverse_adjoint_fails
#print axioms GaugeRightActionEquivariance.corrected_adjoint_identity
