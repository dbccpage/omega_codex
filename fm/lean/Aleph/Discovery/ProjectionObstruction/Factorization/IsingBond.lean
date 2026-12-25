import ProjectionObstruction.Factorization.ShortTimeJets

/-!
# Transverse-field Ising bond in the X basis

The initial vector is |++⟩. In the X basis, Z interchanges the two
basis states and X is diagonal. The commutator is a real skew matrix,
with the phase -i omitted. Its two partial traces vanish, and its
Gram matrix has the two diagonal entries J² on |++⟩ and |--⟩. The
entrywise gauge computations use integer matrices. The Schatten-1 rate
requires a spectral interpretation on the complex operator carrier.

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace ProjectionObstruction.Factorization.IsingBond

private def flip : Mat2x2 := ⟨0, 1, 1, 0⟩
private def diagonal (a b : Int) : Mat2x2 := ⟨a, 0, 0, b⟩
private def identity : Mat2x2 := diagonal 1 1

def bondHamiltonian (coupling leftField rightField : Int) : Mat4x4 :=
  Mat4x4.add (Mat4x4.kron (Mat2x2.intSmul (-coupling) flip) flip)
    (Mat4x4.add
      (Mat4x4.kron (diagonal (-leftField) leftField) identity)
      (Mat4x4.kron identity (diagonal (-rightField) rightField)))

def bondCommutator (coupling : Int) : Mat4x4 :=
  ⟨Mat2x2.zero, ⟨0, coupling, 0, 0⟩, ⟨0, 0, -coupling, 0⟩, Mat2x2.zero⟩

theorem commutator_eq (coupling leftField rightField : Int) :
    Mat4x4.commutator (bondHamiltonian coupling leftField rightField)
      concrete4x4InitialProductState = bondCommutator coupling := by
  simp [bondHamiltonian, bondCommutator, concrete4x4InitialProductState, concreteSiteAState,
    concreteSiteBState, flip, diagonal, identity, Mat4x4.commutator, Mat4x4.sub, Mat4x4.mul,
    Mat4x4.kron, Mat4x4.add, Mat4x4.neg, Mat2x2.intSmul, Mat2x2.mul, Mat2x2.add, Mat2x2.neg,
    Mat2x2.zero]
  omega

theorem marginals_zero (coupling : Int) :
    Mat4x4.partialTraceA (bondCommutator coupling) = Mat2x2.zero ∧
    Mat4x4.partialTraceB (bondCommutator coupling) = Mat2x2.zero := by
  exact ⟨rfl, rfl⟩

/-- The adjoint of this real skew commutator is its negative. -/
theorem gram_eq (coupling : Int) :
    Mat4x4.mul (Mat4x4.neg (bondCommutator coupling)) (bondCommutator coupling) =
      ⟨⟨coupling * coupling, 0, 0, 0⟩, Mat2x2.zero, Mat2x2.zero,
        ⟨0, 0, 0, coupling * coupling⟩⟩ := by
  simp [bondCommutator, Mat4x4.mul, Mat4x4.neg, Mat2x2.mul,
    Mat2x2.add, Mat2x2.neg, Mat2x2.zero, Int.neg_mul_neg]

end ProjectionObstruction.Factorization.IsingBond
