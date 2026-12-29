import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeDeterminantInformationLoss

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 48ff50f6c358f832e8824261f7a8db76a5fc436aed64c0aeb120aeeaea88c526
-/

/-!
The determinant does not faithfully record an SU(2) frame transformation.
This is the exact algebraic obstruction relevant to the determinant-line step
in the supplied manuscript's Theorem 21 (PDF pp. 41-42). It is not a
formalization of the Plucker embedding or the universal-connection theorem.
All matrices and special-unitary membership use Mathlib's existing definitions.
-/
namespace GaugeDeterminantInformationLoss

abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℂ
abbrev SpecialUnitaryTwo := Matrix.specialUnitaryGroup (Fin 2) ℂ

def minusIdentity : SpecialUnitaryTwo :=
  ⟨-(1 : MatrixTwo), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · simp [Matrix.det_neg]⟩

theorem minus_identity_distinct : minusIdentity ≠ (1 : SpecialUnitaryTwo) := by
  intro h
  have h00 := congrArg (fun U : SpecialUnitaryTwo => (U : MatrixTwo) 0 0) h
  norm_num [minusIdentity] at h00

theorem determinant_constant (U : SpecialUnitaryTwo) :
    Matrix.det (U : MatrixTwo) = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2

theorem determinant_not_injective :
    ¬ Function.Injective (fun U : SpecialUnitaryTwo => Matrix.det (U : MatrixTwo)) := by
  intro h
  apply minus_identity_distinct
  apply h
  exact (determinant_constant minusIdentity).trans (determinant_constant 1).symm

/-- The common nonzero generator I commutes with every matrix. Shared membership
alone cannot imply the nonzero commutator asserted in Theorem 17's first step. -/
theorem shared_identity_has_no_nonzero_commutator :
    (1 : MatrixTwo) ≠ 0 ∧ ∀ X : MatrixTwo, X * 1 - 1 * X = 0 := by
  constructor
  · exact one_ne_zero
  · intro X
    simp

end GaugeDeterminantInformationLoss

#print axioms GaugeDeterminantInformationLoss.minus_identity_distinct
#print axioms GaugeDeterminantInformationLoss.determinant_constant
#print axioms GaugeDeterminantInformationLoss.determinant_not_injective
#print axioms GaugeDeterminantInformationLoss.shared_identity_has_no_nonzero_commutator
