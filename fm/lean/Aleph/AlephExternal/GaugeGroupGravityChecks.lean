/-
Bridge-external relocation into AlephExternal (AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/GaugeGroupGravityChecks.lean at dbccpage/omega_codex pin abc966fa44fc3cbb13e1eb610407f4512f3e7779.
Statements preserved verbatim; Mathlib imports kept (this module is
Mathlib-bound and must NOT enter the Aleph aggregate). No forwarding
shim at the Sciences original (no-shims rule): deletion ledgered in
MIGRATION_LEDGER.md. Build fence: fm/lean lakefile has no Mathlib
require and AlephExternal is unrooted there; rooting proposal in
MIGRATION_LEDGER.md (additive lean_lib in the AlephMathlibBridge package).
-/
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Checks for PDF pp. 30--49. These use actual subgroup actions, special-unitary
matrices and matrix Lie subalgebras. The horizontal-flow result is pointwise:
the geometric fact that curl of a basic horizontal form is vertical remains
a written argument for the standard round Hopf metric. No classification of
transitive actions, Cartan connection or Einstein dynamics is formalized.
Existing exponential-derivative and norm-Hessian modules are reused in the
review; those implementations are not repeated here.
-/
noncomputable section
namespace GaugeGroupGravityChecks

theorem equivariance_restricts_to_subgroup {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → X) (hf : ∀ g : G, ∀ x : X, f (g • x) = g • f x) :
    ∀ h : H, ∀ x : X, f (h • x) = h • f x := by
  intro h x
  exact hf (h : G) x

theorem scalar_phase_determinant (n : ℕ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin n) (Fin n) ℂ)) = z ^ n := by
  simp

theorem scalar_i_not_in_standard_su2 :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro h
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp h).2
  rw [scalar_phase_determinant] at hd
  norm_num at hd

theorem quarter_turn_squared (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem quarter_turn_not_involution :
    ¬ Function.Involutive (fun z : ℂ => Complex.I * z) := by
  intro h
  have h1 := h 1
  change Complex.I * (Complex.I * 1) = 1 at h1
  rw [quarter_turn_squared] at h1
  norm_num at h1

attribute [local instance] LieRing.ofAssociativeRing
abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℂ

def centralLine : LieSubalgebra ℂ MatrixTwo where
  carrier := {M | ∃ c : ℂ, M = c • 1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (add_smul a b (1 : MatrixTwo)).symm⟩
  smul_mem' := by
    rintro c A ⟨a, rfl⟩
    exact ⟨c * a, (mul_smul c a (1 : MatrixTwo)).symm⟩
  lie_mem' := by
    rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨0, ?_⟩
    simp [Ring.lie_def, smul_smul, mul_comm]

theorem central_overlap_without_nonzero_bracket :
    (1 : MatrixTwo) ≠ 0 ∧
      (1 : MatrixTwo) ∈ (⊤ : LieSubalgebra ℂ MatrixTwo) ∧
      (1 : MatrixTwo) ∈ centralLine ∧
      ∀ X : MatrixTwo, ⁅X, (1 : MatrixTwo)⁆ = 0 := by
  refine ⟨one_ne_zero, by simp, ⟨1, by simp⟩, ?_⟩
  intro X
  simp [Ring.lie_def]

/-- If a horizontal eigenvector is sent to the vertical line, it is zero.
The hypothesis about the operator's image must be proved geometrically. -/
theorem horizontal_vertical_eigenvector_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (alpha : V →ₗ[ℝ] ℝ) (r v : V) (hr : alpha r = 1)
    (hv : alpha v = 0) (lambda c : ℝ) (hlambda : lambda ≠ 0)
    (he : lambda • v = c • r) : v = 0 := by
  have h := congrArg alpha he
  simp [map_smul, hr, hv] at h
  have hc : c = 0 := h.symm
  rw [hc, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left hlambda

#print axioms equivariance_restricts_to_subgroup
#print axioms scalar_phase_determinant
#print axioms scalar_i_not_in_standard_su2
#print axioms quarter_turn_squared
#print axioms quarter_turn_not_involution
#print axioms centralLine
#print axioms central_overlap_without_nonzero_bracket
#print axioms horizontal_vertical_eigenvector_zero

end GaugeGroupGravityChecks
