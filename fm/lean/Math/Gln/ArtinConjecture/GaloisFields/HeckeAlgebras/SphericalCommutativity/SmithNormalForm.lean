import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetLeftReps

theorem exists_smith_normal_form_matrix {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : Type} [Fintype n]
    [DecidableEq n] (Z : Matrix n n R) (hZ : Function.Injective Z.mulVec) :
    ∃ (P Q : GL n R) (d : n → R), Z = P.val * Matrix.diagonal d * Q.val := by
  let f := Matrix.toLin' Z
  have hinj : Function.Injective f := by
    intro x y h; apply hZ; simpa [f, Matrix.toLin'_apply] using h
  have hrank : Module.finrank R (LinearMap.range f) = Module.finrank R (n → R) :=
    LinearMap.finrank_range_of_inj hinj
  obtain ⟨b', a, ab', hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun R n) hrank
  let e : (n → R) ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hinj
  let β : Module.Basis n R (n → R) := ab'.map e.symm
  have hβ : ∀ i, Z.mulVec (β i) = a i • b' i := by
    intro i
    have h1 : e (β i) = ab' i := by simp [β]
    have h2 : ((e (β i) : LinearMap.range f) : n → R) = f (β i) := rfl
    rw [← hab i, ← h1, h2]
    simp [f, Matrix.toLin'_apply]
  let P := (Pi.basisFun R n).toMatrix b'
  let Q := (Pi.basisFun R n).toMatrix β
  let _ : Invertible P := Module.Basis.invertibleToMatrix _ _
  let _ : Invertible Q := Module.Basis.invertibleToMatrix _ _
  have hZQ : Z * Q = P * Matrix.diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (hβ j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, P, Q, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [this, mul_comm]
  refine ⟨unitOfInvertible P, (unitOfInvertible Q)⁻¹, a, ?_⟩
  have hQ : Q * ((unitOfInvertible Q)⁻¹ : GL n R).val = 1 := by
    change (unitOfInvertible Q).val * _ = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc Z = Z * Q * ((unitOfInvertible Q)⁻¹ : GL n R).val := by rw [mul_assoc, hQ, mul_one]
    _ = _ := by rw [hZQ]; rfl

end ArtinGaloisProofs.DoubleCosetLeftReps
