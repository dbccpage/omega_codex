import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.ConjugationBrackets

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

def matrixEndRestrict (A : Matrix (Fin n) (Fin n) F) : Module.End K (Fin n → F) where
  toFun v := A *ᵥ v
  map_add' v w := Matrix.mulVec_add A v w
  map_smul' c v := by rw [RingHom.id_apply]; exact Matrix.mulVec_smul A c v

theorem matrixEndRestrict_apply (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    matrixEndRestrict (K := K) A v = A *ᵥ v := rfl

theorem matrixEndRestrict_mul (A B : Matrix (Fin n) (Fin n) F) :
    matrixEndRestrict (K := K) (A * B) = matrixEndRestrict A * matrixEndRestrict B :=
  LinearMap.ext fun v => (Matrix.mulVec_mulVec v A B).symm

theorem matrixEndRestrict_sub (A B : Matrix (Fin n) (Fin n) F) :
    matrixEndRestrict (K := K) (A - B) = matrixEndRestrict A - matrixEndRestrict B :=
  LinearMap.ext fun v => Matrix.sub_mulVec A B v

theorem matrixEndRestrict_add (A B : Matrix (Fin n) (Fin n) F) :
    matrixEndRestrict (K := K) (A + B) = matrixEndRestrict A + matrixEndRestrict B :=
  LinearMap.ext fun v => Matrix.add_mulVec A B v

theorem matrixEndRestrict_smul₂ (c : K) (A : Matrix (Fin n) (Fin n) F) :
    matrixEndRestrict (K := K) (c • A) = c • matrixEndRestrict A :=
  LinearMap.ext fun v => Matrix.smul_mulVec c A v

theorem matrixEndRestrict_lie (A B : Matrix (Fin n) (Fin n) F) :
    matrixEndRestrict (K := K) ⁅A, B⁆ = ⁅matrixEndRestrict (K := K) A, matrixEndRestrict (K := K) B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, matrixEndRestrict_sub, matrixEndRestrict_mul, matrixEndRestrict_mul]

theorem matrixEndRestrict_inj : Function.Injective (matrixEndRestrict (K := K) (F := F) (n := n)) := by
  intro A B h
  ext i j
  have := congrArg (fun f : Module.End K (Fin n → F) => f (Pi.single j 1) i) h
  simpa [matrixEndRestrict_apply, Matrix.mulVec_single_one] using this

theorem matrixEndRestrict_smul (A : Matrix (Fin n) (Fin n) F) (c : F) (v : Fin n → F) :
    matrixEndRestrict (K := K) A (c • v) = c • matrixEndRestrict (K := K) A v :=
  Matrix.mulVec_smul A c v

def matrixEndRestrictLinear : Matrix (Fin n) (Fin n) F →ₗ[K] Module.End K (Fin n → F) where
  toFun := matrixEndRestrict
  map_add' := matrixEndRestrict_add
  map_smul' c A := by rw [RingHom.id_apply]; exact matrixEndRestrict_smul₂ c A

def glEquivRestrict (k : Matrix.GeneralLinearGroup (Fin n) F) : (Fin n → F) ≃ₗ[K] (Fin n → F) :=
  { matrixEndRestrict (K := K) (k : Matrix (Fin n) (Fin n) F) with
    invFun := fun v => (↑k⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v
    left_inv := fun v => by
      show (↑k⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ ((k : Matrix (Fin n) (Fin n) F) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    right_inv := fun v => by
      show (k : Matrix (Fin n) (Fin n) F) *ᵥ ((↑k⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }

theorem glEquivRestrict_coe (k : Matrix.GeneralLinearGroup (Fin n) F) :
    ((glEquivRestrict (K := K) k : (Fin n → F) ≃ₗ[K] (Fin n → F)) : Module.End K (Fin n → F)) =
      matrixEndRestrict (k : Matrix (Fin n) (Fin n) F) := LinearMap.ext fun _ => rfl

theorem glEquivRestrict_symm_coe (k : Matrix.GeneralLinearGroup (Fin n) F) :
    (((glEquivRestrict (K := K) k).symm : (Fin n → F) ≃ₗ[K] (Fin n → F)) : Module.End K (Fin n → F)) =
      matrixEndRestrict (↑k⁻¹ : Matrix (Fin n) (Fin n) F) := LinearMap.ext fun _ => rfl

theorem endConj_GE (k : Matrix.GeneralLinearGroup (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    endConj (glEquivRestrict (K := K) k) (matrixEndRestrict X) =
      matrixEndRestrict ((k : Matrix (Fin n) (Fin n) F) * X * (↑k⁻¹ : Matrix (Fin n) (Fin n) F)) := by
  unfold endConj; rw [glEquivRestrict_coe, glEquivRestrict_symm_coe, matrixEndRestrict_mul, matrixEndRestrict_mul]

theorem endConj_GE_symm (k : Matrix.GeneralLinearGroup (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    endConj (glEquivRestrict (K := K) k).symm (matrixEndRestrict X) =
      matrixEndRestrict ((↑k⁻¹ : Matrix (Fin n) (Fin n) F) * X * (k : Matrix (Fin n) (Fin n) F)) := by
  unfold endConj; rw [LinearEquiv.symm_symm, glEquivRestrict_coe, glEquivRestrict_symm_coe, matrixEndRestrict_mul, matrixEndRestrict_mul]

end Hzk
end G
end PadicSections
