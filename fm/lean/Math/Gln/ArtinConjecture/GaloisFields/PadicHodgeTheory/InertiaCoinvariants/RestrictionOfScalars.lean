import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Trace.Defs
set_option autoImplicit false
open Matrix Module

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {F A : Type} [Field F] [CommRing A] [Algebra F A] {m ℓ : ℕ}

def blk (b : Basis (Fin ℓ) F A) (M : Matrix (Fin m) (Fin m) A) : Matrix (Fin m × Fin ℓ) (Fin m × Fin ℓ) F :=
  fun x y => Algebra.leftMulMatrix b (M x.1 y.1) x.2 y.2

theorem blk_mul (b : Basis (Fin ℓ) F A) (M N : Matrix (Fin m) (Fin m) A) : blk b (M * N) = blk b M * blk b N := by
  ext x y
  simp only [blk, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type]

theorem blk_one (b : Basis (Fin ℓ) F A) : blk b (1 : Matrix (Fin m) (Fin m) A) = 1 := by
  ext x y
  simp only [blk, Matrix.one_apply, Prod.ext_iff]
  by_cases h : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h, h2, Matrix.one_apply]

def blkHom (b : Basis (Fin ℓ) F A) : Matrix (Fin m) (Fin m) A →+* Matrix (Fin m × Fin ℓ) (Fin m × Fin ℓ) F where
  toFun := blk b
  map_one' := blk_one b
  map_mul' := blk_mul b
  map_zero' := by ext x y; simp [blk]
  map_add' M N := by ext x y; simp [blk]

def kr (P : Matrix (Fin ℓ) (Fin ℓ) F) : Matrix (Fin m × Fin ℓ) (Fin m × Fin ℓ) F :=
  fun x y => if x.1 = y.1 then P x.2 y.2 else 0

theorem kr_mul_blk_mul_kr_eq_leftMulMatrix (b : Basis (Fin ℓ) F A) (P Q : Matrix (Fin ℓ) (Fin ℓ) F) (M : Matrix (Fin m) (Fin m) A) :
    kr P * blk b M * kr Q = Matrix.of fun x y => (P * Algebra.leftMulMatrix b (M x.1 y.1) * Q) x.2 y.2 := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, kr, blk, Fintype.sum_prod_type, ite_mul, zero_mul, Matrix.of_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem kroneckerOne_mul (P Q : Matrix (Fin ℓ) (Fin ℓ) F) : (kr P * kr Q : Matrix (Fin m × Fin ℓ) _ F) = kr (P * Q) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, kr, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : i = j
  · subst h; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [h, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem kroneckerOne_one : (kr (1 : Matrix (Fin ℓ) (Fin ℓ) F) : Matrix (Fin m × Fin ℓ) _ F) = 1 := by
  ext x y
  simp only [kr, Matrix.one_apply, Prod.ext_iff]
  by_cases h : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h, h2, Matrix.one_apply]

theorem blk_change (b B : Basis (Fin ℓ) F A) (M : Matrix (Fin m) (Fin m) A) :
    blk b M = kr (b.toMatrix B) * blk B M * kr (B.toMatrix b) := by
  rw [kr_mul_blk_mul_kr_eq_leftMulMatrix]
  ext x y
  simp only [Matrix.of_apply, blk]
  congr 1
  simp only [Algebra.leftMulMatrix_apply]
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
