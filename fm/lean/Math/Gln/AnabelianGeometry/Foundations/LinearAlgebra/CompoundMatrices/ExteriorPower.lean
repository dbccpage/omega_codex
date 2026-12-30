import Mathlib

namespace PadicSections
namespace G
namespace CompoundMatrix

open Matrix

variable {k : Type*} [Field k]

noncomputable def cmp (m i : ℕ) (A : Matrix (Fin m) (Fin m) k) :
    Matrix (Set.powersetCard (Fin m) i) (Set.powersetCard (Fin m) i) k :=
  LinearMap.toMatrix ((Pi.basisFun k (Fin m)).exteriorPower i)
    ((Pi.basisFun k (Fin m)).exteriorPower i) (exteriorPower.map i (Matrix.toLin' A))

theorem cmp_mul (m i : ℕ) (A B : Matrix (Fin m) (Fin m) k) :
    cmp m i (A * B) = cmp m i A * cmp m i B := by
  simp only [cmp, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem cmp_one (m i : ℕ) : cmp m i (1 : Matrix (Fin m) (Fin m) k) = 1 := by
  simp only [cmp, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

theorem cmp_apply (m i : ℕ) (A : Matrix (Fin m) (Fin m) k) (T S : Set.powersetCard (Fin m) i) :
    cmp m i A T S = (Matrix.of fun a c =>
      A (Set.powersetCard.ofFinEmbEquiv.symm T c) (Set.powersetCard.ofFinEmbEquiv.symm S a)).det := by
  rw [cmp, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, exteriorPower.basis_coord,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext a c
  simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]

end CompoundMatrix
end G
end PadicSections
