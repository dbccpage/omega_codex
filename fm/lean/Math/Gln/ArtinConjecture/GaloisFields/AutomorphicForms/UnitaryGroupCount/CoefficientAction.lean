import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.ComplexTwist
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Kronecker
open AutomorphyLiftingStatement (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section setup
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [Group G] {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

def complexCoefficientAction (Y : GL κ ℂ) (ξ : G →* Matrix κ κ (Ql p)) : G →* Matrix κ κ ℂ where
  toFun g := Y.val * (ξ g).map ι * Y⁻¹.val
  map_one' := by simp [Matrix.map_one]
  map_mul' g h := by
    rw [map_mul, Matrix.map_mul]
    simp only [mul_assoc, ← mul_assoc (Y⁻¹.val) (Y.val), Units.inv_mul, one_mul]

def PadicContragredient (Λ : G →* Matrix (Fin d) (Fin d) ℂ) : G →* Matrix (Fin d) (Fin d) (Ql p) where
  toFun g := (Λ g⁻¹)ᵀ.map ι.symm
  map_one' := by simp [Matrix.map_one]
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, Matrix.transpose_mul, Matrix.map_mul]

def padicTensorAction (X : GL (Fin d) (Ql p)) (Λ : G →* Matrix (Fin d) (Fin d) ℂ) (ξ : G →* Matrix κ κ (Ql p)) :
    G →* Matrix (Fin d × κ) (Fin d × κ) (Ql p) where
  toFun g := (X.val * PadicContragredient ι Λ g * X⁻¹.val) ⊗ₖ ξ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    simp only [mul_assoc, ← mul_assoc (X⁻¹.val) (X.val), Units.inv_mul, one_mul]

def KroneckerChangeOfBasis (X : GL (Fin d) (Ql p)) (Y : GL κ ℂ) : Matrix (Fin d × κ) (Fin d × κ) ℂ := (X.val.map ι) ⊗ₖ Y⁻¹.val
def InverseKroneckerMatrix (X : GL (Fin d) (Ql p)) (Y : GL κ ℂ) : Matrix (Fin d × κ) (Fin d × κ) ℂ := (X⁻¹.val.map ι) ⊗ₖ Y.val

theorem Wm_mul_Wi_eq_one (X : GL (Fin d) (Ql p)) (Y : GL κ ℂ) : KroneckerChangeOfBasis ι X Y * InverseKroneckerMatrix ι X Y = 1 := by
  rw [KroneckerChangeOfBasis, InverseKroneckerMatrix, ← Matrix.mul_kronecker_mul, ← Matrix.map_mul, Units.mul_inv, Units.inv_mul, Matrix.map_one _ (map_zero ι)
    (map_one ι), Matrix.one_kronecker_one]

theorem Wi_mul_Wm_eq_one (X : GL (Fin d) (Ql p)) (Y : GL κ ℂ) : InverseKroneckerMatrix ι X Y * KroneckerChangeOfBasis ι X Y = 1 := by
  rw [KroneckerChangeOfBasis, InverseKroneckerMatrix, ← Matrix.mul_kronecker_mul, ← Matrix.map_mul, Units.inv_mul, Units.mul_inv, Matrix.map_one _ (map_zero ι)
    (map_one ι), Matrix.one_kronecker_one]

theorem kron_map {m n : Type} (A : Matrix m m (Ql p)) (B : Matrix n n (Ql p)) : (A ⊗ₖ B).map ι = A.map ι ⊗ₖ B.map ι := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, map_mul]

theorem padicTensorAction_map (X : GL (Fin d) (Ql p)) (Y : GL κ ℂ) (Λ : G →* Matrix (Fin d) (Fin d) ℂ) (ξ : G →* Matrix κ κ (Ql p))
    (g : G) : (padicTensorAction ι X Λ ξ g).map ι = KroneckerChangeOfBasis ι X Y * τf (complexCoefficientAction ι Y ξ) Λ g * InverseKroneckerMatrix ι X Y := by
  simp only [padicTensorAction, MonoidHom.coe_mk, OneHom.coe_mk, τf, complexCoefficientAction, PadicContragredient, KroneckerChangeOfBasis, InverseKroneckerMatrix]
  rw [kron_map, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  · rw [Matrix.map_mul, Matrix.map_mul]
    congr 2
    ext a b; simp
  · simp only [mul_assoc, ← mul_assoc (Y⁻¹.val) (Y.val), Units.inv_mul, one_mul, mul_one]
end setup

end ArtinGaloisProofs.UnitaryCountDimensionReduction
