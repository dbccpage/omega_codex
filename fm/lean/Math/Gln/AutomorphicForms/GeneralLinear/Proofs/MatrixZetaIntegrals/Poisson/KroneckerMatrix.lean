import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology Kronecker

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixPoissonSummationKronecker
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

section pure
variable {R : Type} [CommRing R] {n : ℕ}

def kr (A B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n * n)) (Fin (n * n)) R :=
  (Aᵀ ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

lemma kroneckerMatrix_apply (A B : Matrix (Fin n) (Fin n) R) (i j : Fin (n * n)) :
    kr A B i j = A j.divNat i.divNat * B i.modNat j.modNat := rfl

lemma sum_fin {M : Type} [AddCommMonoid M] (f : Fin (n * n) → M) :
    ∑ i, f i = ∑ c : Fin n, ∑ d : Fin n, f (finProdFinEquiv (c, d)) := by
  rw [← Fintype.sum_prod_type' (fun c d => f (finProdFinEquiv (c, d)))]
  exact (Equiv.sum_comp finProdFinEquiv f).symm

lemma div_e (c d : Fin n) : (finProdFinEquiv (c, d)).divNat = c :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c, d))
lemma mod_e (c d : Fin n) : (finProdFinEquiv (c, d)).modNat = d :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (c, d))
lemma finProdFinEquiv_divNat_modNat (i : Fin (n * n)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

lemma vec_vecMul_kroneckerMatrix (A B X : Matrix (Fin n) (Fin n) R) : MatrixZetaIntegrals.vec X ᵥ* kr A B = MatrixZetaIntegrals.vec (A * X * B) := by
  funext j
  simp only [vecMul, dotProduct, MatrixZetaIntegrals.vec, kroneckerMatrix_apply, sum_fin, div_e, mod_e, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

lemma kroneckerMatrix_mulVec_vec (A B Y : Matrix (Fin n) (Fin n) R) : kr A B *ᵥ MatrixZetaIntegrals.vec Y = MatrixZetaIntegrals.vec (B * Yᵀ * A)ᵀ := by
  funext j
  simp only [mulVec, dotProduct, MatrixZetaIntegrals.vec, kroneckerMatrix_apply, sum_fin, div_e, mod_e, Matrix.mul_apply, Finset.sum_mul,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

lemma kroneckerMatrix_mul (A B A' B' : Matrix (Fin n) (Fin n) R) : kr A B * kr A' B' = kr (A' * A) (B * B') := by
  unfold kr
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.transpose_mul]

lemma kroneckerMatrix_one : kr (1 : Matrix (Fin n) (Fin n) R) 1 = 1 := by
  unfold kr
  rw [Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma det_kroneckerMatrix (A B : Matrix (Fin n) (Fin n) R) : (kr A B).det = A.det ^ n * B.det ^ n := by
  unfold kr
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Matrix.det_transpose]
  simp

def krU (a b : GL (Fin n) R) : GL (Fin (n * n)) R where
  val := kr a.val b.val
  inv := kr a⁻¹.val b⁻¹.val
  val_inv := by rw [kroneckerMatrix_mul, ← Units.val_mul, ← Units.val_mul]; simp [kroneckerMatrix_one]
  inv_val := by rw [kroneckerMatrix_mul, ← Units.val_mul, ← Units.val_mul]; simp [kroneckerMatrix_one]

lemma det_kroneckerUnit (a b : GL (Fin n) R) : GeneralLinearGroup.det (krU a b) =
    GeneralLinearGroup.det a ^ n * GeneralLinearGroup.det b ^ n := by
  ext
  simp [krU, det_kroneckerMatrix]

lemma vec_inj : Function.Injective (MatrixZetaIntegrals.vec : Matrix (Fin n) (Fin n) R → Fin (n * n) → R) := by
  intro X Y h
  ext a b
  have := congrFun h (finProdFinEquiv (a, b))
  simpa [MatrixZetaIntegrals.vec, div_e, mod_e] using this

lemma vec_surj (ξ : Fin (n * n) → R) : ∃ X : Matrix (Fin n) (Fin n) R, MatrixZetaIntegrals.vec X = ξ :=
  ⟨fun a b => ξ (finProdFinEquiv (a, b)), by funext i; simp [MatrixZetaIntegrals.vec, finProdFinEquiv_divNat_modNat]⟩
end pure

end GeneralLinearForms.Proofs₂.MatrixPoissonSummationKronecker
