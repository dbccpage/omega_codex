import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Scalars

noncomputable section
namespace Grand.Restriction
open Matrix

variable {n : ℕ} [HasField n] {R S R' S' κ μ ν : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] (e : Restriction n R S)

def scal : S →+* Matrix (Fin n) (Fin n) R := e.mat.comp (scalar _)

theorem scal_eq (a) : e.scal a = e.mat (scalar _ a) := rfl
theorem scal_vec (a x) : e.scal a *ᵥ e.vec x = e.vec (a • x) := (e.mat_vec ..).trans (congrArg _ (funext fun _ => mulVec_diagonal ..))
theorem scal_lift (r) : e.scal (e.lift r) = scalar _ r := e.mat_lift r
theorem scal_emb [Algebra ℚ R] (c) : e.scal (e.emb c) = multIn n R c := e.mat_emb c
theorem scal_comm (a b) : e.scal a * e.scal b = e.scal b * e.scal a := by rw [← map_mul, ← map_mul, mul_comm]

theorem transpose_scal [Algebra ℚ R] (a) : (e.scal a)ᵀ = (twistIn n R).1 * e.scal a * (twistIn n R).1 := by
  have := congrArg transpose (e.mat_transpose (scalar _ a))
  rwa [show (scalar _ a)ᵀ = scalar _ a from diagonal_transpose _, transpose_mul, transpose_mul, transpose_twistIn, transpose_transpose, ← mul_assoc] at this

def cols : Matrix (Fin (frank n)) κ S ≃+ Matrix (Fin n) κ R where
  toFun Y := of fun i c => e.vec (Y · c) i
  invFun X := of fun i c => e.vec.symm (X · c) i
  left_inv Y := Matrix.ext fun i c => congrFun (e.vec.symm_apply_apply (Y · c)) i
  right_inv X := Matrix.ext fun i c => congrFun (e.vec.apply_symm_apply (X · c)) i
  map_add' Y Z := Matrix.ext fun i c => congrFun (e.vec.map_add (Y · c) (Z · c)) i

theorem cols_apply (Y : Matrix (Fin (frank n)) κ S) (i c) : e.cols Y i c = e.vec (Y · c) i := rfl
theorem cols_symm_apply (X : Matrix (Fin n) κ R) (i c) : e.cols.symm X i c = e.vec.symm (X · c) i := rfl
theorem mat_cols (A) (Y : Matrix (Fin (frank n)) κ S) : e.mat A * e.cols Y = e.cols (A * Y) := Matrix.ext fun i c => congrFun (e.mat_vec A (Y · c)) i

theorem Hom.cols {e : Restriction n R S} {e' : Restriction n R' S'} {f g} (h : Hom e e' f g) (Y : Matrix (Fin (frank n)) κ S) :
    e'.cols (Y.map g) = (e.cols Y).map f := Matrix.ext fun i c => congrFun (h.vec (Y · c)) i

theorem Hom.scal {e : Restriction n R S} {e' : Restriction n R' S'} {f g} (h : Hom e e' f g) (a) : e'.scal (g a) = (e.scal a).map f :=
  (congrArg e'.mat (diagonal_map (d := fun _ => a) (map_zero g)).symm).trans (h.mat _)

variable [Fintype κ]

def rmul (X : Matrix (Fin n) κ R) (A : Matrix κ μ S) : Matrix (Fin n) μ R := e.cols (e.cols.symm X * A)

theorem rmul_cols (Y : Matrix (Fin (frank n)) κ S) (A : Matrix κ μ S) : e.rmul (e.cols Y) A = e.cols (Y * A) := by rw [rmul, e.cols.symm_apply_apply]

variable (X X' : Matrix (Fin n) κ R) (A A' : Matrix κ μ S)

theorem rmul_apply (i c) : e.rmul X A i c = ∑ a, ∑ l, e.scal (A a c) i l * X l a := by
  obtain ⟨Y, rfl⟩ := e.cols.surjective X
  rw [rmul_cols, cols_apply, show ((Y * A) · c) = ∑ a, A a c • (Y · a) by ext; simp [mul_apply, mul_comm], map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => (congrFun (e.scal_vec ..) i).symm

theorem rmul_rmul [Fintype μ] (B : Matrix μ ν S) : e.rmul (e.rmul X A) B = e.rmul X (A * B) := (e.rmul_cols ..).trans (congrArg _ (Matrix.mul_assoc ..))
@[simp] theorem rmul_one [DecidableEq κ] : e.rmul X (1 : Matrix κ κ S) = X := by simp [rmul]
@[simp] theorem zero_rmul : e.rmul (0 : Matrix (Fin n) κ R) A = 0 := by simp [rmul]
@[simp] theorem rmul_zero : e.rmul X (0 : Matrix κ μ S) = 0 := by simp [rmul]
theorem add_rmul : e.rmul (X + X') A = e.rmul X A + e.rmul X' A := by simp [rmul, Matrix.add_mul]
theorem sub_rmul : e.rmul (X - X') A = e.rmul X A - e.rmul X' A := by simp [rmul, Matrix.sub_mul]
theorem neg_rmul : e.rmul (-X) A = -e.rmul X A := by simp [rmul]
theorem rmul_add : e.rmul X (A + A') = e.rmul X A + e.rmul X A' := by simp [rmul, Matrix.mul_add]
theorem rmul_sub : e.rmul X (A - A') = e.rmul X A - e.rmul X A' := by simp [rmul, Matrix.mul_sub]

theorem rmul_lift (A : Matrix κ μ R) : e.rmul X (A.map e.lift) = X * A := by
  ext; simp [rmul_apply, scal_lift, diagonal_apply, mul_apply, mul_comm]

theorem mat_rmul (B) : e.rmul (e.mat B * X) A = e.mat B * e.rmul X A := by
  obtain ⟨Y, rfl⟩ := e.cols.surjective X
  simp only [mat_cols, rmul_cols, Matrix.mul_assoc]

theorem mul_rmul [Algebra ℚ R] {M} (h : ∀ c, M * multIn n R c = multIn n R c * M) (X : Matrix (Fin n) κ R) (A : Matrix κ μ S) :
    e.rmul (M * X) A = M * e.rmul X A := e.mat_restrictScalarsLeftInverse h ▸ e.mat_rmul ..

theorem rmul_diagonal [DecidableEq κ] (d : κ → S) (i c) : e.rmul X (diagonal d) i c = (e.scal (d c) * X) i c := by
  rw [rmul_apply, Finset.sum_eq_single c] <;> simp +contextual [mul_apply]

theorem rmul_scalar [DecidableEq κ] (a : S) : e.rmul X (scalar κ a) = e.scal a * X := Matrix.ext (e.rmul_diagonal X _)

theorem Hom.rmul {e : Restriction n R S} {e' : Restriction n R' S'} {f g} (h : Hom e e' f g) (X : Matrix (Fin n) κ R) (A : Matrix κ μ S) :
    e'.rmul (X.map f) (A.map g) = (e.rmul X A).map f := by
  obtain ⟨Y, rfl⟩ := e.cols.surjective X
  simp only [← h.cols, rmul_cols, Matrix.map_mul]

def colMat (A : Matrix κ μ S) : Matrix (Fin n × μ) (Fin n × κ) R := of fun p q => e.scal (A q.2 p.2) p.1 q.1

theorem colMat_mulVec (x) : e.colMat A *ᵥ x = fun p => e.rmul (of fun i c => x (i, c)) A p.1 p.2 :=
  funext fun _ => (Fintype.sum_prod_type_right _).trans (e.rmul_apply ..).symm

variable [DecidableEq κ]

theorem colMat_mul [Fintype μ] (B : Matrix μ ν S) : e.colMat (A * B) = e.colMat B * e.colMat A := ext_iff_mulVec.2 fun x => by
  simp only [← mulVec_mulVec, colMat_mulVec, ← rmul_rmul]; rfl

theorem colMat_one : e.colMat (1 : Matrix κ κ S) = 1 := ext_iff_mulVec.2 fun x => by simp [colMat_mulVec]

def columnGL : GL κ S →* GL (Fin n × κ) R := .mk'
  (fun γ => ⟨e.colMat γ⁻¹.1, e.colMat γ.1, by rw [← colMat_mul, γ.mul_inv, colMat_one], by rw [← colMat_mul, γ.inv_mul, colMat_one]⟩)
  fun γ δ => Units.ext (e.colMat_mul δ⁻¹.1 γ⁻¹.1)

theorem val_columnGL (γ : GL κ S) : (e.columnGL γ).1 = e.colMat γ⁻¹.1 := rfl
theorem val_inv_columnGL (γ : GL κ S) : (e.columnGL γ)⁻¹.1 = e.colMat γ.1 := rfl

theorem Hom.columnGL_map {e : Restriction n R S} {e' : Restriction n R' S'} {f g} (h : Hom e e' f g) (γ : GL κ S) :
    e'.columnGL (GeneralLinearGroup.map g γ) = GeneralLinearGroup.map f (e.columnGL γ) := Units.ext (Matrix.ext fun p q => congrFun₂ (h.scal (γ⁻¹.1 q.2 p.2)) p.1 q.1)

@[simps] def rmulEquiv (γ : GL κ S) : Matrix (Fin n) κ R ≃+ Matrix (Fin n) κ R where
  toFun X := e.rmul X γ.1
  invFun X := e.rmul X γ⁻¹.1
  left_inv X := by simp only [rmul_rmul, γ.mul_inv, rmul_one]
  right_inv X := by simp only [rmul_rmul, γ.inv_mul, rmul_one]
  map_add' _ _ := e.add_rmul ..

end Grand.Restriction
