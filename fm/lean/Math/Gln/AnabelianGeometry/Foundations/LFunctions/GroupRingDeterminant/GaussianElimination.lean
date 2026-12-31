import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.JacobsonUnits
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GaussianElimination
variable {Λ R d a b c : Type} [Ring Λ] [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R)
def bm (A : Matrix a b Λ) : Matrix (a × d) (b × d) R := Matrix.of fun x y => ρ (A x.1 y.1) x.2 y.2
theorem blockMatrix_mul₉ [Fintype b] (A : Matrix a b Λ) (B : Matrix b c Λ) : bm ρ (A * B) = bm ρ A * bm ρ B := by
  ext x y; simp [bm, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
theorem bm_map_sub (A B : Matrix a b Λ) : bm ρ (A - B) = bm ρ A - bm ρ B := by ext x y; simp [bm]
theorem bm_map_neg (A : Matrix a b Λ) : bm ρ (-A) = -bm ρ A := by ext x y; simp [bm]
theorem bm_map_zero : bm ρ (0 : Matrix a b Λ) = 0 := by ext x y; simp [bm]
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
theorem blockMatrix_one₈ : bm ρ (1 : Matrix a a Λ) = 1 := by
  ext ⟨i, j⟩ ⟨k, m⟩; by_cases h : i = k <;> simp [bm, one_apply, h]
theorem det_bm_submatrix_equiv (e : a ≃ b) (A : Matrix b b Λ) : (bm ρ (A.submatrix e e)).det = (bm ρ A).det :=
  det_submatrix_equiv_self (e.prodCongr (Equiv.refl d)) (bm ρ A)
theorem det_bm_fromBlocks (A : Matrix a a Λ) (B : Matrix a b Λ) (C : Matrix b a Λ) (D : Matrix b b Λ) :
    (bm ρ (fromBlocks A B C D)).det = (fromBlocks (bm ρ A) (bm ρ B) (bm ρ C) (bm ρ D)).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumProdDistrib a b d)]
  congr 1; ext ⟨i | i, j⟩ ⟨k | k, m⟩ <;> rfl
theorem det_bm_diagonal (v : a → Λ) : (bm ρ (diagonal v)).det = ∏ i, (ρ (v i)).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm a d)]
  congr 1; ext ⟨i, j⟩ ⟨k, m⟩; by_cases h : i = k <;> simp [bm, blockDiagonal_apply, h]
theorem det_bm_unit (A : Matrix Unit Unit Λ) : (bm ρ A).det = (ρ (A () ())).det := by
  have : A = diagonal fun _ => A () () := by ext; simp
  rw [this, det_bm_diagonal]; simp
variable {O : Type} [CommRing O]
theorem gauss0 (ε : Λ →+* O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson) (m : ℕ) : ∀ A : Matrix (Fin m) (Fin m) Λ, A.map ε = 1 →
    ∃ u, ε u = 1 ∧ ∀ (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R), (bm ρ A).det = (ρ u).det := by
  induction m with
  | zero => exact fun A _ => ⟨1, map_one _, fun R d _ _ _ ρ => by simp⟩
  | succ m ih =>
    intro A hA
    let e : Unit ⊕ Fin m ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp [add_comm])
    have h : (A.submatrix e e).map ε = 1 := by rw [← submatrix_map, hA, submatrix_one_equiv]
    simp only [← fun (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R) => det_bm_submatrix_equiv ρ e A]
    rw [← fromBlocks_toBlocks (A.submatrix e e)] at h ⊢
    generalize (A.submatrix e e).toBlocks₁₁ = a at h ⊢
    generalize (A.submatrix e e).toBlocks₁₂ = b at h ⊢
    generalize (A.submatrix e e).toBlocks₂₁ = c at h ⊢
    generalize (A.submatrix e e).toBlocks₂₂ = d at h ⊢
    rw [fromBlocks_map, ← fromBlocks_one, fromBlocks_inj] at h
    obtain ⟨h1, h2, -, h4⟩ := h
    obtain ⟨a, rfl⟩ := JacobsonUnits.unit ε hε a h1
    obtain ⟨u, hu, H⟩ := ih (d - c * a⁻¹.val * b) (by rw [Matrix.map_sub _ (map_sub ε), Matrix.map_mul, h2, h4]; simp)
    refine ⟨a.val () () * u, by rw [map_mul, hu, mul_one]; exact congrFun (congrFun h1 ()) (), fun R k _ _ _ ρ => ?_⟩
    let _ : Invertible (bm ρ a.val) := ⟨bm ρ a⁻¹.val, by rw [← blockMatrix_mul₉, a.inv_mul, blockMatrix_one₈], by rw [← blockMatrix_mul₉, a.mul_inv, blockMatrix_one₈]⟩
    rw [det_bm_fromBlocks, det_fromBlocks₁₁, map_mul, det_mul, det_bm_unit, ← H, bm_map_sub, blockMatrix_mul₉, blockMatrix_mul₉]; rfl
theorem gauss [Algebra O Λ] (ε : Λ →ₐ[O] O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson) (m : ℕ) (A : Matrix (Fin m) (Fin m) Λ)
    (h : IsUnit (A.map ε)) : ∃ u, IsUnit (ε u) ∧ IsUnit u ∧ ∀ (R d : Type) [CommRing R] [Algebra O R] [Fintype d] [DecidableEq d]
      (ρ : Λ →ₐ[O] Matrix d d R), (bm ρ.toRingHom A).det = (ρ u).det := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨u, hu, H⟩ := gauss0 ε.toRingHom hε m (B⁻¹.val.map (algebraMap O Λ) * A) (by
    rw [Matrix.map_mul, ← B.inv_mul, hB]; congr 1; ext; simp)
  have hu' : ε u = 1 := hu
  have hd := (isUnit_iff_isUnit_det _).1 B.isUnit
  refine ⟨B.val.det • u, by rwa [map_smul, hu', smul_eq_mul, mul_one], ?_, fun R d _ _ _ _ ρ => ?_⟩
  · rw [Algebra.smul_def]
    exact (hd.map _).mul (JacobsonUnits.isUnit_of_sub_one_mem_jacobson _ (hε _ (by rw [map_sub, hu', map_one, sub_self])))
  have e : A = B.val.map (algebraMap O Λ) * (B⁻¹.val.map (algebraMap O Λ) * A) := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, B.mul_inv]; simp
  have e2 : bm ρ.toRingHom (B.val.map (algebraMap O Λ)) = kronecker (B.val.map (algebraMap O R)) 1 := by
    ext x y; simp [bm, algebraMap_matrix_apply, one_apply]
  conv_lhs => rw [e]
  rw [blockMatrix_mul₉, det_mul, H, e2, kronecker, det_kronecker, map_smul, ← algebraMap_smul R, det_smul, RingHom.map_det]
  simp
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GaussianElimination
