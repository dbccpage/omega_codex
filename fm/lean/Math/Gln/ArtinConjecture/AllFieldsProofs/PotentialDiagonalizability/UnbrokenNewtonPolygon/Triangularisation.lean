import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open Matrix

variable {K : Type} [Field K]

def identityWithColumnZero {m : ℕ} (v : Fin (m + 1) → K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun a b => if b = 0 then v a else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) a b

theorem det_identityWithColumnZero {m : ℕ} (v : Fin (m + 1) → K) : (identityWithColumnZero v).det = v 0 := by
  rw [Matrix.det_of_isLowerTriangular (identityWithColumnZero v) (fun a b hab => ?_), Fin.prod_univ_succ]
  · simp [identityWithColumnZero, Fin.succ_ne_zero]
  · have hb : b ≠ 0 := by
      intro h0; subst h0; exact absurd (OrderDual.toDual_lt_toDual.1 hab) (Fin.not_lt_zero a)
    simp only [identityWithColumnZero, Matrix.of_apply, if_neg hb]
    exact Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hab)

theorem step_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (μ : K) (v : Fin (m + 1) → K) (hv0 : v 0 ≠ 0)
    (hMv : M *ᵥ v = μ • v) : ∃ P T₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) K, IsUnit P.det ∧ M * P = P * T₀ ∧
      T₀ 0 0 = μ ∧ ∀ a : Fin m, T₀ a.succ 0 = 0 := by
  set P := identityWithColumnZero v
  have hP : IsUnit P.det := by rw [det_identityWithColumnZero]; exact hv0.isUnit
  refine ⟨P, P⁻¹ * M * P, hP, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
  have hcol : ∀ a, (P⁻¹ * M * P) a 0 = μ * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) a 0 := by
    intro a
    have e1 : ∀ c, (M * P) c 0 = μ * P c 0 := by
      intro c
      have := congrFun hMv c
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp only [Matrix.mul_apply, P, identityWithColumnZero, Matrix.of_apply]
      exact this
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [e1]
    rw [← Matrix.nonsing_inv_mul _ hP, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine ⟨by rw [hcol, Matrix.one_apply_eq, mul_one], fun a => ?_⟩
  rw [hcol, Matrix.one_apply_ne (Fin.succ_ne_zero a), mul_zero]

theorem conj_transport {m : ℕ} (M X T : Matrix (Fin m) (Fin m) K) (σ : Equiv.Perm (Fin m))
    (hX : M.submatrix σ σ * X = X * T) : M * X.submatrix σ.symm id = X.submatrix σ.symm id * T := by
  ext a b
  have h := congrFun (congrFun hX (σ.symm a)) b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id] at h ⊢
  rw [← h]
  exact (Equiv.sum_comp σ (fun c => M a c * X (σ.symm c) b)).symm.trans (by simp)

theorem tri_exists [IsAlgClosed K] : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) K),
    ∃ U T : Matrix (Fin m) (Fin m) K, IsUnit U.det ∧ M * U = U * T ∧ T.BlockTriangular id
  | 0, M => ⟨1, M, by simp, by simp, fun a => a.elim0⟩
  | m + 1, M => by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hMv : M *ᵥ v = μ • v := by
      have := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply] using this
    have hv0 : v ≠ 0 := hv.2
    obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv0 (funext hc)
    set σ := Equiv.swap (0 : Fin (m + 1)) j0 with hσ
    have hM₂ : M.submatrix σ σ *ᵥ (v ∘ σ) = μ • (v ∘ σ) := by
      ext a
      have := congrFun hMv (σ a)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Function.comp, Matrix.submatrix_apply] at this ⊢
      rw [← this]
      exact Equiv.sum_comp σ (fun c => M (σ a) c * v c)
    obtain ⟨P, T₀, hP, hMP, h00, hcol⟩ := step_zero (M.submatrix σ σ) μ (v ∘ σ) (by simp [σ, hj0]) hM₂
    obtain ⟨U', T', hU', hMU', hT'⟩ := tri_exists m (T₀.submatrix Fin.succ Fin.succ)
    let U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b =>
      Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun a' => Fin.cases 0 (fun b' => U' a' b') b) a
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b =>
      Fin.cases (Fin.cases μ (fun b' => ∑ c, T₀ 0 c.succ * U' c b') b) (fun a' => Fin.cases 0 (fun b' => T' a' b') b) a
    have hTU : T₀ * U₁ = U₁ * T := by
      ext a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₁, T, h00]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₁, T]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₁, T, hcol]
      · have := congrFun (congrFun hMU' a') b'
        simp only [Matrix.mul_apply, Matrix.submatrix_apply] at this
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, U₁, T, hcol] using this
    have hU₁ : IsUnit U₁.det := by
      have hsub : U₁.submatrix Fin.succ Fin.succ = U' := by ext a b; simp [U₁]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simpa [U₁, hsub] using hU'
    refine ⟨(P * U₁).submatrix σ.symm id, T, ?_, ?_, ?_⟩
    · rw [show (P * U₁).submatrix σ.symm id = (P * U₁).submatrix σ.symm id from rfl, Matrix.det_permute,
        Matrix.det_mul]
      exact (Units.isUnit _).map (Int.castRingHom K) |>.mul (hP.mul hU₁)
    · apply conj_transport
      rw [← Matrix.mul_assoc, hMP, Matrix.mul_assoc, hTU, Matrix.mul_assoc]
    · intro a b hab
      cases a using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ a' =>
        cases b using Fin.cases with
        | zero => simp [T]
        | succ b' =>
          simp only [T, Matrix.of_apply, Fin.cases_succ]
          exact hT' (Fin.succ_lt_succ_iff.1 hab)

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
