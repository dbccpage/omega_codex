import Mathlib

namespace PadicSections
namespace G
namespace MatrixTriangularization

open Matrix

variable {k : Type*} [Field k]

private theorem exists_eigenvector_mulVec [IsAlgClosed k] (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) k) :
    ∃ (x : k) (v : Fin (n+1) → k), v ≠ 0 ∧ A *ᵥ v = x • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, v, hv.2, ?_⟩
  have := hv.apply_eq_smul
  simpa [Matrix.toLin'_apply] using this

private theorem exists_isUnit_matrix_first_column_eq (n : ℕ) (v : Fin (n+1) → k) (hv : v ≠ 0) :
    ∃ Q : Matrix (Fin (n+1)) (Fin (n+1)) k, IsUnit Q ∧ Q *ᵥ Pi.single 0 1 = v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set σ := Equiv.swap (0 : Fin (n+1)) i with hσ
  let Q : Matrix (Fin (n+1)) (Fin (n+1)) k :=
    Matrix.of fun a c => if c = 0 then v a else if a = σ c then 1 else 0
  refine ⟨Q, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hd
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    apply hy0
    have key : ∀ a, (Q *ᵥ y) a = v a * y 0 + ∑ j : Fin n, (if a = σ j.succ then y j.succ else 0) := by
      intro a
      simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero]
    have h0 : y 0 = 0 := by
      have h1 := congrFun hy i
      rw [key] at h1
      have hs : ∀ j : Fin n, ¬ (i = σ j.succ) := by
        intro j h
        have h2 : σ i = j.succ := by rw [h, Equiv.swap_apply_self]
        rw [hσ, Equiv.swap_apply_right] at h2
        exact Fin.succ_ne_zero j h2.symm
      simp only [hs, if_false, Finset.sum_const_zero, add_zero, Pi.zero_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_left hi
    have hs' : ∀ j : Fin n, y j.succ = 0 := by
      intro j
      have h1 := congrFun hy (σ j.succ)
      rw [key, h0] at h1
      simpa [σ.injective.eq_iff, Fin.succ_inj] using h1
    funext c
    refine Fin.cases ?_ (fun j => ?_) c
    · simpa using h0
    · simpa using hs' j
  · funext a
    simp [Q, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem tri [IsAlgClosed k] : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) k),
    ∃ (P T : Matrix (Fin n) (Fin n) k) (b : Fin n → ℕ), IsUnit P ∧ Function.Injective b ∧
      T.BlockTriangular b ∧ A * P = P * T := by
  intro n
  induction n with
  | zero =>
    intro A
    exact ⟨1, A, fun _ => 0, isUnit_one, fun a => a.elim0, fun a => a.elim0, by simp⟩
  | succ n ih =>
    intro A
    obtain ⟨x, v, hv, hAv⟩ := exists_eigenvector_mulVec n A
    obtain ⟨Q, hQ, hQv⟩ := exists_isUnit_matrix_first_column_eq n v hv
    have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
    set A' := Q⁻¹ * A * Q with hA'
    have h1 : A' *ᵥ Pi.single 0 1 = x • Pi.single 0 1 := by
      rw [hA', ← Matrix.mulVec_mulVec, hQv, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ← hQv,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQd, Matrix.one_mulVec]
    have hcol : ∀ a, A' a 0 = if a = 0 then x else 0 := by
      intro a
      have h2 := congrFun h1 a
      by_cases ha : a = 0
      · subst ha; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
      · simpa [Matrix.mulVec, dotProduct, Pi.single_apply, ha] using h2
    have hQA : Q * A' = A * Q := by
      rw [hA', ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hQd, one_mul]
    obtain ⟨P', T', b', hP', hb', hT', hBP⟩ := ih (A'.submatrix Fin.succ Fin.succ)
    let D : Matrix (Fin (n+1)) (Fin (n+1)) k := Matrix.of fun a c =>
      Fin.cases (Fin.cases 1 (fun _ => 0) c) (fun a' => Fin.cases 0 (fun c' => P' a' c') c) a
    let T : Matrix (Fin (n+1)) (Fin (n+1)) k := Matrix.of fun a c =>
      Fin.cases (Fin.cases x (fun c' => ∑ l, A' 0 l.succ * P' l c') c)
        (fun a' => Fin.cases 0 (fun c' => T' a' c') c) a
    let b : Fin (n+1) → ℕ := Fin.cases 0 (fun a' => b' a' + 1)
    have hDdet : D.det = P'.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [D]
      rfl
    have hD : IsUnit D := by
      rw [Matrix.isUnit_iff_isUnit_det, hDdet]
      exact (Matrix.isUnit_iff_isUnit_det P').1 hP'
    have hAD : A' * D = D * T := by
      ext a c
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun c' => ?_) c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, D, T, hcol, Fin.succ_ne_zero]
      have h3 := congrFun (congrFun hBP a') c'
      simpa [Matrix.mul_apply] using h3
    refine ⟨Q * D, T, b, hQ.mul hD, ?_, ?_, ?_⟩
    · intro a c h
      induction a using Fin.cases <;> induction c using Fin.cases <;> simp [b] at h ⊢
      exact hb' h
    · intro a c h
      induction a using Fin.cases <;> induction c using Fin.cases <;> simp [b, T] at h ⊢
      exact hT' (by omega)
    · rw [← mul_assoc, ← hQA, mul_assoc, hAD, mul_assoc]

end MatrixTriangularization
end G
end PadicSections
