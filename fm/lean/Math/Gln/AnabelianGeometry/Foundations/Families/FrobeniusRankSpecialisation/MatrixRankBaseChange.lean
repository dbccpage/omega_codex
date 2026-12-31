import Mathlib

namespace PadicSections
namespace G
namespace MatrixRankFieldExtension

theorem rank_map_field {K L ι : Type*} [Field K] [Field L] [Fintype ι] [DecidableEq ι] (φ : K →+* L)
    (A : Matrix ι ι K) : (A.map φ).rank = A.rank := by
  classical
  obtain ⟨P, Q, D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  set P' := (P.map Matrix.TransvectionStruct.toMatrix).prod
  set Q' := (Q.map Matrix.TransvectionStruct.toMatrix).prod
  have hP : IsUnit P'.det := by simp [P', Matrix.TransvectionStruct.det_toMatrix_prod]
  have hQ : IsUnit Q'.det := by simp [Q', Matrix.TransvectionStruct.det_toMatrix_prod]
  have hPm : IsUnit (P'.map φ).det := by
    have := RingHom.map_det φ P'; rw [RingHom.mapMatrix_apply] at this; rw [← this]; exact hP.map φ
  have hQm : IsUnit (Q'.map φ).det := by
    have := RingHom.map_det φ Q'; rw [RingHom.mapMatrix_apply] at this; rw [← this]; exact hQ.map φ
  have h1 : A.rank = (Matrix.diagonal D).rank := by
    rw [← h, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  have h2 : (A.map φ).rank = (Matrix.diagonal (φ ∘ D)).rank := by
    have : (P'.map φ) * (A.map φ) * (Q'.map φ) = Matrix.diagonal (φ ∘ D) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.diagonal_map (map_zero φ)]; rfl
    rw [← this, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQm, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPm]
  rw [h1, h2, Matrix.rank_diagonal, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [map_ne_zero_iff _ φ.injective])

end MatrixRankFieldExtension
end G
end PadicSections
