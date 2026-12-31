import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CauchyBinetVanishing

namespace AbsoluteGrothendieck.MagnusFoxCusps.FirstOrderMinorVanishing

open Matrix Finset TrivSqZeroExt AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section

theorem fn_main : FN_Cut := by
  intro K _ R g P D hPP hrk hδ
  classical
  have hdim : g ≤ Module.finrank K (LinearMap.ker (Matrix.mulVecLin P)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P)
    rw [Module.finrank_fin_fun] at h1
    have h2 : Module.finrank K (LinearMap.range (Matrix.mulVecLin P)) = P.rank := rfl
    rw [h2] at h1
    omega
  obtain ⟨w, y, hw, hyw⟩ := exists_kernel_vectors_with_dual P hdim
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  ext a c
  obtain ⟨Y0, hY0, hY0'⟩ : ∃ Y0 : Matrix (Fin (g + 1)) (Fin R) K,
      (∀ r, Y0 0 r = P a r) ∧ ∀ k r, Y0 k.succ r = y k r :=
    ⟨Matrix.of (Fin.cons (fun r => P a r) y : Fin (g + 1) → Fin R → K),
      fun r => by simp, fun k r => by simp⟩
  obtain ⟨W0, hW0, hW0'⟩ : ∃ W0 : Matrix (Fin R) (Fin (g + 1)) K,
      (∀ s, W0 s 0 = P s c) ∧ ∀ s l, W0 s l.succ = w l s :=
    ⟨Matrix.of fun s j => (Fin.cons (fun r => P r c) w : Fin (g + 1) → Fin R → K) j s,
      fun s => by simp, fun s l => by simp⟩
  have hrow : ∀ s, (Y0 * (1 - P) : Matrix (Fin (g + 1)) (Fin R) K) 0 s = 0 := by
    intro s
    have : (Y0 * (1 - P) : Matrix (Fin (g + 1)) (Fin R) K) 0 s = (P * (1 - P) : Matrix (Fin R) (Fin R) K) a s := by simp only [Matrix.mul_apply, hY0]
    rw [this, hPQ, Matrix.zero_apply]
  have hcol0 : ∀ r, ((1 - P) * W0 : Matrix (Fin R) (Fin (g + 1)) K) r 0 = 0 := by
    intro r
    have : ((1 - P) * W0 : Matrix (Fin R) (Fin (g + 1)) K) r 0 = ((1 - P) * P : Matrix (Fin R) (Fin R) K) r c := by simp only [Matrix.mul_apply, hW0]
    rw [this, hQP, Matrix.zero_apply]
  have hcolw : ∀ l r, ((1 - P) * W0 : Matrix (Fin R) (Fin (g + 1)) K) r l.succ = w l r := by
    intro l r
    have : ((1 - P) * W0 : Matrix (Fin R) (Fin (g + 1)) K) r l.succ = ((1 - P) *ᵥ w l) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hW0']
    rw [this, Matrix.sub_mulVec, Matrix.one_mulVec, hw l, sub_zero]
  have hA0r : ∀ j, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 j = 0 := by
    intro j
    rw [Matrix.mul_apply]
    simp only [hrow, zero_mul, Finset.sum_const_zero]
  have hA0c : ∀ i, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0 = 0 := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hcol0, mul_zero, Finset.sum_const_zero]
  have hA0s : ∀ k l : Fin g, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) k.succ l.succ = if k = l then 1 else 0 := by
    intro k l
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hcolw, hY0']
    rw [← hyw k l]
    rfl
  have hA1 : (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 0 = -(P * D * P : Matrix (Fin R) (Fin R) K) a c := by
    simp only [Matrix.mul_apply, hY0, hW0, Matrix.neg_apply]
    simp [mul_neg, neg_mul, Finset.sum_neg_distrib]
  have hmat : Y0.map (inlHom K K) * dualNumberMatrix (1 - P) (-D) * W0.map (inlHom K K) =
      Matrix.of fun i j => (inl ((Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i j) +
        DualNumber.eps * inl ((Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i j) : DualNumber K) := by
    have hd : dualNumberMatrix (1 - P) (-D) =
        Matrix.map (1 - P : Matrix (Fin R) (Fin R) K) (inlHom K K) + (DualNumber.eps : DualNumber K) • Matrix.map (-D) (inlHom K K) := by
      refine Matrix.ext fun i j => ?_
      simp [dualNumberMatrix]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have e1 : Y0.map (inlHom K K) * Matrix.map (1 - P : Matrix (Fin R) (Fin R) K) (inlHom K K) *
        W0.map (inlHom K K) = (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K).map (inlHom K K) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    have e2 : Y0.map (inlHom K K) * Matrix.map (-D) (inlHom K K) *
        W0.map (inlHom K K) = (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K).map (inlHom K K) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [e1, e2]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      TrivSqZeroExt.inlHom_apply]
  have hZ := snd_det_dualNumberMatrix_eq_zero (m := g + 1) (1 - P) (-D) hδ Y0 W0
  rw [hmat, snd_det (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K), Fin.sum_univ_succ] at hZ
  have hrest : ∀ c' : Fin g, ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol c'.succ
      (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i c'.succ)).det = 0 := by
    intro c'
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    rw [Matrix.updateCol_ne (Fin.succ_ne_zero c').symm]
    exact hA0c i
  have h0 : ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
      (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0)).det = (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hz : ∀ j : Fin g, (Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
        (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0) 0 j.succ = 0 := by
      intro j
      rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact hA0r _
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hsub : ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
        (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0)).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
      ext k l
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.updateCol_ne (Fin.succ_ne_zero l),
        Matrix.one_apply]
      exact hA0s k l
    rw [hsub, Matrix.det_one, Matrix.updateCol_self]
    simp
  rw [h0, Finset.sum_congr rfl (fun c' _ => hrest c'), Finset.sum_const_zero, add_zero, hA1] at hZ
  rw [Matrix.zero_apply]
  exact neg_eq_zero.mp hZ


end

end AbsoluteGrothendieck.MagnusFoxCusps.FirstOrderMinorVanishing
