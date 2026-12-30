import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.MinorsAndAdjugates

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open Matrix
noncomputable section

theorem exists_not_dvd_map_of_primitive {Λ ι : Type*} [CommRing Λ] (σ : Λ ≃+* Λ) (g : ι → Λ)
    (hg : ∀ π : Λ, Prime π → ∃ i, ¬ π ∣ g i) (π : Λ) (hπ : Prime π) : ∃ i, ¬ π ∣ σ (g i) := by
  obtain ⟨i, hi⟩ := hg (σ.symm π) ((MulEquiv.prime_iff σ.symm).2 hπ)
  refine ⟨i, fun ⟨c, hc⟩ => hi ⟨σ.symm c, ?_⟩⟩
  rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]

theorem exists_not_dvd_pow_of_primitive {Λ ι : Type*} [CommRing Λ] (g : ι → Λ) (k : ℕ)
    (hg : ∀ π : Λ, Prime π → ∃ i, ¬ π ∣ g i) (π : Λ) (hπ : Prime π) : ∃ i, ¬ π ∣ g i ^ k := by
  obtain ⟨i, hi⟩ := hg π hπ
  exact ⟨i, fun h => hi (hπ.dvd_of_dvd_pow h)⟩

theorem mul_map_dvd_det_sesquilinear {Λ : Type*} [CommRing Λ] [IsDomain Λ] [UniqueFactorizationMonoid Λ] {n e k R : ℕ} (σ : Λ ≃+* Λ)
    (B : Matrix (Fin R) (Fin R) Λ) (N : Fin n → Fin R → Λ) (a : Λ) (lam : (Fin n → Fin R) → Λ) (ha : a ≠ 0)
    (hN : ∀ I, columnMinor N I = a * lam I) (hl : ∀ π : Λ, Prime π → ∃ I, ¬ π ∣ lam I) (hk : k = n + e)
    (u v : Fin k → Fin R → Λ) (hu : ∀ (i : Fin n) (j : Fin k), j.val = i.val → u j = N i)
    (hv : ∀ (i : Fin n) (j : Fin k), j.val = i.val → v j = N i) :
    a * σ a ∣ (Matrix.of fun i j => (fun l => σ (v j l)) ⬝ᵥ (B *ᵥ u i)).det := by
  subst hk
  have hσ : σ a ≠ 0 := fun h => ha (σ.injective (h.trans (map_zero σ).symm))
  have hN' : ∀ I, columnMinor (fun i l => σ (N i l)) I = σ a * σ (lam I) := by
    intro I
    rw [← map_mul, ← hN I, columnMinor, columnMinor]
    exact ((σ : Λ →+* Λ).map_det (Matrix.of fun i j => N i (I j))).symm
  have hU : stackedRowsMatrix N (fun t => u (Fin.natAdd n t)) = Matrix.of fun i => u (finSumFinEquiv i) := by
    ext (i | t) l
    · simp [stackedRowsMatrix, hu i (Fin.castAdd e i) rfl]
    · simp [stackedRowsMatrix]
  have hV : stackedRowsMatrix (fun i l => σ (N i l)) (fun t l => σ (v (Fin.natAdd n t) l)) =
      Matrix.of fun i l => σ (v (finSumFinEquiv i) l) := by
    ext (i | t) l
    · simp [stackedRowsMatrix, hv i (Fin.castAdd e i) rfl]
    · simp [stackedRowsMatrix]
  have hM : (stackedRowsMatrix N (fun t => u (Fin.natAdd n t)) * Bᵀ *
      (stackedRowsMatrix (fun i l => σ (N i l)) (fun t l => σ (v (Fin.natAdd n t) l)))ᵀ).det =
      (Matrix.of fun i j => (fun l => σ (v j l)) ⬝ᵥ (B *ᵥ u i)).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv, hU, hV]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, of_apply, submatrix_apply, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  refine dvd_of_forall_dvd_mul_of_primitive _ (exists_not_dvd_pow_of_primitive _ (n + e) (exists_not_dvd_map_of_primitive σ lam hl)) _ (mul_ne_zero ha hσ) _ fun J => ?_
  refine dvd_of_forall_dvd_mul_of_primitive _ (exists_not_dvd_pow_of_primitive _ (n + e) hl) _ (mul_ne_zero ha hσ) _ fun I => ?_
  have := mul_dvd_pow_mul_det_of_dvd_minors N _ (fun t => u (Fin.natAdd n t)) (fun t l => σ (v (Fin.natAdd n t) l)) Bᵀ a (σ a) lam
    (fun I => σ (lam I)) ha hσ hN hN' I J
  rw [hM] at this
  convert this using 1
  ring

theorem det_bordered₂ {Λ : Type*} [CommRing Λ] {k : ℕ} (M : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) Λ)
    (hc : ∀ i : Fin (k + 1), M i.castSucc 0 = 0) (hr : ∀ j : Fin k, M 0 j.castSucc.succ = 0) :
    M.det = -(M (Fin.last _) 0 * M 0 (Fin.last _) *
      (Matrix.of fun i j : Fin k => M i.castSucc.succ j.castSucc.succ).det) := by
  rw [det_succ_column_zero, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun i _ => by rw [hc]; ring), zero_add,
    det_succ_row_zero, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ => by
      simp only [submatrix_apply, Fin.succAbove_last, Fin.castSucc_zero]; rw [hr]; ring), zero_add]
  simp only [submatrix_apply, Fin.succAbove_last, Fin.castSucc_zero, Fin.succ_last, Fin.val_last,
    submatrix_submatrix]
  have h1 : (-1 : Λ) ^ (k + 1) * (-1) ^ k = -1 := by rw [← pow_add, Odd.neg_one_pow ⟨k, by ring⟩]
  have h2 : M.submatrix (Fin.castSucc ∘ Fin.succ) (Fin.succ ∘ Fin.castSucc) =
      Matrix.of fun i j : Fin k => M i.castSucc.succ j.castSucc.succ := by
    ext i j; simp
  rw [h2]
  linear_combination (M (Fin.last _) 0 * M 0 (Fin.last _) *
      (Matrix.of fun i j : Fin k => M i.castSucc.succ j.castSucc.succ).det) * h1

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
