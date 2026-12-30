import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FrobeniusSumDeterminant
open ArtinAllFields.EF.RankInduction₂ Matrix Finset

theorem det_border {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det
      - ∑ i : Fin m, M i.succ 0 * ((M.submatrix Fin.succ Fin.succ).updateRow i fun j => M 0 j.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun k _ => ?_
  cases m with
  | zero => exact k.elim0
  | succ m =>
    have e : M.submatrix (Fin.succAbove k.succ) Fin.succ =
        ((M.submatrix Fin.succ Fin.succ).updateRow k fun j => M 0 j.succ).submatrix k.cycleRange.symm id := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [Fin.cycleRange_symm_zero, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero k)]
      | succ l => simp [Fin.cycleRange_symm_succ, Fin.succ_succAbove_succ]
    rw [e, det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    push_cast
    have h : ((-1 : R) ^ (k : ℕ)) * (-1) ^ (k : ℕ) = 1 := by rw [← mul_pow]; simp
    rw [Fin.val_succ, pow_succ]
    linear_combination (-(M k.succ 0 * ((M.submatrix Fin.succ Fin.succ).updateRow k fun j => M 0 j.succ).det)) * h

variable {G R ι : Type} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]

theorem frobSum_eq_sum_det (ρ : G →* Matrix ι ι R) : ∀ (m : ℕ) (g : Fin m → G),
    frobSum (fun g => (ρ g).trace) m g = ∑ a : Fin m → ι, (Matrix.of fun i j => ρ (g i) (a j) (a i)).det := by
  intro m
  induction m with
  | zero => intro g; simp [frobSum]
  | succ m ih =>
    intro g
    rw [frobSum]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type]
    simp only [det_border, Finset.sum_sub_distrib]
    congr 1
    · rw [Matrix.trace, Finset.sum_mul_sum]
      rfl
    conv_rhs => rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    let A : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => ρ (g i.succ) (a j) (a i)
    calc _ = (A.updateRow i fun j => ρ (g 0 * g i.succ) (a j) (a i)).det := by
          congr 1
          ext k j
          by_cases hk : k = i
          · subst hk; simp [A]
          · simp [A, hk, Fin.tail]
      _ = ∑ b, ρ (g i.succ) b (a i) * (A.updateRow i fun j => ρ (g 0) (a j) b).det := by
          rw [← cramer_transpose_apply]
          have : (fun j => ρ (g 0 * g i.succ) (a j) (a i)) = ∑ b, ρ (g i.succ) b (a i) • fun j => ρ (g 0) (a j) b := by
            ext j
            simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
          rw [this, map_sum, Finset.sum_apply]
          simp only [cramer_transpose_apply, det_updateRow_smul]
      _ = _ := rfl

theorem frobSum_trace_eq_zero (ρ : G →* Matrix ι ι R) {m : ℕ} (h : Fintype.card ι < m) :
    frobSum (fun g => (ρ g).trace) m = 0 := by
  funext g
  rw [frobSum_eq_sum_det, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simpa using h)
  exact det_zero_of_column_eq hij fun k => by simp [e]

end ArtinAllFieldsProofs.FrobeniusSumDeterminant
