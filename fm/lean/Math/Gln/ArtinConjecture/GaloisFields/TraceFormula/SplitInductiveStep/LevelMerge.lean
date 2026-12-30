import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.ColumnUnipotent
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem padZeroVec_vecMul_lowerLeftUnipotent (n r : ℕ) (hrn : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (v : Fin r → Q.x.K) :
    padZeroVec n v ᵥ* Q.sX n r X = padZeroVec n v := by
  funext c
  simp only [vecMul, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [padZeroVec, show ¬ k.val < r by omega])]
  simp only [padZeroVec, QS.sX, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
  by_cases hc : c.val < r
  · rw [dif_pos hc, Finset.sum_eq_single ⟨c.val, hc⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext (by simpa [Fin.ext_iff] using h))), dif_neg (by simp only [not_and]; intro h; omega),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hc]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hc (by rw [← h]; simp)), dif_neg (by simp only [not_and]; intro h; omega), mul_zero]

theorem lowerLeftUnipotent_mulVec_unitVec (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) (i : ℕ) (hi : r ≤ i) :
    Q.sX n r X *ᵥ ev n i = ev n i := by
  funext c
  simp only [mulVec, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, QS.sX, Matrix.of_apply]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [h])), if_neg hc, dif_neg (by simp only [not_and]; intro _; omega)]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero]), if_neg (by omega)]

theorem unipotentRow_mul_lowerLeftUnipotent_comm (n r j : ℕ) (hrj : r < j) (hjn : j ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (v : Fin r → Q.x.K) :
    lowerUnipotentRow n r j v * Q.sX n r X = Q.sX n r X * lowerUnipotentRow n r j v := by
  rw [unipotentRow_mul n r j hrj, mul_unipotentRow n r j hrj, padZeroVec_vecMul_lowerLeftUnipotent Q n r (by omega), lowerLeftUnipotent_mulVec_unitVec Q n r X _ (by omega)]

theorem sX_shiftedIndicatorMatrix_pred (n r j : ℕ) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n) (hl : n < j + r) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) =
      lowerUnipotentRow n r j (fun c : Fin r => if c.val + 1 = j + r - n then 2 * Q.dv else 0) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) := by
  rw [unipotentRow_mul n r j hrj, padZeroVec_vecMul_lowerLeftUnipotent Q n r (by omega)]
  ext i c
  simp only [QS.sX, QS.shiftedIndicatorMatrix, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply, ev, padZeroVec]
  split_ifs <;> first | (exfalso; omega) | simp

theorem shiftedIndicatorMatrix_pred_of_add_le (n r j : ℕ) (hl : j + r ≤ n) : Q.shiftedIndicatorMatrix n r (j - 1) = Q.shiftedIndicatorMatrix n r j := by
  funext i c
  simp only [QS.shiftedIndicatorMatrix]
  congr 2
  apply propext; constructor <;> intro h <;> omega

def oneAddRankOneRow {K : Type} [Field K] (n i : ℕ) (w : Fin n → K) : Matrix (Fin n) (Fin n) K := 1 + vecMulVec (ev n i) w

theorem mul_unipotentRow_eq_mul_oneAddRankOneRow {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (M : Matrix (Fin n) (Fin n) x.K)
    (hM : M *ᵥ ev n (j - 1) = ev n (j - 1)) (v : Fin r → x.K) :
    M * lowerUnipotentRow n r j v = lowerUnipotentRow n r j v * M * oneAddRankOneRow n (j - 1) (-(padZeroVec n v ᵥ* (M - 1))) := by
  have hR : lowerUnipotentRow n r j v *ᵥ ev n (j - 1) = ev n (j - 1) := by
    rw [unipotentRow_eq_one_add_vecMulVec n r j hrj, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, padZeroVec_dotProduct_unitVec n v _ (by omega)]
    simp
  rw [mul_unipotentRow n r j hrj, hM, oneAddRankOneRow, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, hM, hR,
    unipotentRow_mul n r j hrj, add_assoc, ← vecMulVec_add, Matrix.vecMul_sub, Matrix.vecMul_one]
  congr 2
  abel

theorem oneAddRankOneRow_mul_lowerLeftUnipotent (n r j : ℕ) (hrj : r < j) (hjn : j ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (w : Fin n → Q.x.K)
    (v : Fin r → Q.x.K) (hv : padZeroVec n v = w ᵥ* (Q.sX n r X - 1)) :
    oneAddRankOneRow n (j - 1) w * Q.sX n r X = lowerUnipotentRow n r j v * Q.sX n r X * oneAddRankOneRow n (j - 1) w := by
  have hS : Q.sX n r X *ᵥ ev n (j - 1) = ev n (j - 1) := lowerLeftUnipotent_mulVec_unitVec Q n r X _ (by omega)
  have hR : lowerUnipotentRow n r j v *ᵥ ev n (j - 1) = ev n (j - 1) := by
    rw [unipotentRow_eq_one_add_vecMulVec n r j hrj, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, padZeroVec_dotProduct_unitVec n v _ (by omega)]
    simp
  rw [oneAddRankOneRow, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec,
    ← Matrix.mulVec_mulVec, hS, hR, unipotentRow_mul n r j hrj, padZeroVec_vecMul_lowerLeftUnipotent Q n r (by omega), hv, add_assoc, ← vecMulVec_add]
  congr 2
  rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  abel

theorem upperRightUnipotent_mulVec_unitVec (n r j : ℕ) (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : ℕ) (hi : i ≤ j) :
    Q.nZS n r j z *ᵥ ev n i = ev n i := by
  funext c
  simp only [mulVec, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, QS.nZS, Matrix.of_apply]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [h])), if_neg hc, dif_neg (by simp only [not_and]; intro _; omega)]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero]), if_neg (by omega)]

theorem upperRightUnipotent_mulVec_padZeroVec (n r j : ℕ) (hrj : r ≤ j) (hrn : r ≤ n) (z : Fin r × Fin (n - j - 1) → Q.x.K) (ζ : Fin r → Q.x.K) :
    Q.nZS n r j z *ᵥ padZeroVec n ζ = padZeroVec n ζ := by
  funext c
  simp only [mulVec, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [padZeroVec, show ¬ k.val < r by omega])]
  · simp only [padZeroVec, QS.nZS, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
    by_cases hc : c.val < r
    · rw [dif_pos hc, Finset.sum_eq_single ⟨c.val, hc⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext (by simpa [Fin.ext_iff] using h.symm))), dif_neg (by simp only [not_and]; intro _; omega),
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hc]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (fun h => hc (by rw [h]; simp)), dif_neg (by simp only [not_and]; intro h; omega), zero_mul]

theorem upperRightUnipotent_mul_unipotentCol (n r j : ℕ) (hrj : r ≤ j) (hjn : j + 1 < n) (z : Fin r × Fin (n - (j + 1) - 1) → Q.x.K)
    (ζ : Fin r → Q.x.K) :
    Q.nZS n r (j + 1) z * upperUnipotentColumn n r (j + 1) ζ = Q.nZS n r j
      (fun p => if h : p.2.val = 0 then ζ p.1 else z (p.1, ⟨p.2.val - 1, by omega⟩)) := by
  rw [mul_unipotentCol n r (j + 1) (by omega), upperRightUnipotent_mulVec_padZeroVec Q n r (j + 1) (by omega) (by omega)]
  ext i c
  simp only [QS.nZS, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply, ev, padZeroVec]
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (rw [mul_zero, add_zero]; congr 3)

end ArtinGaloisProofs.SplitOrbitStepPositive
