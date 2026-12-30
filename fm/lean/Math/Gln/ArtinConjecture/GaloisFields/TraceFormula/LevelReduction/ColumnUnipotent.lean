import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {K : Type} [Field K]

theorem sum_lt {n r : ℕ} (hrn : r ≤ n) (f : Fin n → K) (h : ∀ k : Fin n, r ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin r, f (Fin.castLE hrn k) := by
  rw [show ∑ k : Fin r, f (Fin.castLE hrn k) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hrn), f k by
    rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h k ?_).symm
  by_contra hlt
  exact hk (Finset.mem_map.2 ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

def extendByZeroFin (n : ℕ) {r : ℕ} (v : Fin r → K) : Fin n → K := fun c => if h : c.val < r then v ⟨c.val, h⟩ else 0

def ev (n i : ℕ) : Fin n → K := fun c => if c.val = i then 1 else 0

theorem rowUnipotent_eq_one_add_vecMulVec {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (v : Fin r → x.K) :
    lowerUnipotentRow n r j v = 1 + vecMulVec (ev n (j - 1)) (extendByZeroFin n v) := by
  ext i c
  simp only [lowerUnipotentRow, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, ev, extendByZeroFin]
  by_cases hic : i = c
  · subst hic; simp only [if_true]; split_ifs <;> first | rfl | (exfalso; omega) | simp
  · simp only [hic, if_false, zero_add]
    by_cases h : i.val + 1 = j ∧ c.val < r
    · rw [dif_pos h, if_pos (by omega), dif_pos h.2, one_mul]
    · rw [dif_neg h]
      by_cases h1 : i.val = j - 1
      · rw [if_pos h1, dif_neg (by omega), mul_zero]
      · rw [if_neg h1, zero_mul]

theorem colUnipotent_eq_one_add_vecMulVec {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (z : Fin r → x.K) :
    upperUnipotentColumn n r j z = 1 + vecMulVec (extendByZeroFin n z) (ev n j) := by
  ext i c
  simp only [upperUnipotentColumn, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, ev, extendByZeroFin]
  by_cases hic : i = c
  · subst hic; simp only [if_true]; split_ifs <;> first | rfl | (exfalso; omega) | simp
  · simp only [hic, if_false, zero_add]
    by_cases h : c.val = j ∧ i.val < r
    · rw [dif_pos h, if_pos h.1, dif_pos h.2, mul_one]
    · rw [dif_neg h]
      by_cases h1 : c.val = j
      · rw [if_pos h1, dif_neg (by omega), zero_mul]
      · rw [if_neg h1, mul_zero]

theorem upperLeftBlockEmbed_mulVec_basisVec {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) (i : ℕ) (hi : r ≤ i) :
    upperLeftBlockEmbed n a *ᵥ ev n i = ev n i := by
  funext c
  simp only [mulVec, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, upperLeftBlockEmbed, Matrix.of_apply]
    rw [dif_neg (by simp only [not_and]; intro _; omega)]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [h])), if_neg hc]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero]), if_neg (by omega)]

theorem extendByZeroFin_vecMul_upperLeftBlockEmbed {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (hrn : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (v : Fin r → x.K) :
    extendByZeroFin n v ᵥ* upperLeftBlockEmbed n a = extendByZeroFin n (v ᵥ* a) := by
  funext c
  simp only [vecMul, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [extendByZeroFin, show ¬ k.val < r by omega])]
  simp only [extendByZeroFin, upperLeftBlockEmbed, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
  by_cases hc : c.val < r
  · simp only [hc, and_true, dite_true]; rfl
  · simp only [hc, and_false, dite_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (fun h => by rw [← h] at hc; exact hc (by simp)), mul_zero]

theorem upperLeftBlockEmbed_mul_rowUnipotent_vecMul {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (hjn : j ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (v : Fin r → x.K) :
    upperLeftBlockEmbed n a * lowerUnipotentRow n r j (v ᵥ* a) = lowerUnipotentRow n r j v * upperLeftBlockEmbed n a := by
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj, rowUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, upperLeftBlockEmbed_mulVec_basisVec n a _ (by omega), extendByZeroFin_vecMul_upperLeftBlockEmbed n (by omega)]

theorem basisVec_vecMul_upperLeftBlockEmbed {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) (i : ℕ) (hi : r ≤ i) :
    ev n i ᵥ* upperLeftBlockEmbed n a = ev n i := by
  funext c
  simp only [vecMul, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, one_mul, upperLeftBlockEmbed, Matrix.of_apply]
    rw [dif_neg (by simp only [not_and]; intro h; omega)]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc.symm), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [← h])), if_neg hc]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), zero_mul]), if_neg (by omega)]

theorem upperLeftBlockEmbed_mulVec_extendByZeroFin {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (hrn : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (z : Fin r → x.K) :
    upperLeftBlockEmbed n a *ᵥ extendByZeroFin n z = extendByZeroFin n (a *ᵥ z) := by
  funext c
  simp only [mulVec, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [extendByZeroFin, show ¬ k.val < r by omega])]
  simp only [extendByZeroFin, upperLeftBlockEmbed, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
  by_cases hc : c.val < r
  · simp only [hc, true_and, dite_true]; rfl
  · simp only [hc, false_and, dite_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (fun h => by rw [h] at hc; exact hc (by simp)), zero_mul]

theorem upperLeftBlockEmbed_mul_colUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (hjn : j ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (z : Fin r → x.K) :
    upperLeftBlockEmbed n a * upperUnipotentColumn n r j z = upperUnipotentColumn n r j (a *ᵥ z) * upperLeftBlockEmbed n a := by
  rw [colUnipotent_eq_one_add_vecMulVec n r j hrj, colUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, upperLeftBlockEmbed_mulVec_extendByZeroFin n (by omega), basisVec_vecMul_upperLeftBlockEmbed n a _ hrj]

theorem extendByZeroFin_dotProduct_basisVec (n : ℕ) {r : ℕ} (v : Fin r → K) (i : ℕ) (hi : r ≤ i) : extendByZeroFin n v ⬝ᵥ ev n i = 0 :=
  Finset.sum_eq_zero fun k _ => by
    simp only [extendByZeroFin, ev]; split_ifs <;> first | (exfalso; omega) | simp

theorem basisVec_dotProduct_extendByZeroFin (n : ℕ) {r : ℕ} (v : Fin r → K) (i : ℕ) (hi : r ≤ i) : ev n i ⬝ᵥ extendByZeroFin n v = 0 := by
  rw [dotProduct_comm]; exact extendByZeroFin_dotProduct_basisVec n v i hi

theorem rowUnipotent_mul_rowUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (v w : Fin r → x.K) :
    lowerUnipotentRow n r j v * lowerUnipotentRow n r j w = lowerUnipotentRow n r j (v + w) := by
  have e : extendByZeroFin n (v + w) = extendByZeroFin n v + extendByZeroFin n w := by
    funext c; simp only [extendByZeroFin, Pi.add_apply]; split_ifs <;> simp
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj, rowUnipotent_eq_one_add_vecMulVec n r j hrj, rowUnipotent_eq_one_add_vecMulVec n r j hrj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.vecMulVec_mul, vecMul_vecMulVec, extendByZeroFin_dotProduct_basisVec n v _ (by omega), zero_smul, vecMulVec_zero, add_zero,
    e, vecMulVec_add, add_assoc]

theorem rowUnipotent_zero {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) : lowerUnipotentRow n r j (0 : Fin r → x.K) = 1 := by
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj]
  have e : extendByZeroFin n (0 : Fin r → x.K) = 0 := by funext c; simp only [extendByZeroFin, Pi.zero_apply]; split_ifs <;> rfl
  rw [e, vecMulVec_zero, add_zero]

theorem rowUnipotent_inv {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (v : Fin r → x.K) :
    (lowerUnipotentRow n r j v)⁻¹ = lowerUnipotentRow n r j (-v) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [rowUnipotent_mul_rowUnipotent n r j hrj, add_neg_cancel, rowUnipotent_zero n r j hrj]

theorem colUnipotent_mul_colUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (v w : Fin r → x.K) :
    upperUnipotentColumn n r j v * upperUnipotentColumn n r j w = upperUnipotentColumn n r j (v + w) := by
  have e : extendByZeroFin n (v + w) = extendByZeroFin n v + extendByZeroFin n w := by
    funext c; simp only [extendByZeroFin, Pi.add_apply]; split_ifs <;> simp
  rw [colUnipotent_eq_one_add_vecMulVec n r j hrj, colUnipotent_eq_one_add_vecMulVec n r j hrj, colUnipotent_eq_one_add_vecMulVec n r j hrj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.vecMulVec_mul, vecMul_vecMulVec, basisVec_dotProduct_extendByZeroFin n w _ hrj, zero_smul, vecMulVec_zero, add_zero,
    e, add_vecMulVec, add_assoc]

theorem colUnipotent_zero {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) : upperUnipotentColumn n r j (0 : Fin r → x.K) = 1 := by
  rw [colUnipotent_eq_one_add_vecMulVec n r j hrj]
  have e : extendByZeroFin n (0 : Fin r → x.K) = 0 := by funext c; simp only [extendByZeroFin, Pi.zero_apply]; split_ifs <;> rfl
  rw [e, zero_vecMulVec, add_zero]

theorem colUnipotent_inv {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (z : Fin r → x.K) :
    (upperUnipotentColumn n r j z)⁻¹ = upperUnipotentColumn n r j (-z) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [colUnipotent_mul_colUnipotent n r j hrj, add_neg_cancel, colUnipotent_zero n r j hrj]

theorem mul_rowUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (M : Matrix (Fin n) (Fin n) x.K) (v : Fin r → x.K) :
    M * lowerUnipotentRow n r j v = M + vecMulVec (M *ᵥ ev n (j - 1)) (extendByZeroFin n v) := by
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]

theorem rowUnipotent_mul {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (M : Matrix (Fin n) (Fin n) x.K) (v : Fin r → x.K) :
    lowerUnipotentRow n r j v * M = M + vecMulVec (ev n (j - 1)) (extendByZeroFin n v ᵥ* M) := by
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]

theorem mul_colUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (M : Matrix (Fin n) (Fin n) x.K) (z : Fin r → x.K) :
    M * upperUnipotentColumn n r j z = M + vecMulVec (M *ᵥ extendByZeroFin n z) (ev n j) := by
  rw [colUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]

theorem colUnipotent_mul {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r ≤ j) (M : Matrix (Fin n) (Fin n) x.K) (z : Fin r → x.K) :
    upperUnipotentColumn n r j z * M = M + vecMulVec (extendByZeroFin n z) (ev n j ᵥ* M) := by
  rw [colUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]

end ArtinGaloisProofs.StepLeftSideReduction
