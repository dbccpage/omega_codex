import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Matrix
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def ConjugatedCoordinates {K : Type} [Field K] (n r : ℕ) (p : Matrix (Fin r) (Fin r) K) (bF : QL.OffBlockIndex n r → K) : QL.OffBlockIndex n r → K :=
  fun q => if h : q.1.1.val < r ∧ 2 * r < n then
    ∑ c : Fin r, p ⟨q.1.1.val, h.1⟩ c * bF ⟨(⟨c.val, by omega⟩, q.1.2), by
      obtain ⟨h1, h2, h3, h4⟩ := q.2
      refine ⟨?_, h2, ?_, ?_⟩
      · rw [Fin.lt_def]; simp only; omega
      · simp only; omega
      · simp only; omega⟩
  else bF q

theorem sum_lt {K : Type} [Field K] {n r : ℕ} (hr : r ≤ n) (f : Fin r → K) :
    ∑ c : Fin n, (if h : c.val < r then f ⟨c.val, h⟩ else 0) = ∑ c : Fin r, f c := by
  set g : Fin n → K := fun c => if h : c.val < r then f ⟨c.val, h⟩ else 0 with hg
  symm
  calc ∑ c : Fin r, f c = ∑ c : Fin r, g (Fin.castLE hr c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [hg, c.2]
    _ = ∑ x ∈ Finset.univ.image (Fin.castLE hr), g x :=
        (Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hr h)).symm
    _ = ∑ x : Fin n, g x := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have : ¬ x.val < r := by
          intro h; apply hx; exact Finset.mem_image.2 ⟨⟨x.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hg, this]
section facts
variable {G : Glob F k} (Q : QS G) (n r : ℕ)

theorem Y_col_lt (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i l : Fin n) (hl : l.val < r) :
    Q.splitLocalYElement n r bM bF i l = if i = l then 1 else 0 := by
  unfold QS.splitLocalYElement; simp only [Matrix.of_apply]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h2.2.1 hl)

theorem Y_row_first (hr : 2 * r < n) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (c l : Fin n) (hc : c.val < r)
    (hl : ¬ l.val < r) :
    Q.splitLocalYElement n r bM bF c l = bF ⟨(c, l), by dsimp only; rw [Fin.lt_def]; omega, hl, by dsimp only; omega, by dsimp only; omega⟩ := by
  unfold QS.splitLocalYElement; simp only [Matrix.of_apply]
  rw [if_neg (by intro h; rw [h] at hc; exact hl hc)]
  rw [dif_pos ⟨by rw [Fin.lt_def]; omega, hl, by omega⟩, dif_neg (by omega)]

theorem Y_row_ge (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) (p : Matrix (Fin r) (Fin r) Q.x.K)
    (i l : Fin n) (hi : ¬ i.val < r) :
    Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p bF) i l = Q.splitLocalYElement n r bM bF i l := by
  unfold QS.splitLocalYElement; simp only [Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> try rfl
  unfold ConjugatedCoordinates; rw [dif_neg (by simp only; omega)]

theorem upperLeftBlockEmbed_apply_of_lt₂ (a : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) (hi : i.val < r) (hc : c.val < r) :
    (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K) i c = a ⟨i.val, hi⟩ ⟨c.val, hc⟩ := by
  simp [upperLeftBlockEmbed, hi, hc]

theorem upperLeftBlockEmbed_apply_of_not_lt (a : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) (h : ¬ (i.val < r ∧ c.val < r)) :
    (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K) i c = if i = c then 1 else 0 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply]; rw [dif_neg h]

theorem conj_id (hr : 2 * r < n) (p : Matrix (Fin r) (Fin r) Q.x.K) (bM : QL.InertMiddleCoordinates n r → Q.x.K)
    (bF : QL.OffBlockIndex n r → Q.x.K) :
    upperLeftBlockEmbed n p * Q.splitLocalYElement n r bM bF = Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p bF) * upperLeftBlockEmbed n p := by
  refine Matrix.ext fun i l => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i.val < r
  · have hL : ∀ c : Fin n, (upperLeftBlockEmbed n p : Matrix (Fin n) (Fin n) Q.x.K) i c * Q.splitLocalYElement n r bM bF c l =
        if h : c.val < r then p ⟨i.val, hi⟩ ⟨c.val, h⟩ * Q.splitLocalYElement n r bM bF c l else 0 := by
      intro c
      by_cases hc : c.val < r
      · rw [dif_pos hc, upperLeftBlockEmbed_apply_of_lt₂ Q n r p i c hi hc]
      · rw [dif_neg hc, upperLeftBlockEmbed_apply_of_not_lt Q n r p i c (by omega), if_neg (by intro h; rw [h] at hi; exact hc hi), zero_mul]
    have hsum : ∑ c : Fin n, (upperLeftBlockEmbed n p : Matrix (Fin n) (Fin n) Q.x.K) i c * Q.splitLocalYElement n r bM bF c l =
        ∑ c' : Fin r, p ⟨i.val, hi⟩ c' * Q.splitLocalYElement n r bM bF ⟨c'.val, lt_of_lt_of_le c'.isLt (by omega)⟩ l := by
      rw [Finset.sum_congr rfl (fun c _ => hL c)]; exact sum_lt (K := Q.x.K) (n := n) (r := r) (by omega)
        (fun c' => p ⟨i.val, hi⟩ c' * Q.splitLocalYElement n r bM bF ⟨c'.val, lt_of_lt_of_le c'.isLt (by omega)⟩ l)
    rw [hsum]
    by_cases hl : l.val < r
    · rw [Finset.sum_eq_single ⟨l.val, hl⟩, Finset.sum_eq_single i]
      · rw [Y_col_lt Q n r _ _ _ _ hl, if_pos (Fin.ext rfl), Y_col_lt Q n r _ _ _ _ hi, if_pos rfl, one_mul,
          upperLeftBlockEmbed_apply_of_lt₂ Q n r p i l hi hl, mul_one]
      · intro c _ hc
        by_cases hc' : c.val < r
        · rw [Y_col_lt Q n r _ _ _ _ hc', if_neg (Ne.symm hc), zero_mul]
        · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p c l (by omega), if_neg (by intro h; rw [h] at hc'; exact hc' hl), mul_zero]
      · simp
      · intro c _ hc
        rw [Y_col_lt Q n r _ _ _ _ hl, if_neg (by intro h; apply hc; ext; simp [← h]), mul_zero]
      · simp
    · rw [Finset.sum_eq_single l]
      · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p l l (by omega), if_pos rfl, mul_one,
          Y_row_first Q n r hr _ _ i l hi hl]
        unfold ConjugatedCoordinates
        rw [dif_pos ⟨hi, hr⟩]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Y_row_first Q n r hr _ _ _ l (show (⟨c.val, lt_of_lt_of_le c.isLt (by omega)⟩ : Fin n).val < r from c.isLt) hl]
      · intro m _ hm
        rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p m l (by omega), if_neg hm, mul_zero]
      · simp
  · have hL : ∑ c : Fin n, (upperLeftBlockEmbed n p : Matrix (Fin n) (Fin n) Q.x.K) i c * Q.splitLocalYElement n r bM bF c l =
        Q.splitLocalYElement n r bM bF i l := by
      rw [Finset.sum_eq_single i]
      · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p i i (by omega), if_pos rfl, one_mul]
      · intro c _ hc; rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p i c (by omega), if_neg (Ne.symm hc), zero_mul]
      · simp
    rw [hL]
    by_cases hl : l.val < r
    · rw [Y_col_lt Q n r _ _ _ _ hl, if_neg (by intro h; rw [h] at hi; exact hi hl)]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m.val < r
      · rw [Y_col_lt Q n r _ _ _ _ hm, if_neg (by intro h; rw [h] at hi; exact hi hm), zero_mul]
      · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p m l (by omega), if_neg (by intro h; rw [h] at hm; exact hm hl), mul_zero]
    · rw [Finset.sum_eq_single l]
      · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p l l (by omega), if_pos rfl, mul_one, Y_row_ge Q n r _ _ _ _ _ hi]
      · intro m _ hm
        rw [upperLeftBlockEmbed_apply_of_not_lt Q n r p m l (by omega), if_neg hm, mul_zero]
      · simp

theorem upperLeftBlockEmbed_mul (hr : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) :
    (upperLeftBlockEmbed n (a * b) : Matrix (Fin n) (Fin n) Q.x.K) = upperLeftBlockEmbed n a * upperLeftBlockEmbed n b := by
  refine Matrix.ext fun i l => ?_
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hl : l.val < r
    · rw [upperLeftBlockEmbed_apply_of_lt₂ Q n r _ i l hi hl, Matrix.mul_apply]
      have : ∀ c : Fin n, (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K) i c * (upperLeftBlockEmbed n b : Matrix (Fin n) (Fin n) Q.x.K) c l =
          if h : c.val < r then a ⟨i.val, hi⟩ ⟨c.val, h⟩ * b ⟨c.val, h⟩ ⟨l.val, hl⟩ else 0 := by
        intro c; by_cases hc : c.val < r
        · rw [dif_pos hc, upperLeftBlockEmbed_apply_of_lt₂ Q n r _ i c hi hc, upperLeftBlockEmbed_apply_of_lt₂ Q n r _ c l hc hl]
        · rw [dif_neg hc, upperLeftBlockEmbed_apply_of_not_lt Q n r a i c (by omega), if_neg (by intro h; rw [h] at hi; exact hc hi), zero_mul]
      rw [Finset.sum_congr rfl (fun c _ => this c)]
      exact (sum_lt (K := Q.x.K) (n := n) (r := r) hr (fun c => a ⟨i.val, hi⟩ c * b c ⟨l.val, hl⟩)).symm
    · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r _ i l (by omega), Finset.sum_eq_single l]
      · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r b l l (by omega), if_pos rfl, mul_one, upperLeftBlockEmbed_apply_of_not_lt Q n r a i l (by omega)]
      · intro c _ hc; rw [upperLeftBlockEmbed_apply_of_not_lt Q n r b c l (by omega), if_neg hc, mul_zero]
      · simp
  · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r _ i l (by omega), Finset.sum_eq_single i]
    · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r a i i (by omega), if_pos rfl, one_mul, upperLeftBlockEmbed_apply_of_not_lt Q n r b i l (by omega)]
    · intro c _ hc; rw [upperLeftBlockEmbed_apply_of_not_lt Q n r a i c (by omega), if_neg (Ne.symm hc), zero_mul]
    · simp

theorem upperLeftBlockEmbed_one : (upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  refine Matrix.ext fun i l => ?_
  by_cases h : i.val < r ∧ l.val < r
  · rw [upperLeftBlockEmbed_apply_of_lt₂ Q n r _ i l h.1 h.2, Matrix.one_apply, Matrix.one_apply]
    by_cases e : i = l
    · subst e; simp
    · rw [if_neg e, if_neg (by intro h'; apply e; have h2 := congrArg Fin.val h'; exact Fin.ext h2)]
  · rw [upperLeftBlockEmbed_apply_of_not_lt Q n r _ i l h, Matrix.one_apply]

theorem isUnit_det_upperLeftBlockEmbed (hr : r ≤ n) (p : Q.x.G r) : IsUnit (upperLeftBlockEmbed n p.val : Matrix (Fin n) (Fin n) Q.x.K).det := by
  have h : (upperLeftBlockEmbed n p.val : Matrix (Fin n) (Fin n) Q.x.K) * upperLeftBlockEmbed n (p⁻¹).val = 1 := by
    rw [← upperLeftBlockEmbed_mul Q n r hr, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlockEmbed_one]
  exact Matrix.isUnit_det_of_right_inverse h

theorem g_transform (hr : 2 * r < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (p₁ p₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K) :
    (upperLeftBlockEmbed n (a₁ * p₁) * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n (a₂ * p₂) * Q.splitLocalYElement n r 0 bF') =
      (upperLeftBlockEmbed n p₁)⁻¹ * ((upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p₁ bF))⁻¹ * blockSwapMatrix (K := Q.x.K) n r *
        (upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 (ConjugatedCoordinates n r p₂ bF'))) * upperLeftBlockEmbed n p₂ := by
  rw [upperLeftBlockEmbed_mul Q n r (by omega), upperLeftBlockEmbed_mul Q n r (by omega), Matrix.mul_assoc (upperLeftBlockEmbed n a₁), conj_id Q n r hr p₁,
    Matrix.mul_assoc (upperLeftBlockEmbed n a₂), conj_id Q n r hr p₂, ← Matrix.mul_assoc (upperLeftBlockEmbed n a₁), ← Matrix.mul_assoc (upperLeftBlockEmbed n a₂),
    Matrix.mul_inv_rev (upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p₁ bF))]
  simp only [Matrix.mul_assoc]
end facts
end ArtinGaloisProofs.SplitLocalKernelBlocks
