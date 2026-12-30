import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.BlockAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n r t : ℕ}

def eq3 (h : r + (t + r) = n) : Fin r ⊕ (Fin t ⊕ Fin r) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl (Fin r)) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr h))

theorem eq3_l (h : r + (t + r) = n) (i : Fin r) : (eq3 h (Sum.inl i)).val = i.val := by simp [eq3]
theorem val_threeBlockEquiv_inr_inl (h : r + (t + r) = n) (j : Fin t) : (eq3 h (Sum.inr (Sum.inl j))).val = r + j.val := by simp [eq3]
theorem val_threeBlockEquiv_inr_inr (h : r + (t + r) = n) (c : Fin r) : (eq3 h (Sum.inr (Sum.inr c))).val = r + (t + c.val) := by
  simp [eq3]

theorem mul_upperLeftBlockEmbed_apply (hr : r ≤ n) (H : Matrix (Fin n) (Fin n) Q.x.K) (a : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) :
    (H * upperLeftBlockEmbed n a) i j = if hj : j.val < r then ∑ l : Fin r, H i (Fin.castLE hr l) * a l ⟨j, hj⟩ else H i j := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · symm
    refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun l hl => ?_) fun l => ?_
    · have hl' : ¬ l.val < r := fun c => hl ⟨⟨l, c⟩, rfl⟩
      have hne : l ≠ j := fun e => hl' (e ▸ hj)
      simp [upperLeftBlockEmbed, hl', hne]
    · simp [upperLeftBlockEmbed, hj]
  · rw [Finset.sum_eq_single j]
    · simp [upperLeftBlockEmbed, hj]
    · intro l _ hl; simp [upperLeftBlockEmbed, hj, hl]
    · simp

theorem mul_nUp (hr : r ≤ n) (H : Matrix (Fin n) (Fin n) Q.x.K) {c : ℕ} (hc : r ≤ c) (z : Fin r → Q.x.K) (i j : Fin n) :
    (H * Q.nUp n r c z) i j = H i j + if j.val = c then ∑ l : Fin r, H i (Fin.castLE hr l) * z l else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val = c
  · have e : ∀ l : Fin n, H i l * Q.nUp n r c z l j =
        H i l * (if l = j then 1 else 0) + (if hl : l.val < r then H i l * z ⟨l, hl⟩ else 0) := by
      intro l
      by_cases hlj : l = j
      · subst hlj
        have : ¬ l.val < r := by omega
        simp [QS.nUp, this]
      · by_cases hl : l.val < r
        · simp [QS.nUp, hlj, hj, hl]
        · simp [QS.nUp, hlj, hl]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, if_pos hj]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    symm
    refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun l hl => ?_) fun l => ?_
    · have hl' : ¬ l.val < r := fun c => hl ⟨⟨l, c⟩, rfl⟩
      simp [hl']
    · simp
  · rw [if_neg hj, add_zero, Finset.sum_eq_single j]
    · simp [QS.nUp]
    · intro l _ hl; simp [QS.nUp, hl, hj]
    · simp

section entries
variable (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K)

theorem splitUnipotentSection_apply_of_gt {i j : Fin n} (h : j.val < i.val) : Q.splitUnipotentSection n r bA bB Z i j = 0 := by
  have hne : i ≠ j := fun e => by rw [e] at h; omega
  simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem splitUnipotentSection_apply_self (i : Fin n) : Q.splitUnipotentSection n r bA bB Z i i = 1 := by simp [QS.splitUnipotentSection]

theorem splitUnipotentSection_apply_upperLeft {i j : Fin n} (hi : i.val < r) (hj : j.val < r) :
    Q.splitUnipotentSection n r bA bB Z i j = if i = j then 1 else 0 := by
  by_cases e : i = j
  · simp [QS.splitUnipotentSection, e]
  · simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg e]; rw [dif_neg (by omega), dif_neg (by omega)]

theorem splitUnipotentSection_apply_of_col_eq {i j : Fin n} (hi : i.val < r) (hj : j.val = r) : Q.splitUnipotentSection n r bA bB Z i j = 0 := by
  have hne : i ≠ j := fun e => by rw [e] at hi; omega
  simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]; rw [dif_neg (by omega), dif_neg (by omega)]

variable (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K)

theorem H_low (hr : r ≤ n) {i : Fin n} (hi : r ≤ i.val) (j : Fin n) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a) i j = Q.splitUnipotentSection n r bA bB Z i j := by
  rw [mul_upperLeftBlockEmbed_apply Q hr]
  split_ifs with hj
  · rw [splitUnipotentSection_apply_of_gt Q bA bB Z (by omega)]
    exact Finset.sum_eq_zero fun l _ => by rw [splitUnipotentSection_apply_of_gt Q bA bB Z (by simp; omega), zero_mul]
  · rfl

theorem section_mul_upperLeftBlockEmbed_apply_of_lt (hr : r ≤ n) {i j : Fin n} (hi : i.val < r) (hj : j.val < r) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a) i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [mul_upperLeftBlockEmbed_apply Q hr, dif_pos hj, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [splitUnipotentSection_apply_upperLeft Q bA bB Z hi (by simp [hi]), if_pos (Fin.ext (by simp)), one_mul]
  · intro l _ hl
    rw [splitUnipotentSection_apply_upperLeft Q bA bB Z hi (by simp), if_neg, zero_mul]
    intro e; apply hl; ext; simp [e]
  · simp

theorem section_mul_upperLeftBlockEmbed_apply_of_le (hr : r ≤ n) {i j : Fin n} (hj : r ≤ j.val) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a) i j = Q.splitUnipotentSection n r bA bB Z i j := by
  rw [mul_upperLeftBlockEmbed_apply Q hr, dif_neg (by omega)]

theorem G_low (hr : r ≤ n) {i : Fin n} (hi : r ≤ i.val) (j : Fin n) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) i j = Q.splitUnipotentSection n r bA bB Z i j := by
  rw [mul_nUp Q hr _ le_rfl, H_low Q bA bB Z a hr hi]
  split_ifs
  · rw [Finset.sum_eq_zero fun l _ => by rw [H_low Q bA bB Z a hr hi, splitUnipotentSection_apply_of_gt Q bA bB Z (by simp; omega), zero_mul],
      add_zero]
  · rw [add_zero]

theorem section_mul_block_mul_column_apply_of_lt (hr : r ≤ n) {i j : Fin n} (hi : i.val < r) (hj : j.val < r) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [mul_nUp Q hr _ le_rfl, if_neg (by omega), add_zero, section_mul_upperLeftBlockEmbed_apply_of_lt Q bA bB Z a hr hi hj]

theorem G_r (hr : r ≤ n) {i j : Fin n} (hi : i.val < r) (hj : j.val = r) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) i j = ∑ l : Fin r, a ⟨i, hi⟩ l * z l := by
  rw [mul_nUp Q hr _ le_rfl, if_pos hj, section_mul_upperLeftBlockEmbed_apply_of_le Q bA bB Z a hr (by omega), splitUnipotentSection_apply_of_col_eq Q bA bB Z hi hj, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [section_mul_upperLeftBlockEmbed_apply_of_lt Q bA bB Z a hr hi (by simp)]
  rfl

theorem section_mul_block_mul_column_apply_of_gt (hr : r ≤ n) {i j : Fin n} (hj : r < j.val) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) i j = Q.splitUnipotentSection n r bA bB Z i j := by
  rw [mul_nUp Q hr _ le_rfl, if_neg (by omega), add_zero, section_mul_upperLeftBlockEmbed_apply_of_le Q bA bB Z a hr (by omega)]

end entries

section blocks
variable (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K)
  (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) (h : r + (t + r) = n)

theorem E_lt (i : Fin t ⊕ Fin r) : r ≤ (eq3 h (Sum.inr i)).val := by
  rcases i with i | i
  · rw [val_threeBlockEquiv_inr_inl]; omega
  · rw [val_threeBlockEquiv_inr_inr]; omega

theorem block_lower_left_eq_zero (i : Fin t ⊕ Fin r) (j : Fin r) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) (eq3 h (Sum.inr i)) (eq3 h (Sum.inl j)) = 0 := by
  rw [G_low Q bA bB Z a z (by omega) (E_lt h i), splitUnipotentSection_apply_of_gt Q bA bB Z]
  rw [eq3_l]; have := E_lt h i; omega

theorem block_upper_left_eq (i j : Fin r) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) (eq3 h (Sum.inl i)) (eq3 h (Sum.inl j)) = a i j := by
  rw [section_mul_block_mul_column_apply_of_lt Q bA bB Z a z (by omega) (by rw [eq3_l]; exact i.2) (by rw [eq3_l]; exact j.2)]
  congr 1

theorem block_lower_right_structure (Y : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) Q.x.K)
    (hY : ∀ i j, Y i j = (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) (eq3 h (Sum.inr i)) (eq3 h (Sum.inr j))) :
    (∀ i j, Y (Sum.inr i) (Sum.inl j) = 0) ∧ (Y.submatrix Sum.inr Sum.inr).det = 1 ∧
    ∀ (c : Fin r), c.val + 1 = r → ∀ l, Y (Sum.inr c) l = if l = Sum.inr c then 1 else 0 := by
  have hY' : ∀ i j, Y i j = Q.splitUnipotentSection n r bA bB Z (eq3 h (Sum.inr i)) (eq3 h (Sum.inr j)) := fun i j => by
    rw [hY, G_low Q bA bB Z a z (by omega) (E_lt h i)]
  refine ⟨fun i j => ?_, ?_, fun c hc l => ?_⟩
  · rw [hY', splitUnipotentSection_apply_of_gt]; rw [val_threeBlockEquiv_inr_inl, val_threeBlockEquiv_inr_inr]; omega
  · have ht : (Y.submatrix Sum.inr Sum.inr).BlockTriangular id := fun i j (hij : j < i) => by
      simp only [submatrix_apply]
      rw [hY', splitUnipotentSection_apply_of_gt]; rw [val_threeBlockEquiv_inr_inr, val_threeBlockEquiv_inr_inr]; have : j.val < i.val := hij; omega
    rw [det_of_isUpperTriangular ht]
    exact Finset.prod_eq_one fun i _ => by simp only [submatrix_apply]; rw [hY', splitUnipotentSection_apply_self]
  · rw [hY']
    by_cases e : l = Sum.inr c
    · rw [if_pos e, e, splitUnipotentSection_apply_self]
    · rw [if_neg e, splitUnipotentSection_apply_of_gt]
      rcases l with l | l
      · rw [val_threeBlockEquiv_inr_inl, val_threeBlockEquiv_inr_inr]; omega
      · rw [val_threeBlockEquiv_inr_inr, val_threeBlockEquiv_inr_inr]
        have : l ≠ c := fun e' => e (by rw [e'])
        have := Fin.val_ne_of_ne this
        have := l.2
        omega

theorem block_lower_right_inl_inl (Y : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) Q.x.K)
    (hY : ∀ i j, Y i j = (Q.splitUnipotentSection n r 0 bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z) (eq3 h (Sum.inr i)) (eq3 h (Sum.inr j)))
    (i j : Fin t) : Y (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  rw [hY, G_low Q 0 bB Z a z (by omega) (E_lt h _)]
  by_cases e : i = j
  · rw [if_pos e, e, splitUnipotentSection_apply_self]
  · rw [if_neg e]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e) with hl | hl
    · have hne : eq3 h (Sum.inr (Sum.inl i)) ≠ eq3 h (Sum.inr (Sum.inl j)) := fun e' => e (by simpa using e')
      have h1 := val_threeBlockEquiv_inr_inl h i; have h2 := val_threeBlockEquiv_inr_inl h j
      simp only [QS.splitUnipotentSection, Matrix.of_apply, if_neg hne]
      rw [dif_pos (by omega), dif_pos (by omega)]
      rfl
    · rw [splitUnipotentSection_apply_of_gt]; rw [val_threeBlockEquiv_inr_inl, val_threeBlockEquiv_inr_inl]; omega

theorem sectionBasePoint_reindex_apply (i j : Fin (r + (t + r))) :
    Q.sX n r (Q.eRS n r) (eq3 h ((eq3 h).symm (Fin.cast h i))) (eq3 h ((eq3 h).symm (Fin.cast h j))) =
    Q.sX n r (Q.eRS n r) (Fin.cast h i) (Fin.cast h j) := by simp

theorem sX_apply_inl_inl (i j : Fin r) :
    Q.sX n r (Q.eRS n r) (eq3 h (Sum.inl i)) (eq3 h (Sum.inl j)) = if i = j then 1 else 0 := by
  have := eq3_l h i; have := eq3_l h j
  simp only [QS.sX, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem sX_apply_inl_inr (i : Fin r) (j : Fin t ⊕ Fin r) :
    Q.sX n r (Q.eRS n r) (eq3 h (Sum.inl i)) (eq3 h (Sum.inr j)) = 0 := by
  have := eq3_l h i; have := E_lt h j
  simp only [QS.sX, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem sX_apply_inr_inr (i j : Fin t ⊕ Fin r) :
    Q.sX n r (Q.eRS n r) (eq3 h (Sum.inr i)) (eq3 h (Sum.inr j)) = if i = j then 1 else 0 := by
  have := E_lt h i; have := E_lt h j
  have e : eq3 h (Sum.inr i) = eq3 h (Sum.inr j) ↔ i = j := by simp
  simp only [QS.sX, Matrix.of_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (e.2 hij)]
  · rw [if_neg hij, if_neg (fun c => hij (e.1 c)), dif_neg (by omega)]

theorem sXl (i : Fin t) (j : Fin r) :
    Q.sX n r (Q.eRS n r) (eq3 h (Sum.inr (Sum.inl i))) (eq3 h (Sum.inl j)) = 0 := by
  have := val_threeBlockEquiv_inr_inl h i; have := eq3_l h j
  simp only [QS.sX, QS.eRS, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

theorem sXr (c j : Fin r) :
    Q.sX n r (Q.eRS n r) (eq3 h (Sum.inr (Sum.inr c))) (eq3 h (Sum.inl j)) = if c = j then 2 * Q.dv else 0 := by
  have := val_threeBlockEquiv_inr_inr h c; have := eq3_l h j
  simp only [QS.sX, QS.eRS, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

end blocks

end ArtinGaloisProofs.IwasawaCoordinateBounds
