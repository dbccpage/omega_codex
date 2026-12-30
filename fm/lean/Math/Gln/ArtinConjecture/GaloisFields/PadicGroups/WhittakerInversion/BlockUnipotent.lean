import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerUnipotentIntegral₂
open ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n r l q : ℕ}

def LowerBlockMatrix₃ (n : ℕ) (X : Fin l × Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if h : r ≤ i.val ∧ i.val < r + l ∧ c.val < r then X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩) else 0

def ColumnBlockMatrix₂ (n q : ℕ) (z : Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if h : c.val = q ∧ i.val < r then z ⟨i.val, h.2⟩ else 0

def jn (X : Fin l × Fin r → x.K) (w : Fin r → x.K) : Fin (l + 1) × Fin r → x.K := fun p =>
  if h : p.1.val < l then X (⟨p.1.val, h⟩, p.2) else w p.2

theorem Mm_mul_Mm_eq_zero (X : Fin l × Fin r → x.K) {l' : ℕ} (Y : Fin l' × Fin r → x.K) : LowerBlockMatrix₃ n X * LowerBlockMatrix₃ n Y = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlockMatrix₃, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem columnBlockMatrix_mul_eq_zero (hq : r ≤ q) (z w : Fin r → x.K) : ColumnBlockMatrix₂ n q z * ColumnBlockMatrix₂ n q w = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [ColumnBlockMatrix₂, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlockMatrix_add₂ (X Y : Fin l × Fin r → x.K) : LowerBlockMatrix₃ n (X + Y) = LowerBlockMatrix₃ n X + LowerBlockMatrix₃ n Y := by
  refine Matrix.ext fun i c => ?_
  simp only [LowerBlockMatrix₃, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

def u1 (M : Matrix (Fin n) (Fin n) x.K) (h : M * M = 0) : x.G n :=
  ⟨1 + M, 1 - M, by simp [add_mul, mul_sub, h], by simp [sub_mul, mul_add, h]⟩

def LowerBlockUnipotent₅ (n : ℕ) (X : Fin l × Fin r → x.K) : x.G n := u1 (LowerBlockMatrix₃ n X) (Mm_mul_Mm_eq_zero X X)

def ColumnBlockUnipotent (n : ℕ) (hq : r ≤ q) (z : Fin r → x.K) : x.G n := u1 (ColumnBlockMatrix₂ n q z) (columnBlockMatrix_mul_eq_zero hq z z)

theorem Lu_val_eq_one_add_Mm (X : Fin l × Fin r → x.K) : (LowerBlockUnipotent₅ n X).val = 1 + LowerBlockMatrix₃ n X := rfl
theorem Lu_inv_val_eq_one_sub_Mm (X : Fin l × Fin r → x.K) : ((LowerBlockUnipotent₅ n X)⁻¹).val = 1 - LowerBlockMatrix₃ n X := rfl
theorem Cu_val_eq_one_add_Ym (hq : r ≤ q) (z : Fin r → x.K) : (ColumnBlockUnipotent n hq z).val = 1 + ColumnBlockMatrix₂ n q z := rfl

theorem Lu_add_eq_mul (X Y : Fin l × Fin r → x.K) : LowerBlockUnipotent₅ n (X + Y) = LowerBlockUnipotent₅ n X * LowerBlockUnipotent₅ n Y := by
  apply Units.ext
  rw [Units.val_mul, Lu_val_eq_one_add_Mm, Lu_val_eq_one_add_Mm, Lu_val_eq_one_add_Mm, lowerBlockMatrix_add₂]
  simp [add_mul, mul_add, Mm_mul_Mm_eq_zero]; abel

theorem Cu_apply_zero (hq : r ≤ q) : ColumnBlockUnipotent (x := x) n hq 0 = 1 := by
  apply Units.ext
  refine Matrix.ext fun i c => ?_
  simp [Cu_val_eq_one_add_Ym, ColumnBlockMatrix₂]

theorem nLow_eq (X : Fin l × Fin r → x.K) : lowerUnipotentBlock₂ n r l X = (LowerBlockUnipotent₅ n X).val := by
  refine Matrix.ext fun i c => ?_
  simp only [lowerUnipotentBlock₂, Lu_val_eq_one_add_Mm, LowerBlockMatrix₃, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem Mm_jn_zero_eq (X : Fin l × Fin r → x.K) : LowerBlockMatrix₃ n (jn X 0) = LowerBlockMatrix₃ n X := by
  refine Matrix.ext fun i c => ?_
  simp only [LowerBlockMatrix₃, jn, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem nRow_eq (v : Fin r → x.K) : lowerUnipotentRow n r (r + l + 1) v = (LowerBlockUnipotent₅ n (jn (0 : Fin l × Fin r → x.K) v)).val := by
  refine Matrix.ext fun i c => ?_
  simp only [lowerUnipotentRow, Lu_val_eq_one_add_Mm, LowerBlockMatrix₃, jn, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem nCol_eq (hq : r ≤ q) (z : Fin r → x.K) : upperUnipotentColumn n r q z = (ColumnBlockUnipotent n hq z).val := by
  refine Matrix.ext fun i c => ?_
  simp only [upperUnipotentColumn, Cu_val_eq_one_add_Ym, ColumnBlockMatrix₂, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; subst_vars; omega) | simp

theorem upperLeftBlockEmbed_one₂ : upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) x.K) = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [upperLeftBlockEmbed, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem mul_apply_lt (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (P : Matrix (Fin n) (Fin n) x.K)
    (i c : Fin n) (hi : i.val < r) :
    (upperLeftBlockEmbed n a * P) i c = ∑ s : Fin r, a ⟨i.val, hi⟩ s * P (Fin.castLE h s) c := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun t ht => ?_) fun s => ?_).symm
  · have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
    have hne : i ≠ t := by rintro rfl; exact this hi
    simp [upperLeftBlockEmbed, this, hne]
  · simp [upperLeftBlockEmbed, hi]

theorem mul_apply_ge (a : Matrix (Fin r) (Fin r) x.K) (P : Matrix (Fin n) (Fin n) x.K)
    (i c : Fin n) (hi : ¬ i.val < r) : (upperLeftBlockEmbed n a * P) i c = P i c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [upperLeftBlockEmbed, hi]
  · intro t _ ht; simp [upperLeftBlockEmbed, hi, Ne.symm ht]
  · simp

theorem upperLeftBlockEmbed_mul₂ (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed n a * upperLeftBlockEmbed n b = upperLeftBlockEmbed n (a * b) := by
  refine Matrix.ext fun i c => ?_
  by_cases hi : i.val < r
  · rw [mul_apply_lt h a _ i c hi]
    by_cases hc : c.val < r
    · simp [upperLeftBlockEmbed, hi, hc, Matrix.mul_apply]
    · have hne : ∀ s : Fin r, Fin.castLE h s ≠ c := fun s e => hc (e ▸ s.isLt)
      have hic : i ≠ c := fun e => hc (e ▸ hi)
      simp [upperLeftBlockEmbed, hc, hne, hic]
  · rw [mul_apply_ge a _ i c hi]
    simp [upperLeftBlockEmbed, hi]

def UpperLeftBlockUnit (h : r ≤ n) (a : x.G r) : x.G n :=
  ⟨upperLeftBlockEmbed n a.val, upperLeftBlockEmbed n (a⁻¹).val, by rw [upperLeftBlockEmbed_mul₂ h, Units.mul_inv, upperLeftBlockEmbed_one₂],
    by rw [upperLeftBlockEmbed_mul₂ h, Units.inv_mul, upperLeftBlockEmbed_one₂]⟩

theorem ulG_mul_Mm_eq_self (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (X : Fin l × Fin r → x.K) :
    upperLeftBlockEmbed n a * LowerBlockMatrix₃ n X = LowerBlockMatrix₃ n X := by
  refine Matrix.ext fun i c => ?_
  by_cases hi : i.val < r
  · rw [mul_apply_lt h a _ i c hi]
    simp [LowerBlockMatrix₃, Nat.not_le.2 hi]
    exact Finset.sum_eq_zero fun s _ => dif_neg fun h => by omega
  · rw [mul_apply_ge a _ i c hi]

theorem Mm_mul_ulG_eq_vecMul (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (X : Fin l × Fin r → x.K) :
    LowerBlockMatrix₃ n X * upperLeftBlockEmbed n a = LowerBlockMatrix₃ n fun p => ((fun c => X (p.1, c)) ᵥ* a) p.2 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  by_cases hh : r ≤ i.val ∧ i.val < r + l
  · rw [← Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
      (fun s => X (⟨i.val - r, by omega⟩, s) * upperLeftBlockEmbed n a (Fin.castLE h s) c)]
    · by_cases hc : c.val < r
      · simp [upperLeftBlockEmbed, LowerBlockMatrix₃, hc, hh, vecMul, dotProduct]
      · have hne : ∀ s : Fin r, Fin.castLE h s ≠ c := fun s e => hc (e ▸ s.isLt)
        simp [upperLeftBlockEmbed, LowerBlockMatrix₃, hc, hne]
    · intro t ht
      have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
      simp [LowerBlockMatrix₃, this]
    · intro s
      simp [LowerBlockMatrix₃, hh]
  · rw [Finset.sum_eq_zero fun t _ => ?_]
    · simp only [LowerBlockMatrix₃, Matrix.of_apply]; rw [dif_neg]; exact fun e => hh ⟨e.1, e.2.1⟩
    · simp only [LowerBlockMatrix₃, Matrix.of_apply]; rw [dif_neg fun e => hh ⟨e.1, e.2.1⟩, zero_mul]

theorem ulG_mul_Ym_eq_mulVec (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) (z : Fin r → x.K) :
    upperLeftBlockEmbed n a * ColumnBlockMatrix₂ n q z = ColumnBlockMatrix₂ n q (a *ᵥ z) := by
  refine Matrix.ext fun i c => ?_
  by_cases hi : i.val < r
  · rw [mul_apply_lt h a _ i c hi]
    by_cases hc : c.val = q
    · simp [ColumnBlockMatrix₂, hc, hi, mulVec, dotProduct]
    · simp [ColumnBlockMatrix₂, hc]
  · rw [mul_apply_ge a _ i c hi]
    simp [ColumnBlockMatrix₂, hi]

theorem Ym_mul_ulG_eq_self (hq : r ≤ q) (a : Matrix (Fin r) (Fin r) x.K) (z : Fin r → x.K) :
    ColumnBlockMatrix₂ n q z * upperLeftBlockEmbed n a = ColumnBlockMatrix₂ n q z := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  simp only [ColumnBlockMatrix₂, Matrix.of_apply]
  by_cases hh : ∃ t : Fin n, t.val = q
  · obtain ⟨t, ht⟩ := hh
    have hr : ¬ t.val < r := by omega
    rw [Finset.sum_eq_single t]
    · by_cases hc : c = t
      · subst hc; simp [upperLeftBlockEmbed, ht, Nat.not_lt.2 hq]
      · have : ¬ c.val = q := fun e => hc (Fin.ext (e.trans ht.symm))
        simp [upperLeftBlockEmbed, hr, Ne.symm hc, this]
    · intro s _ hs
      rw [dif_neg fun e => hs (Fin.ext (e.1.trans ht.symm)), zero_mul]
    · simp
  · push Not at hh
    simp [hh]

theorem Au_mul_Lu_eq_Lu_vecMul_inv_mul_Au (h : r ≤ n) (a : x.G r) (v : Fin r → x.K) :
    UpperLeftBlockUnit h a * LowerBlockUnipotent₅ n (jn (0 : Fin l × Fin r → x.K) v) =
      LowerBlockUnipotent₅ n (jn (0 : Fin l × Fin r → x.K) (v ᵥ* (a⁻¹).val)) * UpperLeftBlockUnit h a := by
  apply Units.ext
  show upperLeftBlockEmbed n a.val * (1 + _) = (1 + _) * upperLeftBlockEmbed n a.val
  rw [mul_add, mul_one, add_mul, one_mul, ulG_mul_Mm_eq_self h, Mm_mul_ulG_eq_vecMul h]
  congr 2
  funext p
  unfold jn
  by_cases hp : p.1.val < l
  · simp [hp, vecMul, dotProduct]
  · simp only [hp, dif_neg, not_false_eq_true]
    rw [vecMul_vecMul, Units.inv_mul, vecMul_one]

theorem Au_mul_Cu_eq_Cu_mulVec_mul_Au (h : r ≤ n) (hq : r ≤ q) (a : x.G r) (z : Fin r → x.K) :
    UpperLeftBlockUnit h a * ColumnBlockUnipotent n hq z = ColumnBlockUnipotent n hq (a.val *ᵥ z) * UpperLeftBlockUnit h a := by
  apply Units.ext
  show upperLeftBlockEmbed n a.val * (1 + _) = (1 + _) * upperLeftBlockEmbed n a.val
  rw [mul_add, mul_one, add_mul, one_mul, ulG_mul_Ym_eq_mulVec h, Ym_mul_ulG_eq_self hq]

end ArtinGaloisProofs.WhittakerUnipotentIntegral₂
