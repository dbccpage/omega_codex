import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.JointContinuity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.BoundedFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)
variable {n r j : ℕ}

theorem emb_col {l : ℕ} (U : QL.Tri l → Q.x.K) (c c' : Fin r) (h : ¬ (c.val < c'.val ∧ c'.val < l)) :
    Q.upperLeftEmbedSplit l r (Q.uT U) c c' = if c = c' then 1 else 0 := by
  simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega)

theorem emb_U {l : ℕ} (hl : l ≤ r) (U : QL.Tri l → Q.x.K) (t : QL.Tri l) :
    Q.upperLeftEmbedSplit l r (Q.uT U) ⟨t.1.1.val, by omega⟩ ⟨t.1.2.val, by omega⟩ = U t := by
  have h1 := t.1.1.isLt
  have h2 := t.1.2.isLt
  have h3 : t.1.1.val ≠ t.1.2.val := fun e => (ne_of_lt t.2) (Fin.ext e)
  simp [QS.upperLeftEmbedSplit, QS.uT, h1, h2, h3, t.2]

theorem splitBlockSectionMatrix_apply_of_row_lt (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (c i : Fin n) (hc : c.val < r) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) c i = if c = i then 1 else 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem splitBlockSectionMatrix_apply_eq_zero_of_col_lt_row (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (i c : Fin n) (hj : j ≤ i.val) (hc : c.val < i.val) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c = 0 := by
  have hne : i ≠ c := fun e => by subst e; omega
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, if_neg hne]
  split_ifs <;> first | rfl | omega

theorem splitBlockSectionMatrix_apply_diag (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (i : Fin n) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i i = 1 := by
  simp [QS.splitBlockSectionMatrix]

theorem upperRightUnipotent_apply_of_le_or_le (z : Fin r × Fin (n - j - 1) → Q.x.K) (i c : Fin n) (h : r ≤ i.val ∨ c.val ≤ j) :
    Q.nZS n r j z i c = if i = c then 1 else 0 := by
  simp only [QS.nZS, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem upperRightUnipotent_apply_block (hrn : r ≤ n) (hrj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) (c : Fin r) (t : Fin (n - j - 1)) :
    Q.nZS n r j z ⟨c.val, by omega⟩ ⟨j + 1 + t.val, by omega⟩ = z (c, t) := by
  have hc := c.isLt
  have ht := t.isLt
  have hcn : c.val < n := by omega
  have htn : j + 1 + t.val < n := by omega
  have hne : (⟨c.val, hcn⟩ : Fin n) ≠ ⟨j + 1 + t.val, htn⟩ := by
    intro e; simp only [Fin.mk.injEq] at e; omega
  simp only [QS.nZS, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨hc, by simp⟩]
  congr 2
  all_goals (ext; simp only; try omega)

theorem upperLeftBlockEmbed_apply_of_lt (a : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) (hi : i.val < r) (hc : c.val < r) :
    upperLeftBlockEmbed n a i c = a ⟨i.val, hi⟩ ⟨c.val, hc⟩ := by
  simp [upperLeftBlockEmbed, hi, hc]

theorem upperLeftBlockEmbed_apply_of_not_lt₂ (a : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) (h : ¬ (i.val < r ∧ c.val < r)) :
    upperLeftBlockEmbed n a i c = if i = c then 1 else 0 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_neg h]

theorem W_eq (hrj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) (M : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) :
    (Q.nZS n r j z * upperLeftBlockEmbed n M) i c =
      if h : c.val < r then (if hi : i.val < r then M ⟨i.val, hi⟩ ⟨c.val, h⟩ else 0) else Q.nZS n r j z i c := by
  rw [Matrix.mul_apply]
  by_cases h : c.val < r
  · rw [dif_pos h, Finset.sum_eq_single i]
    · rw [upperRightUnipotent_apply_of_le_or_le Q z i i (by omega), if_pos rfl, one_mul]
      by_cases hi : i.val < r
      · rw [dif_pos hi, upperLeftBlockEmbed_apply_of_lt Q M i c hi h]
      · have hic : i ≠ c := fun e => hi (e ▸ h)
        rw [dif_neg hi, upperLeftBlockEmbed_apply_of_not_lt₂ Q M i c (by omega), if_neg hic]
    · intro l _ hl
      by_cases hl' : l.val < r
      · rw [upperRightUnipotent_apply_of_le_or_le Q z i l (by omega), if_neg (Ne.symm hl), zero_mul]
      · have hlc : l ≠ c := fun e => hl' (e ▸ h)
        rw [upperLeftBlockEmbed_apply_of_not_lt₂ Q M l c (by omega), if_neg hlc, mul_zero]
    · simp
  · rw [dif_neg h, Finset.sum_eq_single c]
    · rw [upperLeftBlockEmbed_apply_of_not_lt₂ Q M c c (by omega), if_pos rfl, mul_one]
    · intro l _ hl
      rw [upperLeftBlockEmbed_apply_of_not_lt₂ Q M l c (by omega), if_neg hl, mul_zero]
    · simp

def U1 (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (M : Matrix (Fin r) (Fin r) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) * Q.nZS n r j z * upperLeftBlockEmbed n M

theorem U1_top (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (M : Matrix (Fin r) (Fin r) Q.x.K)
    (c i : Fin n) (hc : c.val < r) :
    U1 Q n r j X yd yk z M c i = if h : i.val < r then M ⟨c.val, hc⟩ ⟨i.val, h⟩ else Q.nZS n r j z c i := by
  rw [U1, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [splitBlockSectionMatrix_apply_of_row_lt Q X yd yk c c hc, if_pos rfl, one_mul, W_eq Q hrj]
    by_cases h : i.val < r
    · rw [dif_pos h, dif_pos h, dif_pos hc]
    · rw [dif_neg h, dif_neg h]
  · intro l _ hl
    rw [splitBlockSectionMatrix_apply_of_row_lt Q X yd yk c l hc, if_neg (Ne.symm hl), zero_mul]
  · simp

theorem U1_low (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (M : Matrix (Fin r) (Fin r) Q.x.K)
    (i c : Fin n) (hi : j ≤ i.val) :
    U1 Q n r j X yd yk z M i c = if c.val < r then 0 else Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c := by
  rw [U1, Matrix.mul_assoc, Matrix.mul_apply]
  by_cases h : c.val < r
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val
    · rw [splitBlockSectionMatrix_apply_eq_zero_of_col_lt_row Q X yd yk i l hi hl, zero_mul]
    · rw [W_eq Q hrj, dif_pos h, dif_neg (by omega), mul_zero]
  · rw [if_neg h, Finset.sum_eq_single c]
    · rw [W_eq Q hrj, dif_neg h, upperRightUnipotent_apply_of_le_or_le Q z c c (by omega), if_pos rfl, mul_one]
    · intro l _ hl
      by_cases hl' : l.val < i.val
      · rw [splitBlockSectionMatrix_apply_eq_zero_of_col_lt_row Q X yd yk i l hi hl', zero_mul]
      · rw [W_eq Q hrj, dif_neg h, upperRightUnipotent_apply_of_le_or_le Q z l c (by omega), if_neg hl, mul_zero]
    · simp

set_option maxHeartbeats 400000 in
theorem sX_mul_sX_eq_add (X Y : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X * Q.sX n r Y = Q.sX n r (X + Y) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun c _ hc => ?_) (by simp)]
    · simp [QS.sX]
    · by_cases hi : r ≤ i.val
      · simp [QS.sX, hc, Nat.not_lt.2 hi]
      · simp [QS.sX, Ne.symm hc, hi]
  · by_cases h : r ≤ i.val ∧ j.val < r
    · rw [Fintype.sum_eq_add i j hij fun c hc => ?_]
      · simp only [QS.sX, Matrix.of_apply, if_true, one_mul, mul_one, if_neg hij, dif_pos h, Pi.add_apply, map_add, mul_add]
        exact add_comm _ _
      · by_cases hc' : r ≤ c.val
        · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hc.1), dif_neg (show ¬(r ≤ i.val ∧ c.val < r) by omega), zero_mul]
        · simp only [QS.sX, Matrix.of_apply, if_neg hc.2, dif_neg (show ¬(r ≤ c.val ∧ j.val < r) by omega), mul_zero]
    · rw [Finset.sum_eq_zero fun c _ => ?_]
      · simp [QS.sX, hij, h]
      · by_cases hc : i = c
        · subst hc; simp [QS.sX, hij, h]
        · by_cases hc' : r ≤ i.val ∧ c.val < r
          · have : c ≠ j := fun e => h ⟨hc'.1, e ▸ hc'.2⟩
            simp [QS.sX, this, Nat.not_le.2 hc'.2]
          · simp [QS.sX, hc, hc']

theorem sX_zero_eq_one : Q.sX n r 0 = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [QS.sX, h, Matrix.one_apply]

theorem tw_ne' : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have h : algebraMap k Q.x.K (2 * G.δ) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)
  rwa [map_mul, map_ofNat] at h

theorem sXm_top (P : Matrix (Fin n) (Fin n) Q.x.K) (c i : Fin n) (hc : c.val < r) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * P) c i = P c i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [QS.sX]
  · intro l _ hl
    simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hl), dif_neg (show ¬(r ≤ c.val ∧ l.val < r) by omega), zero_mul]
  · simp

theorem sXm_low (hrn : r ≤ n) (h2r : 2 * r ≤ n) (P : Matrix (Fin n) (Fin n) Q.x.K) (i c : Fin n) (hi : r ≤ i.val) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * P) i c = P i c -
      (if h : n - r + (j + r - n) ≤ i.val then 2 * Q.dv * P ⟨i.val - (n - r), by omega⟩ c else 0) := by
  rw [Matrix.mul_apply]
  by_cases h : n - r + (j + r - n) ≤ i.val
  · rw [dif_pos h]
    have hq : i ≠ ⟨i.val - (n - r), by omega⟩ := by intro e; simp only [Fin.ext_iff] at e; omega
    rw [Fintype.sum_eq_add i _ hq fun l hl => ?_]
    · have h2 : ¬ i.val - (n - r) < i.val - (n - r) := lt_irrefl _
      simp only [QS.sX, Matrix.of_apply, if_true, one_mul, if_neg hq]
      rw [dif_pos ⟨hi, by (first | omega | (simp only [Fin.val_mk] at *; omega))⟩]
      simp only [Pi.neg_apply, QS.shiftedIndicatorMatrix]
      rw [if_pos ⟨by (first | omega | (simp only [Fin.val_mk] at *; omega)), by (first | omega | (simp only [Fin.val_mk] at *; omega))⟩]
      simp only [map_neg, map_one]
      ring
    · by_cases hl' : r ≤ l.val
      · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hl.1), dif_neg (show ¬(r ≤ i.val ∧ l.val < r) by omega), zero_mul]
      · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hl.1), dif_pos (show (r ≤ i.val ∧ l.val < r) by omega),
          Pi.neg_apply, QS.shiftedIndicatorMatrix]
        rw [if_neg (fun e => hl.2 (Fin.ext (by (first | omega | (simp only [Fin.val_mk] at *; omega)))))]
        simp
  · rw [dif_neg h, sub_zero, Finset.sum_eq_single i]
    · simp [QS.sX]
    · intro l _ hl
      by_cases hl' : r ≤ l.val
      · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hl), dif_neg (show ¬(r ≤ i.val ∧ l.val < r) by omega), zero_mul]
      · simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm hl), dif_pos (show (r ≤ i.val ∧ l.val < r) by omega),
          Pi.neg_apply, QS.shiftedIndicatorMatrix]
        rw [if_neg (fun e => h (by (first | omega | (simp only [Fin.val_mk] at *; omega))))]
        simp
    · simp

end ArtinGaloisProofs.OrbitBoundedCoordinates
