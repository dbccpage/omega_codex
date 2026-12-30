import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.ColumnUnipotent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

def zC {r m a : ℕ} (c : Fin a → Q.x.K) (z : Fin r × Fin m → Q.x.K) (p : Fin r × Fin m) : Q.x.K :=
  z p - (if h : p.1.val < a ∧ a < r then c ⟨p.1.val, h.1⟩ * z (⟨a, h.2⟩, p.2) else 0)

def newX {R r a : ℕ} (c : Fin a → Q.x.K) (X : Fin R × Fin r → Q.x.K) (p : Fin R × Fin r) : Q.x.K :=
  X p + (if p.2.val = a then ∑ k : Fin r, (if h : k.val < a then X (p.1, k) * c ⟨k.val, h⟩ else 0) else 0)

section
variable {n r a : ℕ} (ha : a < r) (hr : r ≤ n)
include ha hr

theorem upperLeftBlockEmbed_columnMatrix_apply (c : Fin a → Q.x.K) (i k : Fin n) : upperLeftBlockEmbed n (cMat Q r c) i k =
    (if i = k then 1 else 0) + (if h : i.val < a ∧ k.val = a then c ⟨i.val, h.1⟩ else 0) := by
  simp only [upperLeftBlockEmbed, cMat, of_apply]
  split_ifs <;> first | rfl | ring1 | (simp; done) | (simp only [mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def] at *); omega) | skip

theorem upperLeftBlockEmbed_columnMatrix_mul (c : Fin a → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i m : Fin n) :
    (upperLeftBlockEmbed n (cMat Q r c) * M) i m = M i m + (if h : i.val < a then c ⟨i.val, h⟩ * M ⟨a, by omega⟩ m else 0) := by
  rw [mul_apply]
  simp only [upperLeftBlockEmbed_columnMatrix_apply Q ha hr, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  by_cases hi : i.val < a
  · rw [dif_pos hi, Finset.sum_eq_single ⟨a, by omega⟩]
    · rw [dif_pos ⟨hi, rfl⟩]
    · intro b _ hb; rw [dif_neg (fun h => hb (Fin.ext h.2)), zero_mul]
    · simp
  · rw [dif_neg hi]; exact Finset.sum_eq_zero fun b _ => by rw [dif_neg (fun h => hi h.1), zero_mul]

theorem mul_upperLeftBlockEmbed_columnMatrix (c : Fin a → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i m : Fin n) :
    (M * upperLeftBlockEmbed n (cMat Q r c)) i m = M i m + (if m.val = a then
      ∑ k : Fin n, (if h : k.val < a then M i k * c ⟨k.val, h⟩ else 0) else 0) := by
  rw [mul_apply]
  simp only [upperLeftBlockEmbed_columnMatrix_apply Q ha hr, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  by_cases hm : m.val = a
  · rw [if_pos hm]; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < a
    · rw [dif_pos ⟨hk, hm⟩, dif_pos hk]
    · rw [dif_neg (fun h => hk h.1), dif_neg hk, mul_zero]
  · rw [if_neg hm]; exact Finset.sum_eq_zero fun k _ => by rw [dif_neg (fun h => hm h.2), mul_zero]

theorem upperLeftBlockEmbed_columnMatrix_mul_neg (c c' : Fin a → Q.x.K) (hc : ∀ i, c i + c' i = 0) :
    upperLeftBlockEmbed n (cMat Q r c) * upperLeftBlockEmbed n (cMat Q r c') = 1 := by
  refine Matrix.ext fun i m => ?_
  rw [upperLeftBlockEmbed_columnMatrix_mul Q ha hr, upperLeftBlockEmbed_columnMatrix_apply Q ha hr, upperLeftBlockEmbed_columnMatrix_apply Q ha hr, one_apply]
  by_cases hi : i.val < a
  · by_cases hm : m.val = a
    · have him : i ≠ m := fun e => by rw [← e] at hm; omega
      rw [if_neg him, dif_pos ⟨hi, hm⟩, dif_pos hi, if_pos (Fin.ext hm.symm),
        dif_neg (fun h => absurd h.1 (lt_irrefl _))]
      have := hc ⟨i.val, hi⟩
      linear_combination this
    · rw [dif_neg (fun h => hm h.2), dif_pos hi, if_neg (show ¬ ((⟨a, by omega⟩ : Fin n) = m) from fun e => hm (by rw [← e])), dif_neg (fun h => hm h.2)]
      simp
  · rw [dif_neg hi, dif_neg (fun h => hi h.1)]; simp

end

section
variable {n r j a : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r) (ha : a + n = j + r)
include h1 h2 h3 h4 h5 ha

theorem nv_mul_nv_eq_one_of_add_eq_zero (v w : Fin r → Q.x.K) (hvw : ∀ i, v i + w i = 0) : nv Q n r j v * nv Q n r j w = 1 := by
  refine Matrix.ext fun i m => ?_
  rw [columnUnipotent_mul_apply Q h1 h2 h3 h4 h5, one_apply]
  simp only [nv, of_apply]
  split_ifs <;> first | (simp; done) | (linear_combination hvw ⟨i.val, by omega⟩) | (simp; linear_combination hvw ⟨i.val, by omega⟩) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)

theorem upperRightUnipotent_apply (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (i m : Fin n) : Q.nZS n r (j - 1) z i m =
    if i = m then 1 else if h : i.val < r ∧ j ≤ m.val then z (⟨i.val, h.1⟩, ⟨m.val - j, by omega⟩) else 0 := by
  simp only [QS.nZS, of_apply]
  split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)

theorem upperRightUnipotent_mul (w z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Q.nZS n r (j - 1) w * Q.nZS n r (j - 1) z = Q.nZS n r (j - 1) (fun p => w p + z p) := by
  refine Matrix.ext fun i m => ?_
  rw [mul_upperRightUnipotent_apply Q h1 h2 h3 h4 h5]
  simp only [upperRightUnipotent_apply Q h1 h2 h3 h4 h5 ha]
  by_cases hm : j ≤ m.val
  · rw [dif_pos hm]
    by_cases hi : i.val < r
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)
      · intro b _ hb
        split_ifs <;> first | (simp; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (exfalso; apply hb; ext; simp only [Fin.ext_iff, Fin.coe_castLE] at *; omega)
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)
      · intro b _
        split_ifs <;> first | (simp; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)
  · rw [dif_neg hm]
    split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)

theorem M3 (c : Fin a → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) * upperLeftBlockEmbed n (cMat Q r c) = upperLeftBlockEmbed n (cMat Q r c) * Q.splitBlockSectionMatrix n r j (newX Q c X) yd yk (fun _ => 0) := by
  refine Matrix.ext fun i m => ?_
  rw [mul_upperLeftBlockEmbed_columnMatrix Q (by omega) (by omega), upperLeftBlockEmbed_columnMatrix_mul Q (by omega) (by omega)]
  rw [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ ⟨a, by omega⟩ m (by simp only; omega)]
  by_cases hi : i.val < r
  · rw [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi, splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 _ _ _ _ _ hi]
    have hs : (∑ k : Fin n, if h : k.val < a then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i k * c ⟨k.val, h⟩ else 0) =
        if h : i.val < a then c ⟨i.val, h⟩ else 0 := by
      rw [Finset.sum_congr rfl fun k _ => by rw [splitBlockSectionMatrix_top Q h1 h2 h3 h4 h5 X yd yk i k hi]]
      by_cases hia : i.val < a
      · rw [dif_pos hia, Finset.sum_eq_single i]
        · rw [dif_pos hia, if_pos rfl, one_mul]
        · intro b _ hb; split_ifs <;> first | (simp; done) | (exfalso; exact hb (Eq.symm ‹_›)) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)
        · simp
      · rw [dif_neg hia]; refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h6 h7 <;> first | (simp; done) | (exfalso; rw [← h7] at h6; omega) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)
    rw [hs]
    split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)
  · rw [dif_neg (by omega : ¬ i.val < a), add_zero]
    by_cases hm : m.val < r
    · rw [splitBlockSectionMatrix_left Q h1 h2 h3 h4 h5 _ _ _ _ _ (by omega) hm, splitBlockSectionMatrix_left Q h1 h2 h3 h4 h5 _ _ _ _ _ (by omega) hm]
      by_cases hij : i.val < j
      · rw [dif_pos hij, dif_pos hij, newX]
        congr 1
        by_cases hma : m.val = a
        · rw [if_pos hma, if_pos hma, sum_lt (n := n) (r := r) (by omega)]
          · refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k.val < a
            · rw [dif_pos (by simpa using hk), dif_pos hk, splitBlockSectionMatrix_left Q h1 h2 h3 h4 h5 _ _ _ _ _ (by omega)
                (by simp only [Fin.coe_castLE]; exact k.2), dif_pos hij]; rfl
            · rw [dif_neg (by simpa using hk), dif_neg hk]
          · intro k hk; rw [dif_neg (by omega)]
        · rw [if_neg hma, if_neg hma]
      · rw [dif_neg hij, dif_neg hij, zero_add]
        split_ifs
        · refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · rw [splitBlockSectionMatrix_left Q h1 h2 h3 h4 h5 _ _ _ _ _ (by omega) (by omega), dif_neg hij, zero_mul]
          · rfl
        · rfl
    · rw [if_neg (by omega), add_zero]
      simp only [QS.splitBlockSectionMatrix, of_apply]
      split_ifs <;> first | rfl | ring1 | (simp; done) | (simp only [mul_zero, zero_mul, add_zero, zero_add, sub_add_cancel]; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def] at *); omega) | skip

theorem M4 (c : Fin a → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Q.nZS n r (j - 1) z * upperLeftBlockEmbed n (cMat Q r c) = upperLeftBlockEmbed n (cMat Q r c) * Q.nZS n r (j - 1) (zC Q c z) := by
  refine Matrix.ext fun i m => ?_
  rw [mul_upperLeftBlockEmbed_columnMatrix Q (by omega) (by omega), upperLeftBlockEmbed_columnMatrix_mul Q (by omega) (by omega)]
  simp only [upperRightUnipotent_apply Q h1 h2 h3 h4 h5 ha, zC]
  have hs : (∑ k : Fin n, if h : k.val < a then (if i = k then (1 : Q.x.K) else if h' : i.val < r ∧ j ≤ k.val then
      z (⟨i.val, h'.1⟩, ⟨k.val - j, by omega⟩) else 0) * c ⟨k.val, h⟩ else 0) =
      if h : i.val < a then c ⟨i.val, h⟩ else 0 := by
    by_cases hia : i.val < a
    · rw [dif_pos hia, Finset.sum_eq_single i]
      · rw [dif_pos hia, if_pos rfl, one_mul]
      · intro b _ hb; split_ifs <;> first | (simp; done) | (exfalso; exact hb (Eq.symm ‹_›)) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)
      · simp
    · rw [dif_neg hia]; refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h6 h7 h8 <;> first | (simp; done) | (exfalso; rw [← h7] at h6; omega) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done)
  rw [hs]
  split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (simp_all [Fin.ext_iff]; done) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1)
end
end ArtinGaloisProofs.ColumnMove
