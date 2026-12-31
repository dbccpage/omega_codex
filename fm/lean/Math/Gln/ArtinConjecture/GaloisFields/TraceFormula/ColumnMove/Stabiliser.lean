import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.RowConjugation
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

theorem upperLeftBlockEmbed_self {r : ℕ} (M : Matrix (Fin r) (Fin r) Q.x.K) : upperLeftBlockEmbed r M = M := by
  refine Matrix.ext fun i m => ?_
  simp only [upperLeftBlockEmbed, of_apply]; rw [dif_pos ⟨i.2, m.2⟩]

theorem upperLeftBlockEmbed_mul₃ {n r : ℕ} (hr : r ≤ n) (A B : Matrix (Fin r) (Fin r) Q.x.K) : upperLeftBlockEmbed n (A * B) = upperLeftBlockEmbed n A * upperLeftBlockEmbed n B := by
  refine Matrix.ext fun i m => ?_
  rw [mul_apply]
  by_cases hi : i.val < r
  · by_cases hm : m.val < r
    · simp only [upperLeftBlockEmbed, of_apply]; rw [dif_pos ⟨hi, hm⟩, mul_apply, sum_lt (n := n) (r := r) hr]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos ⟨hi, k.2⟩, dif_pos ⟨k.2, hm⟩]; rfl
      · intro k hk; rw [dif_neg (fun h => by omega), if_neg (fun e => by rw [← e] at hk; omega), zero_mul]
    · simp only [upperLeftBlockEmbed, of_apply]; rw [dif_neg (fun h => hm h.2), if_neg (fun e => by rw [← e] at hm; omega)]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1) | (simp_all [Fin.ext_iff]; done)
  · simp only [upperLeftBlockEmbed, of_apply]; rw [dif_neg (fun h => hi h.1), Finset.sum_eq_single i]
    · rw [dif_neg (fun h => hi h.1), if_pos rfl, one_mul]; split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1) | (simp_all [Fin.ext_iff]; done)
    · intro b _ hb; rw [dif_neg (fun h => hi h.1), if_neg (Ne.symm hb), zero_mul]
    · simp

theorem M2 {a b r : ℕ} (hab : a + 1 = b) (hbr : b ≤ r) (U : QL.Tri a → Q.x.K) (c : Fin a → Q.x.K) :
    Q.upperLeftEmbedSplit b r (Q.uT (extendByColumn Q hab U c)) = cMat Q r c * Q.upperLeftEmbedSplit b r (Q.uT (extendByZeroColumn Q hab U)) := by
  rw [← upperLeftBlockEmbed_self Q (cMat Q r c)]
  refine Matrix.ext fun i m => ?_
  rw [upperLeftBlockEmbed_columnMatrix_mul Q (by omega) le_rfl]
  simp only [QS.upperLeftEmbedSplit, QS.uT, extendByColumn, extendByZeroColumn, of_apply]
  split_ifs <;> first | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1) | (simp_all [Fin.ext_iff]; done)

section
variable {n r j a : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r) (ha : a + n = j + r)
include h1 h2 h3 h4 h5 ha

theorem mul_columnUnipotent_apply (v : Fin r → Q.x.K) (M : Matrix (Fin n) (Fin n) Q.x.K) (i m : Fin n) :
    (M * nv Q n r j v) i m = M i m + (if m.val = j then ∑ k : Fin r, M i (Fin.castLE (by omega) k) * v k else 0) := by
  rw [mul_apply]
  have e : ∀ x : Fin n, M i x * nv Q n r j v x m = (if x = m then M i m else 0) +
      (if h : x.val < r ∧ m.val = j then M i x * v ⟨x.val, h.1⟩ else 0) := by
    intro x
    simp only [nv, of_apply]
    by_cases hx : x = m
    · subst hx; simp only [if_true, mul_one]; rw [dif_neg (by omega), add_zero]
    · rw [if_neg hx, if_neg hx, zero_add]
      by_cases hc : x.val < r ∧ m.val = j
      · rw [dif_pos hc, dif_pos hc]
      · rw [dif_neg hc, dif_neg hc, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m]
  simp only [Finset.mem_univ, if_true]
  congr 1
  by_cases hm : m.val = j
  · rw [if_pos hm, sum_lt (n := n) (r := r) (by omega)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [dif_pos ⟨k.2, hm⟩]; rfl
    · intro k hk; rw [dif_neg (by omega)]
  · rw [if_neg hm]; exact Finset.sum_eq_zero fun x _ => by rw [dif_neg (by omega)]

theorem s_apply (i m : Fin n) : Q.sX n r (Q.shiftedIndicatorMatrix n r j) i m =
    if i = m then 1 else if i.val = m.val + (n - r) ∧ a ≤ m.val ∧ m.val < r then 2 * Q.dv else 0 := by
  simp only [QS.sX, QS.shiftedIndicatorMatrix, of_apply]
  split_ifs <;> first | (simp; done) | rfl | (simp; done) | ring1 | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | (congr 1; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try simp only [Fin.val_mk]) <;> omega) | (simp; ring1) | (simp_all [Fin.ext_iff]; done)

theorem M7 (c : Fin a → Q.x.K) :
    upperLeftBlockEmbed n (cMat Q r c) * nv Q n r j (fun i => -cHat Q r c i) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) =
      Q.sX n r (Q.shiftedIndicatorMatrix n r j) * nv Q n r j (fun i => -cHat Q r c i) := by
  have hd := ArtinGaloisProofs.a5x_xs2.tw_ne Q
  refine Matrix.ext fun i m => ?_
  rw [Matrix.mul_assoc, upperLeftBlockEmbed_columnMatrix_mul Q (by omega) (by omega), columnUnipotent_mul_apply Q h1 h2 h3 h4 h5, columnUnipotent_mul_apply Q h1 h2 h3 h4 h5,
    mul_columnUnipotent_apply Q h1 h2 h3 h4 h5 ha]
  have hsa : Q.sX n r (Q.shiftedIndicatorMatrix n r j) ⟨a, by omega⟩ m = if m.val = a then 1 else 0 := by
    rw [s_apply Q h1 h2 h3 h4 h5 ha]
    by_cases hm : m.val = a
    · rw [if_pos (Fin.ext hm.symm), if_pos hm]
    · rw [if_neg (fun e => hm (by rw [← e])), if_neg hm, if_neg (by simp only; omega)]
  have hsj : Q.sX n r (Q.shiftedIndicatorMatrix n r j) ⟨j, h4⟩ m = (if m.val = j then 1 else 0) + (if m.val = a then 2 * Q.dv else 0) := by
    rw [s_apply Q h1 h2 h3 h4 h5 ha]
    by_cases hm : m.val = j
    · rw [if_pos (Fin.ext hm.symm), if_pos hm, if_neg (by omega), add_zero]
    · rw [if_neg (fun e => hm (by rw [← e])), if_neg hm, zero_add]
      by_cases hma : m.val = a
      · rw [if_pos ⟨by simp only; omega, by omega, by omega⟩, if_pos hma]
      · rw [if_neg (fun h => hma (by simp only at h; omega)), if_neg hma]
  have hsum : (∑ k : Fin r, Q.sX n r (Q.shiftedIndicatorMatrix n r j) i (Fin.castLE (by omega) k) * -cHat Q r c k) =
      if h : i.val < r then -cHat Q r c ⟨i.val, h⟩ else 0 := by
    have e : ∀ k : Fin r, Q.sX n r (Q.shiftedIndicatorMatrix n r j) i (Fin.castLE (by omega) k) * -cHat Q r c k =
        if i.val = k.val then -cHat Q r c k else 0 := by
      intro k
      rw [s_apply Q h1 h2 h3 h4 h5 ha]
      by_cases hik : i.val = k.val
      · rw [if_pos (Fin.ext (by simp only [Fin.val_castLE]; exact hik)), if_pos hik, one_mul]
      · rw [if_neg (fun e => hik (by rw [e]; simp only [Fin.val_castLE])), if_neg hik]
        by_cases hk : i.val = k.val + (n - r) ∧ a ≤ k.val ∧ k.val < r
        · rw [if_pos (by simp only [Fin.val_castLE]; exact hk)]
          simp only [cHat]; rw [dif_neg (by omega)]; simp
        · rw [if_neg (by simp only [Fin.val_castLE]; exact hk), zero_mul]
    rw [Finset.sum_congr rfl fun k _ => e k]
    by_cases hi : i.val < r
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩, if_pos rfl, dif_pos hi]
      · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e.symm))]
      · simp
    · rw [dif_neg hi]; exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega)]
  have hwa : ∀ h : a < r, cHat Q r c ⟨a, h⟩ = 0 := fun h => by simp only [cHat]; rw [dif_neg (lt_irrefl _)]
  simp only [hsa, hsj, hsum, hwa, neg_zero, zero_mul, add_zero, dite_eq_ite, ite_self]
  rw [add_assoc]; congr 1
  by_cases hi : i.val < r
  · by_cases hma : m.val = a
    · have hmj : ¬ m.val = j := by omega
      simp only [hma, hmj, if_true, if_false, dif_pos hi, zero_add]
      by_cases hia : i.val < a
      · have haj : ¬ a = j := by omega
        have hdv : Q.dv ≠ 0 := right_ne_zero_of_mul hd
        simp only [dif_pos hia, cHat, mul_one, haj, if_false, add_zero, mul_zero]; field_simp; ring
      · simp only [dif_neg hia, cHat, add_zero, dif_neg hia]; simp
    · simp only [hma, if_false, add_zero, mul_zero]
      split_ifs <;> simp
  · have hia : ¬ i.val < a := by omega
    simp only [dif_neg hi, dif_neg hia, add_zero]
    split_ifs <;> simp

end
end ArtinGaloisProofs.ColumnMove
