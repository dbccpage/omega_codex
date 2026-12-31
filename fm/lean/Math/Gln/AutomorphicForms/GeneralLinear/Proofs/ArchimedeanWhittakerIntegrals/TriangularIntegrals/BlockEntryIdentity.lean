import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.DiagonalEntryIdentities

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma zN_zc_eq_mul_YN (h : r + 1 < n) (t : 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜) (i : ℕ) : zN (zc h t Y') i = t * ExtendedMatrixEntry Y' i (n - r - 2) := by
  unfold zN ExtendedMatrixEntry
  by_cases hi : i < r
  · rw [dif_pos hi, dif_pos ⟨hi, by omega⟩]; rfl
  · rw [dif_neg hi, dif_neg (fun hh => hi hh.1), mul_zero]

lemma block_entry_eq_ite_zN_YN (h : r + 1 < n) (y : Fin (n - 2 - r) → 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜) (i j : ℕ) :
    ExtendedMatrixEntry (yy h y Y') i j = if i < r + 1 ∧ j < n - (r + 1) - 1 then
      (if i = 0 then zN y j else ExtendedMatrixEntry Y' (i - 1) j + ExtendedMatrixEntry Y' (i - 1) (n - r - 2) * zN y j) else 0 := by
  unfold ExtendedMatrixEntry
  by_cases hi : i < r + 1 ∧ j < n - (r + 1) - 1
  · rw [dif_pos hi, if_pos hi]
    simp only [yy, zN]
    by_cases h0 : i = 0
    · rw [dif_pos h0, if_pos h0, dif_pos (by omega)]
    · rw [dif_neg h0, if_neg h0, dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  · rw [dif_neg hi, if_neg hi]

lemma blockEntry_of_lt_of_lt (G Y : ℕ → ℕ → 𝕜) {r a b : ℕ} (ha : a < r) (hb : b < r) : hYF r G Y a b = G a b := by rw [hYF, if_pos ha, if_pos hb]
lemma blockEntry_of_lt_of_gt (G Y : ℕ → ℕ → 𝕜) {r a b : ℕ} (c : ℕ) (ha : a < r) (hb : r < b) (hc : c = b - r - 1) : hYF r G Y a b = Y a c := by
  rw [hYF, if_pos ha, if_neg (by omega), if_pos hb, hc]
lemma blockEntry_of_lt_of_eq (G Y : ℕ → ℕ → 𝕜) {r a b : ℕ} (ha : a < r) (hb : b = r) : hYF r G Y a b = 0 := by
  rw [hYF, if_pos ha, if_neg (by omega), if_neg (by omega)]
lemma blockEntry_of_le (G Y : ℕ → ℕ → 𝕜) {r a b : ℕ} (ha : r ≤ a) : hYF r G Y a b = if a = b then 1 else 0 := by rw [hYF, if_neg (by omega)]
lemma rowEntry_zero_of_lt (t : 𝕜) (Y : ℕ → 𝕜) {j b : ℕ} (h0 : b ≠ 0) (hb : b < j + 2) : ujF j t Y 0 b = 0 := by
  rw [ujF, if_pos rfl, if_neg h0, if_neg (by omega)]
lemma rowEntry_zero_of_le (t : 𝕜) (Y : ℕ → 𝕜) {j b : ℕ} (hb : j + 2 ≤ b) : ujF j t Y 0 b = Y (b - (j + 2)) := by
  rw [ujF, if_pos rfl, if_neg (by omega), if_pos hb]

lemma n3 (h : r + 1 < n) (t : 𝕜) (b' : Tri r → 𝕜) (y : Fin (n - 2 - r) → 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜) (a b : ℕ) (ha : a < n) (hb : b < n) :
    hYF r (fun a c => bN b' c a) (ExtendedMatrixEntry Y') (pr n a) (pr n 0) * ujF r t (zN y) 0 b + (if b = 0 then 0 else hYF r (fun a c => bN b' c a) (ExtendedMatrixEntry Y') (pr n a) (pr n b))
      = hYF (r + 1) (fun a c => bN (jt t (zc h t Y') b') c a) (ExtendedMatrixEntry (yy h y Y')) a b := by
  have e1 : n - 1 - r - 1 = n - r - 2 := by omega
  have e3 : b - (r + 1) - 1 = b - (r + 2) := by omega
  have p0 : pr n 0 = n - 1 := by simp [pr]
  rw [p0]
  by_cases b0 : b = 0
  · subst b0
    rw [if_pos rfl, add_zero]
    by_cases a0 : a = 0
    · subst a0
      rw [p0]
      simp only [hYF, ujF, bN_jt_eq_ite, ↓reduceIte]
      split_ifs <;> first | omega | simp
    · have pa : pr n a = a - 1 := by simp [pr, a0]
      rw [pa]
      simp only [hYF, ujF, bN_jt_eq_ite, zN_zc_eq_mul_YN, ↓reduceIte, e1]
      split_ifs <;> first | omega | simp | ring
  · have pb : pr n b = b - 1 := by simp [pr, b0]
    have e2 : b - 1 - r - 1 = b - (r + 2) := by omega
    rw [if_neg b0, pb]
    by_cases a0 : a = 0
    · subst a0
      rw [p0]
      simp only [hYF, ujF, bN_jt_eq_ite, block_entry_eq_ite_zN_YN, ↓reduceIte, e3]
      split_ifs <;> first | omega | simp
    · have pa : pr n a = a - 1 := by simp [pr, a0]
      rw [pa]
      by_cases ar : r < a
      · rw [blockEntry_of_le _ _ (by omega), blockEntry_of_le _ _ (by omega), blockEntry_of_le _ _ (by omega), if_neg (by omega), zero_mul, zero_add]
        split_ifs <;> first | rfl | omega
      · rw [blockEntry_of_lt_of_gt _ _ (n - r - 2) (by omega) (by omega) (by omega)]
        rcases lt_trichotomy b (r + 1) with hb1 | hb1 | hb1
        · rw [rowEntry_zero_of_lt _ _ b0 (by omega), mul_zero, zero_add, blockEntry_of_lt_of_lt _ _ (by omega) (by omega), blockEntry_of_lt_of_lt _ _ (by omega) (by omega), bN_jt_eq_ite, if_neg b0]
          by_cases hba : b ≤ a
          · rw [if_pos ⟨hba, by omega⟩]
          · rw [if_neg (fun hh => hba hh.1), bN_eq_zero_of_not_le_lt _ _ _ (by omega)]
        · rw [rowEntry_zero_of_lt _ _ b0 (by omega), mul_zero, zero_add, blockEntry_of_lt_of_eq _ _ (by omega) (by omega), blockEntry_of_lt_of_eq _ _ (by omega) hb1]
        · rw [rowEntry_zero_of_le _ _ (by omega), blockEntry_of_lt_of_gt _ _ (b - (r + 2)) (by omega) (by omega) (by omega),
            blockEntry_of_lt_of_gt _ _ (b - (r + 2)) (by omega) (by omega) (by omega), block_entry_eq_ite_zN_YN, if_pos ⟨by omega, by omega⟩, if_neg a0]
          ring

end GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
