import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.PartialSumAdditive
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem mul_single (A B : Matrix (Fin N) (Fin N) k) (i j l0 : Fin N) (h : ∀ l, l ≠ l0 → A i l * B l j = 0) :
    (A * B) i j = A i l0 * B l0 j := by
  rw [mul_apply, Finset.sum_eq_single l0 (fun l _ hl => h l hl) (by simp)]

theorem sC_mid (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) (l j : Fin N) (hj1 : r ≤ j.val)
    (hj2 : j.val < N - r) : sCirc c N r a l j = if l = j then 1 else 0 := by
  simp only [sCirc, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega)]
  by_cases h : l = j
  · subst h; simp [hj1, hj2]
  · simp [h]

theorem sC_zero (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) (l j : Fin N)
    (h1 : ¬ (l.val < r ∧ N - r ≤ j.val)) (h2 : ¬ (N - r ≤ l.val ∧ j.val < r)) (h3 : l ≠ j ∨ j.val < r ∨ N - r ≤ j.val) :
    sCirc c N r a l j = 0 := by
  simp only [sCirc, of_apply]
  rw [dif_neg h1, dif_neg h2, if_neg]
  rintro ⟨h4, h5, h6⟩
  rcases h3 with h3 | h3 | h3
  · exact h3 h6
  · subst h6; omega
  · subst h6; omega

theorem rankRepresentative_middle_row (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) (i l : Fin N) (hi1 : r ≤ i.val)
    (hi2 : i.val < N - r) : sCirc c N r a i l = if i = l then 1 else 0 := by
  simp only [sCirc, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega)]
  by_cases h : i = l
  · subst h; simp [hi1, hi2]
  · simp [h]

theorem ne_or_out {r : ℕ} (i l : Fin N) (hi : ¬ (r ≤ i.val ∧ i.val < N - r)) : i ≠ l ∨ l.val < r ∨ N - r ≤ l.val := by
  rcases eq_or_ne i l with h | h
  · subst h; right; omega
  · left; exact h

theorem ne_or_out' {r : ℕ} (l j : Fin N) (hj : ¬ (r ≤ j.val ∧ j.val < N - r)) : l ≠ j ∨ j.val < r ∨ N - r ≤ j.val := by
  right; omega

theorem st_comm (c : Conj F k) {r : ℕ} {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser₂ c N r w)
    (a : Matrix (Fin r) (Fin r) k) : w * sCirc c N r a = sCirc c N r a * bar c w := by
  obtain ⟨⟨hu, hc, hr⟩, hst, hfix⟩ := hw
  ext i j
  have hL : (w * sCirc c N r a) i j = if r ≤ j.val ∧ j.val < N - r then w i j else sCirc c N r a i j := by
    split_ifs with hj
    · rw [mul_single _ _ i j j (fun l hl => by rw [sC_mid c a l j hj.1 hj.2, if_neg hl, mul_zero]),
        sC_mid c a j j hj.1 hj.2, if_pos rfl, mul_one]
    · rw [mul_single _ _ i j i (fun l hl => ?_), hu.1 i, one_mul]
      by_cases hl1 : l.val < r ∧ N - r ≤ j.val
      · rw [hc i l (Ne.symm hl) hl1.1, zero_mul]
      · by_cases hl2 : N - r ≤ l.val ∧ j.val < r
        · rw [hst i l (Ne.symm hl) (Or.inr hl2.1), zero_mul]
        · rw [sC_zero c a l j hl1 hl2 (ne_or_out' l j hj), mul_zero]
  have hR : (sCirc c N r a * bar c w) i j = if r ≤ i.val ∧ i.val < N - r then w i j else sCirc c N r a i j := by
    split_ifs with hi
    · rw [mul_single _ _ i j i (fun l hl => by rw [rankRepresentative_middle_row c a i l hi.1 hi.2, if_neg (Ne.symm hl), zero_mul]),
        rankRepresentative_middle_row c a i i hi.1 hi.2, if_pos rfl, one_mul]
      exact hfix i j
    · rw [mul_single _ _ i j j (fun l hl => ?_)]
      · show sCirc c N r a i j * c.σ (w j j) = _
        rw [hu.1 j, map_one, mul_one]
      · show sCirc c N r a i l * c.σ (w l j) = 0
        by_cases hl1 : i.val < r ∧ N - r ≤ l.val
        · rw [hr l j hl hl1.2, map_zero, mul_zero]
        · by_cases hl2 : N - r ≤ i.val ∧ l.val < r
          · rw [hst l j hl (Or.inl hl2.2), map_zero, mul_zero]
          · rw [sC_zero c a i l hl1 hl2 (ne_or_out i l hi), zero_mul]
  rw [hL, hR]
  split_ifs with h1 h2 h2
  · rfl
  · have hij : i ≠ j := fun e => h2 (e ▸ h1)
    rw [sC_zero c a i j (by omega) (by omega) (Or.inl hij)]
    rcases (show i.val < r ∨ N - r ≤ i.val by omega) with h | h
    · exact hst i j hij (Or.inl h)
    · exact hr i j hij h
  · have hij : i ≠ j := fun e => h1 (e ▸ h2)
    rw [sC_zero c a i j (by omega) (by omega) (Or.inl hij)]
    rcases (show j.val < r ∨ N - r ≤ j.val by omega) with h | h
    · exact (hc i j hij h).symm
    · exact (hst i j hij (Or.inr h)).symm
  · rfl

end ArtinGaloisProofs.RankOrbits
