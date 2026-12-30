import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.ShearIncrements
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {K : Type} [Field K] (n r j : ℕ) (tw : K)
variable {n r j}

section Agree
variable {a b : FlatSectionIndex n r j → K} (H : ∀ s, ht n r j s = 0 → a s = b s)
include H

theorem flatSecondUpperEntry_congr (i c : ℕ) : FlatSecondUpperEntry n r j a i c = FlatSecondUpperEntry n r j b i c := by
  unfold FlatSecondUpperEntry baseCoordEntry; split_ifs
  · exact H _ rfl
  · rfl
theorem flatFirstColumnEntry_congr (i c : ℕ) : FlatFirstColumnEntry n r j a i c = FlatFirstColumnEntry n r j b i c := by
  unfold FlatFirstColumnEntry upperRightBlockEntry xp; split_ifs <;> first | rfl | exact H _ rfl
theorem flatSecondColumnEntry_congr (i c : ℕ) : FlatSecondColumnEntry n r j a i c = FlatSecondColumnEntry n r j b i c := by
  unfold FlatSecondColumnEntry upperRightBlockEntry xp; split_ifs <;> first | rfl | exact H _ rfl
theorem v1_eq (x : PP r K) (c : ℕ) : v1 n r j x a c = v1 n r j x b c := by
  unfold v1; simp only [flatFirstColumnEntry_congr H]
theorem v2_eq (x : PP r K) (c : ℕ) : v2 n r j x a c = v2 n r j x b c := by
  unfold v2; simp only [flatSecondColumnEntry_congr H]
theorem flatFirstUpperEntry_congr (i c : ℕ) (hic : ¬ (i ≤ j - 1 ∧ j ≤ c)) : FlatFirstUpperEntry n r j a i c = FlatFirstUpperEntry n r j b i c := by
  unfold FlatFirstUpperEntry deltaCoordEntry baseCoordEntry
  congr 1
  · split_ifs with h
    · apply H; simp only [ht]; rw [if_neg (by omega)]
    · rfl
  · split_ifs
    · exact H _ rfl
    · rfl
theorem rowCoefficient_congr (x : PP r K) (c : ℕ) (hX : c < n - r ∨ FX n r j a (j - 1) (c - (n - r)) = FX n r j b (j - 1) (c - (n - r))) :
    mm n r j tw x a c = mm n r j tw x b c := by
  unfold mm; split_ifs with h
  · rw [v2_eq H]
  · rw [hX.resolve_left h]
theorem baseCorrectionSum_congr (x : PP r K) (c : ℕ) (hm : ∀ b' : ℕ, b' < c → j ≤ b' → mm n r j tw x a b' = mm n r j tw x b b') :
    sK n r j tw x a c = sK n r j tw x b c := by
  unfold sK
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [flatSecondUpperEntry_congr H]
  split_ifs with h1
  · by_cases h2 : b'.val < c
    · rw [hm _ h2 h1]
    · rw [show FlatSecondUpperEntry n r j b b' c = 0 from baseCoordEntry_eq_zero _ _ _ (by omega), mul_zero, mul_zero]
  · rfl
theorem sY_congr_of_mm_eq (hj1 : 1 ≤ j) (x : PP r K) (c : ℕ) (hm : ∀ b' : ℕ, b' < c → j ≤ b' → mm n r j tw x a b' = mm n r j tw x b b') :
    sY n r j tw x a c = sY n r j tw x b c := by
  unfold sY
  refine Finset.sum_congr rfl fun b' _ => ?_
  split_ifs with h1
  · rw [flatFirstUpperEntry_congr H _ _ (by omega)]
    by_cases h2 : b'.val < c
    · rw [hm _ h2 h1]
    · rw [show FlatFirstUpperEntry n r j b b' c = 0 by
        unfold FlatFirstUpperEntry; rw [deltaCoordEntry_eq_zero _ _ _ (by omega), baseCoordEntry_eq_zero _ _ _ (by omega), add_zero], mul_zero, mul_zero]
  · simp
end Agree

theorem FX_congr_of_lower_height {a b : FlatSectionIndex n r j → K} (hr : r < j) (k : ℕ) (s : FlatSectionIndex n r j) (hs : k + 1 < ht n r j s)
    (H : ∀ s', ht n r j s' < ht n r j s → a s' = b s') : FX n r j a (j - 1) k = FX n r j b (j - 1) k := by
  unfold FX lowerLeftBlockEntry; split_ifs with h
  · apply H
    exact lt_of_eq_of_lt (by simp only [ht]; rw [if_pos (by omega)]) hs
  · rfl

theorem increment_eq_of_eq_on_lower_height (hr : r < j) (hj : j + r ≤ n) : ∀ (p : PP r K) (a b : FlatSectionIndex n r j → K) (s : FlatSectionIndex n r j),
    (∀ s', ht n r j s' < ht n r j s → a s' = b s') → inc n r j tw p a s = inc n r j tw p b s := by
  intro p a b s H
  rcases s with ((q | (q | q)) | q)
  · have h0 : 0 < ht n r j (.inl (.inl q)) := by simp only [ht]; split_ifs <;> omega
    have H0 : ∀ s, ht n r j s = 0 → a s = b s := fun s hs => H s (by omega)
    simp only [inc]; unfold dX
    split_ifs with hi
    · rw [flatFirstUpperEntry_congr H0 _ _ (by omega)]
    · have hq : q.1.val + r = j - 1 := by have := q.1.isLt; omega
      have hh : ht n r j (.inl (.inl q)) = q.2.val + 1 := by simp only [ht]; rw [if_pos hq]
      rw [v2_eq H0, baseCorrectionSum_congr tw H0 p _ fun b' hb' hjb => rowCoefficient_congr tw H0 p b' (by
        by_cases h : b' < n - r
        · exact .inl h
        · exact .inr (FX_congr_of_lower_height hr _ _ (by rw [hh]; omega) H))]
  · simp only [inc]; unfold shearIncrementEntry
    split_ifs with h1 h2
    · have hh : ht n r j (.inl (.inr (.inl q))) = r + 1 := by simp only [ht]; rw [if_pos (by omega)]
      have H0 : ∀ s, ht n r j s = 0 → a s = b s := fun s hs => H s (by omega)
      rw [flatFirstUpperEntry_congr H0 _ _ (by omega), v1_eq H0]
    · have hh : ht n r j (.inl (.inr (.inl q))) = r + 1 := by simp only [ht]; rw [if_pos (by omega)]
      have H0 : ∀ s, ht n r j s = 0 → a s = b s := fun s hs => H s (by omega)
      have hm : ∀ c : ℕ, c < n → mm n r j tw p a c = mm n r j tw p b c := fun c hc => rowCoefficient_congr tw H0 p c (by
        by_cases h : c < n - r
        · exact .inl h
        · exact .inr (FX_congr_of_lower_height hr _ _ (by rw [hh]; omega) H))
      have hq := q.1.2.isLt
      rw [v1_eq H0, hm _ (by omega), sY_congr_of_mm_eq tw H0 (by omega) p _ fun b' hb' _ => hm b' (by omega)]
    · rfl
  · rfl
  · rfl

end ArtinGaloisProofs.TriangularShearMeasure
