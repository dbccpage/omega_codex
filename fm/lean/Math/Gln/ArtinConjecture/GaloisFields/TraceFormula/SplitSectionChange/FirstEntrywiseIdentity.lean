import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.HeightDependence
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {K : Type} [Field K] {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n) (tw : K) (x : PP r K) (a : FlatSectionIndex n r j → K)

theorem flatFirstUpperEntry_eq_zero {i c : ℕ} (h : ¬ (r ≤ i ∧ i < c ∧ c < n)) : FlatFirstUpperEntry n r j a i c = 0 := by
  unfold FlatFirstUpperEntry; rw [deltaCoordEntry_eq_zero _ _ _ (by tauto), baseCoordEntry_eq_zero _ _ _ (by tauto), add_zero]
theorem FX_eq_zero_of_not_mem_range {i k : ℕ} (h : ¬ (r ≤ i ∧ i < j ∧ k < r)) : FX n r j a i k = 0 := lowerLeftBlockEntry_eq_zero _ _ _ h
theorem flatFirstColumnEntry_eq_zero {i c : ℕ} (h : ¬ (i < r ∧ j ≤ c)) : FlatFirstColumnEntry n r j a i c = 0 := by
  unfold FlatFirstColumnEntry xp upperRightBlockEntry; split_ifs <;> first | rfl | (exfalso; omega)
theorem flatSecondColumnEntry_eq_zero {i c : ℕ} (h : ¬ (i < r ∧ j ≤ c)) : FlatSecondColumnEntry n r j a i c = 0 := by
  unfold FlatSecondColumnEntry xp upperRightBlockEntry; split_ifs <;> first | rfl | (exfalso; omega)
include hj in
theorem flatSecondUpperEntry_eq_zero {i c : ℕ} (h : ¬ (j ≤ i ∧ i < c ∧ c < n ∧ n - r ≤ c)) : FlatSecondUpperEntry n r j a i c = 0 := by
  unfold FlatSecondUpperEntry; exact baseCoordEntry_eq_zero _ _ _ (by omega)
theorem xp_eq_zero_of_not_lt {v : Fin r → K} {b : ℕ} (h : ¬ b < r) : xp v b = 0 := dif_neg h

theorem v1_z {c : ℕ} (h : c < j) : v1 n r j x a c = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [flatFirstColumnEntry_eq_zero a (by omega), mul_zero]
theorem v2_z {c : ℕ} (h : c < j) : v2 n r j x a c = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [flatSecondColumnEntry_eq_zero a (by omega), mul_zero]
theorem sY_eq_zero_of_lt_succ {c : ℕ} (h : c < j + 1) : sY n r j tw x a c = 0 :=
  Finset.sum_eq_zero fun b _ => by split_ifs <;> [rw [flatFirstUpperEntry_eq_zero a (by omega), mul_zero]; rw [zero_mul]]

def Y1' (i c : ℕ) : K := if r ≤ i ∧ i < c ∧ c < n then FlatFirstUpperEntry n r j a i c + shearIncrementEntry n r j tw x a i c else 0
def X' (i k : ℕ) : K := if r ≤ i ∧ i < j - 1 ∧ k < r then FX n r j a i k + dX n r j tw x a i k else 0
def g1E (i c : ℕ) : K := (if i = c then 1 else 0) + FlatFirstUpperEntry n r j a i c + FX n r j a i c + FlatFirstColumnEntry n r j a i c +
  ∑ e : Fin n, FX n r j a i e * FlatFirstColumnEntry n r j a e c
def h1E (i c : ℕ) : K := (if i = c then 1 else 0) + Y1' tw x a i c + X' tw x a i c + FlatFirstColumnEntry n r j a i c +
  ∑ e : Fin n, X' tw x a i e * FlatFirstColumnEntry n r j a e c +
  ((if i = j - 1 then 1 else 0) + (if r ≤ i ∧ i < j - 1 then FlatFirstUpperEntry n r j a i (j - 1) else 0)) * xp x.1 c
def mt1 (c : ℕ) : K := if c < r then xp x.1 c - FX n r j a (j - 1) c else if j ≤ c then mm n r j tw x a c else 0

include hr in
theorem pt1 (b c : ℕ) : mt1 tw x a b * g1E a b c = (if b = c then mt1 tw x a b else 0) +
    (if j ≤ b then mm n r j tw x a b else 0) * FlatFirstUpperEntry n r j a b c +
    (xp x.1 b * FlatFirstColumnEntry n r j a b c - FX n r j a (j - 1) b * FlatFirstColumnEntry n r j a b c) := by
  unfold g1E mt1
  by_cases h1 : b < r
  · have e1 : FlatFirstUpperEntry n r j a b c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
    have e2 : FX n r j a b c = 0 := FX_eq_zero_of_not_mem_range a (by omega)
    have e3 : (∑ e : Fin n, FX n r j a b e * FlatFirstColumnEntry n r j a e c) = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [FX_eq_zero_of_not_mem_range a (i := b) (k := e) (by omega), zero_mul]
    have e4 : ¬ j ≤ b := by omega
    simp only [if_pos h1, e1, e2, e3, if_neg e4]
    split_ifs <;> ring
  · have e1 : FlatFirstColumnEntry n r j a b c = 0 := flatFirstColumnEntry_eq_zero a (by omega)
    have e2 : xp x.1 b = 0 := xp_eq_zero_of_not_lt (by omega)
    simp only [if_neg h1, e1, e2]
    by_cases h2 : j ≤ b
    · have e3 : FX n r j a b c = 0 := FX_eq_zero_of_not_mem_range a (by omega)
      have e5 : (∑ e : Fin n, FX n r j a b e * FlatFirstColumnEntry n r j a e c) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [FX_eq_zero_of_not_mem_range a (i := b) (k := e) (by omega), zero_mul]
      simp only [if_pos h2, e3, e5]
      split_ifs <;> ring
    · simp only [if_neg h2]
      split_ifs <;> ring

include hr in
theorem sum_row_mul_firstSectionEntry (c : ℕ) (hc : c < n) : ∑ b : Fin n, mt1 tw x a b * g1E a b c =
    mt1 tw x a c + sY n r j tw x a c + v1 n r j x a c - ∑ b : Fin n, FX n r j a (j - 1) b * FlatFirstColumnEntry n r j a b c := by
  simp only [pt1 hr tw x a, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e : (∑ b : Fin n, if (b : ℕ) = c then mt1 tw x a b else 0) = mt1 tw x a c := by
    rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => if_neg fun h => hb (Fin.ext h)) (by simp)]
    simp
  rw [e]
  unfold sY v1
  ring

include hr in
theorem sum_mul_flatFirstColumnEntry_eq_sub (i c : ℕ) (hi : r ≤ i ∧ i < j - 1) :
    ∑ e : Fin n, X' tw x a i e * FlatFirstColumnEntry n r j a e c =
      ∑ e : Fin n, FX n r j a i e * FlatFirstColumnEntry n r j a e c - FlatFirstUpperEntry n r j a i (j - 1) * v1 n r j x a c := by
  unfold v1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (e : ℕ) < r
  · unfold X' dX
    rw [if_pos ⟨hi.1, hi.2, he⟩, if_pos hi.2]
    ring
  · rw [flatFirstColumnEntry_eq_zero a (i := e) (c := c) (by omega)]
    ring

include hr hj in
theorem core1 (i c : ℕ) (hc : c < n) :
    h1E tw x a i c = g1E a i c + (if i = j - 1 then ∑ b : Fin n, mt1 tw x a b * g1E a b c else 0) := by
  by_cases hij : i = j - 1
  · subst hij
    rw [if_pos rfl, sum_row_mul_firstSectionEntry hr tw x a c hc]
    have hX0 : ∀ e : ℕ, X' tw x a (j - 1) e = 0 := fun e => if_neg (by omega)
    have e1 : FlatFirstColumnEntry n r j a (j - 1) c = 0 := flatFirstColumnEntry_eq_zero a (by omega)
    simp only [h1E, g1E, hX0, zero_mul, Finset.sum_const_zero, add_zero, e1]
    unfold Y1' mt1 shearIncrementEntry
    rcases lt_or_ge c r with hc1 | hc1
    · have f1 : FlatFirstUpperEntry n r j a (j - 1) c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
      have f2 : sY n r j tw x a c = 0 := sY_eq_zero_of_lt_succ tw x a (by omega)
      have f3 : v1 n r j x a c = 0 := v1_z x a (by omega)
      simp only [f1, f2, f3]
      split_ifs <;> (try (exfalso; omega)) <;> ring
    · rcases lt_or_ge c j with hc2 | hc2
      · have f1 : FlatFirstUpperEntry n r j a (j - 1) c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
        have f2 : sY n r j tw x a c = 0 := sY_eq_zero_of_lt_succ tw x a (by omega)
        have f3 : v1 n r j x a c = 0 := v1_z x a (by omega)
        have f4 : FX n r j a (j - 1) c = 0 := FX_eq_zero_of_not_mem_range a (by omega)
        have f5 : xp x.1 c = 0 := xp_eq_zero_of_not_lt (by omega)
        simp only [f1, f2, f3, f4, f5]
        split_ifs <;> (try (exfalso; omega)) <;> ring
      · have f4 : FX n r j a (j - 1) c = 0 := FX_eq_zero_of_not_mem_range a (by omega)
        have f5 : xp x.1 c = 0 := xp_eq_zero_of_not_lt (by omega)
        simp only [f4, f5, true_and]
        split_ifs <;> (try (exfalso; omega)) <;> ring
  · rw [if_neg hij, add_zero]
    rcases lt_or_ge i r with hi1 | hi1
    · have hX0 : ∀ e : ℕ, X' tw x a i e = 0 := fun e => if_neg (by omega)
      have hF0 : ∀ e : ℕ, FX n r j a i e = 0 := fun e => FX_eq_zero_of_not_mem_range a (by omega)
      have f1 : FlatFirstUpperEntry n r j a i c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
      simp only [h1E, g1E, hX0, hF0, f1, zero_mul, Finset.sum_const_zero, add_zero]
      unfold Y1'
      split_ifs <;> (try (exfalso; omega)) <;> ring
    · rcases lt_or_ge i (j - 1) with hi2 | hi2
      · have f0 : FlatFirstColumnEntry n r j a i c = 0 := flatFirstColumnEntry_eq_zero a (by omega)
        simp only [h1E, g1E, sum_mul_flatFirstColumnEntry_eq_sub hr tw x a i c ⟨hi1, hi2⟩, f0]
        unfold Y1' X' shearIncrementEntry dX
        rcases lt_or_ge c r with hc1 | hc1
        · have f1 : FlatFirstUpperEntry n r j a i c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
          have f3 : v1 n r j x a c = 0 := v1_z x a (by omega)
          simp only [f1, f3]
          split_ifs <;> (try (exfalso; omega)) <;> ring
        · have f4 : FX n r j a i c = 0 := FX_eq_zero_of_not_mem_range a (by omega)
          have f5 : xp x.1 c = 0 := xp_eq_zero_of_not_lt (by omega)
          simp only [f4, f5]
          rcases lt_or_ge c j with hc2 | hc2
          · have f3 : v1 n r j x a c = 0 := v1_z x a (by omega)
            simp only [f3]
            by_cases h3 : i < c
            · split_ifs <;> (try (exfalso; omega)) <;> ring
            · have f1 : FlatFirstUpperEntry n r j a i c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
              simp only [f1]
              split_ifs <;> (try (exfalso; omega)) <;> ring
          · split_ifs <;> (try (exfalso; omega)) <;> ring
      · have hX0 : ∀ e : ℕ, X' tw x a i e = 0 := fun e => if_neg (by omega)
        have hF0 : ∀ e : ℕ, FX n r j a i e = 0 := fun e => FX_eq_zero_of_not_mem_range a (by omega)
        have f0 : FlatFirstColumnEntry n r j a i c = 0 := flatFirstColumnEntry_eq_zero a (by omega)
        simp only [h1E, g1E, hX0, hF0, f0, zero_mul, Finset.sum_const_zero, add_zero]
        unfold Y1' shearIncrementEntry
        by_cases h3 : i < c
        · split_ifs <;> (try (exfalso; omega)) <;> ring
        · have f1 : FlatFirstUpperEntry n r j a i c = 0 := flatFirstUpperEntry_eq_zero a (by omega)
          simp only [f1]
          split_ifs <;> (try (exfalso; omega)) <;> ring

end ArtinGaloisProofs.TriangularShearMeasure
