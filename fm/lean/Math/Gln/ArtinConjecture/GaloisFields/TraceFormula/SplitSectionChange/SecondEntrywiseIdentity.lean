import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.FirstEntrywiseIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {K : Type} [Field K] {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n) (tw : K) (x : PP r K) (a : FlatSectionIndex n r j → K)

include hj in
theorem baseCorrectionSum_eq_zero_of_lt {c : ℕ} (h : c < n - r) : sK n r j tw x a c = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [flatSecondUpperEntry_eq_zero hj a (by omega), mul_zero]

def K2' (i c : ℕ) : K := if r ≤ i ∧ i < c ∧ c < n ∧ j - 1 ≤ i ∧ n - r ≤ c then
  (if i = j - 1 then t2 n r j tw x a c else FlatSecondUpperEntry n r j a i c) else 0
def secondSectionEntry (i c : ℕ) : K := (if i = c then 1 else 0) + FlatSecondUpperEntry n r j a i c + FlatSecondColumnEntry n r j a i c
def h2E (i c : ℕ) : K := (if i = c then 1 else 0) + K2' tw x a i c + FlatSecondColumnEntry n r j a i c +
  (if i = j - 1 then 1 else 0) * xp x.2 c
def mt2 (c : ℕ) : K := if c < r then xp x.2 c else if j ≤ c then mm n r j tw x a c else 0

include hr hj in
theorem pt2 (b c : ℕ) : mt2 tw x a b * secondSectionEntry a b c = (if b = c then mt2 tw x a b else 0) +
    (if j ≤ b then mm n r j tw x a b else 0) * FlatSecondUpperEntry n r j a b c + xp x.2 b * FlatSecondColumnEntry n r j a b c := by
  unfold secondSectionEntry mt2
  by_cases h1 : b < r
  · have e1 : FlatSecondUpperEntry n r j a b c = 0 := flatSecondUpperEntry_eq_zero hj a (by omega)
    have e4 : ¬ j ≤ b := by omega
    simp only [if_pos h1, e1, if_neg e4]
    split_ifs <;> ring
  · have e1 : FlatSecondColumnEntry n r j a b c = 0 := flatSecondColumnEntry_eq_zero a (by omega)
    have e2 : xp x.2 b = 0 := xp_eq_zero_of_not_lt (by omega)
    simp only [if_neg h1, e1, e2]
    split_ifs <;> ring

include hr hj in
theorem sum_row_mul_secondSectionEntry (c : ℕ) (hc : c < n) : ∑ b : Fin n, mt2 tw x a b * secondSectionEntry a b c =
    mt2 tw x a c + sK n r j tw x a c + v2 n r j x a c := by
  simp only [pt2 hr hj tw x a, Finset.sum_add_distrib]
  have e : (∑ b : Fin n, if (b : ℕ) = c then mt2 tw x a b else 0) = mt2 tw x a c := by
    rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => if_neg fun h => hb (Fin.ext h)) (by simp)]
    simp
  rw [e]
  unfold sK v2
  ring

include hr hj in
theorem core2 (i c : ℕ) (hc : c < n) :
    h2E tw x a i c = secondSectionEntry a i c + (if i = j - 1 then ∑ b : Fin n, mt2 tw x a b * secondSectionEntry a b c else 0) := by
  by_cases hij : i = j - 1
  · subst hij
    rw [if_pos rfl, sum_row_mul_secondSectionEntry hr hj tw x a c hc]
    have e1 : FlatSecondColumnEntry n r j a (j - 1) c = 0 := flatSecondColumnEntry_eq_zero a (by omega)
    have e2 : FlatSecondUpperEntry n r j a (j - 1) c = 0 := flatSecondUpperEntry_eq_zero hj a (by omega)
    simp only [h2E, secondSectionEntry, e1, e2, add_zero]
    unfold K2' mt2
    rcases lt_or_ge c j with hc1 | hc1
    · have f2 : sK n r j tw x a c = 0 := baseCorrectionSum_eq_zero_of_lt hj tw x a (by omega)
      have f3 : v2 n r j x a c = 0 := v2_z x a (by omega)
      simp only [f2, f3]
      by_cases h2 : c < r
      · split_ifs <;> (try (exfalso; omega)) <;> ring
      · have f5 : xp x.2 c = 0 := xp_eq_zero_of_not_lt h2
        simp only [f5]
        split_ifs <;> (try (exfalso; omega)) <;> ring
    · have f5 : xp x.2 c = 0 := xp_eq_zero_of_not_lt (by omega)
      simp only [f5]
      by_cases h2 : c < n - r
      · have f2 : sK n r j tw x a c = 0 := baseCorrectionSum_eq_zero_of_lt hj tw x a h2
        simp only [f2]
        unfold mm
        split_ifs <;> (try (exfalso; omega)) <;> ring
      · unfold t2
        split_ifs <;> (try (exfalso; omega)) <;> ring
  · rw [if_neg hij, add_zero]
    simp only [h2E, secondSectionEntry, if_neg hij, zero_mul, add_zero]
    unfold K2'
    by_cases h1 : j ≤ i
    · by_cases h2 : r ≤ i ∧ i < c ∧ c < n ∧ j - 1 ≤ i ∧ n - r ≤ c
      · rw [if_pos h2, if_neg hij]
      · rw [if_neg h2, flatSecondUpperEntry_eq_zero hj a (by omega)]
    · rw [flatSecondUpperEntry_eq_zero hj a (i := i) (c := c) (by omega)]
      split_ifs <;> (try (exfalso; omega)) <;> ring

end ArtinGaloisProofs.TriangularShearMeasure
