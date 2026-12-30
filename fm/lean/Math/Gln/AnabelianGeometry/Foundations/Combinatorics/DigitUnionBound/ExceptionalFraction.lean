import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.UnionBound

noncomputable section

namespace PadicSections
namespace G
namespace ExceptionalFractionLimit

open Finset KummerReductionSourceData DigitBackgroundSet BackgroundBlockBounds DigitWordPrescribedPlaces ExceptionalSetUnion

variable {K : Type} [Field K]

open Classical

theorem C_two (q : ℕ) (hq : 2 < q) : 2 ≤ (backgroundLetters q).card := by
  have := Finset.one_lt_card.mpr ⟨_, zero_zero_pred_mem_backgroundLetters q (by omega), _, one_pred_zero_mem_backgroundLetters q (by omega), fun h => zero_zero_pred_apply_ne_one_pred_zero_apply q (by omega) 0 (congrFun h 0)⟩
  omega

theorem frac_bad (X : Src K) (hq : 2 < qq X) (hR : Rot (K := K)) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (i ta : ℕ) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) (Bad : Finset (Fin 3 → ZMod (qq X ^ i.factorial - 1))) (b₀ : ℕ)
    (hBad : Bad.card ≤ b₀) :
    frac (q := qq X) (i := i) (fun h => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad ∨
      ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0) ≤
      ((b₀ : ℝ) + 6) * ((((backgroundLetters (qq X)).card : ℝ) - 1) / (backgroundLetters (qq X)).card) ^
        (i.factorial - (PrescribedDigitPlaces X wep blk i ta).card) := by
  have hc := bad_card X hq hR wep blk i ta hw hb Bad b₀ hBad
  have hC := C_two (qq X) hq
  have hm : (PrescribedDigitPlaces X wep blk i ta).card ≤ i.factorial := by
    have := Finset.card_le_univ (PrescribedDigitPlaces X wep blk i ta); simpa using this
  have hk : (PrescribedDigitPlaces X wep blk i ta)ᶜ.card = i.factorial - (PrescribedDigitPlaces X wep blk i ta).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hk] at hc
  have hcard : Fintype.card (FreeDigitWord (qq X) i) = (backgroundLetters (qq X)).card ^ i.factorial := by
    simp [FreeDigitWord]
  unfold frac
  rw [hcard, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by congr)) (?_ : ((univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad ∨
      ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)).card : ℝ) ≤ _)
  generalize (univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad ∨
      ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)).card = A at hc ⊢
  generalize (PrescribedDigitPlaces X wep blk i ta).card = m at hc hm ⊢
  generalize (backgroundLetters (qq X)).card = C at hc hC ⊢
  have hsplit : ((C ^ i.factorial : ℕ) : ℝ) = (C : ℝ) ^ m * (C : ℝ) ^ (i.factorial - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm, Nat.cast_pow]
  rw [hsplit]
  generalize i.factorial - m = k at hc ⊢
  have hc' : (A : ℝ) ≤ (b₀ : ℝ) * (C : ℝ) ^ m + 6 * ((C : ℝ) ^ m * ((C : ℝ) - 1) ^ k) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub (by omega : 1 ≤ C)] at this
    exact this
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have e : ((((C : ℝ) - 1) / C) ^ k) * ((C : ℝ) ^ m * (C : ℝ) ^ k) = ((C : ℝ) - 1) ^ k * (C : ℝ) ^ m := by
    rw [div_pow, ← mul_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  have h1 : (1 : ℝ) ≤ ((C : ℝ) - 1) ^ k := one_le_pow₀ (by
    have : (2 : ℝ) ≤ C := by exact_mod_cast hC
    linarith)
  have h2 : (0 : ℝ) ≤ (b₀ : ℝ) * (C : ℝ) ^ m := by positivity
  refine le_trans hc' ?_
  rw [mul_assoc, e]
  nlinarith

theorem eventually (X : Src K) (hq : 2 < qq X) (hR : Rot (K := K)) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) (b₀ : ℕ) (Bad : ∀ n : ℕ, Finset (Fin 3 → ZMod (qq X ^ n - 1)))
    (hBad : ∀ n, (Bad n).card ≤ b₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ ta : ℕ,
      frac (q := qq X) (i := i) (fun h => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0) ≤ δ := by
  set C := (backgroundLetters (qq X)).card
  have hC := C_two (qq X) hq
  have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
  set r : ℝ := ((C : ℝ) - 1) / C
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr1 : r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb6 : (0 : ℝ) < (b₀ : ℝ) + 6 := by positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ hb6) hr1
  refine ⟨M + (X.J * wep.length + blk.length), fun i hi ta => ?_⟩
  refine le_trans (frac_bad X hq hR wep blk i ta hw hb (Bad i.factorial) b₀ (hBad _)) ?_
  have hP := card_prescribedDigitPlaces_le X wep blk i ta
  have hfi := Nat.self_le_factorial i
  have hle : r ^ (i.factorial - (PrescribedDigitPlaces X wep blk i ta).card) ≤ r ^ M :=
    pow_le_pow_of_le_one hr0 hr1.le (by omega)
  calc ((b₀ : ℝ) + 6) * r ^ (i.factorial - (PrescribedDigitPlaces X wep blk i ta).card) ≤ ((b₀ : ℝ) + 6) * r ^ M :=
        mul_le_mul_of_nonneg_left hle hb6.le
    _ ≤ ((b₀ : ℝ) + 6) * (δ / ((b₀ : ℝ) + 6)) := mul_le_mul_of_nonneg_left hM.le hb6.le
    _ = δ := by field_simp

end ExceptionalFractionLimit
end G
end PadicSections





