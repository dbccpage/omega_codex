import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitFourier.ProductFormula
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitFourier.LogarithmicBound
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.LetterPairs

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

theorem sum_sq_nearest_int_dist_le (q : ℕ) (θ : Fin 3 → ℝ) :
    ∑ w, DigitNearestInteger.nd (((q : ℝ) - 1) * θ w) ^ 2 ≤ 1 := by
  have h : ∀ t : ℝ, DigitNearestInteger.nd t ^ 2 ≤ 1 / 4 := by
    intro t
    have h1 : DigitNearestInteger.nd t ≤ 1 / 2 := abs_sub_round t
    have h0 : 0 ≤ DigitNearestInteger.nd t := abs_nonneg _
    nlinarith
  rw [Fin.sum_univ_three]
  linarith [h (((q : ℝ) - 1) * θ 0), h (((q : ℝ) - 1) * θ 1), h (((q : ℝ) - 1) * θ 2)]

theorem sum_sq_dist_le_of_large_character_sum (X : Src K) (hq : 2 < qq X) (k : Fin X.t → ℤ) (b : ℕ) (ε : ℝ) (hε : 0 < ε)
    (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (ta : ℕ) (hP : P.card ≤ b)
    (hlt : ε < ‖((Fintype.card (FreeDigitWord (qq X) i) : ℂ))⁻¹ * ∑ h : FreeDigitWord (qq X) i,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ r : Fin X.t, (k r : ℝ) *
          ((qq X : ℝ) ^ ta * ((xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val : ℝ) /
            ((qq X : ℝ) ^ i.factorial - 1)) : ℝ) : ℂ))‖) (w : Fin 3) :
    ∑ y ∈ range i.factorial, DigitNearestInteger.nd (((qq X : ℝ) - 1) * fourTh X i.factorial ta k y w) ^ 2 ≤
      -2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b := by
  rw [norm_character_sum_eq_prod_norm_letter_average X (by omega) k i P g ta] at hlt
  set S : ℕ → ℝ := fun y => ∑ w, DigitNearestInteger.nd (((qq X : ℝ) - 1) * fourTh X i.factorial ta k y w) ^ 2
  have hκ : (0 : ℝ) < 8 / (9 * (qq X : ℝ) ^ 2) := by positivity
  have hlog := mul_sum_le_neg_two_mul_log_of_le_prod ((range i.factorial).filter fun y => y ∉ P)
    (fun y => ‖DigitNearestInteger.sh (qq X) (fourTh X i.factorial ta k y)‖) S _ ε hε
    (fun y _ => DigitNearestInteger.d1_holds (qq X) (by omega) _) hlt.le
  have h1 : ∑ y ∈ (range i.factorial).filter (fun y => y ∉ P), S y ≤
      -2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) := by
    rw [le_div_iff₀ hκ]; linarith
  have h2 : ∑ y ∈ (range i.factorial).filter (fun y => y ∈ P), S y ≤ b := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => sum_sq_nearest_int_dist_le _ _).trans ?_
    simp only [nsmul_eq_mul, mul_one]
    have : ((range i.factorial).filter (fun y => y ∈ P)).card ≤ P.card :=
      Finset.card_le_card fun y hy => (Finset.mem_filter.mp hy).2
    exact_mod_cast this.trans hP
  have h3 : ∑ y ∈ range i.factorial, S y ≤ -2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b := by
    rw [← Finset.sum_filter_add_sum_filter_not (range i.factorial) (fun y => y ∈ P)]
    linarith
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) h3
  exact Finset.single_le_sum (f := fun w => DigitNearestInteger.nd (((qq X : ℝ) - 1) *
    fourTh X i.factorial ta k y w) ^ 2) (fun w _ => sq_nonneg _) (Finset.mem_univ w)

theorem exists_relation_of_large_character_sum (X : Src K) (hq : 2 < qq X) (k : Fin X.t → ℤ) (b : ℕ) (ε : ℝ) (hε : 0 < ε)
    (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (ta : ℕ) (hP : P.card ≤ b)
    (hlt : ε < ‖((Fintype.card (FreeDigitWord (qq X) i) : ℂ))⁻¹ * ∑ h : FreeDigitWord (qq X) i,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ r : Fin X.t, (k r : ℝ) *
          ((qq X : ℝ) ^ ta * ((xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val : ℝ) /
            ((qq X : ℝ) ^ i.factorial - 1)) : ℝ) : ℂ))‖) :
    ∃ (c : Fin 3 × Fin ⌊4 * (qq X : ℝ) ^ 2 * (-2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b)⌋₊ → ℤ)
      (e : Fin 3 × Fin ⌊4 * (qq X : ℝ) ^ 2 * (-2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b)⌋₊ → ℕ),
      (∀ j, |c j| ≤ qq X) ∧ ∀ w,
        ((qq X - 1 : ℕ) : ZMod (qq X ^ i.factorial - 1)) *
            ∑ r, (k r : ZMod (qq X ^ i.factorial - 1)) * X.s r w i.factorial =
          ∑ j, (c (w, j) : ZMod (qq X ^ i.factorial - 1)) *
            (qq X : ZMod (qq X ^ i.factorial - 1)) ^ e (w, j) := by
  have hn : 1 ≤ i.factorial := Nat.factorial_pos i
  have hrel : ∀ w, ∃ (cc : Fin ⌊4 * (qq X : ℝ) ^ 2 * (-2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b)⌋₊ → ℤ)
      (e : Fin ⌊4 * (qq X : ℝ) ^ 2 * (-2 * Real.log ε / (8 / (9 * (qq X : ℝ) ^ 2)) + b)⌋₊ → ℕ),
      (∀ j, |cc j| ≤ qq X) ∧ ((qq X : ℤ) ^ i.factorial - 1) ∣
        ((qq X : ℤ) - 1) * fourierIntegerVector X i.factorial ta k w - ∑ j, cc j * (qq X : ℤ) ^ e j := by
    intro w
    refine exists_pow_sub_one_dvd_sub_sum_bounded_mul_pow (qq X) i.factorial (by omega) hn _ _ ?_
    refine le_trans (le_of_eq ?_) (sum_sq_dist_le_of_large_character_sum X hq k b ε hε i P g ta hP hlt w)
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold fourTh; push_cast; ring_nf
  choose cc e hcc hdv using hrel
  refine ⟨fun p => cc p.1 p.2, fun p => e p.1 p.2 + (i.factorial - 1) * ta, fun p => hcc p.1 p.2, ?_⟩
  intro w
  set Q1 := qq X ^ i.factorial - 1 with hQ1
  have hQ1p : 1 ≤ qq X ^ i.factorial := Nat.one_le_pow _ _ (by omega)
  have hQ1z : ((Q1 : ℕ) : ℤ) = (qq X : ℤ) ^ i.factorial - 1 := by
    rw [hQ1]; push_cast [Nat.cast_sub hQ1p]; ring
  have hQ1ne : Q1 ≠ 0 := by
    have := Nat.le_self_pow (by omega : i.factorial ≠ 0) (qq X)
    omega
  have : NeZero Q1 := ⟨hQ1ne⟩
  have hd := hdv w
  rw [← hQ1z, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  have hM : ((fourierIntegerVector X i.factorial ta k w : ℤ) : ZMod Q1) =
      (qq X : ZMod Q1) ^ ta * ∑ r, (k r : ZMod Q1) * X.s r w i.factorial := by
    unfold fourierIntegerVector; push_cast; simp
  rw [hM, sub_eq_zero] at hd
  have hqn : (qq X : ZMod Q1) ^ i.factorial = 1 := by
    have h0 : ((Q1 : ℕ) : ZMod Q1) = 0 := ZMod.natCast_self Q1
    rw [hQ1, Nat.cast_sub hQ1p, sub_eq_zero] at h0
    simpa using h0
  have hpow : (qq X : ZMod Q1) ^ ta * (qq X : ZMod Q1) ^ ((i.factorial - 1) * ta) = 1 := by
    rw [← pow_add, show ta + (i.factorial - 1) * ta = i.factorial * ta by
      rw [Nat.sub_mul, one_mul]; have : ta ≤ i.factorial * ta := Nat.le_mul_of_pos_left ta hn
      omega, pow_mul, hqn, one_pow]
  have hsplit : ∑ j, (cc w j : ZMod Q1) * (qq X : ZMod Q1) ^ (e w j + (i.factorial - 1) * ta) =
      (∑ j, (cc w j : ZMod Q1) * (qq X : ZMod Q1) ^ e w j) * (qq X : ZMod Q1) ^ ((i.factorial - 1) * ta) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
  show ((qq X - 1 : ℕ) : ZMod Q1) * _ = ∑ j, (cc w j : ZMod Q1) * (qq X : ZMod Q1) ^ (e w j + (i.factorial - 1) * ta)
  rw [hsplit, ← hd, Nat.cast_sub (by omega : 1 ≤ qq X), Nat.cast_one]
  linear_combination (-(((qq X : ZMod Q1) - 1) * ∑ r, (k r : ZMod Q1) * X.s r w i.factorial)) * hpow

end DigitBackgroundSet
end G
end PadicSections
