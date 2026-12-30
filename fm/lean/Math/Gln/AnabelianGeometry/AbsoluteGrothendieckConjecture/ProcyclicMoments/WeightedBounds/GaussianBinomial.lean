import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def gaussianBinomialNum (t : ℂ_[p]) (n k : ℕ) : ℂ_[p] := ∏ i ∈ Finset.range k, (t ^ (n - i) - 1)

def gaussianBinomialDenom (t : ℂ_[p]) (k : ℕ) : ℂ_[p] := ∏ i ∈ Finset.range k, (t ^ (i + 1) - 1)

theorem gaussianBinomialDenom_ne_zero {e : ℕ} {t : ℂ_[p]} (ht : IsPrimitiveRoot t (p ^ e)) {k : ℕ} (hk : k < p ^ e) :
    gaussianBinomialDenom p t k ≠ 0 := by
  unfold gaussianBinomialDenom
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [sub_ne_zero]
  intro h
  have h1 := (ht.pow_eq_one_iff_dvd (i + 1)).1 h
  have := Nat.le_of_dvd (Nat.succ_pos i) h1
  omega

theorem gaussianBinomialNum_eq_zero_of_lt (t : ℂ_[p]) {n k : ℕ} (h : n < k) : gaussianBinomialNum p t n k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by rw [Nat.sub_self, pow_zero, sub_self])

theorem norm_pow_eq_one_of_isPrimitiveRoot {e : ℕ} {t : ℂ_[p]} (ht : IsPrimitiveRoot t (p ^ e)) (a : ℕ) : ‖t ^ a‖ = 1 := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖t‖ ^ (p ^ e) = 1 := by rw [← norm_pow, ht.pow_eq_one, norm_one]
  rw [norm_pow, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).1 h1, one_pow]

theorem gaussianBinomial_pascal {e : ℕ} {t : ℂ_[p]} (ht : IsPrimitiveRoot t (p ^ e)) {n k : ℕ} (hkn : k ≤ n)
    (hk : k + 1 < p ^ e) :
    gaussianBinomialNum p t (n + 1) (k + 1) / gaussianBinomialDenom p t (k + 1) =
      gaussianBinomialNum p t n k / gaussianBinomialDenom p t k + t ^ (k + 1) * (gaussianBinomialNum p t n (k + 1) / gaussianBinomialDenom p t (k + 1)) := by
  have hD := gaussianBinomialDenom_ne_zero p ht hk
  have hD0 := gaussianBinomialDenom_ne_zero p ht (show k < p ^ e by omega)
  have r1 : gaussianBinomialNum p t (n + 1) (k + 1) = gaussianBinomialNum p t n k * (t ^ (n + 1) - 1) := by
    unfold gaussianBinomialNum
    rw [Finset.prod_range_succ', Nat.sub_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
  have r2 : gaussianBinomialNum p t n (k + 1) = gaussianBinomialNum p t n k * (t ^ (n - k) - 1) := by
    unfold gaussianBinomialNum; rw [Finset.prod_range_succ]
  have r3 : gaussianBinomialDenom p t (k + 1) = gaussianBinomialDenom p t k * (t ^ (k + 1) - 1) := by
    unfold gaussianBinomialDenom; rw [Finset.prod_range_succ]
  have hp : t ^ (n + 1) = t ^ (k + 1) * t ^ (n - k) := by
    rw [← pow_add]; congr 1; omega
  rw [r3] at hD ⊢
  have hr : t ^ (k + 1) - 1 ≠ 0 := right_ne_zero_of_mul hD
  rw [r1, r2, hp]
  field_simp
  ring

theorem norm_gaussianBinomial_le_one {e : ℕ} {t : ℂ_[p]} (ht : IsPrimitiveRoot t (p ^ e)) :
    ∀ n k : ℕ, k < p ^ e → ‖gaussianBinomialNum p t n k / gaussianBinomialDenom p t k‖ ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro k _
    rcases k with _ | k
    · simp [gaussianBinomialNum, gaussianBinomialDenom]
    · rw [gaussianBinomialNum_eq_zero_of_lt p t (Nat.succ_pos k), zero_div, norm_zero]; exact zero_le_one
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp [gaussianBinomialNum, gaussianBinomialDenom]
    · by_cases hkn : k ≤ n
      · rw [gaussianBinomial_pascal p ht hkn hk]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih k (by omega)) ?_)
        rw [norm_mul, norm_pow_eq_one_of_isPrimitiveRoot p ht, one_mul]
        exact ih (k + 1) hk
      · push Not at hkn
        rw [gaussianBinomialNum_eq_zero_of_lt p t (show n + 1 < k + 1 by omega), zero_div, norm_zero]; exact zero_le_one

theorem val_Nn_eval (ζ : ℂ_[p]) (j u : ℕ) :
    (CyclotomicNewtonPolynomial p ζ j).eval (ζ ^ u - 1) = ∏ a ∈ Finset.range j, (ζ ^ u - ζ ^ a) := by
  unfold CyclotomicNewtonPolynomial
  rw [eval_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [eval_sub, eval_X, eval_C]; ring

theorem val_fac {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) {a u : ℕ} (h : a ≤ u) :
    ‖ζ ^ u - ζ ^ a‖ = ‖ζ ^ (u - a) - 1‖ := by
  have : ζ ^ u - ζ ^ a = ζ ^ a * (ζ ^ (u - a) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]
  rw [this, norm_mul, norm_pow_eq_one_of_isPrimitiveRoot p hζ, one_mul]

theorem gridValueNormBound_holds : GridValueNormBound p := by
  intro e ζ hζ j u hju hu
  have hj : j < p ^ e := lt_of_le_of_lt hju hu
  rw [val_Nn_eval, val_Nn_eval, norm_prod, norm_prod]
  have hL : ∏ a ∈ Finset.range j, ‖ζ ^ u - ζ ^ a‖ = ‖gaussianBinomialNum p ζ u j‖ := by
    unfold gaussianBinomialNum
    rw [norm_prod]
    exact Finset.prod_congr rfl fun a ha => val_fac p hζ (by rw [Finset.mem_range] at ha; omega)
  have hR : ∏ a ∈ Finset.range j, ‖ζ ^ j - ζ ^ a‖ = ‖gaussianBinomialDenom p ζ j‖ := by
    unfold gaussianBinomialDenom
    rw [norm_prod]
    have h1 : ∀ a ∈ Finset.range j, ‖ζ ^ j - ζ ^ a‖ = ‖ζ ^ (j - 1 - a + 1) - 1‖ := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [val_fac p hζ ha.le, show j - 1 - a + 1 = j - a by omega]
    rw [Finset.prod_congr rfl h1]
    exact Finset.prod_range_reflect (fun i => ‖ζ ^ (i + 1) - 1‖) j
  rw [hL, hR]
  have hD := gaussianBinomialDenom_ne_zero p hζ hj
  have := norm_gaussianBinomial_le_one p hζ u j hj
  rwa [norm_div, div_le_one (norm_pos_iff.2 hD)] at this

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
