import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.MinkowskiSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.SmoothBump
set_option autoImplicit false
open Complex Real
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW

def PolynomialGrowthWeight (n L : ℕ) (j : ℤ) : ℝ := (1 + |(j : ℝ)| / n) ^ L

lemma Wt_pos (n L : ℕ) (j : ℤ) : 0 < PolynomialGrowthWeight n L j := by unfold PolynomialGrowthWeight; positivity
lemma Wt_one (n L : ℕ) (j : ℤ) : 1 ≤ PolynomialGrowthWeight n L j := by
  unfold PolynomialGrowthWeight
  have : 0 ≤ |(j : ℝ)| / n := by positivity
  exact one_le_pow₀ (by linarith)

lemma Wt_mul (n L : ℕ) (k m : ℤ) : PolynomialGrowthWeight n L (k + m) ≤ PolynomialGrowthWeight n L k * PolynomialGrowthWeight n L m := by
  unfold PolynomialGrowthWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h1 : |((k + m : ℤ) : ℝ)| ≤ |(k : ℝ)| + |(m : ℝ)| := by push_cast; exact abs_add_le _ _
  have hk : 0 ≤ |(k : ℝ)| / n := by positivity
  have hm : 0 ≤ |(m : ℝ)| / n := by positivity
  have : |((k + m : ℤ) : ℝ)| / n ≤ |(k : ℝ)| / n + |(m : ℝ)| / n := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 (by positivity)
  nlinarith

lemma Wt_big (n L : ℕ) (R : ℝ) (j : ℤ) (hj : R < |(j : ℝ)|) (hR : 0 ≤ R) : (1 + R / n) ^ L ≤ PolynomialGrowthWeight n L j := by
  unfold PolynomialGrowthWeight
  apply pow_le_pow_left₀ (by positivity)
  have : R / n ≤ |(j : ℝ)| / n := div_le_div_of_nonneg_right hj.le (by positivity)
  linarith

lemma conv_bd (II : Finset ℤ) (n L : ℕ) (κ : ℤ → ℂ) (S : ℝ)
    (hκ : Summable (fun m => ‖κ m‖ * PolynomialGrowthWeight n L m)) (hS : ∑' m, ‖κ m‖ * PolynomialGrowthWeight n L m ≤ S)
    (x : ℤ → ℤ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hx : ∀ j, nv II (x j) ≤ PolynomialGrowthWeight n L j * A) (k : ℤ) (y : ℤ → ℂ)
    (hy : ∀ t ∈ II, HasSum (fun m => κ m * x (k + m) t) (y t)) :
    nv II y ≤ PolynomialGrowthWeight n L k * S * A := by
  have hb : ∀ m, ‖κ m‖ * nv II (x (k + m)) ≤ ‖κ m‖ * PolynomialGrowthWeight n L m * (PolynomialGrowthWeight n L k * A) := by
    intro m
    calc ‖κ m‖ * nv II (x (k + m)) ≤ ‖κ m‖ * (PolynomialGrowthWeight n L (k + m) * A) :=
          mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
      _ ≤ ‖κ m‖ * (PolynomialGrowthWeight n L k * PolynomialGrowthWeight n L m * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Wt_mul n L k m) hA) (norm_nonneg _)
      _ = _ := by ring
  have hsum : Summable (fun m => ‖κ m‖ * PolynomialGrowthWeight n L m * (PolynomialGrowthWeight n L k * A)) := hκ.mul_right _
  have hs2 : Summable (fun m => ‖κ m‖ * nv II (x (k + m))) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (finsetNorm_nonneg _ _)) hb hsum
  refine (nv_le_tsum_of_hasSum II κ (fun m => x (k + m)) y hy hs2).trans ?_
  refine (hs2.tsum_le_tsum hb hsum).trans ?_
  rw [tsum_mul_right]
  have : 0 ≤ PolynomialGrowthWeight n L k * A := mul_nonneg (Wt_pos n L k).le hA
  calc (∑' m, ‖κ m‖ * PolynomialGrowthWeight n L m) * (PolynomialGrowthWeight n L k * A) ≤ S * (PolynomialGrowthWeight n L k * A) := mul_le_mul_of_nonneg_right hS this
    _ = _ := by ring

lemma summable_one_div_one_add_abs_sq : Summable (fun m : ℤ => 1 / (1 + |(m : ℝ)|) ^ 2) := by
  have h1 : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 : ℝ)) + (if m = 0 then 1 else 0)) :=
    (summable_abs_int_rpow (by norm_num)).add (summable_of_ne_finset_zero (s := {0})
      (fun m hm => by simp at hm; simp [hm]))
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
  by_cases h : m = 0
  · subst h; simp
  · simp only [h, if_false, add_zero]
    have hm : 0 < |(m : ℝ)| := by simp [h]
    rw [Real.rpow_neg hm.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hm.le (by linarith) 2

def kap (η : ℝ → ℂ) (n : ℕ) (k : ℤ) : ℂ := hat η (k / n * I) / (2 * π * n)

lemma kap_sum (L : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ a₁ c₁ a₂ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ 4 → 1 ≤ a₂ → a₂ ≤ 4 →
    -c₁ / a₁ ≤ c₂ / a₂ → Summable (fun m => ‖kap (complexSmoothBump a₁ c₁ a₂ c₂) n m‖ * PolynomialGrowthWeight n L m) ∧
      ∑' m, ‖kap (complexSmoothBump a₁ c₁ a₂ c₂) n m‖ * PolynomialGrowthWeight n L m ≤ C * (c₂ / a₂ + c₁ / a₁) * n := by
  obtain ⟨C₀, hC₀, hC⟩ := kern_hat (L + 2)
  set c₀ := ∑' m : ℤ, 1 / (1 + |(m : ℝ)|) ^ 2
  have hc₀ : 0 ≤ c₀ := tsum_nonneg fun m => by positivity
  refine ⟨C₀ * c₀, mul_nonneg hC₀ hc₀, ?_⟩
  intro n hn a₁ c₁ a₂ c₂ h1 h1' h2 h2' hab
  set D := c₂ / a₂ + c₁ / a₁
  have hD : 0 ≤ D := by
    have : 0 ≤ c₂ / a₂ - -c₁ / a₁ := by linarith
    have e : c₂ / a₂ - -c₁ / a₁ = D := by simp only [D]; ring
    linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ∀ m : ℤ, ‖kap (complexSmoothBump a₁ c₁ a₂ c₂) n m‖ * PolynomialGrowthWeight n L m ≤ (C₀ * D * n) * (1 / (1 + |(m : ℝ)|) ^ 2) := by
    intro m
    have hθ := hC a₁ c₁ a₂ c₂ h1 h1' h2 h2' hab ((m : ℝ) / n)
    have earg : ((m : ℂ) / (n : ℂ) * I) = (((m : ℝ) / n : ℝ) : ℂ) * I := by push_cast; ring
    unfold kap PolynomialGrowthWeight
    rw [earg, norm_div]
    have hden : ‖(2 * (π : ℂ) * n)‖ = 2 * π * n := by
      rw [show (2 * (π : ℂ) * n) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hden]
    have habs : |(m : ℝ) / n| = |(m : ℝ)| / n := by rw [abs_div, Nat.abs_cast]
    rw [habs] at hθ
    set y := 1 + |(m : ℝ)| / n
    have hy : 0 < y := by positivity
    have hy2 : (1 + |(m : ℝ)|) / n ≤ y := by
      simp only [y]; rw [add_div]
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hnr
      linarith
    set h := ‖hat (complexSmoothBump a₁ c₁ a₂ c₂) ((((m : ℝ) / n : ℝ) : ℂ) * I)‖
    have hh : 0 ≤ h := norm_nonneg _
    have key : h * y ^ L ≤ C₀ * D / y ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]; exact hθ
    have hm1 : 0 < 1 + |(m : ℝ)| := by positivity
    have hyy : ((1 + |(m : ℝ)|) / n) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy2 2
    have k2 : C₀ * D / y ^ 2 ≤ C₀ * D * n ^ 2 / (1 + |(m : ℝ)|) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + |(m : ℝ)|) ^ 2 ≤ n ^ 2 * y ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)] at hyy; linarith
      have hCD : 0 ≤ C₀ * D := mul_nonneg hC₀ hD
      nlinarith
    have hpi : (1 : ℝ) ≤ 2 * π * n := by nlinarith [Real.pi_gt_three]
    calc h / (2 * π * n) * y ^ L = h * y ^ L / (2 * π * n) := by ring
      _ ≤ C₀ * D * n ^ 2 / (1 + |(m : ℝ)|) ^ 2 / (2 * π * n) :=
          div_le_div_of_nonneg_right (key.trans k2) (by positivity)
      _ ≤ C₀ * D * n * (1 / (1 + |(m : ℝ)|) ^ 2) := by
          rw [div_div, div_le_iff₀ (by positivity)]
          have hCD : 0 ≤ C₀ * D := mul_nonneg hC₀ hD
          have : C₀ * D * n * (1 / (1 + |(m : ℝ)|) ^ 2) * ((1 + |(m : ℝ)|) ^ 2 * (2 * π * n)) =
              C₀ * D * n * (2 * π * n) := by field_simp
          rw [this]
          have e : (n : ℝ) ^ 2 ≤ n * (2 * π * n) := by nlinarith [Real.pi_gt_three]
          calc C₀ * D * (n : ℝ) ^ 2 ≤ C₀ * D * (n * (2 * π * n)) := mul_le_mul_of_nonneg_left e hCD
            _ = _ := by ring
  have hs : Summable (fun m : ℤ => (C₀ * D * n) * (1 / (1 + |(m : ℝ)|) ^ 2)) := summable_one_div_one_add_abs_sq.mul_left _
  have hs' := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Wt_pos n L m).le) hb hs
  refine ⟨hs', (hs'.tsum_le_tsum hb hs).trans ?_⟩
  rw [tsum_mul_left]
  nlinarith [mul_nonneg hC₀ hD, hc₀]

end ArtinGaloisProofs.CutoffOperatorEstimate
