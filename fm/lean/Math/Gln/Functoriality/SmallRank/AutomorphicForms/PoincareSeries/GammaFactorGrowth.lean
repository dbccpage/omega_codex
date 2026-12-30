import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
open MeasureTheory Filter Topology Complex
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
def HasPolynomialGrowthOnReal (f : ℝ → ℂ) : Prop := ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ τ, ‖f τ‖ ≤ C * (1 + |τ|) ^ m
theorem HasPolynomialGrowthOnReal.bdd {f : ℝ → ℂ} {C : ℝ} (h : ∀ τ, ‖f τ‖ ≤ C) : HasPolynomialGrowthOnReal f :=
  ⟨C, 0, (norm_nonneg _).trans (h 0), by simpa using h⟩
theorem HasPolynomialGrowthOnReal.mul {f g : ℝ → ℂ} (hf : HasPolynomialGrowthOnReal f) (hg : HasPolynomialGrowthOnReal g) : HasPolynomialGrowthOnReal fun τ => f τ * g τ := by
  obtain ⟨C, m, hC, h⟩ := hf
  obtain ⟨C', m', hC', h'⟩ := hg
  refine ⟨C * C', m + m', by positivity, fun τ => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h τ) (h' τ) (norm_nonneg _) (by positivity)
theorem HasPolynomialGrowthOnReal.prod {ι : Type} (S : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i, HasPolynomialGrowthOnReal (f i)) :
    HasPolynomialGrowthOnReal fun τ => ∏ i ∈ S, f i τ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact HasPolynomialGrowthOnReal.bdd (C := 1) (by simp)
  | insert a S ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
theorem HasPolynomialGrowthOnReal.of_norm {f g : ℝ → ℂ} (hg : HasPolynomialGrowthOnReal g) (h : ∀ τ, ‖f τ‖ = ‖g τ‖) : HasPolynomialGrowthOnReal f := by
  simpa only [HasPolynomialGrowthOnReal, h] using hg
theorem HasPolynomialGrowthOnReal.lin (c : ℂ) : HasPolynomialGrowthOnReal fun τ => c + τ / 2 * I := by
  refine ⟨‖c‖ + 1, 1, by positivity, fun τ => (norm_add_le _ _).trans ?_⟩
  have := abs_nonneg τ; have := norm_nonneg c
  simp only [norm_mul, norm_div, norm_real, Real.norm_eq_abs, norm_I, Complex.norm_ofNat]
  nlinarith
theorem beta_bd (u v : ℂ) :
    ‖betaIntegral u v‖ ≤ ∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - x : ℂ) ^ (v - 1)‖ := by
  rw [betaIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, ofReal_re]
theorem ratio (a : ℂ) (ha : 0 < a.re) (N : ℕ) : ∀ c : ℂ, a.re < c.re + N →
    HasPolynomialGrowthOnReal fun τ => Gamma (a + τ / 2 * I) * (Gamma (c + τ / 2 * I))⁻¹ := by
  induction N with
  | zero =>
    intro c hc
    have hd : 0 < (c - a).re := by simpa using hc
    refine HasPolynomialGrowthOnReal.bdd (C := (∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ ((a.re : ℂ) - 1) * (1 - x : ℂ) ^ (c - a - 1)‖) /
      ‖Gamma (c - a)‖) fun τ => ?_
    have h1 : (a + τ / 2 * I).re = a.re := by simp
    have e := Gamma_mul_Gamma_eq_betaIntegral (s := a + τ / 2 * I) (by rwa [h1]) hd
    rw [show a + τ / 2 * I + (c - a) = c + τ / 2 * I by ring] at e
    have n1 := Gamma_ne_zero_of_re_pos hd
    have n2 : Gamma (c + τ / 2 * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp at hc ⊢; linarith)
    have b := beta_bd (a + τ / 2 * I) (c - a)
    rw [h1] at b
    have : Gamma (a + τ / 2 * I) * (Gamma (c + τ / 2 * I))⁻¹ =
        betaIntegral (a + τ / 2 * I) (c - a) / Gamma (c - a) := by
      rw [eq_div_iff n1, mul_right_comm, e, mul_comm (Gamma _), mul_inv_cancel_right₀ n2]
    rw [this, norm_div]
    exact div_le_div_of_nonneg_right b (norm_nonneg _)
  | succ N ih =>
    intro c hc
    refine ((HasPolynomialGrowthOnReal.lin c).mul (ih (c + 1) (by push_cast at hc; simp; linarith))).of_norm fun τ => ?_
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + τ / 2 * I), add_right_comm c 1]
    congr 1; ring
theorem polynomialGrowth_cpow {q : ℝ} (hq : 0 < q) {z : ℝ → ℂ} {x : ℝ} (h : ∀ τ, (z τ).re = x) :
    HasPolynomialGrowthOnReal fun τ => (q : ℂ) ^ z τ :=
  HasPolynomialGrowthOnReal.bdd (C := q ^ x) fun τ => by rw [norm_cpow_eq_rpow_re_of_pos hq, h]
theorem ratioR (a c : ℂ) (ha : 0 < a.re) :
    HasPolynomialGrowthOnReal fun τ => Gammaℝ (a - τ * I) * (Gammaℝ (c + τ * I))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (a.re / 2 - c.re / 2)
  have h := ratio (starRingEnd ℂ a / 2) (by simpa using ha) N (c / 2) (by simp; linarith)
  have h1 := polynomialGrowth_cpow Real.pi_pos (z := fun τ => -(a - τ * I) / 2) (x := -a.re / 2) (by simp)
  have h2 := polynomialGrowth_cpow Real.pi_pos (z := fun τ => (c + τ * I) / 2) (x := c.re / 2) (by simp)
  refine ((h.mul h1).mul h2).of_norm fun τ => ?_
  have e : Gamma ((a - τ * I) / 2) = starRingEnd ℂ (Gamma (starRingEnd ℂ a / 2 + τ / 2 * I)) := by
    rw [← Gamma_conj]; congr 1
    simp only [map_add, map_div₀, map_mul, conj_conj, conj_ofReal, conj_I, map_ofNat]; ring
  rw [Gammaℝ_def, Gammaℝ_def, e, neg_div 2 (c + τ * I), cpow_neg, mul_inv, inv_inv,
    show (c + τ * I) / 2 = c / 2 + τ / 2 * I by ring]
  simp only [norm_mul, RCLike.norm_conj]; ring
end SymplecticTransfer.HeightCountXiIntegral
namespace SymplecticTransfer
open HeightCountXiIntegral
theorem tGam : GammaObligation := by
  rintro ⟨a, μ, b, α, q⟩ ⟨a', μ', b', α', q'⟩ c A ς B hA hB ⟨r1, r2⟩ ha hq γ
  dsimp only at ha hq r1 r2
  subst ha
  have lt : ∀ j (τ : ℝ), ‖α' j * (q' j : ℂ) ^ (-(1 - (-ς + τ * I + 1 / 2 : ℂ)))‖ =
      ‖α' j‖ * q' j ^ (-(ς + 1 / 2)) := fun j τ => by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (r2 j).1)]
    congr 2; simp; ring
  have lt1 : ∀ j, ‖α' j‖ * q' j ^ (-(ς + 1 / 2)) < 1 := fun j => by
    have h0 := zero_lt_one.trans (r2 j).1
    rw [Real.rpow_neg h0.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos h0 _), one_mul]
    exact (r2 j).2.trans_le (Real.rpow_le_rpow_of_exponent_le (r2 j).1.le (by linarith))
  have lo : ∀ j (τ : ℝ), 1 - ‖α' j‖ * q' j ^ (-(ς + 1 / 2)) ≤
      ‖1 - α' j * (q' j : ℂ) ^ (-(1 - (-ς + τ * I + 1 / 2 : ℂ)))‖ := fun j τ => by
    rw [← lt j τ]; exact le_of_eq_of_le (by rw [norm_one]) (norm_sub_norm_le (1 : ℂ) _)
  constructor
  · have cs : Continuous fun τ : ℝ => (-ς + τ * I + 1 / 2 : ℂ) := by fun_prop
    simp only [γ, LocalFactorsTheory.localGammaFactorProduct, div_inv_eq_mul]
    refine Continuous.mul (Continuous.mul (continuous_const.mul
      (cs.const_cpow (Or.inl (by exact_mod_cast hA.ne')))) (Continuous.inv₀ ?_ fun τ => ?_)) ?_
    · exact (LocalFactorsTheory.LocalLFactorData.inv_diff _ fun j => (r2 j).1).continuous.comp (continuous_const.sub cs)
    · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
        (Gammaℝ_ne_zero_of_re_pos ?_)) (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
      · have := r1 j; simp; linarith
      · exact norm_pos_iff.1 ((sub_pos.2 (lt1 j)).trans_le (lo j τ))
    · exact (LocalFactorsTheory.LocalLFactorData.inv_diff _ hq).continuous.comp cs
  · have h1 : HasPolynomialGrowthOnReal fun τ : ℝ => c * (A : ℂ) ^ (-ς + τ * I + 1 / 2 : ℂ) :=
      (HasPolynomialGrowthOnReal.bdd fun _ => le_rfl).mul (polynomialGrowth_cpow hA (x := -ς + 1 / 2) (by simp))
    have h2 := HasPolynomialGrowthOnReal.prod Finset.univ fun j => ratioR (ς + 1 / 2 + μ' j) (-ς + 1 / 2 + μ j)
      (by have := r1 j; simp; linarith)
    have h3 : HasPolynomialGrowthOnReal fun τ : ℝ => ∏ j, (1 - α' j * (q' j : ℂ) ^ (-(1 - (-ς + τ * I + 1 / 2 : ℂ))))⁻¹ :=
      HasPolynomialGrowthOnReal.prod _ fun j => HasPolynomialGrowthOnReal.bdd (C := (1 - ‖α' j‖ * q' j ^ (-(ς + 1 / 2)))⁻¹) fun τ => by
        rw [norm_inv]; exact inv_anti₀ (sub_pos.2 (lt1 j)) (lo j τ)
    have h4 : HasPolynomialGrowthOnReal fun τ : ℝ => ∏ j, (1 - α j * (q j : ℂ) ^ (-(-ς + τ * I + 1 / 2 : ℂ))) :=
      HasPolynomialGrowthOnReal.prod _ fun j => HasPolynomialGrowthOnReal.bdd (C := 1 + ‖α j‖ * q j ^ (ς - 1 / 2)) fun τ => by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (hq j)), norm_one]
        congr 3; simp; ring
    obtain ⟨C, m, -, h⟩ := ((h1.mul h2).mul h3).mul h4
    refine ⟨C, m, fun τ => le_of_eq_of_le ?_ ((h τ).trans_eq (by rw [Real.rpow_natCast]))⟩
    congr 1
    simp only [γ, LocalFactorsTheory.localGammaFactorProduct, div_inv_eq_mul]
    simp only [LocalFactorsTheory.LocalLFactorData.inv, mul_inv, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, inv_inv]
    have e1 : ∀ j, 1 - (-ς + τ * I + 1 / 2 : ℂ) + μ' j = ς + 1 / 2 + μ' j - τ * I := fun j => by ring
    have e2 : ∀ j, (-ς + τ * I + 1 / 2 : ℂ) + μ j = -ς + 1 / 2 + μ j + τ * I := fun j => by ring
    simp only [e1, e2]; ring
end SymplecticTransfer
