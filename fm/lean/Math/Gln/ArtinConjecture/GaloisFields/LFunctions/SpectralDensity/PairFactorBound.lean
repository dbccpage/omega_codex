import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.WeightBoundOnLine
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem x0_lt (R : ℕ) (a b : ℕ) (ha : a ≤ R) (hb : b ≤ R) (σ : ℝ) (hσ : σ ≤ th R / 10) :
    -2 / ((max (a : ℝ) b) ^ 2 + 1) < -(2 * σ) := by
  have h1 : max (a : ℝ) b ≤ R := max_le (by exact_mod_cast ha) (by exact_mod_cast hb)
  have h2 : -2 / ((max (a : ℝ) b) ^ 2 + 1) ≤ -2 / ((R : ℝ) ^ 2 + 1) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [le_max_left (a : ℝ) b, Nat.cast_nonneg (α := ℝ) a])
  have h3 : th R = 1 / ((R : ℝ) ^ 2 + 1) := rfl
  have h4 : 0 < th R := th_pos R
  have h5 : -2 / ((R : ℝ) ^ 2 + 1) = -2 * th R := by rw [h3]; ring
  linarith

set_option maxHeartbeats 800000 in
theorem exists_pairFactor_bound_on_line (R r : ℕ) (hrR : r + 1 ≤ R) (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ ≤ th R / 10)
    (KL CL : ℝ) (hL1 : ∀ ρ ρ' : Form k, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R →
      IsEntireRankinSelbergExtension (W0 T Tw n gc) ρ ρ' (DEz (W0 T Tw n gc) ρ ρ') ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖DEz (W0 T Tw n gc) ρ ρ' z‖ ≤ KL * ((base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖)) ^ (CL * 1))
    (C4 Kb : ℝ) (hC4 : 0 ≤ C4) (hKb : 0 < Kb)
    (hbr : ∀ ρ ρ' : Form k, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R → ∀ t : ℝ,
      Kb * ((base T).cond ρ * (base T).cond ρ' * (1 + |t|)) ^ (-C4) ≤ ‖(W0 T Tw n gc).DD ρ ρ' (t * I)‖)
    (hc1 : ∀ ρ : Form k, 1 ≤ (base T).cond ρ) (hcS : ∀ ρ : Form k, (base T).cond (conjugateDualForm ρ) = (base T).cond ρ)
    (hrS : ∀ ρ : Form k, (base T).rank (conjugateDualForm ρ) = (base T).rank ρ) (hr1 : ∀ ρ : Form k, 1 ≤ (base T).rank ρ) :
    ∃ B, 0 ≤ B ∧ ∀ (ρ ρ' : Form k) (t t' : ℝ), (base T).rank ρ ≤ r + 1 → (base T).rank ρ' ≤ r + 1 →
      ‖(W0 T Tw n gc).pf 0 (ρ, (σ : ℂ) + t * I) (ρ', (σ : ℂ) + t' * I)‖ ≤
        B * (((base T).cond ρ * (1 + |t|)) * ((base T).cond ρ' * (1 + |t'|))) ^ (2 * |CL| + 2 * C4) := by
  set W := W0 T Tw n gc
  set KL' := max KL 0
  refine ⟨(KL' * (4 : ℝ) ^ |CL| / (2 * σ)) ^ 2 * (Kb⁻¹) ^ 2, by positivity, fun ρ ρ' t t' hρ hρ' => ?_⟩
  have hRρ : (base T).rank ρ ≤ R := le_trans hρ hrR
  have hRρ' : (base T).rank ρ' ≤ R := le_trans hρ' hrR
  set y := (base T).cond ρ * (1 + |t|)
  set y' := (base T).cond ρ' * (1 + |t'|)
  have hy : 1 ≤ y := by nlinarith [hc1 ρ, abs_nonneg t]
  have hy' : 1 ≤ y' := by nlinarith [hc1 ρ', abs_nonneg t']
  set Y := y * y'
  have hY : 1 ≤ Y := by nlinarith
  set s : ℂ := (σ : ℂ) + t * I
  set s' : ℂ := (σ : ℂ) + t' * I
  have hth : th R ≤ 1 := th_le_one R
  obtain ⟨l1, -, -, l4⟩ := line_facts σ t hσ0.le (by linarith)
  obtain ⟨l1', -, -, l4'⟩ := line_facts σ t' hσ0.le (by linarith)
  have hfar : ∀ (ρ₁ ρ₂ : Form k) (z : ℂ), (base T).rank ρ₁ ≤ R → (base T).rank ρ₂ ≤ R →
      (base T).cond ρ₁ * (base T).cond ρ₂ = (base T).cond ρ * (base T).cond ρ' → |z.re| = 2 * σ →
      ‖z‖ ≤ ‖s‖ + ‖s'‖ → ‖W.DL ρ₁ ρ₂ z‖ ≤ KL' * (4 : ℝ) ^ |CL| / (2 * σ) * Y ^ |CL| := by
    intro ρ₁ ρ₂ z h1 h2 hc hzre hzn
    have hz : -2 / ((max ((base T).rank ρ₁ : ℝ) ((base T).rank ρ₂)) ^ 2 + 1) < z.re := by
      have := x0_lt R _ _ h1 h2 σ hσ
      have : -(2 * σ) ≤ z.re := by have := neg_abs_le z.re; linarith
      linarith
    rw [DL_eq_DEz_div_ee W rfl (hr1 ρ₁) (hL1 ρ₁ ρ₂ h1 h2).1 hz, norm_div]
    have hz0 : 2 * σ ≤ ‖z‖ := by rw [← hzre]; exact Complex.abs_re_le_norm z
    have hee : 2 * σ ≤ ‖ee (B := base T) ρ₁ ρ₂ z‖ := by
      unfold ee; split
      · exact hz0
      · simp; linarith
    have hD := (hL1 ρ₁ ρ₂ h1 h2).2 z (by have := neg_abs_le z.re; linarith) (by have := le_abs_self z.re; linarith)
    rw [hc, mul_one] at hD
    have hX1 : 1 ≤ (base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖) := by
      have h1 := hc1 ρ; have h2 := hc1 ρ'
      have h3 : 1 ≤ (base T).cond ρ * (base T).cond ρ' := one_le_mul_of_one_le_of_one_le h1 h2
      have h4 : (1 : ℝ) ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have hX2 : (base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖) ≤ 4 * Y := by
      have : 2 + ‖z‖ ≤ 4 * ((1 + |t|) * (1 + |t'|)) := by nlinarith [abs_nonneg t, abs_nonneg t']
      calc (base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖) ≤ (base T).cond ρ * (base T).cond ρ' * (4 * ((1 + |t|) * (1 + |t'|))) :=
            mul_le_mul_of_nonneg_left this (by nlinarith [hc1 ρ, hc1 ρ'])
        _ = 4 * Y := by simp only [Y, y, y']; ring
    have hX3 : ((base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖)) ^ CL ≤ (4 * Y) ^ |CL| :=
      le_trans (rpow_le_of_one_le hX1 (le_abs_self CL)) (Real.rpow_le_rpow (by linarith) hX2 (abs_nonneg _))
    have hnum : ‖DEz W ρ₁ ρ₂ z‖ ≤ KL' * (4 * Y) ^ |CL| :=
      le_trans hD (mul_le_mul (le_max_left _ _) hX3 (by positivity) (le_max_right _ _))
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hnum
    calc ‖DEz W ρ₁ ρ₂ z‖ / ‖ee (B := base T) ρ₁ ρ₂ z‖ ≤ KL' * ((4 : ℝ) ^ |CL| * Y ^ |CL|) / (2 * σ) :=
          div_le_div₀ (by positivity) hnum (by positivity) hee
      _ = _ := by ring
  have hnear : ∀ (ρ₁ ρ₂ : Form k) (u : ℝ), (base T).rank ρ₁ ≤ R → (base T).rank ρ₂ ≤ R →
      (base T).cond ρ₁ * (base T).cond ρ₂ = (base T).cond ρ * (base T).cond ρ' → |u| ≤ |t| + |t'| →
      ‖(W.DL ρ₁ ρ₂ (u * I))⁻¹‖ ≤ Kb⁻¹ * Y ^ C4 := by
    intro ρ₁ ρ₂ u h1 h2 hc hu
    have hb := hbr ρ₁ ρ₂ h1 h2 u
    rw [hc] at hb
    have hX : (base T).cond ρ * (base T).cond ρ' * (1 + |u|) ≤ Y := by
      have : 1 + |u| ≤ (1 + |t|) * (1 + |t'|) := by nlinarith [abs_nonneg t, abs_nonneg t']
      calc (base T).cond ρ * (base T).cond ρ' * (1 + |u|) ≤ (base T).cond ρ * (base T).cond ρ' * ((1 + |t|) * (1 + |t'|)) :=
            mul_le_mul_of_nonneg_left this (by nlinarith [hc1 ρ, hc1 ρ'])
        _ = Y := by simp only [Y, y, y']; ring
    have hX1 : 0 < (base T).cond ρ * (base T).cond ρ' * (1 + |u|) :=
      mul_pos (mul_pos (by linarith [hc1 ρ]) (by linarith [hc1 ρ'])) (by positivity)
    have hlb : Kb * Y ^ (-C4) ≤ ‖W.DD ρ₁ ρ₂ (u * I)‖ :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX1 hX (by linarith)) hKb.le) hb
    have hlb0 : 0 < Kb * Y ^ (-C4) := mul_pos hKb (Real.rpow_pos_of_pos (by linarith) _)
    have hDL : ‖W.DD ρ₁ ρ₂ (u * I)‖ ≤ ‖W.DL ρ₁ ρ₂ (u * I)‖ ∨ W.DL ρ₁ ρ₂ (u * I) = 0 := by
      unfold TowerWithFamilies.DL; split
      · by_cases hu0 : u = 0
        · right; simp [hu0]
        · left
          rw [norm_div, norm_mul]
          have hz : ‖(u : ℂ) * I‖ ≤ ‖(u : ℂ) * I + 1‖ := by
            have e1 : ‖(u : ℂ) * I‖ = |u| := by simp
            have e2 : ‖(u : ℂ) * I + 1‖ = Real.sqrt (u ^ 2 + 1) := by
              rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
            rw [e1, e2]
            exact Real.abs_le_sqrt (by nlinarith [sq_abs u])
          have hz0 : 0 < ‖(u : ℂ) * I‖ := by simp [hu0]
          rw [le_div_iff₀ hz0]
          exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      · left; exact le_refl _
    rcases hDL with h | h
    · rw [norm_inv]
      rw [show Kb⁻¹ * Y ^ C4 = (Kb * Y ^ (-C4))⁻¹ by rw [mul_inv, Real.rpow_neg (by linarith), inv_inv]]
      exact inv_anti₀ hlb0 (le_trans hlb h)
    · rw [h, inv_zero, norm_zero]; positivity
  have e1 : (0 : ℂ) - s - s' = -s - s' := by ring
  have e2 : (0 : ℂ) + s + s' = s + s' := by ring
  have e3 : (0 : ℂ) + s - s' = ((t - t' : ℝ) : ℂ) * I := by simp [s, s']; ring
  have e4 : (0 : ℂ) + s' - s = ((t' - t : ℝ) : ℂ) * I := by simp [s, s']; ring
  have hre1 : |(-s - s').re| = 2 * σ := by simp [s, s']; rw [abs_of_neg (by linarith)]; ring
  have hre2 : |(s + s').re| = 2 * σ := by simp [s, s']; rw [abs_of_pos (by linarith)]; ring
  have hn1 : ‖-s - s'‖ ≤ ‖s‖ + ‖s'‖ := by
    rw [show -s - s' = -(s + s') by ring, norm_neg]; exact norm_add_le _ _
  have hn2 : ‖s + s'‖ ≤ ‖s‖ + ‖s'‖ := norm_add_le _ _
  have hu1 : |t - t'| ≤ |t| + |t'| := abs_sub _ _
  have hu2 : |t' - t| ≤ |t| + |t'| := by rw [abs_sub_comm]; exact abs_sub _ _
  have f1 := hfar (conjugateDualForm ρ) ρ' (-s - s') (by rw [hrS]; exact hRρ) hRρ' (by rw [hcS]) hre1 hn1
  have f2 := hfar ρ (conjugateDualForm ρ') (s + s') hRρ (by rw [hrS]; exact hRρ') (by rw [hcS]) hre2 hn2
  have f3 := hnear ρ ρ' (t - t') hRρ hRρ' rfl hu1
  have f4 := hnear ρ' ρ (t' - t) hRρ' hRρ (by ring) hu2
  unfold TowerWithFamilies.pf
  simp only
  rw [e1, e2, e3, e4, norm_mul, norm_mul, norm_mul]
  have hYp : Y ^ (2 * |CL| + 2 * C4) = (Y ^ |CL| * Y ^ |CL|) * (Y ^ C4 * Y ^ C4) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [hYp]
  calc ‖W.DL (conjugateDualForm ρ) ρ' (-s - s')‖ * ‖W.DL ρ (conjugateDualForm ρ') (s + s')‖ * ‖(W.DL ρ ρ' (((t - t' : ℝ) : ℂ) * I))⁻¹‖ *
        ‖(W.DL ρ' ρ (((t' - t : ℝ) : ℂ) * I))⁻¹‖
      ≤ (KL' * (4 : ℝ) ^ |CL| / (2 * σ) * Y ^ |CL|) * (KL' * (4 : ℝ) ^ |CL| / (2 * σ) * Y ^ |CL|) *
          (Kb⁻¹ * Y ^ C4) * (Kb⁻¹ * Y ^ C4) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.a12_s4
