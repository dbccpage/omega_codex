import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanData
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.GammaFactorStatement
section
open Complex Filter Topology Set
noncomputable section
namespace UnitaryWhittaker.GammaStripBound

theorem gam_bd {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (a b : ℝ) (ha : 0 < a + n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → δ ≤ |w.im| → ‖Gamma w‖ ≤ C := by
  induction n generalizing a b with
  | zero =>
    have ha' : 0 < a := by simpa using ha
    have hc : ContinuousOn Real.Gamma (Icc a b) := fun x hx =>
      (Real.differentiableAt_Gamma fun m hm => by
        have : x ≤ 0 := by rw [hm]; simp
        linarith [hx.1]).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨|M|, abs_nonneg _, fun w h1 h2 _ => ?_⟩
    have := hM w.re ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at this
    have h3 := LocalFactorsTheory.norm_Gamma_le (w := w) (by linarith)
    linarith [le_abs_self (Real.Gamma w.re), le_abs_self M]
  | succ n ih =>
    obtain ⟨C, C0, h⟩ := ih (a + 1) (b + 1) (by push_cast at ha; linarith)
    refine ⟨C / δ, by positivity, fun w h1 h2 h3 => ?_⟩
    have nw : δ ≤ ‖w‖ := h3.trans (Complex.abs_im_le_norm w)
    have w0 : w ≠ 0 := fun e => by rw [e] at nw; simp at nw; linarith
    have := h (w + 1) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    rw [Complex.Gamma_add_one w w0, norm_mul] at this
    rw [le_div_iff₀ hδ]
    nlinarith [norm_nonneg (Gamma w)]
theorem gam_bd' {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → δ ≤ |w.im| → ‖Gamma w‖ ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  exact gam_bd hδ n a b (by linarith)
theorem gam_ne {w : ℂ} (h : w.im ≠ 0) : Gamma w ≠ 0 := Complex.Gamma_ne_zero fun m e => h (by rw [e]; simp)
theorem norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have e1 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by simp; exact le_abs_self _)
  have e2 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by simp; exact neg_le_abs _)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have := norm_sub_le (cexp (-z * I)) (cexp (z * I))
  simp only [Complex.norm_ofNat]
  linarith
theorem inv_gam_bd (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖(Gamma w)⁻¹‖ ≤ C * Real.exp (Real.pi * |w.im|) := by
  obtain ⟨C1, c1, h1⟩ := gam_bd' one_pos (1 - b) (1 - a)
  obtain ⟨C2, h2⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (s := Icc a b)).exists_bound_of_continuousOn
    (f := fun s : ℂ => (Gamma s)⁻¹) differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨C1 + |C2|, by positivity, fun w p q => ?_⟩
  have E : 1 ≤ Real.exp (Real.pi * |w.im|) := Real.one_le_exp (by positivity)
  by_cases hy : |w.im| ≤ 1
  · have := h2 w (by rw [Complex.mem_reProdIm]; exact ⟨⟨p, q⟩, abs_le.1 hy⟩)
    calc _ ≤ |C2| := this.trans (le_abs_self _)
      _ ≤ (C1 + |C2|) * 1 := by linarith
      _ ≤ _ := by gcongr
  · push Not at hy
    have y0 : w.im ≠ 0 := fun e => by rw [e] at hy; simp at hy; linarith
    have y1 : (1 - w).im ≠ 0 := by simpa using y0
    have g0 := gam_ne y0
    have g1 := gam_ne y1
    have r := Complex.Gamma_mul_Gamma_one_sub w
    have s0 : Complex.sin (Real.pi * w) ≠ 0 := fun e => by
      rw [e, div_zero] at r; exact mul_ne_zero g0 g1 r
    have pi0 : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have e : (Gamma w)⁻¹ = Gamma (1 - w) * Complex.sin (Real.pi * w) / Real.pi := by
      rw [eq_div_iff s0] at r
      generalize Complex.sin (Real.pi * w) = S at r ⊢
      field_simp
      linear_combination -r
    have b1 := h1 (1 - w) (by simp; linarith) (by simp; linarith) (by simpa using hy.le)
    have b2 := norm_sin_le (Real.pi * w)
    have im : ((Real.pi : ℂ) * w).im = Real.pi * w.im := by simp
    rw [im, abs_mul, abs_of_pos Real.pi_pos] at b2
    have n1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ Real.pi_pos]
    calc _ ≤ C1 * Real.exp (Real.pi * |w.im|) := by gcongr
      _ ≤ (C1 + |C2|) * Real.exp (Real.pi * |w.im|) * Real.pi := by
        have : 0 < Real.exp (Real.pi * |w.im|) := Real.exp_pos _
        nlinarith [abs_nonneg C2, mul_nonneg (abs_nonneg C2) this.le, mul_nonneg c1 this.le]
theorem ratio_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖Gamma (α + y * I) / Gamma ((α + r : ℝ) + y * I)‖ ≤ C := by
  set B : ℝ := ∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((r : ℂ) - 1)‖ with hB
  have g0 : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  refine ⟨B / Real.Gamma r, div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _) g0.le, fun y => ?_⟩
  set z : ℂ := α + y * I with hz
  have zre : z.re = α := by simp [hz]
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := z) (t := r) (by rw [zre]; exact hα) (by simpa using hr)
  have e : ((α + r : ℝ) : ℂ) + y * I = z + r := by rw [hz]; push_cast; ring
  have n : Gamma (z + r) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [zre]; linarith)
  have gr : Gamma (r : ℂ) = (Real.Gamma r : ℂ) := (Complex.Gamma_ofReal r)
  have gr0 : (Real.Gamma r : ℂ) ≠ 0 := by exact_mod_cast g0.ne'
  rw [e]
  rw [gr] at h
  have q : Gamma z / Gamma (z + r) = betaIntegral z r / (Real.Gamma r : ℂ) := by
    field_simp
    linear_combination h
  rw [q, norm_div, Complex.norm_real, Real.norm_of_nonneg g0.le]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr_ae (.of_forall fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  simp [zre]
def GammaRatioPolynomialBound (δ α β : ℝ) : Prop := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y : ℝ, δ ≤ |y| →
  ‖Gamma (α + y * I) / Gamma (β + y * I)‖ ≤ C * |y| ^ N
theorem gammaRatioPolynomialBound_of_add_nat_left {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {α β : ℝ} (h : GammaRatioPolynomialBound δ (α + n) β) : GammaRatioPolynomialBound δ α β := by
  induction n generalizing α with
  | zero => simpa using h
  | succ n ih =>
    refine ih ?_
    obtain ⟨C, N, C0, b⟩ := h
    refine ⟨C / δ, N, by positivity, fun y hy => ?_⟩
    set w : ℂ := ((α + n : ℝ) : ℂ) + y * I with hw
    have nw : δ ≤ ‖w‖ := hy.trans (by simpa [hw] using Complex.abs_im_le_norm w)
    have w0 : w ≠ 0 := fun e => by rw [e] at nw; simp at nw; linarith
    have e : ((α + (n + 1 : ℕ) : ℝ) : ℂ) + y * I = w + 1 := by rw [hw]; push_cast; ring
    have := b y hy
    rw [e, Complex.Gamma_add_one w w0, mul_div_assoc, norm_mul] at this
    have p : 0 ≤ ‖Gamma w / Gamma (β + y * I)‖ := norm_nonneg _
    calc _ ≤ (‖w‖ * ‖Gamma w / Gamma (β + y * I)‖) / δ := by
          rw [le_div_iff₀ hδ]; nlinarith
      _ ≤ C * |y| ^ N / δ := by gcongr
      _ = _ := by ring
theorem gammaRatioPolynomialBound_of_add_nat_right {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {α β : ℝ} (h : GammaRatioPolynomialBound δ α (β + n)) : GammaRatioPolynomialBound δ α β := by
  induction n generalizing β with
  | zero => simpa using h
  | succ n ih =>
    refine ih ?_
    obtain ⟨C, N, C0, b⟩ := h
    set B := β + n with hB
    refine ⟨C * (|B| / δ + 1), N + 1, by positivity, fun y hy => ?_⟩
    set w : ℂ := ((B : ℝ) : ℂ) + y * I with hw
    have y0 : y ≠ 0 := fun e => by rw [e] at hy; simp at hy; linarith
    have w0 : w ≠ 0 := fun e => y0 (by simpa [hw] using congrArg Complex.im e)
    have e : ((β + (n + 1 : ℕ) : ℝ) : ℂ) + y * I = w + 1 := by rw [hw, hB]; push_cast; ring
    have := b y hy
    rw [e, Complex.Gamma_add_one w w0] at this
    have gw : Gamma w ≠ 0 := gam_ne (by simpa [hw] using y0)
    have q : Gamma (α + y * I) / Gamma w = w * (Gamma (α + y * I) / (w * Gamma w)) := by field_simp
    have nw : ‖w‖ ≤ (|B| / δ + 1) * |y| := by
      have h1 : ‖w‖ ≤ |B| + |y| := by
        refine (norm_add_le _ _).trans ?_
        simp
      have h2 : |B| ≤ |B| / δ * |y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; gcongr
      linarith
    rw [q, norm_mul]
    calc _ ≤ ((|B| / δ + 1) * |y|) * (C * |y| ^ N) := by gcongr
      _ = _ := by ring
theorem gam_pol {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) : GammaRatioPolynomialBound δ α β := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-α)
  obtain ⟨n', hn'⟩ := exists_nat_gt (α + n - β)
  refine gammaRatioPolynomialBound_of_add_nat_left hδ n (gammaRatioPolynomialBound_of_add_nat_right hδ n' ?_)
  obtain ⟨C, C0, h⟩ := ratio_pos (α := α + n) (r := β + n' - (α + n)) (by linarith) (by linarith)
  refine ⟨C, 0, C0, fun y _ => ?_⟩
  have := h y
  rw [show α + n + (β + n' - (α + n)) = β + n' by ring] at this
  simpa using this
end UnitaryWhittaker.GammaStripBound
end
end
section
open Complex Filter Topology Set
noncomputable section
namespace UnitaryWhittaker.GammaStripBound

def At (a : ℂ) (β l κ : ℝ) (t : ℂ) : ℂ := a * cexp (β * t) * (Gamma (l * t + κ))⁻¹
structure Gd (A B : ℂ → ℂ) : Prop where
  dA : Differentiable ℂ A
  dB : Differentiable ℂ B
  nA : ∀ t : ℂ, 0 < t.re → A t ≠ 0
  nB : ∀ t : ℂ, t.re < 1 → B t ≠ 0
  nI : ∀ t : ℂ, 1 ≤ |t.im| → A t ≠ 0 ∧ B t ≠ 0
  up : ∀ x y : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℂ, x ≤ t.re → t.re ≤ y →
    ‖A t‖ ≤ C * Real.exp (C * |t.im|) ∧ ‖B t‖ ≤ C * Real.exp (C * |t.im|)
  lo : ∀ x y : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℂ, x ≤ t.re → t.re ≤ y → 1 ≤ |t.im| → ‖(A t)⁻¹‖ ≤ C ∧ ‖(B t)⁻¹‖ ≤ C
  po : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ t : ℂ, t.re = σ → 1 ≤ |t.im| →
    ‖A t / B t‖ ≤ C * |t.im| ^ N ∧ ‖B t / A t‖ ≤ C * |t.im| ^ N
theorem dualGammaFactorBounds_one : Gd (fun _ => 1) fun _ => 1 := by
  refine ⟨differentiable_const _, differentiable_const _, fun _ _ => one_ne_zero, fun _ _ => one_ne_zero,
    fun _ _ => ⟨one_ne_zero, one_ne_zero⟩, fun _ _ => ⟨1, le_rfl, fun t _ _ => ?_⟩, fun _ _ => ⟨1, le_rfl, fun t _ _ _ => by simp⟩,
    fun _ => ⟨1, 0, le_rfl, fun t _ _ => by simp⟩⟩
  have : (1 : ℝ) ≤ Real.exp (1 * |t.im|) := Real.one_le_exp (by positivity)
  simp

section
variable {a : ℂ} {β l κ : ℝ}
theorem at_diff : Differentiable ℂ (At a β l κ) := by
  have : Differentiable ℂ fun t : ℂ => (Gamma (l * t + κ))⁻¹ :=
    differentiable_one_div_Gamma.comp (f := fun t : ℂ => (l : ℂ) * t + κ) (by fun_prop)
  unfold At
  exact ((differentiable_const _).mul (by fun_prop)).mul this
theorem exp_bd (β x y : ℝ) {t : ℂ} (h1 : x ≤ t.re) (h2 : t.re ≤ y) : ‖cexp (β * t)‖ ≤ Real.exp (|β| * (|x| + |y|)) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e : ((β : ℂ) * t).re = β * t.re := by simp
  rw [e]
  have : |t.re| ≤ |x| + |y| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x, le_abs_self y, abs_nonneg x, abs_nonneg y]
  calc _ ≤ |β * t.re| := le_abs_self _
    _ = |β| * |t.re| := abs_mul ..
    _ ≤ _ := by gcongr
theorem at_up (hl : 0 < l) (x y : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℂ, x ≤ t.re → t.re ≤ y →
    ‖At a β l κ t‖ ≤ C * Real.exp (C * |t.im|) := by
  obtain ⟨C, C0, h⟩ := inv_gam_bd (l * x + κ) (l * y + κ)
  set E := Real.exp (|β| * (|x| + |y|)) with hE
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  have P : 0 ≤ ‖a‖ * E * C := by positivity
  have pl : 0 ≤ Real.pi * l := by positivity
  refine ⟨1 + ‖a‖ * E * C + Real.pi * l, by linarith, fun t p q => ?_⟩
  have re : ((l : ℂ) * t + κ).re = l * t.re + κ := by simp
  have im : ((l : ℂ) * t + κ).im = l * t.im := by simp
  have b := h (l * t + κ) (by rw [re]; nlinarith) (by rw [re]; nlinarith)
  rw [im, abs_mul, abs_of_pos hl] at b
  have b2 := exp_bd β x y p q
  rw [At, norm_mul, norm_mul]
  calc _ ≤ ‖a‖ * E * (C * Real.exp (Real.pi * (l * |t.im|))) := by gcongr
    _ = (‖a‖ * E * C) * Real.exp ((Real.pi * l) * |t.im|) := by ring_nf
    _ ≤ _ := by
      gcongr
      · linarith
      · linarith
theorem at_inv (a0 : a ≠ 0) (t : ℂ) : (At a β l κ t)⁻¹ = a⁻¹ * cexp ((-β : ℝ) * t) * Gamma (l * t + κ) := by
  rw [At, mul_inv, mul_inv, inv_inv, ← Complex.exp_neg]
  push_cast
  rw [neg_mul]
theorem at_lo (a0 : a ≠ 0) (hl : 0 < l) (x y : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℂ, x ≤ t.re → t.re ≤ y → 1 ≤ |t.im| →
    ‖(At a β l κ t)⁻¹‖ ≤ C := by
  obtain ⟨C, C0, h⟩ := gam_bd' hl (l * x + κ) (l * y + κ)
  set E := Real.exp (|-β| * (|x| + |y|)) with hE
  have E0 : 0 ≤ E := (Real.exp_pos _).le
  have P : 0 ≤ ‖a⁻¹‖ * E * C := by positivity
  refine ⟨1 + ‖a⁻¹‖ * E * C, by linarith, fun t p q r => ?_⟩
  have re : ((l : ℂ) * t + κ).re = l * t.re + κ := by simp
  have im : ((l : ℂ) * t + κ).im = l * t.im := by simp
  have b := h (l * t + κ) (by rw [re]; nlinarith) (by rw [re]; nlinarith) (by
    rw [im, abs_mul, abs_of_pos hl]; nlinarith)
  have b2 := exp_bd (-β) x y p q
  rw [at_inv a0, norm_mul, norm_mul]
  calc _ ≤ ‖a⁻¹‖ * E * C := by gcongr
    _ ≤ _ := by linarith
theorem at_ratio (a0 : a ≠ 0) (hl : 0 < l) (σ : ℝ) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ t : ℂ, t.re = σ → 1 ≤ |t.im| →
    ‖At a β l κ t / At a β l κ (1 - t)‖ ≤ C * |t.im| ^ N := by
  obtain ⟨C, N, C0, h⟩ := gam_pol hl (l * (1 - σ) + κ) (l * σ + κ)
  set E := Real.exp (β * σ) / Real.exp (β * (1 - σ)) with hE
  have E0 : 0 ≤ E := by positivity
  have P : 0 ≤ E * (C * l ^ N) := by positivity
  refine ⟨1 + E * (C * l ^ N), N, by linarith, fun t p q => ?_⟩
  have y0 : t.im ≠ 0 := fun e => by rw [e] at q; simp at q; linarith
  set Y := l * t.im with hY
  have aY : l ≤ |Y| := by rw [hY, abs_mul, abs_of_pos hl]; nlinarith
  have b := h Y aY
  have w1 : (l : ℂ) * t + κ = ((l * σ + κ : ℝ) : ℂ) + Y * I := by
    apply Complex.ext <;> simp [hY, p]
  have w2 : (starRingEnd ℂ) ((l : ℂ) * (1 - t) + κ) = ((l * (1 - σ) + κ : ℝ) : ℂ) + Y * I := by
    apply Complex.ext <;> simp [hY, p]
  have g1 : Gamma (l * t + κ) ≠ 0 := gam_ne (by simp [hl.ne', y0])
  have g2 : Gamma (l * (1 - t) + κ) ≠ 0 := gam_ne (by simp [hl.ne', y0])
  have e : At a β l κ t / At a β l κ (1 - t) =
      cexp (β * t) / cexp (β * (1 - t)) * (Gamma (l * (1 - t) + κ) / Gamma (l * t + κ)) := by
    simp only [At]
    field_simp
  have n2 : ‖Gamma (l * (1 - t) + κ)‖ = ‖Gamma (((l * (1 - σ) + κ : ℝ) : ℂ) + Y * I)‖ := by
    rw [← w2, Complex.Gamma_conj, Complex.norm_conj]
  have n3 : ‖cexp (β * t) / cexp (β * (1 - t))‖ = E := by
    rw [norm_div, Complex.norm_exp, Complex.norm_exp, hE]
    simp [p]
  have n4 : ‖Gamma (l * (1 - t) + κ) / Gamma (l * t + κ)‖ ≤ C * |Y| ^ N := by
    rw [norm_div, n2, w1, ← norm_div]; exact b
  have n5 : |Y| ^ N = l ^ N * |t.im| ^ N := by rw [hY, abs_mul, abs_of_pos hl, mul_pow]
  rw [e, norm_mul, n3]
  have T : 0 ≤ |t.im| ^ N := by positivity
  calc _ ≤ E * (C * |Y| ^ N) := by gcongr
    _ = E * (C * l ^ N) * |t.im| ^ N := by rw [n5]; ring
    _ ≤ _ := by gcongr; linarith
theorem at_ne (a0 : a ≠ 0) (hl : 0 < l) (hκ : 0 ≤ κ) {t : ℂ} (h : 0 < t.re) : At a β l κ t ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero a0 (Complex.exp_ne_zero _)) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_))
  simp; positivity
theorem at_ne' (a0 : a ≠ 0) (hl : 0 < l) {t : ℂ} (h : 1 ≤ |t.im|) : At a β l κ t ≠ 0 := by
  have y0 : t.im ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  exact mul_ne_zero (mul_ne_zero a0 (Complex.exp_ne_zero _)) (inv_ne_zero (gam_ne (by simp [hl.ne', y0])))
theorem gd_expMulInvGamma_one_sub (a0 : a ≠ 0) (hl : 0 < l) (hκ : 0 ≤ κ) : Gd (At a β l κ) fun t => At a β l κ (1 - t) := by
  refine ⟨at_diff, at_diff.comp (f := fun t : ℂ => 1 - t) (by fun_prop), fun t h => at_ne a0 hl hκ h,
    fun t h => at_ne a0 hl hκ (by simp; linarith),
    fun t h => ⟨at_ne' a0 hl h, at_ne' a0 hl (by simpa using h)⟩, fun x y => ?_, fun x y => ?_, fun σ => ?_⟩
  · obtain ⟨C, C1, h⟩ := at_up (a := a) (β := β) (κ := κ) hl x y
    obtain ⟨D, D1, h'⟩ := at_up (a := a) (β := β) (κ := κ) hl (1 - y) (1 - x)
    refine ⟨C + D, by linarith, fun t p q => ⟨(h t p q).trans ?_, (h' (1 - t) (by simp; linarith) (by simp; linarith)).trans ?_⟩⟩
    · gcongr <;> linarith
    · simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
      gcongr <;> linarith
  · obtain ⟨C, C1, h⟩ := at_lo (β := β) (κ := κ) a0 hl x y
    obtain ⟨D, D1, h'⟩ := at_lo (β := β) (κ := κ) a0 hl (1 - y) (1 - x)
    refine ⟨C + D, by linarith, fun t p q r => ⟨(h t p q r).trans (by linarith), (h' (1 - t) (by simp; linarith) (by simp; linarith)
      (by simpa using r)).trans (by linarith)⟩⟩
  · obtain ⟨C, N, C1, h⟩ := at_ratio (β := β) (κ := κ) a0 hl σ
    obtain ⟨D, M, D1, h'⟩ := at_ratio (β := β) (κ := κ) a0 hl (1 - σ)
    refine ⟨C + D, N + M, by linarith, fun t p q => ⟨(h t p q).trans ?_, ?_⟩⟩
    · gcongr
      · linarith
      · omega
    · have := h' (1 - t) (by simp [p]) (by simpa using q)
      rw [sub_sub_cancel] at this
      refine this.trans ?_
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
      gcongr
      · linarith
      · omega
end
theorem cp {q : ℝ} (hq : 0 < q) (z : ℂ) : ((q : ℂ) ^ (-z))⁻¹ = cexp ((Real.log q : ℝ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le, ← Complex.exp_neg]
  congr 1; ring
theorem exists_iC_eq_At_one (l : ℤ) : ∃ (a : ℂ) (β κ : ℝ), a ≠ 0 ∧ 0 ≤ κ ∧ RankinSelbergTheory.iC l = At a β 1 κ := by
  set L := Real.log (2 * Real.pi) with hL
  set κ : ℝ := (l.natAbs : ℝ) / 2 with hκ
  refine ⟨2⁻¹ * cexp (L * κ), L, κ, mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), by positivity, funext fun t => ?_⟩
  have k : (l.natAbs : ℂ) / 2 = (κ : ℂ) := by rw [hκ]; push_cast; rfl
  have p : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [RankinSelbergTheory.iC, k, Complex.Gammaℂ_def, mul_inv, mul_inv, p, cp (by positivity), At, mul_add, Complex.exp_add]
  simp only [Complex.ofReal_one, one_mul]
  ring
theorem exists_iR_eq_At_half (e : ℕ) : ∃ (a : ℂ) (β κ : ℝ), a ≠ 0 ∧ 0 ≤ κ ∧ RankinSelbergTheory.iR e = At a β (1 / 2) κ := by
  set L := Real.log Real.pi with hL
  set ε : ℝ := ((e % 2 : ℕ) : ℝ) with hε
  refine ⟨cexp (L * (ε / 2 : ℝ)), (L / 2 : ℝ), (ε / 2 : ℝ), Complex.exp_ne_zero _, by positivity, funext fun t => ?_⟩
  have k : ((e % 2 : ℕ) : ℂ) = (ε : ℂ) := by rw [hε]; push_cast; rfl
  have z : ((1 / 2 : ℝ) : ℂ) * t + ((ε / 2 : ℝ) : ℂ) = (t + ε) / 2 := by push_cast; ring
  rw [RankinSelbergTheory.iR, k, Complex.Gammaℝ_def, mul_inv, At, z, neg_div, cp Real.pi_pos, ← Complex.exp_add]
  congr 2
  push_cast; ring
theorem gd_iC_one_sub (l : ℤ) : Gd (RankinSelbergTheory.iC l) fun t => RankinSelbergTheory.iC l (1 - t) := by
  obtain ⟨a, β, κ, a0, k0, e⟩ := exists_iC_eq_At_one l
  rw [e]; exact gd_expMulInvGamma_one_sub a0 one_pos k0
theorem gd_iR_one_sub (e : ℕ) : Gd (RankinSelbergTheory.iR e) fun t => RankinSelbergTheory.iR e (1 - t) := by
  obtain ⟨a, β, κ, a0, k0, e'⟩ := exists_iR_eq_At_half e
  rw [e']; exact gd_expMulInvGamma_one_sub a0 (by norm_num) k0
end UnitaryWhittaker.GammaStripBound
end
end
section
open Complex Filter Topology Set
noncomputable section
namespace UnitaryWhittaker.GammaStripBound
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

structure VerticalStripFactorBounds (Q Q' : ℂ → X → Prop) (L L' : ℂ → X → ℂ) : Prop where
  d1 : ∀ s, Differentiable ℂ (L s)
  d2 : ∀ s, Differentiable ℂ (L' s)
  up : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℂ) (p : X), |s.re| ≤ R → ‖p‖ ≤ R →
    ‖L s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖L' s p‖ ≤ C * Real.exp (C * |s.im|)
  e1 : ∀ p, Differentiable ℂ (L · p)
  e2 : ∀ p, Differentiable ℂ (L' · p)
  n1 : ∀ s p, Q s p → L s p ≠ 0
  n2 : ∀ s p, Q' s p → L' s p ≠ 0
  nI : ∀ (s : ℂ) (p : X), 1 + 2 * ‖p‖ ≤ |s.im| → L s p ≠ 0 ∧ L' s p ≠ 0
  lo : ∀ (p : X) (a b : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 + 2 * ‖p‖ ≤ |s.im| →
    ‖(L s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖(L' s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|)
  po : ∀ (p : X) (σ : ℝ), ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ s : ℂ, s.re = σ → 1 + 2 * ‖p‖ ≤ |s.im| →
    ‖L s p / L' s p‖ ≤ C * |s.im| ^ N ∧ ‖L' s p / L s p‖ ≤ C * |s.im| ^ N
theorem mul_E {a b C D Y : ℝ} (C1 : 1 ≤ C) (D1 : 1 ≤ D) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ C * Real.exp (C * Y)) (h2 : b ≤ D * Real.exp (D * Y)) :
    a * b ≤ (C * D + C + D) * Real.exp ((C * D + C + D) * Y) := by
  have CD : 0 ≤ C * D := by positivity
  calc a * b ≤ (C * Real.exp (C * Y)) * (D * Real.exp (D * Y)) := by gcongr
    _ = C * D * Real.exp ((C + D) * Y) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      · linarith
      · linarith
theorem VerticalStripFactorBounds.mul {Q Q' : ℂ → X → Prop} {L L' M M' : ℂ → X → ℂ} (h : VerticalStripFactorBounds Q Q' L L') (g : VerticalStripFactorBounds Q Q' M M') :
    VerticalStripFactorBounds Q Q' (fun s p => L s p * M s p) fun s p => L' s p * M' s p := by
  refine ⟨fun s => (h.d1 s).mul (g.d1 s), fun s => (h.d2 s).mul (g.d2 s), fun R => ?_, fun p => (h.e1 p).mul (g.e1 p),
    fun p => (h.e2 p).mul (g.e2 p), fun s p q => mul_ne_zero (h.n1 s p q) (g.n1 s p q),
    fun s p q => mul_ne_zero (h.n2 s p q) (g.n2 s p q),
    fun s p q => ⟨mul_ne_zero (h.nI s p q).1 (g.nI s p q).1, mul_ne_zero (h.nI s p q).2 (g.nI s p q).2⟩, fun p a b => ?_, fun p σ => ?_⟩
  · obtain ⟨C, C1, u⟩ := h.up R
    obtain ⟨D, D1, v⟩ := g.up R
    refine ⟨C * D + C + D, by nlinarith, fun s p a b => ?_⟩
    rw [norm_mul, norm_mul]
    exact ⟨mul_E C1 D1 (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (u s p a b).1 (v s p a b).1,
      mul_E C1 D1 (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (u s p a b).2 (v s p a b).2⟩
  · obtain ⟨C, C1, u⟩ := h.lo p a b
    obtain ⟨D, D1, v⟩ := g.lo p a b
    refine ⟨C * D + C + D, by nlinarith, fun s x y z => ?_⟩
    rw [mul_inv, mul_inv, norm_mul, norm_mul]
    exact ⟨mul_E C1 D1 (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (u s x y z).1 (v s x y z).1,
      mul_E C1 D1 (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (u s x y z).2 (v s x y z).2⟩
  · obtain ⟨C, N, C1, u⟩ := h.po p σ
    obtain ⟨D, M, D1, v⟩ := g.po p σ
    refine ⟨C * D, N + M, by nlinarith, fun s x y => ?_⟩
    rw [mul_div_mul_comm, mul_div_mul_comm, norm_mul, norm_mul, pow_add]
    have e : C * D * (|s.im| ^ N * |s.im| ^ M) = (C * |s.im| ^ N) * (D * |s.im| ^ M) := by ring
    rw [e]
    exact ⟨mul_le_mul (u s x y).1 (v s x y).1 (norm_nonneg _) (by positivity),
      mul_le_mul (u s x y).2 (v s x y).2 (norm_nonneg _) (by positivity)⟩
theorem VerticalStripFactorBounds.const (Q Q' : ℂ → X → Prop) {c : ℂ} (c0 : c ≠ 0) : VerticalStripFactorBounds Q Q' (fun _ _ => c) fun _ _ => 1 := by
  have n0 : 0 ≤ ‖c‖ := norm_nonneg _
  have n1 : 0 ≤ ‖c⁻¹‖ := norm_nonneg _
  set C := 1 + ‖c‖ + ‖c⁻¹‖ with hC
  have C1 : 1 ≤ C := by linarith
  have E : ∀ Y : ℝ, 0 ≤ Y → C ≤ C * Real.exp (C * Y) := fun Y hY =>
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
  refine ⟨fun _ => differentiable_const _, fun _ => differentiable_const _, fun R => ⟨C, C1, fun s p _ _ => ?_⟩,
    fun _ => differentiable_const _, fun _ => differentiable_const _, fun _ _ _ => c0, fun _ _ _ => one_ne_zero,
    fun _ _ _ => ⟨c0, one_ne_zero⟩, fun p a b => ⟨C, C1, fun s _ _ _ => ?_⟩, fun p σ => ⟨C, 0, C1, fun s _ _ => ?_⟩⟩
  · have := E _ (abs_nonneg s.im)
    exact ⟨by linarith, by simp only [norm_one]; linarith⟩
  · have := E _ (abs_nonneg s.im)
    exact ⟨by linarith, by simp only [inv_one, norm_one]; linarith⟩
  · simp only [pow_zero, mul_one, div_one, one_div]
    exact ⟨by linarith, by linarith⟩
theorem VerticalStripFactorBounds.prod {ι : Type} {Q Q' : ℂ → X → Prop} (t : Finset ι) {L L' : ι → ℂ → X → ℂ} (h : ∀ i ∈ t, VerticalStripFactorBounds Q Q' (L i) (L' i)) :
    VerticalStripFactorBounds Q Q' (fun s p => ∏ i ∈ t, L i s p) fun s p => ∏ i ∈ t, L' i s p := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using VerticalStripFactorBounds.const Q Q' (c := 1) one_ne_zero
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem VerticalStripFactorBounds.shift {Q Q' : ℂ → X → Prop} {A B : ℂ → ℂ} (hd : Gd A B) {x : X → ℂ} (hx : Differentiable ℂ x)
    (hn : ∀ p, ‖x p‖ ≤ 2 * ‖p‖) (hQ : ∀ s p, Q s p → 0 < (s + x p).re) (hQ' : ∀ s p, Q' s p → (s + x p).re < 1) :
    VerticalStripFactorBounds Q Q' (fun s p => A (s + x p)) fun s p => B (s + x p) := by
  have re : ∀ p, |(x p).re| ≤ 2 * ‖p‖ := fun p => (Complex.abs_re_le_norm _).trans (hn p)
  have im : ∀ p, |(x p).im| ≤ 2 * ‖p‖ := fun p => (Complex.abs_im_le_norm _).trans (hn p)
  have i1 : ∀ (s : ℂ) (p : X), 1 + 2 * ‖p‖ ≤ |s.im| → 1 ≤ |(s + x p).im| := fun s p q => by
    have i := im p
    simp only [Complex.add_im]
    have := abs_sub_abs_le_abs_sub s.im (-(x p).im)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  refine ⟨fun s => hd.dA.comp (by fun_prop), fun s => hd.dB.comp (by fun_prop), fun R => ?_,
    fun p => hd.dA.comp (by fun_prop), fun p => hd.dB.comp (by fun_prop), fun s p q => hd.nA _ (hQ s p q),
    fun s p q => hd.nB _ (hQ' s p q), fun s p q => hd.nI _ (i1 s p q), fun p a b => ?_, fun p σ => ?_⟩
  · obtain ⟨C, C1, u⟩ := hd.up (-(3 * R)) (3 * R)
    set D := C * Real.exp (C * (2 * |R|)) + C with hD
    have E0 : 0 < C * Real.exp (C * (2 * |R|)) := by positivity
    refine ⟨D, by linarith, fun s p a b => ?_⟩
    have r := re p
    have i := im p
    have R' : ‖p‖ ≤ |R| := b.trans (le_abs_self _)
    have h1 := abs_le.1 a
    have h2 := abs_le.1 r
    have t := u (s + x p) (by simp only [Complex.add_re]; linarith) (by simp only [Complex.add_re]; linarith)
    have im2 : |(s + x p).im| ≤ |s.im| + 2 * |R| := by
      simp only [Complex.add_im]; exact (abs_add_le _ _).trans (by linarith)
    have key : C * Real.exp (C * |(s + x p).im|) ≤ D * Real.exp (D * |s.im|) := by
      have Y : 0 ≤ |s.im| := abs_nonneg _
      calc _ ≤ C * Real.exp (C * (|s.im| + 2 * |R|)) := by gcongr
        _ = C * Real.exp (C * (2 * |R|)) * Real.exp (C * |s.im|) := by rw [mul_add, Real.exp_add]; ring
        _ ≤ _ := by
          gcongr
          · linarith
          · linarith
    exact ⟨t.1.trans key, t.2.trans key⟩
  · obtain ⟨C, C1, u⟩ := hd.lo (a - 2 * ‖p‖) (b + 2 * ‖p‖)
    refine ⟨C, C1, fun s h1 h2 h3 => ?_⟩
    have r := abs_le.1 (re p)
    have i := im p
    have := i1 s p h3
    have t := u (s + x p) (by simp only [Complex.add_re]; linarith) (by simp only [Complex.add_re]; linarith) this
    have E : C ≤ C * Real.exp (C * |s.im|) := le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    exact ⟨t.1.trans E, t.2.trans E⟩
  · obtain ⟨C, N, C1, u⟩ := hd.po (σ + (x p).re)
    have P : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    refine ⟨C * 2 ^ N, N, by nlinarith, fun s h1 h3 => ?_⟩
    have i := im p
    have l1 := i1 s p h3
    have l2 : |(s + x p).im| ≤ 2 * |s.im| := by
      simp only [Complex.add_im]
      refine (abs_add_le _ _).trans ?_
      linarith
    have t := u (s + x p) (by simp only [Complex.add_re, h1]) l1
    have key : C * |(s + x p).im| ^ N ≤ C * 2 ^ N * |s.im| ^ N := by
      rw [mul_assoc, ← mul_pow]; gcongr
    exact ⟨t.1.trans key, t.2.trans key⟩
end UnitaryWhittaker.GammaStripBound
end
end
section
open Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.GammaStripBound
open ArchimedeanWhittakerTheory.R (st off)
open BaseChangeAndInduction
open TotallyRealFunctoriality.Rx (ComplexGammaRatio)
variable {m n : ℕ}

def sc (kk : Fin m → ℕ) (i : Fin m) : Prop := ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kk j
def HasDisjointPairBlocksAt (kk : Fin m → ℕ) : Prop := ∀ i, 0 < kk i → ∃ j : Fin m, j.val = i.val + 1 ∧ kk j = 0
def nx (i : Fin m) : Fin m := if h : ∃ j : Fin m, j.val = i.val + 1 then h.choose else i
section
variable {kk : Fin m → ℕ} {i : Fin m}
theorem nextIndex_val (h : HasDisjointPairBlocksAt kk) (hi : 0 < kk i) : (nx i).val = i.val + 1 := by
  have e : ∃ j : Fin m, j.val = i.val + 1 := (h i hi).imp fun _ x => x.1
  rw [nx, dif_pos e]; exact e.choose_spec
theorem blockWeight_nextIndex_eq_zero (h : HasDisjointPairBlocksAt kk) (hi : 0 < kk i) : kk (nx i) = 0 := by
  obtain ⟨j, a, b⟩ := h i hi
  have : nx i = j := Fin.ext ((nextIndex_val h hi).trans a.symm)
  rw [this, b]
theorem sc_z (h : HasDisjointPairBlocksAt kk) (hs : sc kk i) : kk i = 0 := by
  obtain ⟨j, a, b⟩ := hs
  have : nx j = i := Fin.ext ((nextIndex_val h b).trans a)
  rw [← this, blockWeight_nextIndex_eq_zero h b]
def PairBlockProduct (kk : Fin m → ℕ) (f : Fin m → ℂ) (i : Fin m) : ℂ :=
  if sc kk i then 1 else if 0 < kk i then f i * f (nx i) else f i
theorem Gp_eq_one_of_sc (f : Fin m → ℂ) (h : sc kk i) : PairBlockProduct kk f i = 1 := if_pos h
theorem Gp_eq_self_of_eq_zero (f : Fin m → ℂ) (h : ¬ sc kk i) (k : kk i = 0) : PairBlockProduct kk f i = f i := by simp [PairBlockProduct, h, k]
theorem Gp_eq_mul_nx_of_pos (f : Fin m → ℂ) (h : ¬ sc kk i) (k : 0 < kk i) : PairBlockProduct kk f i = f i * f (nx i) := by simp [PairBlockProduct, h, k]
theorem prod_eq_prod_pairBlocks (h : HasDisjointPairBlocksAt kk) (f : Fin m → ℂ) : ∏ i, f i = ∏ i, PairBlockProduct kk f i := by
  have e : ∀ i, PairBlockProduct kk f i = (if ¬ sc kk i then f i else 1) * (if 0 < kk i then f (nx i) else 1) := fun i => by
    by_cases s : sc kk i
    · simp [PairBlockProduct, s, sc_z h s]
    · by_cases k : 0 < kk i <;> simp [PairBlockProduct, s, k]
  simp only [e, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have b : ∏ i ∈ Finset.univ.filter (fun i => 0 < kk i), f (nx i) = ∏ i ∈ Finset.univ.filter (fun i => sc kk i), f i := by
    refine Finset.prod_bij (fun i _ => nx i) (fun i hi => ?_) (fun a ha b hb e => ?_) (fun b hb => ?_) fun _ _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨i, (nextIndex_val h hi).symm, hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have := nextIndex_val h ha
      have := nextIndex_val h hb
      have : (nx a).val = (nx b).val := by rw [e]
      exact Fin.ext (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨j, x, y⟩ := hb
      exact ⟨j, by simpa using y, Fin.ext ((nextIndex_val h y).trans x)⟩
  rw [b, mul_comm, Finset.prod_filter_mul_prod_filter_not]
theorem Gp_finset_prod {ι : Type} (t : Finset ι) (Q : Fin m → ι → ℂ) (i : Fin m) :
    PairBlockProduct kk (fun i' => ∏ j ∈ t, Q i' j) i = ∏ j ∈ t, PairBlockProduct kk (fun i' => Q i' j) i := by
  by_cases s : sc kk i
  · simp [PairBlockProduct, s]
  · by_cases k : 0 < kk i <;> simp [PairBlockProduct, s, k, Finset.prod_mul_distrib]
theorem prod_prod_eq_prod_prod_pairBlocks {kk' : Fin n → ℕ} (h : HasDisjointPairBlocksAt kk) (h' : HasDisjointPairBlocksAt kk') (F : Fin m → Fin n → ℂ) :
    ∏ i, ∏ j, F i j = ∏ i, ∏ j, PairBlockProduct kk (fun i' => PairBlockProduct kk' (F i') j) i := by
  calc _ = ∏ i, ∏ j, PairBlockProduct kk' (F i) j := Finset.prod_congr rfl fun i _ => prod_eq_prod_pairBlocks h' _
    _ = ∏ i, PairBlockProduct kk (fun i' => ∏ j, PairBlockProduct kk' (F i') j) i := prod_eq_prod_pairBlocks h _
    _ = _ := Finset.prod_congr rfl fun i _ => Gp_finset_prod _ _ _
theorem blockStart_eq_self_of_not_second (h : ¬ sc kk i) : st kk i = i := dif_neg h
theorem blockStart_nextIndex (h : HasDisjointPairBlocksAt kk) (hi : 0 < kk i) : st kk (nx i) = i := by
  have e : ∃ j : Fin m, j.val + 1 = (nx i).val ∧ 0 < kk j := ⟨i, (nextIndex_val h hi).symm, hi⟩
  rw [st, dif_pos e]
  have := e.choose_spec.1
  have := nextIndex_val h hi
  exact Fin.ext (by omega)
def bq (kk : Fin m → ℕ) (c : Fin m → ℂ) (i : Fin m) : ℂ := c (st kk i) + off kk i
theorem bq_eq_add_half_of_not_sc (c : Fin m → ℂ) (h : ¬ sc kk i) : bq kk c i = c i + (kk i : ℂ) / 2 := by
  rw [bq, off, blockStart_eq_self_of_not_second h, if_pos rfl]
theorem bq_nx_eq_sub_half (c : Fin m → ℂ) (h : HasDisjointPairBlocksAt kk) (hi : 0 < kk i) : bq kk c (nx i) = c i - (kk i : ℂ) / 2 := by
  have : i ≠ nx i := fun e => by
    have := nextIndex_val h hi
    rw [← e] at this; omega
  rw [bq, off, blockStart_nextIndex h hi, if_neg this]
  ring
end
theorem realTateFactor_congr_of_mod_two_eq {E E' : ℕ} (h : E % 2 = E' % 2) : gR E = gR E' := by
  funext u s; simp only [gR, RankinSelbergTheory.iR, h]
theorem Kc_eq_shift_add (κ U s : ℂ) : ComplexGammaRatio κ U s = ComplexGammaRatio κ 0 (s + U) := by
  simp only [ComplexGammaRatio]
  rw [show 1 - s - U + κ = 1 - (s + U) - 0 + κ by ring, show s + U + κ = s + U + 0 + κ by ring]
theorem Kc_half_natAbs_eq_iC_div_iC_one_sub (l : ℤ) (U s : ℂ) : ComplexGammaRatio ((l.natAbs : ℂ) / 2) U s = RankinSelbergTheory.iC l (s + U) / RankinSelbergTheory.iC l (1 - (s + U)) := by
  simp only [ComplexGammaRatio, RankinSelbergTheory.iC, inv_div_inv]
  rw [show 1 - s - U = 1 - (s + U) by ring, add_assoc s U]
theorem k0 (E : ℕ) (U s : ℂ) : gR E U s = I ^ (E % 2) * (RankinSelbergTheory.iR E (s + U) / RankinSelbergTheory.iR E (1 - (s + U))) := by
  rw [gR, show 1 - s - U = 1 - (s + U) by ring, mul_div_assoc]
theorem c1 (k E₁ E₂ : ℕ) (par : (E₁ + E₂ + k + 1) % 2 = 0) : ∃ c : ℂ, c ≠ 0 ∧ ∀ U : ℂ,
    MeromorphicEq (fun s => gR E₁ (U + (k : ℂ) / 2) s * gR E₂ (U - (k : ℂ) / 2) s) fun s => c * ComplexGammaRatio ((k : ℂ) / 2) U s := by
  obtain ⟨c, c0, h⟩ := TotallyRealFunctoriality.Rx.pair k (k + 1 + E₂) E₂ _ _ 0 rfl rfl rfl
  refine ⟨c, c0, fun U => ?_⟩
  refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h.shift U).trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [realTateFactor_congr_of_mod_two_eq (show E₁ % 2 = (k + 1 + E₂) % 2 by omega), ← TotallyRealFunctoriality.RealPlaceInduction.realGamma_add_shift, ← TotallyRealFunctoriality.RealPlaceInduction.realGamma_add_shift]
    rw [show (0 : ℂ) + (k : ℂ) / 2 + U = U + (k : ℂ) / 2 by ring, show (0 : ℂ) - (k : ℂ) / 2 + U = U - (k : ℂ) / 2 by ring]
  · rw [← Kc_eq_shift_add]
theorem c2 (k l E₁₁ E₁₂ E₂₁ E₂₂ : ℕ) (p₁ : (E₁₁ + E₂₁ + k + 1) % 2 = 0) (p₂ : (E₁₂ + E₂₂ + k + 1) % 2 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ U : ℂ, MeromorphicEq (fun s => (gR E₁₁ (U + (l : ℂ) / 2 + (k : ℂ) / 2) s * gR E₂₁ (U + (l : ℂ) / 2 - (k : ℂ) / 2) s) *
      (gR E₁₂ (U - (l : ℂ) / 2 + (k : ℂ) / 2) s * gR E₂₂ (U - (l : ℂ) / 2 - (k : ℂ) / 2) s))
      fun s => c * ComplexGammaRatio ((((k : ℤ) + l).natAbs : ℂ) / 2) U s * ComplexGammaRatio ((((k : ℤ) - l).natAbs : ℂ) / 2) U s := by
  obtain ⟨a, a0, ha⟩ := c1 k E₁₁ E₂₁ p₁
  obtain ⟨b, b0, hb⟩ := c1 k E₁₂ E₂₂ p₂
  obtain ⟨d, d0, hd⟩ := TotallyRealFunctoriality.RealPlaceInduction.Pr_Kc_natAbs_half ((k : ℤ) - l) 0
  refine ⟨a * b * d, mul_ne_zero (mul_ne_zero a0 b0) d0, fun U => ?_⟩
  have h1 := (ha (U + (l : ℂ) / 2)).mul (hb (U - (l : ℂ) / 2))
  have h3 := hd.shift U
  have n : ((((k : ℤ) + l).natAbs : ℂ)) = k + l := by
    rw [show ((k : ℤ) + l) = ((k + l : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]; push_cast; rfl
  refine h1.trans (MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h3.mul (MeromorphicEq.rfl (f := fun s => a * b * ComplexGammaRatio (((k : ℂ) + l) / 2) U s))).trans (MeromorphicEq.of_eq fun s => ?_)))
  · show a * ComplexGammaRatio ((k : ℂ) / 2) (U + (l : ℂ) / 2) s * (b * ComplexGammaRatio ((k : ℂ) / 2) (U - (l : ℂ) / 2) s) = _
    have := TotallyRealFunctoriality.Rx.Kc_add_mul_Kc_sub_swap ((k : ℂ) / 2) ((l : ℂ) / 2) U s
    rw [mul_mul_mul_comm, this, Kc_eq_shift_add (_ - _) U s]
    have e : ((((k : ℤ) - l : ℤ) : ℂ)) / 2 = (k : ℂ) / 2 - (l : ℂ) / 2 := by push_cast; ring
    rw [e, add_div]
    ring
  · show d * ComplexGammaRatio (_) 0 (s + U) * (a * b * ComplexGammaRatio _ U s) = _
    rw [← Kc_eq_shift_add, n]
    ring
end UnitaryWhittaker.GammaStripBound
end
end
section
open Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.GammaStripBound
open ArchimedeanWhittakerTheory.R (st off)
open BaseChangeAndInduction
open TotallyRealFunctoriality.Rx (ComplexGammaRatio)
variable {m n : ℕ}
def Fr (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ)
    (s : ℂ) (i : Fin m) (j : Fin n) : ℂ := gR (e i + e' j) (bq kk c₁ i + bq kk' c₂ j) s
def BlockPairGammaFactor (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ)
    (s : ℂ) (i : Fin m) (j : Fin n) : ℂ := PairBlockProduct kk (fun i' => PairBlockProduct kk' (Fr e e' kk kk' c₁ c₂ s i') j) i
def PairFactorIdentity (e : Fin m → ℕ) (e' : Fin n → ℕ) (kk : Fin m → ℕ) (kk' : Fin n → ℕ) (i : Fin m) (j : Fin n) : Prop :=
  ∃ (c : ℂ) (A₁ B₁ A₂ B₂ : ℂ → ℂ), c ≠ 0 ∧ Gd A₁ B₁ ∧ Gd A₂ B₂ ∧ ∀ (c₁ : Fin m → ℂ) (c₂ : Fin n → ℂ),
    MeromorphicEq (fun s => BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j) fun s => c * (A₁ (s + (c₁ (st kk i) + c₂ (st kk' j))) / B₁ (s + (c₁ (st kk i) + c₂ (st kk' j)))) *
      (A₂ (s + (c₁ (st kk i) + c₂ (st kk' j))) / B₂ (s + (c₁ (st kk i) + c₂ (st kk' j))))
section
variable {e : Fin m → ℕ} {e' : Fin n → ℕ} {kk : Fin m → ℕ} {kk' : Fin n → ℕ} {i : Fin m} {j : Fin n}
theorem Lc_one (h : ∀ c₁ c₂ s, BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j = 1) : PairFactorIdentity e e' kk kk' i j :=
  ⟨1, _, _, _, _, one_ne_zero, dualGammaFactorBounds_one, dualGammaFactorBounds_one, fun c₁ c₂ => MeromorphicEq.of_eq fun s => by simp [h]⟩
theorem Lc_C {l : ℤ} {c : ℂ} (c0 : c ≠ 0) (h : ∀ c₁ c₂, MeromorphicEq (fun s => BlockPairGammaFactor e e' kk kk' c₁ c₂ s i j)
    fun s => c * ComplexGammaRatio ((l.natAbs : ℂ) / 2) (c₁ (st kk i) + c₂ (st kk' j)) s) : PairFactorIdentity e e' kk kk' i j :=
  ⟨c, RankinSelbergTheory.iC l, fun t => RankinSelbergTheory.iC l (1 - t), fun _ => 1, fun _ => 1, c0, gd_iC_one_sub l, dualGammaFactorBounds_one, fun c₁ c₂ =>
    (h c₁ c₂).trans (MeromorphicEq.of_eq fun s => by rw [Kc_half_natAbs_eq_iC_div_iC_one_sub]; simp)⟩
theorem pairFactorIdentity_of_zero_of_zero (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (z₁ : kk i = 0) (z₂ : kk' j = 0) : PairFactorIdentity e e' kk kk' i j := by
  refine ⟨I ^ ((e i + e' j) % 2), RankinSelbergTheory.iR (e i + e' j), fun t => RankinSelbergTheory.iR (e i + e' j) (1 - t), fun _ => 1, fun _ => 1,
    pow_ne_zero _ I_ne_zero, gd_iR_one_sub _, dualGammaFactorBounds_one, fun c₁ c₂ => MeromorphicEq.of_eq fun s => ?_⟩
  rw [BlockPairGammaFactor, Gp_eq_self_of_eq_zero _ s₁ z₁, Gp_eq_self_of_eq_zero _ s₂ z₂, Fr, k0, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, z₁, z₂]
  simp
theorem pairFactorIdentity_of_pos_of_zero (hk : HasDisjointPairBlocksAt kk) (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (p₁ : 0 < kk i) (z₂ : kk' j = 0) : PairFactorIdentity e e' kk kk' i j := by
  obtain ⟨c, c0, h⟩ := c1 (kk i) (e i + e' j) (e (nx i) + e' j) (by have := par i (nx i) p₁ (nextIndex_val hk p₁); omega)
  refine Lc_C (l := kk i) c0 fun c₁ c₂ => ?_
  refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [BlockPairGammaFactor, Gp_eq_mul_nx_of_pos _ s₁ p₁, Gp_eq_self_of_eq_zero _ s₂ z₂, Gp_eq_self_of_eq_zero _ s₂ z₂, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_nx_eq_sub_half _ hk p₁, bq_eq_add_half_of_not_sc _ s₂, z₂]
    congr 2 <;> push_cast <;> ring
  · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂]; simp
theorem pairFactorIdentity_of_zero_of_pos (hk : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin n, 0 < kk' i → j.val = i.val + 1 → (e' i + e' j + kk' i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (z₁ : kk i = 0) (p₂ : 0 < kk' j) : PairFactorIdentity e e' kk kk' i j := by
  obtain ⟨c, c0, h⟩ := c1 (kk' j) (e i + e' j) (e i + e' (nx j)) (by have := par j (nx j) p₂ (nextIndex_val hk p₂); omega)
  refine Lc_C (l := kk' j) c0 fun c₁ c₂ => ?_
  refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [BlockPairGammaFactor, Gp_eq_self_of_eq_zero _ s₁ z₁, Gp_eq_mul_nx_of_pos _ s₂ p₂, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, bq_nx_eq_sub_half _ hk p₂, z₁]
    congr 2 <;> push_cast <;> ring
  · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂]; simp
theorem pairFactorIdentity_of_pos_of_pos (hk : HasDisjointPairBlocksAt kk) (hk' : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (s₁ : ¬ sc kk i) (s₂ : ¬ sc kk' j) (p₁ : 0 < kk i) (p₂ : 0 < kk' j) : PairFactorIdentity e e' kk kk' i j := by
  have q := par i (nx i) p₁ (nextIndex_val hk p₁)
  obtain ⟨c, c0, h⟩ := c2 (kk i) (kk' j) (e i + e' j) (e i + e' (nx j)) (e (nx i) + e' j) (e (nx i) + e' (nx j)) (by omega) (by omega)
  refine ⟨c, RankinSelbergTheory.iC ((kk i : ℤ) + kk' j), fun t => RankinSelbergTheory.iC ((kk i : ℤ) + kk' j) (1 - t), RankinSelbergTheory.iC ((kk i : ℤ) - kk' j),
    fun t => RankinSelbergTheory.iC ((kk i : ℤ) - kk' j) (1 - t), c0, gd_iC_one_sub _, gd_iC_one_sub _, fun c₁ c₂ => ?_⟩
  refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((h (c₁ i + c₂ j)).trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [BlockPairGammaFactor, Gp_eq_mul_nx_of_pos _ s₁ p₁, Gp_eq_mul_nx_of_pos _ s₂ p₂, Gp_eq_mul_nx_of_pos _ s₂ p₂, Fr, Fr, Fr, Fr, bq_eq_add_half_of_not_sc _ s₁, bq_eq_add_half_of_not_sc _ s₂, bq_nx_eq_sub_half _ hk p₁, bq_nx_eq_sub_half _ hk' p₂]
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring]
    congr 3 <;> ring
  · rw [blockStart_eq_self_of_not_second s₁, blockStart_eq_self_of_not_second s₂, Kc_half_natAbs_eq_iC_div_iC_one_sub, Kc_half_natAbs_eq_iC_div_iC_one_sub, mul_assoc]
theorem loc (hk : HasDisjointPairBlocksAt kk) (hk' : HasDisjointPairBlocksAt kk') (par : ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0)
    (par' : ∀ i j : Fin n, 0 < kk' i → j.val = i.val + 1 → (e' i + e' j + kk' i + 1) % 2 = 0) (i : Fin m) (j : Fin n) :
    PairFactorIdentity e e' kk kk' i j := by
  by_cases s₁ : sc kk i
  · exact Lc_one fun c₁ c₂ s => Gp_eq_one_of_sc _ s₁
  by_cases s₂ : sc kk' j
  · refine Lc_one fun c₁ c₂ s => ?_
    rw [BlockPairGammaFactor]
    simp only [Gp_eq_one_of_sc _ s₂]
    simp [PairBlockProduct]
  rcases Nat.eq_zero_or_pos (kk i) with z₁ | p₁ <;> rcases Nat.eq_zero_or_pos (kk' j) with z₂ | p₂
  · exact pairFactorIdentity_of_zero_of_zero s₁ s₂ z₁ z₂
  · exact pairFactorIdentity_of_zero_of_pos hk' par' s₁ s₂ z₁ p₂
  · exact pairFactorIdentity_of_pos_of_zero hk par s₁ s₂ p₁ z₂
  · exact pairFactorIdentity_of_pos_of_pos hk hk' par s₁ s₂ p₁ p₂
end
end UnitaryWhittaker.GammaStripBound
end
end
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R GammaStripBound BaseChangeAndInduction
section
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
theorem nr1 (c : Par K m) (w : RP K) (i : Fin m) : ‖c.1 w i‖ ≤ ‖c‖ :=
  ((norm_le_pi_norm (c.1 w) i).trans (norm_le_pi_norm c.1 w)).trans (norm_fst_le c)
theorem nr2 (c : Par K m) (w : CP K) (i : Fin m) : ‖c.2 w i‖ ≤ ‖c‖ :=
  ((norm_le_pi_norm (c.2 w) i).trans (norm_le_pi_norm c.2 w)).trans (norm_snd_le c)
def xR (a : Fin m) (b : Fin n) (w : RP K) (p : Par K m × Par K n) : ℂ := p.1.1 w a + p.2.1 w b
def xC (a : Fin m) (b : Fin n) (w : CP K) (p : Par K m × Par K n) : ℂ := p.1.2 w a + p.2.2 w b
theorem differentiable_xR (a : Fin m) (b : Fin n) (w : RP K) : Differentiable ℂ (xR (K := K) a b w) := by
  unfold xR; fun_prop
theorem differentiable_xC (a : Fin m) (b : Fin n) (w : CP K) : Differentiable ℂ (xC (K := K) a b w) := by
  unfold xC; fun_prop
theorem norm_xR_le_two_mul (a : Fin m) (b : Fin n) (w : RP K) (p) : ‖xR a b w p‖ ≤ 2 * ‖p‖ := by
  have h1 := (nr1 p.1 w a).trans (norm_fst_le p)
  have h2 := (nr1 p.2 w b).trans (norm_snd_le p)
  have := norm_add_le (p.1.1 w a) (p.2.1 w b)
  rw [xR]; linarith
theorem norm_xC_le_two_mul (a : Fin m) (b : Fin n) (w : CP K) (p) : ‖xC a b w p‖ ≤ 2 * ‖p‖ := by
  have h1 := (nr2 p.1 w a).trans (norm_fst_le p)
  have h2 := (nr2 p.2 w b).trans (norm_snd_le p)
  have := norm_add_le (p.1.2 w a) (p.2.2 w b)
  rw [xC]; linarith
end
theorem trueLFactor_aux_holds : TrueL' := by
  intro K _ _ m n e l k e' l' k' hB hB' par par'
  have LC := fun (w : RP K) (i : Fin m) (j : Fin n) => loc (e := e w) (e' := e' w) (kk := k w) (kk' := k' w) (hB w) (hB' w) (par w) (par' w) i j
  unfold PairFactorIdentity at LC
  choose cR A₁ B₁ A₂ B₂ c0 g₁ g₂ hE using LC
  let Q : ℂ → Par K m × Par K n → Prop := fun s p => Str 0 ⊤ s (cn k p.1) (cn k' p.2)
  let Q' : ℂ → Par K m × Par K n → Prop := fun s p => Str ⊥ 1 s (cn k p.1) (cn k' p.2)
  have q1 : ∀ w i j s p, Q s p → 0 < (s + xR (st (k w) i) (st (k' w) j) w p).re := fun w i j s p h => by
    have := ((h i j).1 w).1
    have e1 : (0 : ℝ) < (s + (cn k p.1).1 w i + (cn k' p.2).1 w j).re := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q2 : ∀ w i j s p, Q' s p → (s + xR (st (k w) i) (st (k' w) j) w p).re < 1 := fun w i j s p h => by
    have := ((h i j).1 w).2
    have e1 : (s + (cn k p.1).1 w i + (cn k' p.2).1 w j).re < (1 : ℝ) := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q3 : ∀ w i j s p, Q s p → 0 < (s + xC i j w p).re := fun w i j s p h => by
    have := ((h i j).2 w).1
    have e1 : (0 : ℝ) < (s + (cn k p.1).2 w i + (cn k' p.2).2 w j).re := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have q4 : ∀ w i j s p, Q' s p → (s + xC i j w p).re < 1 := fun w i j s p h => by
    have := ((h i j).2 w).2
    have e1 : (s + (cn k p.1).2 w i + (cn k' p.2).2 w j).re < (1 : ℝ) := by exact_mod_cast this
    rw [add_assoc] at e1; exact e1
  have hr := fun w i j => ((VerticalStripFactorBounds.const Q Q' (c0 w i j)).mul
    (VerticalStripFactorBounds.shift (g₁ w i j) (differentiable_xR (st (k w) i) (st (k' w) j) w) (norm_xR_le_two_mul _ _ w) (q1 w i j) (q2 w i j))).mul
    (VerticalStripFactorBounds.shift (g₂ w i j) (differentiable_xR (st (k w) i) (st (k' w) j) w) (norm_xR_le_two_mul _ _ w) (q1 w i j) (q2 w i j))
  have hc := fun (w : CP K) (i : Fin m) (j : Fin n) => (VerticalStripFactorBounds.const Q Q' (c := Complex.I ^ (l w i + l' w j).natAbs) (pow_ne_zero _ Complex.I_ne_zero)).mul
    (VerticalStripFactorBounds.shift (gd_iC_one_sub (l w i + l' w j)) (differentiable_xC i j w) (norm_xC_le_two_mul i j w) (q3 w i j) (q4 w i j))
  have hR := VerticalStripFactorBounds.prod Finset.univ fun w _ => VerticalStripFactorBounds.prod Finset.univ fun i _ => VerticalStripFactorBounds.prod Finset.univ fun j _ => hr w i j
  have hC := VerticalStripFactorBounds.prod Finset.univ fun w _ => VerticalStripFactorBounds.prod Finset.univ fun i _ => VerticalStripFactorBounds.prod Finset.univ fun j _ => hc w i j
  obtain ⟨L, L', T, hT⟩ : ∃ L L', VerticalStripFactorBounds Q Q' L L' ∧ ∀ p : Par K m × Par K n,
      MeromorphicEq (fun s => L s p / L' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) := by
    refine ⟨_, _, hR.mul hC, fun p => ?_⟩
    have F : ∀ s, TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2) s =
        (∏ w, ∏ i, ∏ j, BlockPairGammaFactor (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s i j) *
        ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (p.1.2 w i + p.2.2 w j) s := fun s => by
      unfold TateGammaProduct
      congr 1
      exact Finset.prod_congr rfl fun w _ => prod_prod_eq_prod_prod_pairBlocks (hB w) (hB' w) (Fr (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s)
    have ER : ∀ w i j, MeromorphicEq (fun s => (cR w i j * A₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * A₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p)) /
        (1 * B₁ w i j (s + xR (st (k w) i) (st (k' w) j) w p) * B₂ w i j (s + xR (st (k w) i) (st (k' w) j) w p)))
        fun s => BlockPairGammaFactor (e w) (e' w) (k w) (k' w) (p.1.1 w) (p.2.1 w) s i j := fun w i j =>
      (MeromorphicEq.of_eq fun s => by simp only [xR]; ring).trans (hE w i j (p.1.1 w) (p.2.1 w)).symm
    have EC : ∀ w i j, MeromorphicEq (fun s => (Complex.I ^ (l w i + l' w j).natAbs * RankinSelbergTheory.iC (l w i + l' w j) (s + xC i j w p)) /
        (1 * RankinSelbergTheory.iC (l w i + l' w j) (1 - (s + xC i j w p))))
        fun s => gC (l w i + l' w j) (p.1.2 w i + p.2.2 w j) s := fun w i j => MeromorphicEq.of_eq fun s => by
      simp only [gC, xC]
      rw [sub_add_eq_sub_sub, one_mul]
    have M := MeromorphicEq.mul (MeromorphicEq.prod Finset.univ fun w _ => MeromorphicEq.prod Finset.univ fun i _ => MeromorphicEq.prod Finset.univ fun j _ => ER w i j)
      (MeromorphicEq.prod Finset.univ fun w _ => MeromorphicEq.prod Finset.univ fun i _ => MeromorphicEq.prod Finset.univ fun j _ => EC w i j)
    refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) (M.trans (MeromorphicEq.of_eq fun s => (F s).symm))
    exact (mul_div_mul_comm _ _ _ _).trans (by simp only [Finset.prod_div_distrib])
  refine ⟨L, L', fun s => ⟨T.d1 s, T.d2 s⟩, fun R => ?_, fun p => ⟨T.e1 p, T.e2 p, fun s h => T.n1 s p h, fun s h => T.n2 s p h,
    hT p, fun s h => T.nI s p h, fun a b => ?_, fun σ => ?_⟩⟩
  · obtain ⟨C, _, h⟩ := T.up R
    exact ⟨C, h⟩
  · obtain ⟨C, _, h⟩ := T.lo p a b
    exact ⟨C, h⟩
  · obtain ⟨C, N, _, h⟩ := T.po p σ
    exact ⟨C, N, h⟩
theorem trueLFactor_holds : ArchimedeanWhittakerTheory.R.BlockParameterLFactors := by
  intro K _ _ m n e l k e' l' k' hB hB' par par'
  obtain ⟨L, L', a, b, c⟩ := trueLFactor_aux_holds K m n e l k e' l' k' hB hB' par par'
  exact ⟨L, L', a, b, fun p => ⟨(c p).1, (c p).2.1, (c p).2.2.1, (c p).2.2.2.1, (c p).2.2.2.2.1, (c p).2.2.2.2.2.2⟩⟩
end UnitaryWhittaker
end
end
