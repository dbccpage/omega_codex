import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.Basic

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

lemma jacobiThetaTwo_tau_add_one (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  refine tsum_congr fun m => ?_
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self m
  have hk' : (m : ℂ) ^ 2 = m + 2 * (k : ℂ) := by
    have : (m : ℂ) * ((m : ℂ) - 1) = k + k := by exact_mod_cast hk
    linear_combination this
  simp only [jacobiTheta₂_term]
  rw [show 2 * π * I * m * (z + 1 / 2) + π * I * m ^ 2 * τ =
      (2 * π * I * m * z + π * I * m ^ 2 * (τ + 1)) + ((-k : ℤ) : ℂ) * (2 * π * I) by
        push_cast; linear_combination (-(π * I)) * hk',
    Complex.exp_add (2 * π * I * m * z + π * I * m ^ 2 * (τ + 1)), Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma thetaTwo_add_one (τ : ℂ) : th2 (τ + 1) = cexp (π * I / 4) * th2 τ := by
  unfold th2
  rw [jacobiThetaTwo_tau_add_one, show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 = π * I * τ / 4 + π * I / 4 by ring, Complex.exp_add]
  ring

lemma thetaFour_add_one (τ : ℂ) : thetaFour (τ + 1) = th3 τ := by
  unfold thetaFour th3
  rw [jacobiThetaTwo_tau_add_one, show (1 / 2 : ℂ) + 1 / 2 = 0 + 1 by norm_num, jacobiTheta₂_add_left]

lemma thetaThree_add_one (τ : ℂ) : th3 (τ + 1) = thetaFour τ := by
  unfold thetaFour th3
  rw [jacobiThetaTwo_tau_add_one, zero_add]

theorem th_T : ∀ τ ∈ LambdaComplexDomain, tA (τ + 1) = -tA τ ∧ tB (τ + 1) = tC τ ∧ tC (τ + 1) = tB τ ∧ f0 (τ + 2) = f0 τ := by
  intro τ _
  have e4 : cexp (π * I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * (π * I / 4) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tA]; rw [thetaTwo_add_one, mul_pow, e4]; ring
  · simp only [tB, tC]; rw [thetaFour_add_one]
  · simp only [tB, tC]; rw [thetaThree_add_one]
  · simp only [f0, th3]; rw [jacobiTheta₂_add_right]

lemma jacobiThetaTwo_functional_equation (z τ : ℂ) (hτ : τ ≠ 0) : jacobiTheta₂ (z / τ) (-1 / τ) =
    (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta₂ z τ := by
  have hr : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hτ]
  have hE : cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show π * I * z ^ 2 / τ + -π * I * z ^ 2 / τ = 0 by ring, Complex.exp_zero]
  rw [jacobiTheta₂_functional_equation z τ]
  rw [show (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ) *
      cexp (-π * I * z ^ 2 / τ) * jacobiTheta₂ (z / τ) (-1 / τ)) =
      ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
      (cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ)) * jacobiTheta₂ (z / τ) (-1 / τ) by ring,
    mul_one_div_cancel hr, hE]
  ring

theorem th_S : ∀ τ ∈ LambdaComplexDomain, tA (-1 / τ) = -τ ^ 2 * tB τ ∧ tB (-1 / τ) = -τ ^ 2 * tA τ ∧ tC (-1 / τ) = -τ ^ 2 * tC τ := by
  intro τ hτ
  have h0 : τ ≠ 0 := by
    rintro rfl
    simp [LambdaComplexDomain] at hτ
  have r2 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [← Complex.cpow_nat_mul]; norm_num
  have r4 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = -τ ^ 2 := by
    rw [show ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = (((-I * τ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, r2]
    linear_combination τ ^ 2 * I_sq
  have h3 : th3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th3 τ := by
    have := jacobiThetaTwo_functional_equation 0 τ h0
    rw [zero_div, show π * I * (0 : ℂ) ^ 2 / τ = 0 by ring, Complex.exp_zero, mul_one] at this
    exact this
  have h2 : th2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * thetaFour τ := by
    unfold th2 thetaFour
    have hE : cexp (π * I * (-1 / τ) / 4) * cexp (π * I * (1 / 2) ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add, show π * I * (-1 / τ) / 4 + π * I * (1 / 2) ^ 2 / τ = 0 by ring,
        Complex.exp_zero]
    rw [show (-1 / τ) / 2 = -((1 / 2) / τ) by ring, jacobiTheta₂_neg_left, jacobiThetaTwo_functional_equation _ _ h0]
    linear_combination ((-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ (1 / 2) τ) * hE
  have h4 : thetaFour (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th2 τ := by
    unfold thetaFour th2
    have e1 : τ / 2 / τ = 1 / 2 := by field_simp
    have e2 : π * I * (τ / 2) ^ 2 / τ = π * I * τ / 4 := by field_simp; ring
    have := jacobiThetaTwo_functional_equation (τ / 2) τ h0
    rw [e1, e2] at this
    rw [this]; ring
  simp only [tA, tB, tC]
  rw [h2, h4, h3]
  refine ⟨?_, ?_, ?_⟩ <;> rw [mul_pow, r4]

lemma hasSum_group_by_exponent_fibers {ι : Type*} (e : ι → ℕ) {z s : ℂ} (h : HasSum (fun i => z ^ e i) s) :
    At (zs (PowerSeries.mk fun j => (Nat.card (e ⁻¹' {j}) : ℤ))) z s := by
  unfold At
  convert h.tsum_fiberwise e using 1
  funext j
  have h1 : coeff j (zs (PowerSeries.mk fun j => (Nat.card (e ⁻¹' {j}) : ℤ))) * z ^ j =
      ∑' _ : e ⁻¹' {j}, z ^ j := by
    rw [tsum_const, nsmul_eq_mul, coeff_map, coeff_mk]; simp
  rw [h1]
  refine tsum_congr fun b => ?_
  have hb : e b = j := b.2
  simp [hb]

def thetaThreeSeries : ℤ⟦X⟧ := PowerSeries.mk fun j => (Nat.card ((fun m : ℤ => m.natAbs ^ 2) ⁻¹' {j}) : ℤ)
def thetaFourSeries : ℤ⟦X⟧ := PowerSeries.mk fun j => (-1) ^ j * (Nat.card ((fun m : ℤ => m.natAbs ^ 2) ⁻¹' {j}) : ℤ)
def thetaTwoSeries : ℤ⟦X⟧ := PowerSeries.mk fun j => (Nat.card ((fun m : ℕ => m * (m + 1)) ⁻¹' {j}) : ℤ)

lemma constantCoeff_thetaThreeSeries_thetaFourSeries : constantCoeff thetaThreeSeries = 1 ∧ constantCoeff thetaFourSeries = 1 := by
  have : (fun m : ℤ => m.natAbs ^ 2) ⁻¹' {0} = {0} := by ext m; simp
  simp only [thetaThreeSeries, thetaFourSeries, constantCoeff_mk, this]
  simp [Nat.card_unique]

lemma constantCoeff_thetaTwoSeries : constantCoeff thetaTwoSeries = 1 := by
  have : (fun m : ℕ => m * (m + 1)) ⁻¹' {0} = {0} := by ext m; simp
  simp only [thetaTwoSeries, constantCoeff_mk, this]
  simp [Nat.card_unique]

lemma thetaThreeSeries_at_nome {w : ℂ} (hw : 0 < w.im) : At (zs thetaThreeSeries) (cexp (π * I * w)) (th3 w) := by
  unfold th3
  refine hasSum_group_by_exponent_fibers (fun m : ℤ => m.natAbs ^ 2) ?_
  convert hasSum_jacobiTheta₂_term 0 hw using 1
  funext m
  rw [jacobiTheta₂_term, ← Complex.exp_nat_mul]
  congr 1
  have : ((m.natAbs ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by
    have h : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq m
    rw [← Int.cast_natCast, h, Int.cast_pow]
  rw [this]; ring

lemma thetaFourSeries_at_nome {w : ℂ} (hw : 0 < w.im) : At (zs thetaFourSeries) (cexp (π * I * w)) (thetaFour w) := by
  have h := thetaThreeSeries_at_nome (w := w + 1) (by simpa using hw)
  rw [thetaThree_add_one, show π * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I] at h
  unfold At at h ⊢
  convert h using 1
  funext j
  simp [thetaFourSeries, thetaThreeSeries, mul_pow] <;> ring

lemma thetaTwoSeries_at_nome {w : ℂ} (hw : 0 < w.im) :
    At (zs thetaTwoSeries) (cexp (π * I * w)) (th2 w / (2 * cexp (π * I * w / 4))) := by
  have h := (hasSum_jacobiTheta₂_term (w / 2) hw).nat_add_neg_add_one
  have h' : HasSum (fun m : ℕ => cexp (π * I * w) ^ (m * (m + 1))) (jacobiTheta₂ (w / 2) w / 2) := by
    convert h.div_const 2 using 1
    funext m
    have e1 : jacobiTheta₂_term (m : ℤ) (w / 2) w = cexp (π * I * w) ^ (m * (m + 1)) := by
      rw [jacobiTheta₂_term, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : jacobiTheta₂_term (-((m : ℤ) + 1)) (w / 2) w = cexp (π * I * w) ^ (m * (m + 1)) := by
      rw [jacobiTheta₂_term, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  have := hasSum_group_by_exponent_fibers (fun m : ℕ => m * (m + 1)) h'
  rw [show th2 w / (2 * cexp (π * I * w / 4)) = jacobiTheta₂ (w / 2) w / 2 by
    unfold th2; rw [mul_comm (2 : ℂ), mul_div_mul_left _ _ (Complex.exp_ne_zero _)]]
  exact this

lemma qExpansion_of_series_at_nome {F : ℂ → ℂ} {p : ℂ⟦X⟧} (h : ∀ w : ℂ, 0 < w.im → At p (cexp (π * I * w)) (F w)) :
    HasQExpansion₂ 1 F p := by
  unfold HasQExpansion₂ HasExponentialExpansion Rad
  refine ⟨fun t ht => ?_, fun w hw => by simpa using h w hw⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have : j ≠ 0 := by simpa using hj
    simp [zero_pow this]
  · have h1 : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr ht0) ht
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero hπ I_ne_zero
    have hw : 0 < (Complex.log t / (π * I)).im := by
      rw [Complex.div_im]
      simp [Complex.log_re, Complex.normSq_apply]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 Real.pi_pos) (mul_pos Real.pi_pos Real.pi_pos)
    have := (h _ hw).summable
    rwa [show π * I * (Complex.log t / (π * I)) = Complex.log t by field_simp,
      Complex.exp_log ht0] at this

lemma qExpansion_level_one_pow {h : ℂ → ℂ} {p : ℂ⟦X⟧} (a : HasQExpansion₂ 1 h p) (k : ℕ) : HasQExpansion₂ 1 (fun w => h w ^ k) (p ^ k) := by
  induction k with
  | zero => simpa [HasQExpansion₂] using (HasExponentialExpansion.const (lq := fun τ => π * I * τ) (N := 1) 1)
  | succ k ih => simpa [HasQExpansion₂, pow_succ] using HasExponentialExpansion.mul ih a

lemma qExpansion_level_one_congr {F G : ℂ → ℂ} {p q : ℂ⟦X⟧} (h : HasQExpansion₂ 1 F p) (hp : p = q)
    (hF : ∀ w, 0 < w.im → F w = G w) : HasQExpansion₂ 1 G q := by
  subst hp
  unfold HasQExpansion₂ HasExponentialExpansion at *
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, fun w hw => by rw [← hF w hw]; exact h2 w hw⟩

theorem th_q : ∃ a b c : ℤ⟦X⟧, constantCoeff a = 1 ∧ constantCoeff b = 1 ∧ constantCoeff c = 1 ∧
    HasQExpansion₂ 1 (fun τ => tA τ / (16 * exp (π * I * τ))) (zs a) ∧ HasQExpansion₂ 1 tB (zs b) ∧ HasQExpansion₂ 1 f0 (zs c) := by
  refine ⟨thetaTwoSeries ^ 4, thetaFourSeries ^ 4, thetaThreeSeries ^ 2, by simp [constantCoeff_thetaTwoSeries], by simp [constantCoeff_thetaThreeSeries_thetaFourSeries.2],
    by simp [constantCoeff_thetaThreeSeries_thetaFourSeries.1], ?_, ?_, ?_⟩
  · refine qExpansion_level_one_congr (qExpansion_level_one_pow (qExpansion_of_series_at_nome fun w hw => thetaTwoSeries_at_nome hw) 4) (by simp [zs]) fun w hw => ?_
    have E4 : cexp (π * I * w / 4) ^ 4 = cexp (π * I * w) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [tA]; rw [div_pow, mul_pow, E4]; norm_num
  · exact qExpansion_level_one_congr (qExpansion_level_one_pow (qExpansion_of_series_at_nome fun w hw => thetaFourSeries_at_nome hw) 4) (by simp [zs]) fun w _ => rfl
  · exact qExpansion_level_one_congr (qExpansion_level_one_pow (qExpansion_of_series_at_nome fun w hw => thetaThreeSeries_at_nome hw) 2) (by simp [zs]) fun w _ => rfl

lemma tendsto_nome_atImInfty₂ : Tendsto (fun τ : ℍ => cexp (π * I * (τ : ℂ))) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun τ : ℍ => π * τ.im) atImInfty atTop :=
    Tendsto.const_mul_atTop Real.pi_pos tendsto_comap
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr fun τ => ?_
  simp [Complex.norm_exp]

lemma constantCoeff_intSeries_eq_one (p : ℤ⟦X⟧) (hp : constantCoeff p = 1) : constantCoeff (zs p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hp]; simp

lemma theta_constants_tendsto_atImInfty : Tendsto (fun τ : ℍ => tA τ) atImInfty (𝓝 0) ∧ Tendsto (fun τ : ℍ => tB τ) atImInfty (𝓝 1) ∧
    Tendsto (fun τ : ℍ => tC τ) atImInfty (𝓝 1) ∧
    ∀ᶠ τ : ℍ in atImInfty, tA τ ≠ 0 ∧ tB τ ≠ 0 ∧ tC τ ≠ 0 := by
  obtain ⟨a, b, c, ha, hb, hc, qa, qb, qc⟩ := th_q
  have la := (HasQExpansion₂.lim qa one_ne_zero).1
  have lb := (HasQExpansion₂.lim qb one_ne_zero).1
  have lc := (HasQExpansion₂.lim qc one_ne_zero).1
  rw [constantCoeff_intSeries_eq_one a ha] at la
  rw [constantCoeff_intSeries_eq_one b hb] at lb
  rw [constantCoeff_intSeries_eq_one c hc] at lc
  have lA : Tendsto (fun τ : ℍ => tA τ) atImInfty (𝓝 0) := by
    have := (tendsto_const_nhds (x := (16 : ℂ))).mul (tendsto_nome_atImInfty₂.mul la)
    rw [zero_mul, mul_zero] at this
    refine this.congr fun τ => ?_
    have : cexp (π * I * (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have lC : Tendsto (fun τ : ℍ => tC τ) atImInfty (𝓝 1) := by
    have := lc.pow 2
    rw [one_pow] at this
    refine this.congr fun τ => ?_
    simp only [tC, f0]; ring
  refine ⟨lA, lb, lC, ?_⟩
  filter_upwards [la.eventually_ne one_ne_zero, lb.eventually_ne one_ne_zero,
    lC.eventually_ne one_ne_zero] with τ h1 h2 h3
  refine ⟨fun h => h1 ?_, h2, h3⟩
  simp [h]

lemma differentiableAt_jacobiTheta2_comp {g : ℂ → ℂ} {τ : ℂ} (hg : DifferentiableAt ℂ g τ) (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (fun τ => jacobiTheta₂ (g τ) τ) τ := by
  have hp : DifferentiableAt ℂ (fun x => (g x, x)) τ := hg.prodMk differentiableAt_id
  exact (hasFDerivAt_jacobiTheta₂ (g τ) hτ).differentiableAt.comp (f := fun x => (g x, x)) τ hp

lemma theta_constants_differentiableAt (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ tA τ ∧ DifferentiableAt ℂ tB τ ∧
    DifferentiableAt ℂ tC τ ∧ DifferentiableAt ℂ f0 τ := by
  have d2 : DifferentiableAt ℂ th2 τ :=
    (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ => cexp (π * I * τ / 4)) τ).mul
      (differentiableAt_jacobiTheta2_comp (g := fun τ => τ / 2) (by fun_prop) hτ)
  have d3 : DifferentiableAt ℂ th3 τ := differentiableAt_jacobiTheta2_comp (g := fun _ => 0) (by fun_prop) hτ
  have d4 : DifferentiableAt ℂ thetaFour τ := differentiableAt_jacobiTheta2_comp (g := fun _ => 1 / 2) (by fun_prop) hτ
  exact ⟨d2.pow 4, d4.pow 4, d3.pow 4, d3.pow 2⟩

theorem th_ne : ∀ τ ∈ LambdaComplexDomain, tA τ ≠ 0 ∧ tB τ ≠ 0 ∧ tC τ ≠ 0 ∧ f0 τ ≠ 0 := by
  obtain ⟨lA, lB, lC, ev⟩ := theta_constants_tendsto_atImInfty
  have key : ∀ τ ∈ LambdaComplexDomain, (tA τ * tB τ * tC τ) ^ 2 ≠ 0 := by
    intro τ hτ h0
    have hv := van 12 (fun τ => (tA τ * tB τ * tC τ) ^ 2)
      (fun τ hτ => ((((theta_constants_differentiableAt τ hτ).1.mul (theta_constants_differentiableAt τ hτ).2.1).mul
        (theta_constants_differentiableAt τ hτ).2.2.1).pow 2).differentiableWithinAt)
      (fun τ hτ => by obtain ⟨h1, h2, h3, -⟩ := th_T τ hτ; rw [h1, h2, h3]; ring)
      (fun τ hτ => by obtain ⟨h1, h2, h3⟩ := th_S τ hτ; rw [h1, h2, h3]; ring)
      (by simpa using ((lA.mul lB).mul lC).pow 2)
      (Or.inr ⟨rfl, τ, hτ, h0⟩)
    obtain ⟨τ₁, h1, h2, h3⟩ := ev.exists
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h1 h2) h3) (hv τ₁ τ₁.im_pos)
  intro τ hτ
  have h := key τ hτ
  have hA : tA τ ≠ 0 := fun e => h (by rw [e]; ring)
  have hB : tB τ ≠ 0 := fun e => h (by rw [e]; ring)
  have hC : tC τ ≠ 0 := fun e => h (by rw [e]; ring)
  refine ⟨hA, hB, hC, fun e => hC ?_⟩
  simp only [f0] at e
  simp only [tC]
  rw [show th3 τ ^ 4 = (th3 τ ^ 2) ^ 2 by ring, e]; ring

theorem th_jac : ∀ τ ∈ LambdaComplexDomain, tA τ + tB τ = tC τ ∧ tC τ = f0 τ ^ 2 ∧ lam τ ∉ S01 := by
  obtain ⟨lA, lB, lC, -⟩ := theta_constants_tendsto_atImInfty
  have hv := van 4 (fun τ => (tA τ + tB τ - tC τ) ^ 2)
    (fun τ hτ => ((((theta_constants_differentiableAt τ hτ).1.add (theta_constants_differentiableAt τ hτ).2.1).sub
      (theta_constants_differentiableAt τ hτ).2.2.1).pow 2).differentiableWithinAt)
    (fun τ hτ => by obtain ⟨h1, h2, h3, -⟩ := th_T τ hτ; rw [h1, h2, h3]; ring)
    (fun τ hτ => by obtain ⟨h1, h2, h3⟩ := th_S τ hτ; rw [h1, h2, h3]; ring)
    (by simpa using ((lA.add lB).sub lC).pow 2)
    (Or.inl (by norm_num))
  intro τ hτ
  have hj : tA τ + tB τ = tC τ := by
    have := hv τ hτ
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  obtain ⟨hA, hB, hC, -⟩ := th_ne τ hτ
  refine ⟨hj, by simp only [tC, f0]; ring, ?_⟩
  simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or, lam]
  refine ⟨div_ne_zero hA hC, fun e => hB ?_⟩
  rw [div_eq_one_iff_eq hC] at e
  linear_combination hj - e

theorem th_diff : DifferentiableOn ℂ tA LambdaComplexDomain ∧ DifferentiableOn ℂ tB LambdaComplexDomain ∧ DifferentiableOn ℂ tC LambdaComplexDomain ∧
    DifferentiableOn ℂ f0 LambdaComplexDomain ∧ DifferentiableOn ℂ lam LambdaComplexDomain :=
  ⟨fun τ hτ => (theta_constants_differentiableAt τ hτ).1.differentiableWithinAt,
    fun τ hτ => (theta_constants_differentiableAt τ hτ).2.1.differentiableWithinAt,
    fun τ hτ => (theta_constants_differentiableAt τ hτ).2.2.1.differentiableWithinAt,
    fun τ hτ => (theta_constants_differentiableAt τ hτ).2.2.2.differentiableWithinAt,
    fun τ hτ => ((theta_constants_differentiableAt τ hτ).1.div (theta_constants_differentiableAt τ hτ).2.2.1 (th_ne τ hτ).2.2.1).differentiableWithinAt⟩

theorem lam_q : (∃ a : ℤ⟦X⟧, constantCoeff a = 1 ∧ HasQExpansion₂ 1 (fun τ => lam τ / (16 * exp (π * I * τ))) (zs a)) ∧
    ∃ b, HasQExpansion₂ 1 (fun τ => (1 - lam τ)⁻¹) (zs b) := by
  obtain ⟨a, b, c, ha, hb, hc, qa, qb, qc⟩ := th_q
  obtain ⟨c', hc', qc'⟩ := HasQExpansion₂.inv qc hc fun τ hτ => (th_ne τ hτ).2.2.2
  obtain ⟨b', -, qb'⟩ := HasQExpansion₂.inv qb hb fun τ hτ => (th_ne τ hτ).2.1
  refine ⟨⟨a * c' ^ 2, by simp [ha, hc'],
    qExpansion_level_one_congr (HasExponentialExpansion.mul qa (qExpansion_level_one_pow qc' 2)) (by simp [zs]) fun w hw => ?_⟩,
    c ^ 2 * b', qExpansion_level_one_congr (HasExponentialExpansion.mul (qExpansion_level_one_pow qc 2) qb') (by simp [zs]) fun w hw => ?_⟩
  · simp only [lam, tC, f0]; ring
  · obtain ⟨hj, -, -⟩ := th_jac w hw
    obtain ⟨-, hB, hC, -⟩ := th_ne w hw
    have e : tB w / tC w = 1 - tA w / tC w := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, hj, div_self hC]
    simp only [lam]
    rw [← e, inv_div]
    simp only [tC, f0]; ring

end MumfordTateTateForms.Q.Le
