import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.MajorantIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.SimplePoleIdentity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NumeratorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Big (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (δ : ℝ) : Prop where
  L1 : 1 ≤ W.𝓛 i
  th : 200 * W.ι i ≤ c.ϑ
  dl : 0 ≤ δ
  small : ∀ π, W.Pool c i π → ∀ x : ℝ, W.𝓛 i ^ (-10 : ℝ) ≤ x → nsq (sh (W.dat π) (x : ℂ)) ≤ δ

lemma Big.iota {δ : ℝ} (h : Big W c i δ) : 0 < W.ι i ∧ W.𝓛 i ^ (-10 : ℝ) ≤ W.ι i / 2 := by
  have hL : 0 < W.𝓛 i := by linarith [h.L1]
  have hι : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  refine ⟨hι, ?_⟩
  have hth := (theta_bd c).2
  have := h.th
  have e : W.𝓛 i ^ (-10 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.L1 (by norm_num)
  have e2 : W.𝓛 i ^ (-2 : ℝ) = W.ι i * W.ι i := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hL, Real.rpow_neg_one, TowerWithFamilies.ι, one_div]
  nlinarith

lemma line_rep (hC : LabelledConfigurationBounds.CutInt) (hM : MeanValueSeriesProperties.Mono) {g : ℂ → ℂ} (hg : Kern g) (hA : W.Ax c) {δ : ℝ} (hb : Big W c i δ)
    {l l' : List (Ptc B)} (hl : Good W c i l) (hl' : Good W c i l') (α : ℂ) (hα : 0 ≤ α.re) (Y : ℝ) (hY : 0 < Y)
    {K₀ : ℝ} (hK : ∀ w : ℂ, |w.re| ≤ 1 → ‖g w‖ * (1 + ‖w‖) ^ 0 ≤ K₀ / (1 + w.im ^ 2)) :
    let σ : ℝ := 13 * W.ι i
    let b : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (Real.log Y * σ) * K₀ / σ * Real.exp (4 * δ) * Real.pi)
    lengthTruncatedExponential (pw (sh (hv W l) α) (hv W l')) Y = (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, RealComplexPower Y (σ + t * I) * (g (σ + t * I) / (σ + t * I)) * ContinuedListDirichletProduct W l l' (α + (σ + t * I)) ∧
      ‖lengthTruncatedExponential (pw (sh (hv W l) α) (hv W l')) Y‖ ≤ b ∧ ‖lengthTruncatedExponential (-pw (sh (hv W l) α) (hv W l')) Y‖ ≤ b := by
  intro σ b
  obtain ⟨hι, hι10⟩ := hb.iota
  have hσ : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by linarith [hb.th, (theta_bd c).2]
  have key : ∀ t : ℝ, (Summable fun p => ‖pw (sh (hv W l) (α + (σ + t * I))) (hv W l') p‖) ∧
      exp (∑' p, pw (sh (hv W l) (α + (σ + t * I))) (hv W l') p) = ContinuedListDirichletProduct W l l' (α + (σ + t * I)) ∧
      ‖∑' p, pw (sh (hv W l) (α + (σ + t * I))) (hv W l') p‖ ≤ 4 * δ := fun t => by
    refine exp_tsum_pw_eq_DH hA hM hb.dl hl hl' _ fun a ha b hb' => ?_
    have e : (α + (σ + t * I) + a.2 + b.2).re = α.re + σ + a.2.re + b.2.re := by simp
    have h1 := abs_le.1 (hl.2 a ha).2.2.1
    have h2 := abs_le.1 (hl'.2 b hb').2.2.1
    have h3 : W.ι i ≤ (α + (σ + t * I) + a.2 + b.2).re := by rw [e]; linarith [h1.1, h2.1, show σ = 13 * W.ι i from rfl]
    exact ⟨by linarith, fun π hπ => hb.small π hπ _ (by linarith)⟩
  have hbd : ∀ f : B.P → ℂ, (∀ t : ℝ, (Summable fun p => ‖sh f (σ + t * I) p‖) ∧ ‖∑' p, sh f (σ + t * I) p‖ ≤ 4 * δ) →
      lengthTruncatedExponential f Y = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, RealComplexPower Y (σ + t * I) * (g (σ + t * I) / (σ + t * I)) * exp (∑' p, sh f (σ + t * I) p) ∧
      ‖lengthTruncatedExponential f Y‖ ≤ b := fun f hf => by
    have e := cutE_eq_integral hC hM hg hA.pl f Y σ hY hσ (by simpa using (hf 0).1)
    refine ⟨e, ?_⟩
    rw [e, norm_mul, norm_inv, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp : ∀ t : ℝ, ‖RealComplexPower Y (σ + t * I) * (g (σ + t * I) / (σ + t * I)) * exp (∑' p, sh f (σ + t * I) p)‖ ≤
        (Real.exp (Real.log Y * σ) * K₀ / σ * Real.exp (4 * δ)) / (1 + t ^ 2) := fun t => by
      have h1 := hK (σ + t * I) (by simp [abs_of_pos hσ, hσ1])
      rw [pow_zero, mul_one, (line_re σ t).2] at h1
      have h2 : σ ≤ ‖(σ : ℂ) + t * I‖ := by simpa using Complex.re_le_norm ((σ : ℂ) + t * I)
      have h3 : ‖exp (∑' p, sh f (σ + t * I) p)‖ ≤ Real.exp (4 * δ) :=
        (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hf t).2)
      have h4 : 0 ≤ K₀ / (1 + t ^ 2) := (norm_nonneg _).trans h1
      rw [norm_mul, norm_mul, norm_div, norm_realComplexPower, (line_re σ t).1]
      calc _ ≤ Real.exp (Real.log Y * σ) * ((K₀ / (1 + t ^ 2)) / σ) * Real.exp (4 * δ) := by gcongr
        _ = _ := by ring
    have h0 : 0 ≤ Real.exp (Real.log Y * σ) * K₀ / σ * Real.exp (4 * δ) := by
      simpa using (norm_nonneg _).trans (hp 0)
    refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall hp)).trans (le_of_eq ?_)
    · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (Real.exp (Real.log Y * σ) * K₀ / σ * Real.exp (4 * δ))
    · simp only [div_eq_mul_inv]; rw [integral_const_mul, integral_univ_inv_one_add_sq]
  obtain ⟨e1, b1⟩ := hbd (pw (sh (hv W l) α) (hv W l')) fun t => by
    rw [(sh_pw hA hM _ _ α _).1]; exact ⟨(key t).1, (key t).2.2⟩
  obtain ⟨-, b2⟩ := hbd (-pw (sh (hv W l) α) (hv W l')) fun t => by
    rw [(sh_pw hA hM _ _ α _).2]
    refine ⟨by simpa using (key t).1, ?_⟩
    simp only [Pi.neg_apply]
    rw [tsum_neg, norm_neg]; exact (key t).2.2
  refine ⟨?_, b1, b2⟩
  rw [e1]; congr 1; apply integral_congr_ae; filter_upwards with t
  rw [(sh_pw hA hM _ _ α _).1, (key t).2.1]

lemma moved (hC : LabelledConfigurationBounds.CutInt) (hM : MeanValueSeriesProperties.Mono) (hV : A6.VShift) {g : ℂ → ℂ} (hg : Kern g) (hA : W.Ax c) {δ : ℝ}
    (hb : Big W c i δ) {l l' : List (Ptc B)} (hl : Good W c i l) (hl' : Good W c i l') (α : ℂ) (hα : 0 ≤ α.re)
    (hα' : α.re ≤ 9 * W.ι i) (Y : ℝ) (hY : 0 < Y) {Kb : ℝ} {P : ℕ} (hKb0 : 0 < Kb)
    (hKb : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → (∀ a ∈ l, ∀ b ∈ l', c.ϑ / 16 ≤ |(z + a.2 + b.2).re| ∨ 1 ≤ |(z + a.2 + b.2).im|) →
      ‖ContinuedListDirichletProduct W l l' z‖ ≤ Kb * (W.H c i ^ 3 * (1 + ‖z‖)) ^ P)
    {K₀ Kg K' : ℝ} (hK : ∀ w : ℂ, |w.re| ≤ 1 → ‖g w‖ * (1 + ‖w‖) ^ 0 ≤ K₀ / (1 + w.im ^ 2))
    (hKg : ∀ w : ℂ, |w.re| ≤ 1 → ‖g w‖ * (1 + ‖w‖) ^ P ≤ Kg / (1 + w.im ^ 2))
    (hK' : ∀ w : ℂ, |w.re| ≤ 1 → ‖g w‖ * (1 + ‖w‖) ^ 1 ≤ K')
    (G : ℂ → ℂ) (z₀ r : ℂ) (Z : Finset ℂ) (hG : AnalyticOnNhd ℂ G {z | -c.ϑ / 2 ≤ z.re}) (hz₀ : |z₀.re| ≤ 3 * W.ι i)
    (hid : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → z ∉ Z → ContinuedListDirichletProduct W l l' z = G z + r / (z - z₀))
    (hn : ∀ a ∈ l, ∀ b ∈ l', α.im + a.2.im + b.2.im ≠ 0) :
    ‖ContinuedListDirichletProduct W l l' α - numReg (sh (hv W l) α) (hv W l') Y‖ ≤
                                   (2 * Real.pi)⁻¹ * (Real.exp (Real.log Y * (-c.ϑ / 4)) * (4 / c.ϑ) * Kb * Kg * Real.pi) * (W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P
                                     + ‖r‖ * Real.exp (|Real.log Y| * (12 * W.ι i)) * K' / (‖z₀ - α‖ * (1 + ‖z₀ - α‖)) ∧
      (r ≠ 0 → ∃ a ∈ l, ∃ b ∈ l', |α.im + a.2.im + b.2.im| ≤ ‖z₀ - α‖ ∧ 0 < ‖z₀ - α‖) := by
  obtain ⟨hι, -⟩ := hb.iota
  obtain ⟨hth, hth1⟩ := theta_bd c
  have norms_le_uniformBound := hb.th
  set σ : ℝ := 13 * W.ι i with hσ
  set a : ℝ := -c.ϑ / 4 with ha
  have hz := abs_le.1 hz₀
  have hre : ∀ x ∈ l, ∀ y ∈ l', |x.2.re + y.2.re| ≤ 4 * W.ι i := fun x hx y hy =>
    (abs_add_le _ _).trans (by linarith [(hl.2 x hx).2.2.1, (hl'.2 y hy).2.2.1])
  have hid' := fun z h1 h2 => DH_eq_add_div_sub hA hl hl' (by linarith) G z₀ r Z hG hid z h1 h2
  have hpole : r ≠ 0 → ∃ a ∈ l, ∃ b ∈ l', |α.im + a.2.im + b.2.im| ≤ ‖z₀ - α‖ ∧ 0 < ‖z₀ - α‖ := fun hr => by
    by_contra hc
    refine hr ((hid' z₀ (by linarith) fun x hx y hy he => hc ⟨x, hx, y, hy, ?_⟩).1 rfl)
    have hi : |α.im + x.2.im + y.2.im| ≤ ‖z₀ - α‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      rw [← abs_neg, Complex.sub_im]
      have := congrArg Complex.im he
      simp at this
      congr 1; linarith
    exact ⟨hi, lt_of_lt_of_le (abs_pos.2 (hn x hx y hy)) hi⟩
  refine ⟨?_, hpole⟩
  have hw : r ≠ 0 → z₀ - α ≠ 0 := fun hr => by
    obtain ⟨_, _, _, _, -, h⟩ := hpole hr
    exact norm_pos_iff.1 h
  have hDα := (hid' α (by linarith) fun x hx y hy he => hn x hx y hy (by simpa using congrArg Complex.im he)).2
  set R : ℝ := 20 * W.H c i + |α.im| + |z₀.im| + 2 with hR
  have hG' : AnalyticOnNhd ℂ (fun w => G (α + w)) {z | a ≤ z.re ∧ z.re ≤ σ} := fun z hz' =>
    (hG (α + z) (by simp; linarith [hz'.1])).comp (f := fun w => α + w) (analyticAt_const.add analyticAt_id)
  have hGb : ∃ (R K₁ : ℝ) (P : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → R ≤ |z.im| → ‖G (α + z)‖ ≤ K₁ * (1 + ‖z‖) ^ P := by
    refine ⟨R, Kb * (W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P + ‖r‖, P, fun z h1 h2 h3 => ?_⟩
    have him : ∀ x ∈ l, ∀ y ∈ l', 1 ≤ |(α + z + x.2 + y.2).im| := fun x hx y hy => by
      have := abs_le.1 (hl.2 x hx).2.2.2
      have := abs_le.1 (hl'.2 y hy).2.2.2
      simp only [Complex.add_im]
      rcases le_abs.1 h3 with h | h
      · exact le_abs.2 (Or.inl (by linarith [neg_abs_le α.im, abs_nonneg z₀.im]))
      · exact le_abs.2 (Or.inr (by linarith [le_abs_self α.im, abs_nonneg z₀.im]))
    have hd : 1 ≤ ‖α + z - z₀‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.sub_im, Complex.add_im]
      have hH0 : 0 ≤ W.H c i := Real.rpow_nonneg (by linarith [hA.T1 i]) _
      rcases le_abs.1 h3 with h | h
      · exact le_abs.2 (Or.inl (by linarith [neg_abs_le α.im, le_abs_self z₀.im]))
      · exact le_abs.2 (Or.inr (by linarith [le_abs_self α.im, neg_abs_le z₀.im]))
    have hre' : -c.ϑ / 2 < (α + z).re := by simp; linarith
    have e := (hid' (α + z) hre' fun x hx y hy he => by
      have := him x hx y hy; rw [he] at this; norm_num at this).2
    rw [← sub_eq_iff_eq_add] at e
    rw [← e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div]
    have hH0 : 0 ≤ W.H c i := Real.rpow_nonneg (by linarith [hA.T1 i]) _
    have h4 := hKb (α + z) hre'.le fun x hx y hy => Or.inr (him x hx y hy)
    have h5 : (1 + ‖α + z‖) ≤ (1 + ‖α‖) * (1 + ‖z‖) := by
      nlinarith [norm_add_le α z, norm_nonneg α, norm_nonneg z]
    rw [add_mul]
    refine add_le_add (h4.trans ?_) ((div_le_self (norm_nonneg _) hd).trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg z]))))
    rw [mul_pow]
    calc _ ≤ Kb * ((W.H c i ^ 3) ^ P * ((1 + ‖α‖) * (1 + ‖z‖)) ^ P) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hsh := shift_two hV hg Y a σ (z₀ - α) r (fun w => G (α + w)) (by linarith) (by linarith)
    (by simp; linarith) (by simp; linarith) hw hG' hGb
  simp only at hsh
  have eσ : ∀ t : ℝ, G (α + (σ + t * I)) + r / (σ + t * I - (z₀ - α)) = ContinuedListDirichletProduct W l l' (α + (σ + t * I)) := fun t => by
    rw [(hid' (α + (σ + t * I)) (by simp; linarith) fun x hx y hy he => by
      have := congrArg Complex.re he; simp at this; linarith [abs_le.1 (hre x hx y hy)]).2]
    congr 2; ring
  have hane : ∀ t : ℝ, ∀ x ∈ l, ∀ y ∈ l', c.ϑ / 16 ≤ |(α + (a + t * I) + x.2 + y.2).re| := fun t x hx y hy => by
    refine le_abs.2 (Or.inr ?_)
    simp; linarith [abs_le.1 (hre x hx y hy)]
  have ea : ∀ t : ℝ, G (α + (a + t * I)) + r / (a + t * I - (z₀ - α)) = ContinuedListDirichletProduct W l l' (α + (a + t * I)) := fun t => by
    rw [(hid' (α + (a + t * I)) (by simp; linarith) fun x hx y hy he => by
      have := hane t x hx y hy; rw [he] at this; norm_num at this; linarith).2]
    congr 2; ring
  simp only [eσ, ea, add_zero] at hsh
  have e := (line_rep hC hM hg hA hb hl hl' α hα Y hY hK).1
  rw [← hσ, hsh] at e
  set Ia := ∫ t : ℝ, RealComplexPower Y (a + t * I) * (g (a + t * I) / (a + t * I)) * ContinuedListDirichletProduct W l l' (α + (a + t * I))
  have hdiff : ContinuedListDirichletProduct W l l' α - numReg (sh (hv W l) α) (hv W l') Y =
      -((2 * Real.pi : ℂ)⁻¹ * Ia) - r * (RealComplexPower Y (z₀ - α) * g (z₀ - α)) / (z₀ - α) := by
    rw [numReg, e, hDα, show r / (α - z₀) = -(r / (z₀ - α)) by rw [← neg_sub z₀ α, div_neg]]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hdiff]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul, norm_inv, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set A := Real.exp (Real.log Y * a) * (4 / c.ϑ) * Kb * Kg * ((W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P)
    have hp : ∀ t : ℝ, ‖RealComplexPower Y (a + t * I) * (g (a + t * I) / (a + t * I)) * ContinuedListDirichletProduct W l l' (α + (a + t * I))‖ ≤ A / (1 + t ^ 2) := fun t => by
      set w : ℂ := a + t * I with hw'
      have hwre : w.re = a := by simp [hw']
      have h1 := hKg w (by rw [hwre, abs_le]; constructor <;> linarith)
      rw [show w.im = t by simp [hw']] at h1
      have h2 := hKb (α + w) (by simp [hwre]; linarith) fun x hx y hy => Or.inl (hane t x hx y hy)
      have hH0 : 0 ≤ W.H c i := Real.rpow_nonneg (by linarith [hA.T1 i]) _
      have h3 : (1 + ‖α + w‖) ≤ (1 + ‖α‖) * (1 + ‖w‖) := by
        nlinarith [norm_add_le α w, norm_nonneg α, norm_nonneg w]
      have h4 : c.ϑ / 4 ≤ ‖w‖ := le_trans (by rw [hwre, abs_of_neg (by linarith)]; linarith) (Complex.abs_re_le_norm w)
      rw [norm_mul, norm_mul, norm_div, norm_realComplexPower, hwre]
      calc _ ≤ Real.exp (Real.log Y * a) * (‖g w‖ / (c.ϑ / 4)) * (Kb * (W.H c i ^ 3 * ((1 + ‖α‖) * (1 + ‖w‖))) ^ P) := by
            refine mul_le_mul ?_ (h2.trans (by gcongr)) (norm_nonneg _) (by positivity)
            gcongr
        _ = Real.exp (Real.log Y * a) * (4 / c.ϑ) * Kb * ((W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P) * (‖g w‖ * (1 + ‖w‖) ^ P) := by
            rw [mul_pow, mul_pow]; field_simp
        _ ≤ Real.exp (Real.log Y * a) * (4 / c.ϑ) * Kb * ((W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P) * (Kg / (1 + t ^ 2)) := by gcongr
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall hp)).trans (le_of_eq ?_)
    · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
    · simp only [div_eq_mul_inv]; rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  · rcases eq_or_ne r 0 with rfl | hr
    · simp
    set w := z₀ - α with hw'
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (hw hr)
    have hwre : |w.re| ≤ 12 * W.ι i := by
      rw [abs_le]; simp [hw']; constructor <;> linarith
    have h1 := hK' w (by linarith)
    rw [pow_one] at h1
    have h2 : ‖RealComplexPower Y w‖ ≤ Real.exp (|Real.log Y| * (12 * W.ι i)) := by
      rw [norm_realComplexPower, Real.exp_le_exp]
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    rw [norm_div, norm_mul, norm_mul, div_le_div_iff₀ hw0 (by positivity)]
    calc ‖r‖ * (‖RealComplexPower Y w‖ * ‖g w‖) * (‖w‖ * (1 + ‖w‖)) = ‖r‖ * ‖w‖ * (‖RealComplexPower Y w‖ * (‖g w‖ * (1 + ‖w‖))) := by ring
      _ ≤ ‖r‖ * ‖w‖ * (Real.exp (|Real.log Y| * (12 * W.ι i)) * K') := by gcongr
      _ = _ := by ring

end ArtinGaloisProofs.NumeratorFactorBound
