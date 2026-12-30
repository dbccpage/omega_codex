import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanSquareBound.KernelIdentity
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma ae_line (a : ℝ) (Z : Finset ℂ) : ∀ᵐ t : ℝ, (a : ℂ) + t * I ∉ Z := by
  rw [ae_iff]
  have : {t : ℝ | ¬ (a : ℂ) + t * I ∉ Z} ⊆ (fun w : ℂ => w.im) '' (Z : Set ℂ) := fun t ht =>
    ⟨(a : ℂ) + t * I, not_not.1 ht, by simp⟩
  exact measure_mono_null this ((Z.finite_toSet.image _).measure_zero _)

lemma re_add_bd {a b : ℂ} {u : ℝ} (ha : |a.re| ≤ u) (hb : |b.re| ≤ u) (z : ℂ) :
    z.re - 2 * u ≤ (z + a + b).re := by
  simp only [add_re]; linarith [(abs_le.1 ha).1, (abs_le.1 hb).1]

lemma pole_of (hA : W.Ax c) {l l' : List (Ptc B)} (hl : IsBoundedShortList W c i l) (hl' : IsBoundedShortList W c i l') (hι : W.ι i ≤ c.ϑ / 16)
    {Gh : ℂ → ℂ} {z₀ r : ℂ} {Z : Finset ℂ} (hGh : AnalyticOnNhd ℂ Gh {z | -c.ϑ / 2 ≤ z.re}) (hz₀ : -c.ϑ / 2 < z₀.re)
    (hrep : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → z ∉ Z → ContinuedListDirichletProduct W l l' z = Gh z + r / (z - z₀)) (hr : r ≠ 0) :
    ∃ a ∈ l, ∃ b ∈ l', z₀ = -(a.2 + b.2) := by
  by_contra hne
  push Not at hne
  have hth := theta_pos c
  have hc : ContinuousAt (ContinuedListDirichletProduct W l l') z₀ := continuousAt_DH hA.a4 (fun a ha => (hl.2 a ha).1) (fun a ha => (hl'.2 a ha).1)
    fun a ha b hb => ⟨by linarith [re_add_bd (hl.2 a ha).2.2.1 (hl'.2 b hb).2.2.1 z₀],
      fun e => hne a ha b hb (eq_neg_of_add_eq_zero_left (by rw [← e]; ring))⟩
  have hg : ContinuousAt Gh z₀ := (hGh z₀ hz₀.le).continuousAt
  have h0 : Tendsto (fun z => (ContinuedListDirichletProduct W l l' z - Gh z) * (z - z₀)) (𝓝[≠] z₀) (𝓝 0) := by
    have : ContinuousAt (fun z => (ContinuedListDirichletProduct W l l' z - Gh z) * (z - z₀)) z₀ := (hc.sub hg).mul (by fun_prop)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hZ : ∀ᶠ z in 𝓝[≠] z₀, z ∈ ((↑(Z.erase z₀) : Set ℂ))ᶜ :=
    mem_nhdsWithin_of_mem_nhds ((Z.erase z₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  have hre : ∀ᶠ z in 𝓝[≠] z₀, -c.ϑ / 2 < z.re :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds hz₀)
  have h1 : Tendsto (fun z => (ContinuedListDirichletProduct W l l' z - Gh z) * (z - z₀)) (𝓝[≠] z₀) (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hZ, hre, self_mem_nhdsWithin] with z h1 h2 h3
    have h3' : z ≠ z₀ := h3
    have hnot : z ∉ Z := fun hm => h1 (by simp [hm, h3'])
    rw [hrep z h2.le hnot, add_sub_cancel_left, div_mul_cancel₀ _ (sub_ne_zero.2 h3')]
  exact hr (tendsto_nhds_unique h1 h0)

lemma line_bd {G : ℂ → ℂ} {n : ℕ} {Kg E Qh : ℝ} (hn : E + 2 ≤ n) (hKg : 0 ≤ Kg)
    (hK : ∀ z : ℂ, |z.re| ≤ 1 → ‖G z‖ ≤ Kg * (1 + ‖z‖) ^ (-(n : ℝ))) (hQh : 0 ≤ Qh)
    {D P z : ℂ} {M : ℝ} (hz : |z.re| ≤ 1) (hD : ‖D‖ ≤ Qh * (1 + ‖z‖) ^ E) (hP : ‖P‖ ≤ M * ‖G z‖) (hM : 0 ≤ M) :
    ‖P * D‖ ≤ M * Kg * Qh * f z.im := by
  have h1 : 0 < 1 + ‖z‖ := by positivity
  rw [norm_mul]
  calc _ ≤ (M * (Kg * (1 + ‖z‖) ^ (-(n : ℝ)))) * (Qh * (1 + ‖z‖) ^ E) :=
        mul_le_mul (hP.trans (mul_le_mul_of_nonneg_left (hK z hz) hM)) hD (norm_nonneg _) (by positivity)
    _ = M * Kg * Qh * (1 + ‖z‖) ^ (-(n : ℝ) + E) := by rw [Real.rpow_add h1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_f z (by linarith)) (by positivity)

lemma shift_bd (hA : W.Ax c) (hV : A6.VShift) {G : ℂ → ℂ} (hG : GBd G) {n : ℕ} {Kg E Qh : ℝ} (hn : E + 2 ≤ n)
    (hKg : 0 ≤ Kg) (hK : ∀ z : ℂ, |z.re| ≤ 1 → ‖G z‖ ≤ Kg * (1 + ‖z‖) ^ (-(n : ℝ))) (hQh : 0 ≤ Qh)
    {l l' : List (Ptc B)} (hl : IsBoundedShortList W c i l) (hl' : IsBoundedShortList W c i l') (hι : W.ι i ≤ c.ϑ / 16)
    (hDH : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → (∀ a ∈ l, ∀ b ∈ l', -c.ϑ ≤ (z + a.2 + b.2).re ∧ c.ϑ / 4 ≤ ‖z + a.2 + b.2‖) →
      ‖ContinuedListDirichletProduct W l l' z‖ ≤ Qh * (1 + ‖z‖) ^ E)
    {Gh : ℂ → ℂ} {z₀ r : ℂ} {Z : Finset ℂ} (hGh : AnalyticOnNhd ℂ Gh {z | -c.ϑ / 2 ≤ z.re}) (hz₀ : |z₀.re| ≤ 3 * W.ι i)
    (hrep : ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → z ∉ Z → ContinuedListDirichletProduct W l l' z = Gh z + r / (z - z₀)) {L₀ L₁ : ℝ} (hL : L₀ ≤ L₁) :
    ‖(2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ExpSlopeProduct G L₀ L₁ ((1 : ℝ) + t * I) * ContinuedListDirichletProduct W l l' ((1 : ℝ) + t * I)‖ ≤
      (2 * Real.exp (-c.ϑ / 2 * L₀) / (c.ϑ / 2)) * Kg * Qh + ‖r‖ * ‖ExpSlopeProduct G L₀ L₁ z₀‖ := by
  have hth := theta_pos c
  have hth1 := theta_le c
  set a := -c.ϑ / 2 with ha
  have hza : a < z₀.re := by linarith [(abs_le.1 hz₀).1]
  have hz1 : z₀.re < 1 := by linarith [(abs_le.1 hz₀).2]
  set U : ℂ → ℂ := fun z => ExpSlopeProduct G L₀ L₁ z * (Gh z * (z - z₀) + r) with hU
  have hstrip : {z : ℂ | a ≤ z.re ∧ z.re ≤ 1} ⊆ {z | -c.ϑ / 2 ≤ z.re} := fun z hz => hz.1
  have hUa : AnalyticOnNhd ℂ U {z | a ≤ z.re ∧ z.re ≤ 1} := fun z hz =>
    ((differentiable_of_differentiable_factor hG.1 L₀ L₁).analyticAt z).mul (((hGh z (hstrip hz)).mul (analyticAt_id.sub analyticAt_const)).add analyticAt_const)
  have hUeq : ∀ z : ℂ, a ≤ z.re → z ≠ z₀ → z ∉ Z → U z / (z - z₀) = ExpSlopeProduct G L₀ L₁ z * ContinuedListDirichletProduct W l l' z := by
    intro z hz hne hZ
    have := sub_ne_zero.2 hne
    rw [hrep z hz hZ, hU]
    field_simp
  set T₀ := 6 * W.H c i + |z₀.im| + 2 + ∑ w ∈ Z, |w.im| with hT₀
  have hsum : 0 ≤ ∑ w ∈ Z, |w.im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH : 0 ≤ W.H c i := Real.rpow_nonneg (by linarith [hA.T1 i]) _
  set S := {z : ℂ | (a ≤ z.re ∧ z.re ≤ 1) ∧ |z.im| ≤ T₀ ∧ (1 ≤ |z.im - z₀.im| ∨ z.re = a ∨ z.re = 1)}
  have hSc : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Set.Icc a 1 ×ℂ Set.Icc (-T₀) T₀)) ?_ ?_
    · refine ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
        ((isClosed_le (continuous_abs.comp continuous_im) continuous_const).inter
          ((isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => |z.im - z₀.im|)).union
            ((isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_re continuous_const))))
    · intro z hz
      exact ⟨hz.1, abs_le.1 hz.2.1⟩
  have hSne : ∀ z ∈ S, z - z₀ ≠ 0 := by
    intro z hz e
    obtain rfl := sub_eq_zero.1 e
    rcases hz.2.2 with h | h | h
    · simp at h; linarith
    · linarith
    · linarith
  obtain ⟨C₀, hC₀⟩ := hSc.exists_bound_of_continuousOn (f := fun z => U z / (z - z₀) * ((1 + z.im ^ 2 : ℝ) : ℂ)) (by
    refine ((hUa.continuousOn.mono fun z hz => hz.1).div (by fun_prop) hSne).mul (by fun_prop))
  set Mb := (Real.exp |L₁| + Real.exp |L₀|) * Kg * Qh
  set w : ℝ → ℝ := fun t => max (max C₀ 0) Mb * f t with hw
  have hw0 : Tendsto w (cocompact ℝ) (nhds 0) := by
    have : Tendsto f (cocompact ℝ) (nhds 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ?_)
      have h := (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
      simpa [Function.comp_def, sq_abs] using h
    simpa [hw] using this.const_mul (max (max C₀ 0) Mb)
  have hbd : ∀ z : ℂ, a ≤ z.re → z.re ≤ 1 → (1 ≤ |z.im - z₀.im| ∨ z.re = a ∨ z.re = 1) → ‖U z / (z - z₀)‖ ≤ w z.im := by
    intro z h1 h2 h3
    by_cases hT : |z.im| ≤ T₀
    · have h := hC₀ z ⟨⟨h1, h2⟩, hT, h3⟩
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 + z.im ^ 2)] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left C₀ 0).trans (le_max_left _ _)) (f_pos _).le)
      rw [f, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    · push Not at hT
      have hzne : z ≠ z₀ := by rintro rfl; linarith
      have hzZ : z ∉ Z := fun hm => by
        have := Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun _ _ => abs_nonneg _) hm
        linarith [abs_nonneg z₀.im]
      have hzn : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z, abs_nonneg z₀.im]
      have hre : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, h2⟩
      rw [hUeq z h1 hzne hzZ]
      refine (line_bd hn hKg hK hQh hre (hDH z h1 fun a' ha' b hb => ?_) ?_ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (f_pos _).le)
      · obtain ⟨-, -, a3, a4⟩ := hl.2 a' ha'
        obtain ⟨-, -, b3, b4⟩ := hl'.2 b hb
        refine ⟨by linarith [re_add_bd a3 b3 z], le_trans ?_ (abs_im_le_norm _)⟩
        simp only [add_im]
        have := abs_sub_abs_le_abs_sub z.im (-(a'.2.im + b.2.im))
        rw [abs_neg, sub_neg_eq_add, ← add_assoc] at this
        linarith [abs_add_le a'.2.im b.2.im, abs_nonneg z₀.im]
      · rw [Ph_eq_of_ne_zero _ _ _ (norm_pos_iff.1 (by linarith)), norm_mul, norm_div]
        refine mul_le_mul ?_ (div_le_self (norm_nonneg _) hzn) (by positivity) (by positivity)
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        · rw [norm_exp, re_ofReal_mul]
          refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) hre
  have key := hV U a 1 z₀ (U z₀) w hza hz1 hUa (int_f.const_mul _) hw0 hbd rfl
  have hU0 : U z₀ = ExpSlopeProduct G L₀ L₁ z₀ * r := by simp [hU]
  have hone : (∫ t : ℝ, ExpSlopeProduct G L₀ L₁ ((1 : ℝ) + t * I) * ContinuedListDirichletProduct W l l' ((1 : ℝ) + t * I)) =
      ∫ t : ℝ, U ((1 : ℝ) + t * I) / ((1 : ℝ) + t * I - z₀) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_line 1 Z] with t ht
    refine (hUeq _ (by simp; linarith) (fun e => ?_) ht).symm
    have h := congrArg Complex.re e
    simp at h; linarith
  set Ca := 2 * Real.exp (a * L₀) / (c.ϑ / 2) * Kg * Qh with hCa
  have hleft : ‖∫ t : ℝ, U (a + t * I) / (a + t * I - z₀)‖ ≤ Ca * Real.pi := by
    rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (int_f.const_mul _) ?_
    filter_upwards [ae_line a Z] with t ht
    rw [hUeq _ (by simp) (fun e => by have h := congrArg Complex.re e; simp at h; linarith) ht]
    have := line_bd (z := (a : ℂ) + t * I) (P := ExpSlopeProduct G L₀ L₁ ((a : ℂ) + t * I)) (D := ContinuedListDirichletProduct W l l' ((a : ℂ) + t * I))
      (M := 2 * Real.exp (a * L₀) / (c.ϑ / 2)) hn hKg hK hQh
      (by simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact abs_le.2 ⟨by linarith, by linarith⟩)
      (hDH _ (by simp [ha]) fun a' ha' b hb => by
        obtain ⟨-, -, a3, -⟩ := hl.2 a' ha'
        obtain ⟨-, -, b3, -⟩ := hl'.2 b hb
        refine ⟨by have := re_add_bd a3 b3 ((a : ℂ) + t * I); simp at this ⊢; linarith, le_trans ?_ (abs_re_le_norm _)⟩
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        refine le_trans ?_ (neg_le_abs _)
        linarith [(abs_le.1 a3).2, (abs_le.1 b3).2])
      ((norm_Ph_le_of_re_neg (a := a) (by linarith) hL (by simp)).trans (le_of_eq (by rw [ha]; ring)))
      (by positivity)
    simpa [f] using this
  have hpi := Real.pi_pos
  rw [hone, key, hU0, norm_mul]
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos hpi]
  calc _ ≤ (2 * Real.pi)⁻¹ * (Ca * Real.pi + 2 * Real.pi * (‖r‖ * ‖ExpSlopeProduct G L₀ L₁ z₀‖)) := by
        rw [h2pi]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hleft (le_of_eq ?_))) (by positivity)
        simp [abs_of_pos hpi]; ring
    _ ≤ _ := by
      have h0 : 0 ≤ Ca := by positivity
      field_simp
      nlinarith

end ArtinGaloisProofs.MeanSquareLineBound
