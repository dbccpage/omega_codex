import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauLemma
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Metric
noncomputable section
namespace ArtinGaloisProofs.gramJ

lemma logDeriv_multiset_prod (s : Multiset ℂ) (x : ℂ) (hx : ∀ ρ ∈ s, x ≠ ρ) :
    DifferentiableAt ℂ (fun z => (s.map fun ρ => z - ρ).prod) x ∧
    logDeriv (fun z => (s.map fun ρ => z - ρ).prod) x = (s.map fun ρ => 1 / (x - ρ)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    obtain ⟨hd, hl⟩ := ih (fun ρ hρ => hx ρ (Multiset.mem_cons_of_mem hρ))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hb : x - b ≠ 0 := sub_ne_zero.2 (hx b (Multiset.mem_cons_self b t))
    have hp : (t.map fun ρ => x - ρ).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simp only [Multiset.mem_map, not_exists, not_and]
      intro ρ hρ
      exact sub_ne_zero.2 (hx ρ (Multiset.mem_cons_of_mem hρ))
    refine ⟨(differentiableAt_id.sub_const b).mul hd, ?_⟩
    rw [CompatibilityTheory.logDeriv_mul (f := fun z : ℂ => z - b) x hb hp (differentiableAt_id.sub_const b) hd, hl]
    congr 1
    simp [logDeriv_apply]

lemma re_sum_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ((s.map f).sum).re = (s.map fun ρ => (f ρ).re).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b t ih => simp [ih]

lemma term_nonneg (x : ℝ) (ρ : ℂ) (hx : 0 < x) (hρ : ρ.re ≤ 0) :
    0 ≤ x * (1 / ((x : ℂ) - ρ)).re := by
  rw [one_div, Complex.inv_re]
  refine mul_nonneg hx.le (div_nonneg ?_ (Complex.normSq_nonneg _))
  simp only [Complex.sub_re, Complex.ofReal_re]; linarith

lemma term_near (x δ : ℝ) (ρ : ℂ) (hx : 0 < x) (hd : 0 < δ) (hρ : ρ.re ≤ 0)
    (hn : ‖ρ‖ ≤ δ * x) :
    (1 - δ) / (1 + δ) ^ 2 ≤ x * (1 / ((x : ℂ) - ρ)).re := by
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.ofReal_re]
  have h1 : ‖(x : ℂ) - ρ‖ ≤ (1 + δ) * x := by
    have := norm_sub_le (x : ℂ) ρ
    rw [Complex.norm_of_nonneg hx.le] at this
    linarith
  have h2 : x ≤ ‖(x : ℂ) - ρ‖ := by
    have := Complex.re_le_norm ((x : ℂ) - ρ)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have h3 : 0 < ‖(x : ℂ) - ρ‖ := lt_of_lt_of_le hx h2
  calc (1 - δ) / (1 + δ) ^ 2 ≤ 1 / (1 + δ) ^ 2 := by gcongr; linarith
    _ = x ^ 2 / ((1 + δ) * x) ^ 2 := by field_simp
    _ ≤ x ^ 2 / ‖(x : ℂ) - ρ‖ ^ 2 := by gcongr
    _ ≤ x * ((x - ρ.re) / ‖(x : ℂ) - ρ‖ ^ 2) := by
      rw [mul_div_assoc']
      gcongr
      nlinarith

lemma sum_bound (x δ : ℝ) (s : Multiset ℂ) (hx : 0 < x) (hd : 0 < δ)
    (hρ : ∀ ρ ∈ s, ρ.re ≤ 0) :
    ((s.filter fun ρ => ‖ρ‖ ≤ δ * x).card : ℝ) * (1 - δ) / (1 + δ) ^ 2
      ≤ x * ((s.map fun ρ => 1 / ((x : ℂ) - ρ)).sum).re := by
  rw [re_sum_map, mul_div_assoc]
  induction s using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    have ih' := ih (fun ρ h => hρ ρ (Multiset.mem_cons_of_mem h))
    have hb := hρ b (Multiset.mem_cons_self b t)
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    by_cases hn : ‖b‖ ≤ δ * x
    · rw [Multiset.filter_cons_of_pos (p := fun ρ : ℂ => ‖ρ‖ ≤ δ * x) _ hn, Multiset.card_cons]
      push_cast
      have := term_near x δ b hx hd hb hn
      linarith
    · rw [Multiset.filter_cons_of_neg (p := fun ρ : ℂ => ‖ρ‖ ≤ δ * x) _ hn]
      have := term_nonneg x b hx hb
      linarith

theorem main (hL : ArtinGalois.LandauGramTools.LandauLogDerivative) : ArtinGalois.LandauGramTools.GramEntry := by
  obtain ⟨C, hC, hL⟩ := hL
  refine ⟨C / 4, by positivity, ?_⟩
  intro h a B x δ hd hnz ha hbd hx hxa hδ hδ2
  have han : AnalyticOnNhd ℂ h (closedBall (a : ℂ) (4 * a)) := fun z _ => hd.analyticAt z
  have hha : h a ≠ 0 := hnz _ (by simpa using ha)
  obtain ⟨s, g, hs, -, hg, hfac, hgd⟩ :=
    hL h a (4 * a) (Real.exp B) (by positivity) han hha hbd
  rw [show 4 * a / 2 = 2 * a by ring] at hs hg hfac
  rw [show 4 * a / 4 = a by ring] at hgd
  have hre : ∀ ρ ∈ s, ρ.re ≤ 0 := by
    intro ρ hρ
    by_contra hc
    push Not at hc
    have h0 := (hfac ρ (by rw [mem_closedBall, dist_eq_norm]; exact hs ρ hρ)).2
    refine hnz ρ hc ?_
    rw [h0, Multiset.prod_eq_zero, zero_mul]
    exact Multiset.mem_map.2 ⟨ρ, hρ, sub_self ρ⟩
  have hδx : δ * x ≤ a / 2 := by nlinarith
  have hball : closedBall (0 : ℂ) (δ * x) ⊆ closedBall (a : ℂ) (2 * a) := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_of_nonneg ha.le]
    linarith
  refine ⟨s.filter (fun ρ => ‖ρ‖ ≤ δ * x), fun ρ hρ => (Multiset.mem_filter.1 hρ).2,
    ⟨fun z => ((s.filter fun ρ => ¬ ‖ρ‖ ≤ δ * x).map fun ρ => z - ρ).prod * g z, ?_, ?_⟩, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z (hball hz))
    generalize (s.filter fun ρ => ¬ ‖ρ‖ ≤ δ * x) = t
    induction t using Multiset.induction with
    | empty => simpa using analyticAt_const
    | cons b t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (analyticAt_id.sub analyticAt_const).mul ih
  · intro z hz
    refine ⟨mul_ne_zero ?_ (hfac z (hball hz)).1, ?_⟩
    · apply Multiset.prod_ne_zero
      simp only [Multiset.mem_map, not_exists, not_and]
      intro ρ hρ he
      have hzρ := sub_eq_zero.1 he
      rw [mem_closedBall, dist_zero_right, hzρ] at hz
      exact (Multiset.mem_filter.1 hρ).2 hz
    · rw [← mul_assoc, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      exact (hfac z (hball hz)).2
  · have hxb : dist (x : ℂ) (a : ℂ) < a := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hx2 : (x : ℂ) ∈ closedBall (a : ℂ) (2 * a) := by
      rw [mem_closedBall]; linarith
    have hxne : ∀ ρ ∈ s, (x : ℂ) ≠ ρ := by
      intro ρ hρ he
      have := hre ρ hρ
      rw [← he] at this
      simp at this; linarith
    have hgd' := hgd x (by rw [mem_closedBall]; linarith)
    have hev : h =ᶠ[nhds (x : ℂ)] fun z => (s.map fun ρ => z - ρ).prod * g z := by
      filter_upwards [closedBall_mem_nhds_of_mem (show (x : ℂ) ∈ ball (a : ℂ) (2 * a) by
        rw [mem_ball]; linarith)] with z hz
      exact (hfac z hz).2
    obtain ⟨hpd, hpl⟩ := logDeriv_multiset_prod s x hxne
    have hpn : (s.map fun ρ => (x : ℂ) - ρ).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simp only [Multiset.mem_map, not_exists, not_and]
      exact fun ρ hρ => sub_ne_zero.2 (hxne ρ hρ)
    have hlog : logDeriv h x = (s.map fun ρ => 1 / ((x : ℂ) - ρ)).sum + logDeriv g x := by
      rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
        CompatibilityTheory.logDeriv_mul (x : ℂ) hpn (hfac _ hx2).1 hpd (hg _ hx2).differentiableAt, hpl]
    rw [hlog, Complex.add_re, mul_add]
    have hsum := sum_bound x δ s hx hδ hre
    rw [Real.log_exp] at hgd'
    have hg2 : -(logDeriv g x).re ≤ C * B / (4 * a) := by
      have h1 := Complex.abs_re_le_norm (logDeriv g (x : ℂ))
      rw [abs_le] at h1
      rw [logDeriv_apply] at h1 ⊢
      linarith [h1.1]
    have hg3 := mul_le_mul_of_nonneg_left hg2 hx.le
    have he : x * (C * B / (4 * a)) = C / 4 * x * B / a := by field_simp
    linarith

end ArtinGaloisProofs.gramJ

theorem ArtinGalois.LandauGramTools.gramJ_holds : ArtinGalois.LandauGramTools.GramEntryOfLandau := by
  unfold ArtinGalois.LandauGramTools.GramEntryOfLandau
  exact ArtinGaloisProofs.gramJ.main
