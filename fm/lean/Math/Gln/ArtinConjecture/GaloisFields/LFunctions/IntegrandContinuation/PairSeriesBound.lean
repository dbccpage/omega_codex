import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.PairSeries
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

lemma norm_primePower_pos {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (0 : ℝ) < nm p := by
  have := (ArtinGaloisProofs.A6Mono.bar_facts hAx p).2.2.2
  exact_mod_cast (show 0 < nm p by omega)

lemma norm_sh' {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (w : ℂ) (p : B.P) :
    ‖sh a w p‖ = ‖a p‖ * (nm p : ℝ) ^ (-w.re) := by
  have := (ArtinGaloisProofs.A6Mono.bar_facts hAx p).2.2.2
  simp only [sh, norm_mul]
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]

lemma norm_sh_mono {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (w w' : ℂ) (h : w'.re ≤ w.re) (p : B.P) :
    ‖sh a w p‖ ≤ ‖sh a w' p‖ := by
  rw [norm_sh' hAx, norm_sh' hAx]
  have h1 : (1 : ℝ) ≤ nm p := by have := (ArtinGaloisProofs.A6Mono.bar_facts hAx p).2.2.2; exact_mod_cast (show 1 ≤ nm p by omega)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (norm_nonneg _)

lemma pairSeries_shift_split {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (a b : B.P → ℂ) (z : ℂ) (t : ℝ) :
    pr (sh a z) b = pr (sh a (z - t)) (sh b t) := by
  unfold pr
  refine tsum_congr fun p => ?_
  obtain ⟨-, hnb, -, h2⟩ := ArtinGaloisProofs.A6Mono.bar_facts hAx p
  have hne : (nm p : ℂ) ≠ 0 := by exact_mod_cast (show nm p ≠ 0 by omega)
  simp only [sh, hnb]
  rw [show -z = -(z - (t : ℂ)) + -(t : ℂ) by ring, Complex.cpow_add _ _ hne]
  ring

lemma sq_le_half {x P Q : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : x ^ 2 ≤ P * Q) : x ≤ (P + Q) / 2 := by
  nlinarith [sq_nonneg (P - Q), sq_nonneg (x - (P + Q) / 2)]

theorem inv_pairFactor_holomorphic_bound : InvPairFactorHolomorphicBound := by
  intro A k _ _ k' L K _ _ hS T gc hk R Tw n π hπ θ hθ
  have hAx : (places k).HasBoundedNormMultiplicity := A.pl k
  have hAx' : (base T).toPlaces.HasBoundedNormMultiplicity := hAx
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C, -, hC⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  have h4 := hC 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hcR : R ≤ 2 * max A₀ R + 1 := by omega
  have hsumm : ∀ π₁ : Form k, (base T).rank π₁ ≤ R → ∀ x > (0 : ℝ),
      Summable fun p => ‖sh ((W0 T Tw n gc).dat π₁) x p‖ ^ 2 :=
    fun π₁ h x hx => h4.summ π₁ (h.trans hcR) x hx
  have hBa := continuation_base A k k' L K hS T gc hk
  obtain ⟨T₀, hT₀⟩ := h4.b43 1 1 one_pos
  set NA : ℝ := nsq (sh ((W0 T Tw n gc).dat π) ((θ / 2 : ℝ) : ℂ)) with hNA
  set T₁ : ℝ := max (max T₀ (Real.exp (1 + 2 / θ))) 1 with hT₁
  have hT₁1 : 1 ≤ T₁ := le_max_right _ _
  refine ⟨Real.exp (NA / 2 + Real.log T₁ / 2), fun π' hπ' => ⟨?_, ?_⟩⟩
  ·
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    set δ : ℝ := z₀.re / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set a := (W0 T Tw n gc).dat π
    set b := (W0 T Tw n gc).dat π'
    have hsum : Summable fun p => ‖sh a ((δ / 2 : ℝ) : ℂ) p * sh b ((δ / 2 : ℝ) : ℂ) (bar p)‖ :=
      (ArtinGaloisProofs.A6Mono.norm_pairing_sq_le_normSq_mul hAx' _ _ (hsumm π hπ _ (by positivity)) (hsumm π' hπ' _ (by positivity))).1
    have hU : IsOpen {w : ℂ | δ < w.re} := isOpen_lt continuous_const continuous_re
    have hd : DifferentiableOn ℂ (fun w => ∑' p, sh a w p * b (bar p)) {w : ℂ | δ < w.re} := by
      refine differentiableOn_tsum_of_summable_norm hsum (fun p => ?_) hU (fun p w hw => ?_)
      · have hne : (nm p : ℂ) ≠ 0 := by exact_mod_cast (norm_primePower_pos hAx' p).ne'
        have : Differentiable ℂ fun w : ℂ => a p * (nm p : ℂ) ^ (-w) * b (bar p) :=
          ((differentiable_id.neg.const_cpow (Or.inl hne)).const_mul _).mul_const _
        exact this.differentiableOn
      · obtain ⟨-, hnb, -, -⟩ := ArtinGaloisProofs.A6Mono.bar_facts hAx' p
        have hw' : δ < w.re := hw
        rw [norm_mul, norm_mul, norm_sh' hAx', norm_sh' hAx', norm_sh' hAx', hnb]
        simp only [Complex.ofReal_re]
        have hn := norm_primePower_pos hAx' p
        have h1 : (1 : ℝ) ≤ nm p := by
          have := (ArtinGaloisProofs.A6Mono.bar_facts hAx' p).2.2.2; exact_mod_cast (show 1 ≤ nm p by omega)
        have e : (nm p : ℝ) ^ (-(δ / 2)) * (nm p : ℝ) ^ (-(δ / 2)) = (nm p : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add hn]; ring_nf
        have e2 : (nm p : ℝ) ^ (-w.re) ≤ (nm p : ℝ) ^ (-δ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        calc ‖a p‖ * (nm p : ℝ) ^ (-w.re) * ‖b (bar p)‖ ≤ ‖a p‖ * (nm p : ℝ) ^ (-δ) * ‖b (bar p)‖ := by
              gcongr
          _ = _ := by rw [← e]; ring
    have hd' : DifferentiableOn ℂ (fun z => exp (-pr (sh a z) b)) {w : ℂ | δ < w.re} :=
      (hd.neg).cexp
    exact ((hd'.differentiableAt (hU.mem_nhds (by show δ < z₀.re; linarith))).differentiableWithinAt)
  · intro z hz
    set a := (W0 T Tw n gc).dat π
    set b := (W0 T Tw n gc).dat π'
    have hc1 := (hBa π').2.1
    set T' : ℝ := max T₁ ((base T).cond π') with hT'
    have hT'0 : T₀ ≤ T' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hTe : Real.exp (1 + 2 / θ) ≤ T' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hT'1 : 1 ≤ T' := le_trans hT₁1 (le_max_left _ _)
    have hlog : 1 + 2 / θ ≤ Real.log T' := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hTe
    have hx : Real.log T' ^ (-10 : ℝ) ≤ θ / 2 := by
      have h2θ : 0 ≤ 2 / θ := by positivity
      have hl1 : 1 ≤ Real.log T' := by linarith
      calc Real.log T' ^ (-10 : ℝ) ≤ Real.log T' ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
        _ = 1 / Real.log T' := by rw [Real.rpow_neg_one, one_div]
        _ ≤ θ / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            have : 2 / θ * θ = 2 := by field_simp
            nlinarith
    have hNB : nsq (sh b ((θ / 2 : ℝ) : ℂ)) ≤ 1 * Real.log T' :=
      ((hT₀ T' hT'0 (θ / 2) hx.ge).2 π' (hπ'.trans hcR) (by rw [Real.rpow_one]; exact le_max_right _ _))
    have hlogT : Real.log T' ≤ Real.log T₁ + Real.log ((base T).cond π') := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      apply Real.log_le_log (by linarith)
      exact max_le (le_mul_of_one_le_right (by linarith) hc1) (le_mul_of_one_le_left (by linarith) hT₁1)
    have hsa := hsumm π hπ (θ / 2) (by positivity)
    have hsb := hsumm π' hπ' (θ / 2) (by positivity)
    have hle : ∀ p, ‖sh a (z - ((θ / 2 : ℝ) : ℂ)) p‖ ≤ ‖sh a ((θ / 2 : ℝ) : ℂ) p‖ :=
      norm_sh_mono hAx' a _ _ (by simp; linarith)
    have hsa' : Summable fun p => ‖sh a (z - ((θ / 2 : ℝ) : ℂ)) p‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun p => pow_le_pow_left₀ (norm_nonneg _) (hle p) 2) hsa
    have hNA' : nsq (sh a (z - ((θ / 2 : ℝ) : ℂ))) ≤ NA :=
      hsa'.tsum_le_tsum (fun p => pow_le_pow_left₀ (norm_nonneg _) (hle p) 2) hsa
    obtain ⟨-, hCS⟩ := ArtinGaloisProofs.A6Mono.norm_pairing_sq_le_normSq_mul hAx' _ _ hsa' hsb
    rw [← pairSeries_shift_split hAx'] at hCS
    have hN0 : 0 ≤ nsq (sh a (z - ((θ / 2 : ℝ) : ℂ))) := tsum_nonneg fun _ => sq_nonneg _
    have hNB0 : 0 ≤ nsq (sh b ((θ / 2 : ℝ) : ℂ)) := tsum_nonneg fun _ => sq_nonneg _
    have hpr := sq_le_half (norm_nonneg _) hN0 hNB0 hCS
    have hlc : 0 ≤ Real.log ((base T).cond π') := Real.log_nonneg hc1
    rw [Complex.norm_exp]
    calc Real.exp (-pr (sh a z) b).re ≤ Real.exp (NA / 2 + Real.log T₁ / 2 + Real.log ((base T).cond π')) := by
          apply Real.exp_le_exp.2
          have := Complex.re_le_norm (-pr (sh a z) b)
          rw [norm_neg] at this
          linarith
      _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]

end ArtinGaloisProofs.PsiContinuation
