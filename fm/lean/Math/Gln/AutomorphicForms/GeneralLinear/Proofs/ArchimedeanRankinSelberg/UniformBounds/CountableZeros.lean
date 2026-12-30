import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GammaFactors.Comparison

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformVerticalStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison

theorem hpR (ρ : ℝ) : IsOpen {s : ℂ | ρ < s.re} := isOpen_lt continuous_const continuous_re
theorem hpL (ρ : ℝ) : IsOpen {s : ℂ | s.re < ρ} := isOpen_lt continuous_re continuous_const
theorem cpR (ρ : ℝ) : IsPreconnected {s : ℂ | ρ < s.re} := (convex_halfSpace_re_gt ρ).isPreconnected
theorem cpL (ρ : ℝ) : IsPreconnected {s : ℂ | s.re < ρ} := (convex_halfSpace_re_lt ρ).isPreconnected

theorem idR (f g : ℂ → ℂ) (ρ σ : ℝ) (hf : DifferentiableOn ℂ f {s | ρ < s.re}) (hg : DifferentiableOn ℂ g {s | ρ < s.re}) (h : ∀ s : ℂ, σ < s.re → f s = g s) :
    ∀ s : ℂ, ρ < s.re → f s = g s := by
  intro s hs
  set x₀ : ℝ := max ρ σ + 1
  have h1 : ρ < x₀ := lt_of_le_of_lt (le_max_left ρ σ) (lt_add_one _)
  have h2 : σ < x₀ := lt_of_le_of_lt (le_max_right ρ σ) (lt_add_one _)
  have hev : f =ᶠ[𝓝 (x₀ : ℂ)] g := by
    filter_upwards [(hpR σ).mem_nhds (show (x₀ : ℂ) ∈ {s : ℂ | σ < s.re} by simpa using h2)] with z hz
    exact h z hz
  exact (hf.analyticOnNhd (hpR ρ)).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd (hpR ρ)) (cpR ρ) (show (x₀ : ℂ) ∈ {s : ℂ | ρ < s.re} by simpa using h1) hev hs

theorem idL (f g : ℂ → ℂ) (ρ σ : ℝ) (hf : DifferentiableOn ℂ f {s | s.re < ρ}) (hg : DifferentiableOn ℂ g {s | s.re < ρ}) (h : ∀ s : ℂ, s.re < σ → f s = g s) :
    ∀ s : ℂ, s.re < ρ → f s = g s := by
  intro s hs
  set x₀ : ℝ := min ρ σ - 1
  have h1 : x₀ < ρ := lt_of_lt_of_le (sub_one_lt _) (min_le_left ρ σ)
  have h2 : x₀ < σ := lt_of_lt_of_le (sub_one_lt _) (min_le_right ρ σ)
  have hev : f =ᶠ[𝓝 (x₀ : ℂ)] g := by
    filter_upwards [(hpL σ).mem_nhds (show (x₀ : ℂ) ∈ {s : ℂ | s.re < σ} by simpa using h2)] with z hz
    exact h z hz
  exact (hf.analyticOnNhd (hpL ρ)).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd (hpL ρ)) (cpL ρ) (show (x₀ : ℂ) ∈ {s : ℂ | s.re < ρ} by simpa using h1) hev hs

theorem exists_entire_eq_on_halfPlanes (ρR ρL σ₀ : ℝ) (h1 : ρR < 1 / 2) (h2 : 1 / 2 < ρL) (ze zd H eL eR rg' rd : ℂ → ℂ) (sg u : ℂ)
    (dze : DifferentiableOn ℂ ze {s | ρR < s.re}) (dzd : DifferentiableOn ℂ zd {s | s.re < ρL}) (dH : Differentiable ℂ H) (deL : Differentiable ℂ eL) (deR : Differentiable ℂ eR)
    (drg : Differentiable ℂ rg') (drd : Differentiable ℂ rd) (hR : ∀ s : ℂ, σ₀ < s.re → ze s * eL s = H s) (hL : ∀ s : ℂ, σ₀ < s.re → zd (-s) * sg * eR (-s) = H (-s))
    (hu : ∀ s, eR s * rg' s = u * eL s * rd s) (hZ : HasCountableZeros eL) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, ρR < s.re → E s = ze s * rg' s) ∧ ∀ s : ℂ, s.re < ρL → E s = zd s * sg * u * rd s := by
  have eqR : ∀ s : ℂ, ρR < s.re → ze s * eL s = H s := idR _ _ ρR σ₀ (dze.mul deL.differentiableOn) dH.differentiableOn hR
  have eqL : ∀ s : ℂ, s.re < ρL → zd s * sg * eR s = H s := by
    refine idL _ _ ρL (-σ₀) ((dzd.mul_const sg).mul deR.differentiableOn) dH.differentiableOn fun s hs => ?_
    have := hL (-s) (by rw [neg_re]; linarith)
    rwa [neg_neg] at this
  have dA : DifferentiableOn ℂ (fun s => ze s * rg' s) {s | ρR < s.re} := dze.mul drg.differentiableOn
  have dB : DifferentiableOn ℂ (fun s => zd s * sg * u * rd s) {s | s.re < ρL} := ((dzd.mul_const sg).mul_const u).mul drd.differentiableOn
  have hO : IsOpen ({s : ℂ | ρR < s.re} ∩ {s : ℂ | s.re < ρL}) := (hpR ρR).inter (hpL ρL)
  have ov : ∀ s : ℂ, ρR < s.re → s.re < ρL → ze s * rg' s = zd s * sg * u * rd s := by
    intro s hs1 hs2
    by_contra hne
    have hcont : ContinuousOn (fun w => ze w * rg' w - zd w * sg * u * rd w) ({s : ℂ | ρR < s.re} ∩ {s : ℂ | s.re < ρL}) :=
      (dA.continuousOn.mono Set.inter_subset_left).sub (dB.continuousOn.mono Set.inter_subset_right)
    have hV := hcont.isOpen_inter_preimage hO (isOpen_compl_singleton (x := (0 : ℂ)))
    obtain ⟨w, hw, hwZ⟩ := (hZ.dense_compl ℝ).inter_open_nonempty _ hV ⟨s, ⟨hs1, hs2⟩, sub_ne_zero.mpr hne⟩
    have hw0 : eL w ≠ 0 := hwZ
    apply hw.2
    show ze w * rg' w - zd w * sg * u * rd w = 0
    have e1 := eqR w hw.1.1
    have e2 := eqL w hw.1.2
    have e3 := hu w
    have : (ze w * rg' w - zd w * sg * u * rd w) * eL w = 0 := by
      linear_combination rg' w * e1 - rg' w * e2 + zd w * sg * e3
    exact (mul_eq_zero.mp this).resolve_right hw0
  refine ⟨fun s => if 1 / 2 ≤ s.re then ze s * rg' s else zd s * sg * u * rd s, ?_, ?_, ?_⟩
  · have eA : ∀ s : ℂ, ρR < s.re → (if 1 / 2 ≤ s.re then ze s * rg' s else zd s * sg * u * rd s) = ze s * rg' s := by
      intro s hs
      split_ifs with h
      · rfl
      · exact (ov s hs (by push_neg at h; linarith)).symm
    have eB : ∀ s : ℂ, s.re < ρL → (if 1 / 2 ≤ s.re then ze s * rg' s else zd s * sg * u * rd s) = zd s * sg * u * rd s := by
      intro s hs
      split_ifs with h
      · exact ov s (by linarith) hs
      · rfl
    intro s
    rcases lt_or_ge ρR s.re with h | h
    · refine ((dA.differentiableAt ((hpR ρR).mem_nhds h)).congr_of_eventuallyEq ?_)
      filter_upwards [(hpR ρR).mem_nhds h] with w hw
      exact eA w hw
    · have h' : s.re < ρL := by linarith
      refine ((dB.differentiableAt ((hpL ρL).mem_nhds h')).congr_of_eventuallyEq ?_)
      filter_upwards [(hpL ρL).mem_nhds h'] with w hw
      exact eB w hw
  · intro s hs
    show (if 1 / 2 ≤ s.re then ze s * rg' s else zd s * sg * u * rd s) = _
    split_ifs with h
    · rfl
    · exact (ov s hs (by push_neg at h; linarith)).symm
  · intro s hs
    show (if 1 / 2 ≤ s.re then ze s * rg' s else zd s * sg * u * rd s) = _
    split_ifs with h
    · exact ov s (by linarith) hs
    · rfl

theorem countable_zeros_leftFactor_real (M : Multiset CharacterEntry) : HasCountableZeros (GaussianGammaProductLeft ℝ M) := by
  unfold GaussianGammaProductLeft
  refine cz_multiset_prod M _ fun x => ?_
  have hsub : {s : ℂ | Complex.exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2) = 0} ⊆ (Set.range fun n : ℕ => -(2 * (n : ℂ)) - (wt ℝ x.1 : ℂ) - x.2) ∪ (Set.range fun n : ℕ => -(n : ℂ) - (wt ℝ x.1 : ℂ) / 2 - x.2) := by
    intro s hs
    have h0 : iL ℝ (x.1, s + x.2) = 0 := (mul_eq_zero.mp hs).resolve_left (Complex.exp_ne_zero _)
    unfold iL at h0
    split_ifs at h0
    · left
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp (inv_eq_zero.mp h0)
      exact ⟨n, by simp only at hn ⊢; linear_combination -hn⟩
    · right
      have h1 : Gammaℂ (s + x.2 + (wt ℝ x.1 : ℂ) / 2) = 0 := inv_eq_zero.mp h0
      rw [Gammaℂ_def] at h1
      have h2 : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(s + x.2 + (wt ℝ x.1 : ℂ) / 2)) ≠ 0 := by
        refine mul_ne_zero two_ne_zero ?_
        rw [Ne, Complex.cpow_eq_zero_iff]
        intro h
        exact (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) h.1
      obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp ((mul_eq_zero.mp h1).resolve_left h2)
      exact ⟨m, by simp only; linear_combination -hm⟩
  exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub

end GeneralLinearForms.Proofs₂.UniformVerticalStripBound
