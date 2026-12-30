import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.PowerMultiplication

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetContinuationUnique
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma nN_val {n : ℕ} (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (a b : Fin n) :
    (nN x).val a b = if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : 𝕜) else if h : a < b then x ⟨(a, b), h⟩ else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have h1 : ¬ i = j := fun e => by subst e; exact lt_irrefl _ hij
      have h2 : ¬ i < j := fun e => lt_asymm e hij
      simp [h1, h2]
  unfold nN gm
  rw [dif_pos hu]
  rfl

lemma norm_additiveCharacter_eq_one (x : 𝕜) : ‖ek x‖ = 1 := by
  unfold ek
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma continuous_additiveCharacter : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

lemma continuous_additiveCharacter_superdiagonalSum (c : 𝕜) : Continuous fun x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ek (-(c * sup 0 (nN x))) := by
  refine continuous_additiveCharacter.comp (continuous_const.mul ?_).neg
  unfold sup
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  by_cases h : 0 ≤ a.val ∧ a.val + 1 = b.val
  · simp only [h, and_self, if_true, nN_val]
    by_cases h1 : a = b
    · simp only [h1, if_true]; exact continuous_const
    · by_cases h2 : a < b
      · simp only [h1, h2, if_false, dif_pos]; exact continuous_apply _
      · simp only [h1, h2, if_false, dif_neg, not_false_eq_true]; exact continuous_const
  · simp only [h, if_false]; exact continuous_const

theorem main : SmoothNormPolynomialGrowth → ExponentListShiftRules → St_flat → ArchimedeanRankinSelberg.JacquetIntegralConvergenceBound → JacquetFunctionalUniqueness₂ := by
  intro hk3 hlst hflat hgk 𝕜 _ _ _ μ n c l l' hSD hl hl' L f hf
  set v : Fin n → ℂ := fun i => -((i.val : ℝ) : ℂ) with hv
  obtain ⟨F, hHS, hF0, hFII, -⟩ := hflat 𝕜 n L v f hf
  set φ : ℂ → ℂ := fun s => l (auxiliaryItem₄ L (s • v)) (F s) - l' (auxiliaryItem₄ L (s • v)) (F s) with hφ
  have hd : Differentiable ℂ φ := (hl.hol L v F hHS.1 hFII).sub (hl'.hol L v F hHS.1 hFII)
  set D : ℝ := ∑ i : Fin n, ∑ j : Fin n, |(L.getD j 0).2.re - (L.getD i 0).2.re| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hDij : ∀ i j : Fin n, (L.getD j 0).2.re - (L.getD i 0).2.re ≤ D := by
    intro i j
    refine (le_abs_self _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, |(L.getD j 0).2.re - (L.getD i 0).2.re|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j : Fin n => |(L.getD j 0).2.re - (L.getD i 0).2.re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hfar : ∀ s : ℂ, D < s.re → φ s = 0 := by
    intro s hs
    have hlen : (auxiliaryItem₄ L (s • v)).length = n := by simp [auxiliaryItem₄]
    have hpw : (auxiliaryItem₄ L (s • v)).Pairwise fun x y => y.2.re < x.2.re := by
      unfold auxiliaryItem₄
      rw [List.pairwise_ofFn]
      intro i j hij
      have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have h1 := hDij i j
      simp only [hv, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
      nlinarith
    obtain ⟨C, hC⟩ := hgk 𝕜 μ hSD.1 n _ hlen hpw
    obtain ⟨_, _, hk⟩ := hk3 𝕜 n (auxiliaryItem₄ L (s • v)) 0 0
    obtain ⟨B, hB⟩ := (hk _ (fun i _ => by simp) (F s) (hFII s)).1
    have hi := (hC (F s) (hFII s) B (fun o ho => hB [] le_rfl o ho)).1
    have hi2 : Integrable (fun x => F s (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (Measure.pi fun _ => μ) := by
      refine hi.mul_bdd (c := 1) (continuous_additiveCharacter_superdiagonalSum c).aestronglyMeasurable (Filter.Eventually.of_forall fun x => (norm_additiveCharacter_eq_one _).le)
    simp only [hφ]
    rw [hl.int _ _ (hFII s) hi2, hl'.int _ _ (hFII s) hi2, sub_self]
  have hA : AnalyticOnNhd ℂ φ Set.univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hA0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun _ _ => analyticAt_const
  have hev : φ =ᶠ[𝓝 ((D + 1 : ℝ) : ℂ)] fun _ => 0 := by
    have hO : IsOpen {s : ℂ | D < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp : ((D + 1 : ℝ) : ℂ) ∈ {s : ℂ | D < s.re})] with s hs
    exact hfar s hs
  have h0 := hA.eqOn_of_preconnected_of_eventuallyEq hA0 isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ (0 : ℂ))
  simp only [hφ, zero_smul, hF0] at h0
  rw [← hl.nrm L, ← hl'.nrm L] at h0
  exact sub_eq_zero.mp h0

end GeneralLinearForms.Proofs₂.JacquetContinuationUnique
