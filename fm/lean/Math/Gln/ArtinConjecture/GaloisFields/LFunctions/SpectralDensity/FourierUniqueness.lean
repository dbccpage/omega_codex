import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_s4

theorem int_wd {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (G : α → ℂ) :
    ∫ t, G t ∂(μ.withDensity fun t => ENNReal.ofReal (f t)) = ∫ t, ((max (f t) 0 : ℝ) : ℂ) * G t ∂μ := by
  have h1 : (fun t => ENNReal.ofReal (f t)) = fun t => ((f t).toNNReal : ENNReal) := rfl
  rw [h1, integral_withDensity_eq_integral_smul hf.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ((f t).toNNReal) • G t = _
  rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal']

theorem fin_wd {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : Integrable f μ) :
    IsFiniteMeasure (μ.withDensity fun t => ENNReal.ofReal (f t)) :=
  isFiniteMeasure_withDensity_ofReal hf.2

theorem intble_bdd {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (G : α → ℂ)
    (hG : AEStronglyMeasurable G μ) (C : ℝ) (hC : ∀ t, ‖G t‖ ≤ C) : Integrable G μ :=
  Integrable.of_bound hG C (Eventually.of_forall hC)

variable {m : ℕ}

theorem four_re (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (lam : Measure (Fin m → ℝ)) (φ ψ : (Fin m → ℝ) → ℝ)
    (hφ : Measurable φ) (Cφ : ℝ) (hφb : ∀ t, |φ t| ≤ Cφ) (hψm : Measurable ψ) (hψ : Integrable ψ lam)
    (h : ∀ L : StrongDual ℝ (Fin m → ℝ), ∫ t, exp (L t * I) * (φ t : ℂ) ∂ν = ∫ t, exp (L t * I) * (ψ t : ℂ) ∂lam)
    (F : (Fin m → ℝ) → ℂ) (hF : Measurable F) (CF : ℝ) (hFb : ∀ t, ‖F t‖ ≤ CF) :
    ∫ t, F t * (φ t : ℂ) ∂ν = ∫ t, F t * (ψ t : ℂ) ∂lam := by
  have hφi : Integrable φ ν := Integrable.of_bound hφ.aestronglyMeasurable Cφ
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hφb t)
  have hnφi : Integrable (fun t => -φ t) ν := hφi.neg
  have hnψi : Integrable (fun t => -ψ t) lam := hψ.neg
  have := fin_wd ν φ hφi
  have := fin_wd ν (fun t => -φ t) hnφi
  have := fin_wd lam ψ hψ
  have := fin_wd lam (fun t => -ψ t) hnψi
  set μ1 := ν.withDensity (fun t => ENNReal.ofReal (φ t)) + lam.withDensity (fun t => ENNReal.ofReal (-ψ t))
  set μ2 := ν.withDensity (fun t => ENNReal.ofReal (-φ t)) + lam.withDensity (fun t => ENNReal.ofReal (ψ t))
  have key : ∀ G : (Fin m → ℝ) → ℂ, Measurable G → ∀ CG : ℝ, (∀ t, ‖G t‖ ≤ CG) →
      (∫ t, G t ∂μ1 = ∫ t, ((max (φ t) 0 : ℝ) : ℂ) * G t ∂ν + ∫ t, ((max (-ψ t) 0 : ℝ) : ℂ) * G t ∂lam) ∧
      (∫ t, G t ∂μ2 = ∫ t, ((max (-φ t) 0 : ℝ) : ℂ) * G t ∂ν + ∫ t, ((max (ψ t) 0 : ℝ) : ℂ) * G t ∂lam) := by
    intro G hG CG hGb
    have i1 : ∀ (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ], Integrable G μ := fun μ _ =>
      intble_bdd μ G hG.aestronglyMeasurable CG hGb
    constructor
    · rw [integral_add_measure (i1 _) (i1 _), int_wd _ _ hφ, int_wd _ (fun t => -ψ t) hψm.neg]
    · rw [integral_add_measure (i1 _) (i1 _), int_wd _ (fun t => -φ t) hφ.neg, int_wd _ _ hψm]
  have dφ : ∀ t, (φ t : ℂ) = ((max (φ t) 0 : ℝ) : ℂ) - ((max (-φ t) 0 : ℝ) : ℂ) := by
    intro t; rw [← Complex.ofReal_sub]; congr 1
    rcases le_total 0 (φ t) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have dψ : ∀ t, (ψ t : ℂ) = ((max (ψ t) 0 : ℝ) : ℂ) - ((max (-ψ t) 0 : ℝ) : ℂ) := by
    intro t; rw [← Complex.ofReal_sub]; congr 1
    rcases le_total 0 (ψ t) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have ipν : ∀ (g : (Fin m → ℝ) → ℝ), Measurable g → (∀ t, |g t| ≤ Cφ) → ∀ G : (Fin m → ℝ) → ℂ, Measurable G →
      ∀ CG : ℝ, (∀ t, ‖G t‖ ≤ CG) → Integrable (fun t => ((max (g t) 0 : ℝ) : ℂ) * G t) ν := by
    intro g hg hgb G hG CG hGb
    refine intble_bdd ν _ ((Complex.measurable_ofReal.comp (hg.max measurable_const)).mul hG).aestronglyMeasurable
      (Cφ * CG) fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |max (g t) 0| ≤ Cφ := by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_trans (le_abs_self _) (hgb t)) (le_trans (abs_nonneg _) (hgb t))
    exact mul_le_mul h1 (hGb t) (norm_nonneg _) (le_trans (abs_nonneg _) h1)
  have ipv : ∀ (g : (Fin m → ℝ) → ℝ), Measurable g → Integrable g lam → ∀ G : (Fin m → ℝ) → ℂ, Measurable G →
      ∀ CG : ℝ, (∀ t, ‖G t‖ ≤ CG) → Integrable (fun t => ((max (g t) 0 : ℝ) : ℂ) * G t) lam := by
    intro g hg hgi G hG CG hGb
    have hmi : Integrable (fun t => ((max (g t) 0 : ℝ) : ℂ)) lam := by
      have : Integrable (fun t => max (g t) 0) lam := hgi.pos_part
      exact this.ofReal
    refine (hmi.norm.mul_const CG).mono' ((Complex.measurable_ofReal.comp (hg.max measurable_const)).mul
      hG).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGb t) (norm_nonneg _)
  have hφb' : ∀ t, |-φ t| ≤ Cφ := fun t => by rw [abs_neg]; exact hφb t
  have hch : charFunDual μ1 = charFunDual μ2 := by
    funext L
    have hL : Measurable fun t : Fin m → ℝ => exp (L t * I) := by
      have : Continuous fun t : Fin m → ℝ => exp (L t * I) := by fun_prop
      exact this.measurable
    have hLb : ∀ t : Fin m → ℝ, ‖exp (L t * I)‖ ≤ 1 := fun t => by
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [charFunDual_apply, charFunDual_apply, (key _ hL 1 hLb).1, (key _ hL 1 hLb).2]
    have e1 := h L
    have a1 := ipν φ hφ hφb _ hL 1 hLb
    have a2 := ipν (fun t => -φ t) hφ.neg hφb' _ hL 1 hLb
    have a3 := ipv ψ hψm hψ _ hL 1 hLb
    have a4 := ipv (fun t => -ψ t) hψm.neg hnψi _ hL 1 hLb
    have e2 : ∫ t, exp (L t * I) * (φ t : ℂ) ∂ν = ∫ t, ((max (φ t) 0 : ℝ) : ℂ) * exp (L t * I) ∂ν -
        ∫ t, ((max (-φ t) 0 : ℝ) : ℂ) * exp (L t * I) ∂ν := by
      refine Eq.trans ?_ (integral_sub a1 a2)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [dφ t]; ring
    have e3 : ∫ t, exp (L t * I) * (ψ t : ℂ) ∂lam = ∫ t, ((max (ψ t) 0 : ℝ) : ℂ) * exp (L t * I) ∂lam -
        ∫ t, ((max (-ψ t) 0 : ℝ) : ℂ) * exp (L t * I) ∂lam := by
      refine Eq.trans ?_ (integral_sub a3 a4)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [dψ t]; ring
    rw [e2, e3] at e1
    linear_combination e1
  have hμ : μ1 = μ2 := Measure.ext_of_charFunDual hch
  have k1 := key F hF CF hFb
  have hFF : ∫ t, F t ∂μ1 = ∫ t, F t ∂μ2 := by rw [hμ]
  rw [k1.1, k1.2] at hFF
  have b1 := ipν φ hφ hφb F hF CF hFb
  have b2 := ipν (fun t => -φ t) hφ.neg hφb' F hF CF hFb
  have b3 := ipv ψ hψm hψ F hF CF hFb
  have b4 := ipv (fun t => -ψ t) hψm.neg hnψi F hF CF hFb
  have e2 : ∫ t, F t * (φ t : ℂ) ∂ν = ∫ t, ((max (φ t) 0 : ℝ) : ℂ) * F t ∂ν -
      ∫ t, ((max (-φ t) 0 : ℝ) : ℂ) * F t ∂ν := by
    refine Eq.trans ?_ (integral_sub b1 b2)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; rw [dφ t]; ring
  have e3 : ∫ t, F t * (ψ t : ℂ) ∂lam = ∫ t, ((max (ψ t) 0 : ℝ) : ℂ) * F t ∂lam -
      ∫ t, ((max (-ψ t) 0 : ℝ) : ℂ) * F t ∂lam := by
    refine Eq.trans ?_ (integral_sub b3 b4)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; rw [dψ t]; ring
  rw [e2, e3]
  linear_combination hFF

theorem intble_mul_bdd {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ} (hg : Integrable g μ)
    {G : α → ℂ} (hG : Measurable G) (C : ℝ) (hC : ∀ t, ‖G t‖ ≤ C) : Integrable (fun t => G t * g t) μ := by
  refine (hg.norm.const_mul C).mono' (hG.aestronglyMeasurable.mul hg.1) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

theorem four_eq (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (lam : Measure (Fin m → ℝ)) (φ ψ : (Fin m → ℝ) → ℂ)
    (hφ : Measurable φ) (Cφ : ℝ) (hφb : ∀ t, ‖φ t‖ ≤ Cφ) (hψm : Measurable ψ) (hψ : Integrable ψ lam)
    (h : ∀ L : StrongDual ℝ (Fin m → ℝ), ∫ t, exp (L t * I) * φ t ∂ν = ∫ t, exp (L t * I) * ψ t ∂lam)
    (F : (Fin m → ℝ) → ℂ) (hF : Measurable F) (CF : ℝ) (hFb : ∀ t, ‖F t‖ ≤ CF) :
    ∫ t, F t * φ t ∂ν = ∫ t, F t * ψ t ∂lam := by
  have eL : ∀ L : StrongDual ℝ (Fin m → ℝ), Measurable fun t : Fin m → ℝ => exp (L t * I) := fun L => by
    have : Continuous fun t : Fin m → ℝ => exp (L t * I) := by fun_prop
    exact this.measurable
  have eLb : ∀ (L : StrongDual ℝ (Fin m → ℝ)) (t : Fin m → ℝ), ‖exp (L t * I)‖ ≤ 1 := fun L t => by
    rw [Complex.norm_exp_ofReal_mul_I]
  have iν : ∀ G : (Fin m → ℝ) → ℂ, Measurable G → ∀ C : ℝ, (∀ t, ‖G t‖ ≤ C) → Integrable G ν :=
    fun G hG C hC => intble_bdd ν G hG.aestronglyMeasurable C hC
  have hcφ : Measurable fun t => conj (φ t) := Complex.continuous_conj.measurable.comp hφ
  have hcψ : Integrable (fun t => conj (ψ t)) lam :=
    hψ.norm.mono' (Complex.continuous_conj.measurable.comp hψm).aestronglyMeasurable
      (Eventually.of_forall fun t => by simp only [Complex.norm_conj, le_refl])
  have hconj : ∀ L : StrongDual ℝ (Fin m → ℝ),
      ∫ t, exp (L t * I) * conj (φ t) ∂ν = ∫ t, exp (L t * I) * conj (ψ t) ∂lam := by
    intro L
    have h1 := congrArg conj (h (-L))
    rw [← integral_conj, ← integral_conj] at h1
    have e : ∀ z : ℂ, ∀ t : Fin m → ℝ, conj (exp ((-L) t * I) * z) = exp (L t * I) * conj z := by
      intro z t
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        neg_apply, Complex.ofReal_neg]
      ring_nf
    simp only [e] at h1
    exact h1
  have hre : ∀ L : StrongDual ℝ (Fin m → ℝ),
      ∫ t, exp (L t * I) * ((φ t).re : ℂ) ∂ν = ∫ t, exp (L t * I) * ((ψ t).re : ℂ) ∂lam := by
    intro L
    have a1 := iν (fun t => exp (L t * I) * φ t) (show Measurable fun t => exp (L t * I) * φ t from (eL L).mul hφ) Cφ fun t => by rw [norm_mul]; nlinarith [eLb L t, norm_nonneg (φ t), hφb t, norm_nonneg (exp (L t * I))]
    have a2 := iν (fun t => exp (L t * I) * conj (φ t)) (show Measurable fun t => exp (L t * I) * conj (φ t) from (eL L).mul hcφ) Cφ fun t => by rw [norm_mul, Complex.norm_conj]; nlinarith [eLb L t, norm_nonneg (φ t), hφb t, norm_nonneg (exp (L t * I))]
    have b1 := intble_mul_bdd hψ (eL L) 1 (eLb L)
    have b2 := intble_mul_bdd hcψ (eL L) 1 (eLb L)
    have l1 : ∫ t, exp (L t * I) * ((φ t).re : ℂ) ∂ν =
        (∫ t, exp (L t * I) * φ t ∂ν + ∫ t, exp (L t * I) * conj (φ t) ∂ν) / 2 := by
      rw [← integral_add a1 a2, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [Complex.re_eq_add_conj]; ring
    have l2 : ∫ t, exp (L t * I) * ((ψ t).re : ℂ) ∂lam =
        (∫ t, exp (L t * I) * ψ t ∂lam + ∫ t, exp (L t * I) * conj (ψ t) ∂lam) / 2 := by
      rw [← integral_add b1 b2, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [Complex.re_eq_add_conj]; ring
    rw [l1, l2, h L, hconj L]
  have him : ∀ L : StrongDual ℝ (Fin m → ℝ),
      ∫ t, exp (L t * I) * ((φ t).im : ℂ) ∂ν = ∫ t, exp (L t * I) * ((ψ t).im : ℂ) ∂lam := by
    intro L
    have a1 := iν (fun t => exp (L t * I) * φ t) (show Measurable fun t => exp (L t * I) * φ t from (eL L).mul hφ) Cφ fun t => by rw [norm_mul]; nlinarith [eLb L t, norm_nonneg (φ t), hφb t, norm_nonneg (exp (L t * I))]
    have a2 := iν (fun t => exp (L t * I) * conj (φ t)) (show Measurable fun t => exp (L t * I) * conj (φ t) from (eL L).mul hcφ) Cφ fun t => by rw [norm_mul, Complex.norm_conj]; nlinarith [eLb L t, norm_nonneg (φ t), hφb t, norm_nonneg (exp (L t * I))]
    have b1 := intble_mul_bdd hψ (eL L) 1 (eLb L)
    have b2 := intble_mul_bdd hcψ (eL L) 1 (eLb L)
    have l1 : ∫ t, exp (L t * I) * ((φ t).im : ℂ) ∂ν =
        (∫ t, exp (L t * I) * φ t ∂ν - ∫ t, exp (L t * I) * conj (φ t) ∂ν) / (2 * I) := by
      rw [← integral_sub a1 a2, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [Complex.im_eq_sub_conj]; ring
    have l2 : ∫ t, exp (L t * I) * ((ψ t).im : ℂ) ∂lam =
        (∫ t, exp (L t * I) * ψ t ∂lam - ∫ t, exp (L t * I) * conj (ψ t) ∂lam) / (2 * I) := by
      rw [← integral_sub b1 b2, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; rw [Complex.im_eq_sub_conj]; ring
    rw [l1, l2, h L, hconj L]
  have hrm : Measurable fun t => (φ t).re := Complex.measurable_re.comp hφ
  have him' : Measurable fun t => (φ t).im := Complex.measurable_im.comp hφ
  have r1 := four_re ν lam (fun t => (φ t).re) (fun t => (ψ t).re) hrm Cφ
    (fun t => le_trans (Complex.abs_re_le_norm _) (hφb t)) (Complex.measurable_re.comp hψm) hψ.re hre F hF CF hFb
  have r2 := four_re ν lam (fun t => (φ t).im) (fun t => (ψ t).im) him' Cφ
    (fun t => le_trans (Complex.abs_im_le_norm _) (hφb t)) (Complex.measurable_im.comp hψm) hψ.im him F hF CF hFb
  have c1 := iν (fun t => F t * ((φ t).re : ℂ)) (show Measurable fun t => F t * ((φ t).re : ℂ) from hF.mul (Complex.measurable_ofReal.comp hrm)) (CF * Cφ) fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hFb t) (le_trans (Complex.abs_re_le_norm _) (hφb t)) (abs_nonneg _) (le_trans (norm_nonneg _) (hFb t))
  have c2 := iν (fun t => F t * ((φ t).im : ℂ)) (show Measurable fun t => F t * ((φ t).im : ℂ) from hF.mul (Complex.measurable_ofReal.comp him')) (CF * Cφ) fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hFb t) (le_trans (Complex.abs_im_le_norm _) (hφb t)) (abs_nonneg _) (le_trans (norm_nonneg _) (hFb t))
  have d1 : Integrable (fun t => F t * ((ψ t).re : ℂ)) lam := intble_mul_bdd (g := fun t => ((ψ t).re : ℂ)) hψ.re.ofReal hF CF hFb
  have d2 : Integrable (fun t => F t * ((ψ t).im : ℂ)) lam := intble_mul_bdd (g := fun t => ((ψ t).im : ℂ)) hψ.im.ofReal hF CF hFb
  have f1 : ∫ t, F t * φ t ∂ν = ∫ t, F t * ((φ t).re : ℂ) ∂ν + I * ∫ t, F t * ((φ t).im : ℂ) ∂ν := by
    rw [← integral_const_mul, ← integral_add c1 (c2.const_mul I)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    conv_lhs => rw [← Complex.re_add_im (φ t)]
    ring
  have f2 : ∫ t, F t * ψ t ∂lam = ∫ t, F t * ((ψ t).re : ℂ) ∂lam + I * ∫ t, F t * ((ψ t).im : ℂ) ∂lam := by
    rw [← integral_const_mul, ← integral_add d1 (d2.const_mul I)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    conv_lhs => rw [← Complex.re_add_im (ψ t)]
    ring
  rw [f1, f2, r1, r2]

end ArtinGaloisProofs.a12_s4
