import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.ConvolutionBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanOdeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
theorem compactSupportClass_mul_exp {d : ℝ → ℂ} (h : IsContinuousCompactSupport₅ d) (s : ℂ) : IsContinuousCompactSupport₅ fun x : ℝ => d x * exp (s * x) := ⟨h.1.mul (by fun_prop), h.2.mul_right⟩
theorem ci {d : ℝ → ℂ} (h : IsContinuousCompactSupport₅ d) : Integrable d := h.1.integrable_of_hasCompactSupport h.2

theorem uniq (d d' : ℝ → ℂ) (h : IsContinuousCompactSupport₅ d) (h' : IsContinuousCompactSupport₅ d') (e : ∀ s : ℂ, ∫ x, d' x * exp (s * x) = ∫ x, d x * exp (s * x)) : d = d' := by
  have i : Integrable (d - d') := (ci h).sub (ci h')
  have z : FourierTransform.fourier (d - d') = 0 := by
    ext w
    have := e (-2 * Real.pi * w * I)
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← integral_sub (ci (compactSupportClass_mul_exp h _)) (ci (compactSupportClass_mul_exp h' _))] at this
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) this
    simp only [smul_eq_mul, Pi.sub_apply]
    rw [mul_comm, sub_mul]; congr 3 <;> (push_cast; ring)
  have := (h.1.sub h'.1).fourierInv_fourier_eq i (by
    change Integrable (FourierTransform.fourier (d - d')); rw [z]; exact integrable_zero _ _ _)
  change FourierTransform.fourierInv (FourierTransform.fourier (d - d')) = d - d' at this
  rw [z, eq_comm, sub_eq_iff_eq_add] at this
  rw [this]; ext x; simp [Real.fourierInv_eq]

theorem trc {d : ℝ → ℂ} (h : IsContinuousCompactSupport₅ d) : Continuous fun s : ℂ => ∫ x, d x * exp (s * x) := by
  have := continuous_parametric_integral_of_continuous (μ := volume) (f := fun (s : ℂ) (x : ℝ) => d x * exp (s * x))
    ((h.1.comp continuous_snd).mul (by fun_prop)) h.2.isCompact
  convert this using 2 with s
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]).symm

theorem weighted_lintegral_sq_le {a' a ε : ℝ} {ω : ℝ → ℝ} (hω : IsModerateWeight a' a ω) (z : ℂ) (d g : ℝ → ℂ) (h : IsContinuousCompactSupport₅ d) (S : Set ℝ) (hS : MeasurableSet S) (b : ℝ) (hε : 0 < ε)
    (hg : ∀ x, ‖g x‖ₑ = ‖exp (-z * x) * ∫ y in {y | x - y ∈ S}, d y * exp (z * y)‖ₑ) (h1 : ∀ u ∈ S, (a - z.re) * u ≤ b * u ∧ (a' - z.re) * u ≤ b * u)
    (h2 : IntegrableOn (fun u => Real.exp (b * u)) S) (h3 : ∫ u in S, Real.exp (b * u) = ε⁻¹) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2 ≤ ENNReal.ofReal (ε⁻¹ ^ 2) * ∫⁻ x, ‖d x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2 := by
  have e : ∫⁻ u, S.indicator (fun u => ENNReal.ofReal (Real.exp (b * u))) u = ENNReal.ofReal ε⁻¹ := by
    rw [lintegral_indicator hS, ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => (Real.exp_pos _).le), h3]
  have m : Measurable fun x => ‖d x‖ₑ * ENNReal.ofReal (ω x) := h.1.enorm.measurable.mul (ENNReal.continuous_ofReal.comp hω.1).measurable
  have := young volume volume (S.indicator fun u => ENNReal.ofReal (Real.exp (b * u))) (fun x u : ℝ => ‖d (x - u)‖ₑ * ENNReal.ofReal (ω (x - u)))
    (∫⁻ x, (‖d x‖ₑ * ENNReal.ofReal (ω x)) ^ 2) (Measurable.indicator (by fun_prop) hS) (m.comp measurable_sub)
    (fun u => (lintegral_sub_right_eq_self (fun x => (‖d x‖ₑ * ENNReal.ofReal (ω x)) ^ 2) u).le)
    (fun u => by by_cases hu : u ∈ S <;> simp [hu]) (by rw [e]; simp)
  rw [e, ← ENNReal.ofReal_pow (by positivity)] at this
  simp only [← mul_pow]
  refine le_trans (lintegral_mono fun x => pow_le_pow_left' ?_ 2) this
  have hS' : MeasurableSet {y | x - y ∈ S} := (measurable_const.sub measurable_id) hS
  rw [hg, ← integral_const_mul, ← lintegral_sub_left_eq_self _ x]
  refine (mul_le_mul_left (enorm_integral_le_lintegral_enorm _) _).trans ?_
  rw [← lintegral_mul_const' _ _ (by simp), ← lintegral_indicator hS']
  refine lintegral_mono fun y => ?_
  by_cases hy : x - y ∈ S
  · rw [Set.indicator_of_mem (show y ∈ {y | x - y ∈ S} from hy), Set.indicator_of_mem hy, sub_sub_cancel, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have w := hω.2.2 y (x - y)
    rw [add_sub_cancel] at w
    have k : Real.exp (-z.re * (x - y)) * max (Real.exp (a * (x - y))) (Real.exp (a' * (x - y))) ≤ Real.exp (b * (x - y)) := by
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      refine max_le ?_ ?_ <;> rw [Real.exp_le_exp] <;> linarith [(h1 _ hy).1, (h1 _ hy).2]
    have k2 : ‖exp (-z * x) * (d y * exp (z * y))‖ = ‖d y‖ * Real.exp (-z.re * (x - y)) := by
      rw [mul_left_comm, ← Complex.exp_add, norm_mul, norm_exp]; congr 2; simp; ring
    rw [k2]
    calc _ ≤ ‖d y‖ * Real.exp (-z.re * (x - y)) * (ω y * max (Real.exp (a * (x - y))) (Real.exp (a' * (x - y)))) := by gcongr
      _ = Real.exp (-z.re * (x - y)) * max (Real.exp (a * (x - y))) (Real.exp (a' * (x - y))) * (‖d y‖ * ω y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k (mul_nonneg (norm_nonneg _) (hω.2.1 y).le)
  · rw [Set.indicator_of_notMem (show y ∉ {y | x - y ∈ S} from hy)]; exact zero_le

theorem one {a' a ε : ℝ} {ω : ℝ → ℝ} (hω : IsModerateWeight a' a ω) (z : ℂ) (d : ℝ → ℂ) (h : IsContinuousCompactSupport₅ d) (hε : 0 < ε) (ha : a' ≤ a) (hz : z.re ≤ a' - ε ∨ a + ε ≤ z.re)
    (h0 : ∫ x, d x * exp (z * x) = 0) : ∃ g : ℝ → ℂ, IsContinuousCompactSupport₅ g ∧ (∀ s : ℂ, ∫ x, d x * exp (s * x) = (z - s) * ∫ x, g x * exp (s * x)) ∧
    ∫⁻ x, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2 ≤ ENNReal.ofReal (ε⁻¹ ^ 2) * ∫⁻ x, ‖d x‖ₑ ^ 2 * ENNReal.ofReal (ω x) ^ 2 := by
  have hc := compactSupportClass_mul_exp h z
  set G : ℝ → ℂ := fun x => ∫ y in Set.Iic x, d y * exp (z * y) with hG
  have G1 : ∀ x, HasDerivAt G (d x * exp (z * x)) x := fun x => by
    have : G = fun x => G 0 + ∫ y in (0 : ℝ)..x, d y * exp (z * y) := by
      ext x; rw [← intervalIntegral.integral_Iic_sub_Iic (ci hc).integrableOn (ci hc).integrableOn]; simp [G]
    rw [this]; exact (hc.1.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _
  have G2 : ∀ x, G x = -∫ y in Set.Ioi x, d y * exp (z * y) := fun x => by
    rw [eq_neg_iff_add_eq_zero, intervalIntegral.integral_Iic_add_Ioi (ci hc).integrableOn (ci hc).integrableOn, h0]
  have G3 : IsContinuousCompactSupport₅ G := by
    refine ⟨continuous_iff_continuousAt.2 fun x => (G1 x).continuousAt, ?_⟩
    obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => ?_
    have k : ∀ y, R < |y| → d y * exp (z * y) = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (f := d) fun hh => by have := hR hh; simp at this; linarith, zero_mul]
    simp at hx
    rcases le_total x 0 with h | h
    · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => k y (by
        have : y ≤ x := hy
        rw [abs_of_nonpos h] at hx; rw [abs_of_nonpos (by linarith)]; linarith)
    · rw [G2, neg_eq_zero]; exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => k y (by
        have : x < y := hy
        rw [abs_of_nonneg h] at hx; rw [abs_of_nonneg (by linarith)]; linarith)
  refine ⟨fun x => G x * exp (-z * x), compactSupportClass_mul_exp G3 _, fun s => ?_, ?_⟩
  · have k := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => G x * exp ((s - z) * x)) (f' := fun x => d x * exp (s * x) - (z - s) * (G x * exp (-z * x) * exp (s * x)))
      (fun x => by
        have := (G1 x).mul ((((hasDerivAt_id (x : ℂ)).const_mul (s - z)).cexp).comp_ofReal)
        refine HasDerivAt.congr_deriv this ?_
        simp only [id, mul_assoc, ← Complex.exp_add]
        rw [show z * x + (s - z) * x = s * x by ring, show -z * x + s * x = (s - z) * x by ring]; ring)
      ((ci (compactSupportClass_mul_exp h s)).sub ((ci (compactSupportClass_mul_exp (compactSupportClass_mul_exp G3 _) s)).const_mul _)) (ci (compactSupportClass_mul_exp G3 _))
    rwa [integral_sub (ci (compactSupportClass_mul_exp h s)) ((ci (compactSupportClass_mul_exp (compactSupportClass_mul_exp G3 _) s)).const_mul _), integral_const_mul, sub_eq_zero] at k
  · rcases hz with hz | hz
    · refine weighted_lintegral_sq_le hω z d _ h (Set.Iio 0) measurableSet_Iio ε hε (fun x => ?_) (fun u hu => ?_) ((integrableOn_exp_mul_Iic hε 0).mono_set Set.Iio_subset_Iic_self) ?_
      · rw [G2, neg_mul, enorm_neg, mul_comm]; congr 4; ext y; simp
      · have : u < 0 := hu
        constructor <;> nlinarith
      · rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hε]; simp
    · refine weighted_lintegral_sq_le hω z d _ h (Set.Ici 0) measurableSet_Ici (-ε) hε (fun x => ?_) (fun u hu => ?_) ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_mul_Ioi (by linarith) 0)) ?_
      · rw [mul_comm, show {y | x - y ∈ Set.Ici (0 : ℝ)} = Set.Iic x by ext y; simp]
      · have : 0 ≤ u := hu
        constructor <;> nlinarith
      · rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith)]; simp

theorem main : ArchimedeanBounds.LaplaceTransformODEBound := by
  intro a' a ε ω r d d' hε ha hω hr hd hd' h
  induction r using Multiset.induction_on generalizing d' with
  | empty => rw [uniq d d' hd hd' (by simpa using h)]; simp
  | cons z r ih =>
    obtain ⟨g, g1, g2, g3⟩ := one hω z d' hd' hε ha (hr z (by simp)) (by rw [h]; simp)
    have e : (fun s : ℂ => ∫ x, g x * exp (s * x)) = fun s => (r.map (· - s)).prod * ∫ x, d x * exp (s * x) := by
      refine Continuous.ext_on (dense_compl_singleton z) (trc g1) ((continuous_multiset_prod r (f := fun a s => a - s) fun _ _ => by fun_prop).mul (trc hd)) fun s hs => ?_
      have := h s
      rw [g2, Multiset.map_cons, Multiset.prod_cons, mul_assoc] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hs)) this
    refine (ih g (fun w hw => hr w (by simp [hw])) g1 (congrFun e)).trans ((mul_le_mul_right g3 _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add]; simp [mul_add]

end GeneralLinearForms.Proofs₂.ArchimedeanOdeBound
