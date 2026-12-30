import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.CoefficientBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ} {N : ℕ} {KD : ℝ}

theorem integral_QG_mul_mono_properties (E : Env W c i e₂ N KD) {h : ℕ} (hN : 2 + h * 2 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a))))
    (hj : 0 ≤ (j : ℝ)) (e₄ : ℝ) {Ee Kk : ℝ} (hT : 0 < W.T i) (hTe : (W.T i ^ e₄) ^ W.ι i ≤ Ee)
    (hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk)
    {ζ : ℝ → ℂ} {C lo hi : ℝ} (hζ : TwiceDiffBoundedCut C lo hi ζ) (hhi : 0 ≤ hi) {u : ℂ} {s : ℝ} (hu : u.re = s) :
    Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) ∧
      (∀ μ : B.P →₀ ℕ, Real.exp (hi + 2 * h * (j + 2 * h)) < len μ →
        ∫ t, ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * mono (ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) μ = 0) ∧
      (∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t‖) ≤
        C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)) * ZPartSizeBound W i KD h j * (Ee * Kk) := by
  have hM := E.hM
  have hB := E.hB
  obtain ⟨hKi, hKb, hKz⟩ := kernel_factor_on_lines (W := W) (i := i) vdm η j hη E.hι
  obtain ⟨b, hbs, hb⟩ := exists_majorant_pw_and_norm_D_az_le E (by omega) hS ψ hd
  set x : ℝ := W.ι i - s with hx
  obtain ⟨hζi, hζb⟩ := hζ.line x
  set A : ℝ → ℂ := fun θ => ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat ζ (x + θ * I) with hA
  set Cw : ℝ → ℂ := fun w =>
    ((W.T i ^ e₄ : ℝ) : ℂ) ^ ((W.ι i : ℝ) + w * I : ℂ) * kk (W.ι i + w * I) with hC
  set Kv : (Fin h → ℝ) → ℂ := fun v => ArtinGalois.A9.kz vdm η j (zv W i v) with hKv
  have hTp : 0 < W.T i ^ e₄ := Real.rpow_pos_of_pos hT _
  have hCi : Integrable Cw := hk.1.bdd_mul
    (Continuous.aestronglyMeasurable (Continuous.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast hTp.ne')))) (c := (W.T i ^ e₄) ^ W.ι i)
    (ae_of_all _ fun w => le_of_eq (by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hTp]; simp))
  have hAi : Integrable A := hζi.const_mul _
  set G0 : ArtinGalois.A9.LineParameters h → ℂ := fun t => A t.1 * (Kv t.2.1 * Cw t.2.2) with hG0
  have hG0i : Integrable G0 := by
    rw [Measure.volume_eq_prod]
    exact hAi.mul_prod (hKi.mul_prod hCi)
  have hz : ∀ t : ArtinGalois.A9.LineParameters h, ∀ a, (ArtinGalois.A9.lz W i t a).re = 2 * W.ι i := fun t a => by simp [ArtinGalois.A9.lz]
  have eG : ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u = fun t => G0 t * exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p) := by
    funext t
    simp only [ArtinGalois.A9.KernelLineWeight, D_az_eq_exp_tsum, hG0, hA, hC, hKv, ArtinGalois.A9.lυ, ArtinGalois.A9.lα, hx, hu]
    simp only [show zv W i t.2.1 = ArtinGalois.A9.lz W i t from rfl]
    push_cast
    ring
  have hlm : ∀ p, Measurable fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p := fun p => by
    simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
    exact (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)).measurable
  have hDm : Measurable fun t : ArtinGalois.A9.LineParameters h => exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p) := by
    haveI := countable_P hB
    have hs : ∀ t, Summable fun p => pw W ψ (ArtinGalois.A9.lz W i t) p := fun t =>
      Summable.of_norm_bounded hbs fun p => ((hb _ (hz t)).1 p).trans
        ((le_abs_self _).trans_eq (by simp))
    refine Complex.continuous_exp.measurable.comp (continuous_tsum (fun p => ?_) hbs fun p t =>
      ((hb _ (hz t)).1 p).trans ((le_abs_self _).trans_eq (by simp))).measurable
    simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)
  have hDb : ∀ t : ArtinGalois.A9.LineParameters h, ‖exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t) p)‖ ≤ KD ^ h := fun t => by
    rw [← D_az_eq_exp_tsum]; exact (hb _ (hz t)).2
  have hGi : Integrable (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) := by
    rw [eG]; exact hG0i.mul_bdd hDm.aestronglyMeasurable (ae_of_all _ hDb)
  set a : ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t => ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t with ha
  have hti : ∀ t, IsShiftedTame W c i (2 + h * 2) (a t) := fun t => isShiftedTame_theta_add ψ E hd u t
  have ham : ∀ p, Measurable fun t => a t p := fun p => by
    simp only [ha, Pi.add_apply, ArtinGalois.A9.Θφ, ArtinGalois.A9.Θψ, Pi.sub_apply, sh, ArtinGalois.A9.az, Finset.sum_apply,
      cpow_exp hM hB, ArtinGalois.A9.lυ, ArtinGalois.A9.lz, ArtinGalois.A9.lα]
    exact (by fun_prop : Continuous _).measurable
  obtain ⟨bb, hbb⟩ := E.bd
  have hL : ∀ μ : B.P →₀ ℕ, Real.exp (hi + 2 * h * (j + 2 * h)) < len μ →
      ∫ t, ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * mono (a t) μ = 0 := by
    intro μ hμ
    have hμ' : hi + 2 * h * (j + 2 * h) < Real.log (len μ) := by
      rw [← Real.log_exp (hi + _)]; exact Real.log_lt_log (Real.exp_pos _) hμ
    have hf := (GradedExponentials.grd (W := W) (i := i) h u).mono_mem hM hB a (fun p => Real.log (nm p))
      (fun p => (theta_mem ψ E u p).1) μ
    rw [log_len hM hB] at hf
    have key := (GradedExponentials.grd (W := W) (i := i) h u).vanish hM hB hG0i hμ' ?_ hf (measurable_mono ham μ)
      (C := ‖mono (fun p => (bb p : ℂ)) μ‖)
      (fun t => norm_mono_le (fun p => hbb _ (tame_of_isShiftedTame hM E.hW (isShiftedTame_mono (hti t) hN) E.hι) p) μ)
      (fun t p => pw W ψ (ArtinGalois.A9.lz W i t) p) hlm (fun p => (theta_mem ψ E u p).2) b
      (fun t p => (hb _ (hz t)).1 p) hbs
    · rw [← key, eG]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rintro y hy _ ⟨d0, d, g, hd0, hyd, rfl⟩
    set e0 : ℝ → ℂ := fun θ => exp (-(((x : ℂ) + θ * I) * d0)) with he0
    set e1 : (Fin h → ℝ) → ℂ := fun v => exp (-(∑ a, zv W i v a * d a)) with he1
    set e3 : ℝ → ℂ := fun w => exp (-(((W.ι i : ℂ) + w * I) * g)) with he3
    have ee : (fun t => G0 t * el W i u d0 d g t) =
        fun t => (A t.1 * e0 t.1) * ((Kv t.2.1 * e1 t.2.1) * (Cw t.2.2 * e3 t.2.2)) := by
      funext t
      simp only [hG0, el, he0, he1, he3, ArtinGalois.A9.lυ, ArtinGalois.A9.lα, hx, hu]
      push_cast
      ring
    have i0 : Integrable fun θ => A θ * e0 θ :=
      hAi.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (c := Real.exp (-(x * d0)))
        (ae_of_all _ fun θ => le_of_eq (by simp [he0, Complex.norm_exp]))
    have i1 : Integrable fun v => Kv v * e1 v :=
      hKi.mul_bdd (Continuous.aestronglyMeasurable (by simp only [he1, zv]; fun_prop))
        (c := Real.exp (-(∑ a, 2 * W.ι i * d a)))
        (ae_of_all _ fun v => le_of_eq (by simp [he1, zv, Complex.norm_exp]))
    have i3 : Integrable fun w => Cw w * e3 w :=
      hCi.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (c := Real.exp (-(W.ι i * g)))
        (ae_of_all _ fun w => le_of_eq (by simp [he3, Complex.norm_exp]))
    rw [ee, Measure.volume_eq_prod]
    refine ⟨i0.mul_prod (i1.mul_prod i3), ?_⟩
    rw [integral_prod_mul (fun θ => A θ * e0 θ)
      (fun q : (Fin h → ℝ) × ℝ => (Kv q.1 * e1 q.1) * (Cw q.2 * e3 q.2))]
    rcases lt_or_ge hi d0 with h0 | h0
    · simp only [hA, he0, mul_assoc]
      rw [integral_const_mul, hζ.inv, hζ.zero _ (Or.inr h0)]
      simp
    · have : ∃ a, (j : ℝ) + 2 * h < d a := by
        by_contra hh
        push Not at hh
        have : ∑ a, d a ≤ h * ((j : ℝ) + 2 * h) :=
          (Finset.sum_le_sum fun a _ => hh a).trans (by simp; linarith)
        linarith
      rw [Measure.volume_eq_prod, integral_prod_mul (fun v => Kv v * e1 v) (fun w => Cw w * e3 w),
        show ∫ v, Kv v * e1 v = 0 from hKz d this]
      simp
  refine ⟨hGi, hL, ?_⟩
  have e1 : ∫ t, ‖G0 t‖ = (∫ θ, ‖A θ‖) * ((∫ v, ‖Kv v‖) * ∫ w, ‖Cw w‖) := by
    simp only [hG0, norm_mul]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun θ => ‖A θ‖)
      (fun q : (Fin h → ℝ) × ℝ => ‖Kv q.1‖ * ‖Cw q.2‖), Measure.volume_eq_prod,
      integral_prod_mul (fun v => ‖Kv v‖) (fun w => ‖Cw w‖)]
  have h2p : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hAb : ∫ θ, ‖A θ‖ ≤ ((2 * Real.pi) ^ (h + 2))⁻¹ *
      (2 * Real.pi * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi))) := by
    simp only [hA, norm_mul, integral_const_mul]
    rw [show ‖((2 * Real.pi : ℂ) ^ (h + 2))⁻¹‖ = ((2 * Real.pi) ^ (h + 2))⁻¹ by
      simp [abs_of_pos Real.pi_pos]]
    exact mul_le_mul_of_nonneg_left hζb (by positivity)
  have hCb : ∫ w, ‖Cw w‖ ≤ Ee * Kk := by
    have e : (fun w => ‖Cw w‖) = fun w : ℝ => (W.T i ^ e₄) ^ W.ι i * ‖kk (W.ι i + w * I)‖ := by
      funext w
      rw [hC, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hTp]
      simp
    rw [e, integral_const_mul]
    exact mul_le_mul hTe hk.2 (integral_nonneg fun w => norm_nonneg _)
      ((Real.rpow_nonneg hTp.le _).trans hTe)
  calc ∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t‖ ≤ ∫ t, KD ^ h * ‖G0 t‖ := by
        refine integral_mono hGi.norm (hG0i.norm.const_mul _) fun t => ?_
        rw [eG, norm_mul, mul_comm (KD ^ h)]
        exact mul_le_mul_of_nonneg_left (hDb t) (norm_nonneg _)
    _ ≤ KD ^ h * ((((2 * Real.pi) ^ (h + 2))⁻¹ *
        (2 * Real.pi * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)))) *
        ((h.factorial : ℝ) * (2 * Real.pi * (4 * h * Real.exp (2 * W.ι i * (j + 2 * h)))) ^ h * (Ee * Kk))) := by
        rw [integral_const_mul, e1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul hAb (mul_le_mul hKb hCb
          (integral_nonneg fun w => norm_nonneg _) (le_trans (integral_nonneg fun v => norm_nonneg _) hKb))
          ?_ (le_trans (integral_nonneg fun v => norm_nonneg _) hAb)) (pow_nonneg (zero_le_one.trans E.one_le) _)
        exact mul_nonneg (integral_nonneg fun w => norm_nonneg _) (integral_nonneg fun w => norm_nonneg _)
    _ = (2 * Real.pi)⁻¹ * (C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)) * ZPartSizeBound W i KD h j * (Ee * Kk)) := by
        simp only [ZPartSizeBound, mul_pow, pow_add]
        field_simp
    _ ≤ _ := by
        refine mul_le_of_le_one_left ?_ (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
        have : 0 ≤ C := hζ.nonneg
        have : 0 ≤ hi - lo := sub_nonneg.2 hζ.le
        have : 0 ≤ Ee * Kk := mul_nonneg ((Real.rpow_nonneg hTp.le _).trans hTe)
          ((integral_nonneg fun w => norm_nonneg _).trans hk.2)
        have : 0 ≤ KD := zero_le_one.trans E.one_le
        have : 0 ≤ ZPartSizeBound W i KD h j := by simp only [ZPartSizeBound]; positivity
        positivity

def tw {U : Type} (P Q : U → B.P → ℂ) (y : ℝ) (t : U) : B.P → ℂ := fun p =>
  P t p * exp (-((Real.log (nm p) : ℂ) * y * I)) + Q t p * exp (-(((-Real.log (nm p) : ℝ) : ℂ) * y * I))

def IsShortExponentialMonomial {U : Type} [MeasurableSpace U] (P Q : U → B.P → ℂ) (M : ℝ) (μ : B.P →₀ ℕ) : Prop :=
  ∃ (n : ℕ) (ν : Fin n → ℝ) (g : Fin n → U → ℂ), (∀ k, |ν k| ≤ Real.log (len μ)) ∧ (∀ k, Measurable (g k)) ∧
    (∀ t, ∑ k, ‖g k t‖ ≤ ‖mono (fun p : B.P => ((2 * M * nm p : ℝ) : ℂ)) μ‖) ∧
    ∀ (y : ℝ) t, mono (tw P Q y t) μ = ∑ k, g k t * exp (-((ν k : ℂ) * y * I))

theorem mono_expand (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] (P Q : U → B.P → ℂ)
    (M : ℝ) (hP : ∀ p, Measurable fun t => P t p) (hQ : ∀ p, Measurable fun t => Q t p)
    (hPb : ∀ t p, ‖P t p‖ ≤ M * nm p) (hQb : ∀ t p, ‖Q t p‖ ≤ M * nm p) (μ : B.P →₀ ℕ) : IsShortExponentialMonomial P Q M μ := by
  obtain ⟨hbar, -, -, hlen, -, -, -, -⟩ := hM B.toPlaces hB
  have hpos : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) ≠ 0 := fun μ => Nat.cast_ne_zero.2 (by linarith [(hlen μ μ).2.1])
  have hadd : ∀ μ μ', IsShortExponentialMonomial P Q M μ → IsShortExponentialMonomial P Q M μ' → IsShortExponentialMonomial P Q M (μ + μ') := by
    rintro μ μ' ⟨n, ν, g, a1, a2, a3, a4⟩ ⟨n', ν', g', b1, b2, b3, b4⟩
    refine ⟨n * n', fun k => ν (finProdFinEquiv.symm k).1 + ν' (finProdFinEquiv.symm k).2,
      fun k t => g (finProdFinEquiv.symm k).1 t * g' (finProdFinEquiv.symm k).2 t, fun k => ?_,
      fun k => (a2 _).mul (b2 _), fun t => ?_, fun y t => ?_⟩
    · rw [(hlen μ μ').1, Nat.cast_mul, Real.log_mul (hpos μ) (hpos μ')]
      exact (abs_add_le _ _).trans (add_le_add (a1 _) (b1 _))
    · rw [(hlen μ μ').2.2, norm_mul, Equiv.sum_comp finProdFinEquiv.symm (fun k => ‖g k.1 t * g' k.2 t‖),
        Fintype.sum_prod_type]
      simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul (a3 t) (b3 t) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    · rw [(hlen μ μ').2.2, a4, b4, Equiv.sum_comp finProdFinEquiv.symm
        (fun k => g k.1 t * g' k.2 t * exp (-(((ν k.1 + ν' k.2 : ℝ) : ℂ) * y * I))), Fintype.sum_prod_type,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [show -(((ν k + ν' k' : ℝ) : ℂ) * y * I) = -((ν k : ℂ) * y * I) + -((ν' k' : ℂ) * y * I) by push_cast; ring,
        exp_add]
      ring
  have hzero : IsShortExponentialMonomial P Q M 0 := ⟨1, fun _ => 0, fun _ _ => 1, fun _ => by simp [len], fun _ => measurable_const,
    fun t => by simp [mono], fun y t => by simp [mono]⟩
  have hone : ∀ p, IsShortExponentialMonomial P Q M (Finsupp.single p 1) := fun p => by
    have e1 : ∀ f : B.P → ℂ, mono f (Finsupp.single p 1) = f p := fun f => by
      simp [mono, Finsupp.prod_single_index]
    refine ⟨2, ![Real.log (nm p), -Real.log (nm p)], ![fun t => P t p, fun t => Q t p], fun k => ?_, fun k => ?_,
      fun t => ?_, fun y t => ?_⟩
    · rw [show len (Finsupp.single p 1) = nm p by simp [len, Finsupp.prod_single_index]]
      fin_cases k <;> simp [abs_of_nonneg (Real.log_natCast_nonneg _)]
    · fin_cases k
      · exact hP p
      · exact hQ p
    · rw [e1, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (by simpa using (by linarith [hPb t p, hQb t p] : ‖P t p‖ + ‖Q t p‖ ≤ 2 * M * nm p)) (le_abs_self _)
    · rw [e1, Fin.sum_univ_two]
      simp [tw]
  induction μ using Finsupp.induction_linear with
  | zero => exact hzero
  | add μ μ' h1 h2 => exact hadd μ μ' h1 h2
  | single p n =>
    induction n with
    | zero => rw [Finsupp.single_zero]; exact hzero
    | succ n ih => rw [Finsupp.single_add]; exact hadd _ _ ih (hone p)

theorem shift_phi (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {h : ℕ} (u : ℂ) (t : ArtinGalois.A9.LineParameters h) (p : B.P) :
    ArtinGalois.A9.Θφ W i u t p = ArtinGalois.A9.Θφ W i (u.re : ℂ) t p * exp (-((Real.log (nm p) : ℂ) * u.im * I)) := by
  simp only [ArtinGalois.A9.Θφ, Pi.sub_apply, sh, cpow_exp hM hB, ArtinGalois.A9.lυ, Complex.ofReal_re, sub_mul, mul_assoc,
    ← Complex.exp_add]
  conv_lhs => rw [← Complex.re_add_im u]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, mul_one, sub_self, add_zero]
  ring_nf

theorem shift_psi (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {h : ℕ} (ψ : Fin h → Option B.Form) (u : ℂ)
    (t : ArtinGalois.A9.LineParameters h) (p : B.P) : ArtinGalois.A9.Θψ W i ψ u t p =
      ArtinGalois.A9.Θψ W i ψ (u.re : ℂ) t p * exp (-(((-Real.log (nm p) : ℝ) : ℂ) * u.im * I)) := by
  simp only [ArtinGalois.A9.Θψ, Pi.sub_apply, sh, cpow_exp hM hB, ArtinGalois.A9.lυ, Complex.ofReal_re, sub_mul, mul_assoc,
    ← Complex.exp_add]
  conv_lhs => rw [← Complex.re_add_im u]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, mul_one, sub_self, add_zero]
  push_cast
  ring_nf

theorem theta_le (E : Env W c i e₂ N KD) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a, ArtinGalois.A6.Tame W c i 1 a → ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) {h : ℕ}
    (ψ : Fin h → Option B.Form) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) (s : ℝ) (t : ArtinGalois.A9.LineParameters h) (p : B.P) :
    ‖ArtinGalois.A9.Θφ W i (s : ℂ) t p‖ ≤ 2 * (h + 1) * K * nm p ∧ ‖ArtinGalois.A9.Θψ W i ψ (s : ℂ) t p‖ ≤ 2 * (h + 1) * K * nm p := by
  have hM := E.hM
  have hB := E.hB
  have hι := E.hι
  have hp : (1 : ℝ) ≤ nm p := by
    have := two_le_placeNorm₂ hM hB p
    exact_mod_cast (by omega : 1 ≤ nm p)
  have one : ∀ d, T1 W c i d → ∀ v : ℂ, 0 ≤ v.re → ‖sh d v p‖ ≤ K * nm p := fun d hd' v hv =>
    (hb _ (tame_single hd' hv) p).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c])).trans hp) hK)
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hKp : 0 ≤ K * (nm p : ℝ) := by positivity
  constructor
  · simp only [ArtinGalois.A9.Θφ, Pi.sub_apply, sh_sh hM hB]
    refine ((norm_sub_le _ _).trans (add_le_add (one _ (Or.inl rfl) _ ?_) (one _ (Or.inl rfl) _ ?_))).trans
      (by nlinarith)
    · simp [ArtinGalois.A9.lυ, hι]
    · simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lα]; linarith
  · have part : ∀ w : ℂ, -(2 * W.ι i) ≤ w.re → ‖sh (ArtinGalois.A9.az W ψ (ArtinGalois.A9.lz W i t)) w p‖ ≤ h * (K * nm p) := by
      intro w hw
      simp only [sh, ArtinGalois.A9.az, Finset.sum_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * nm p) fun a _ => ?_).trans
        (le_of_eq (by simp)))
      have := one _ (T1_st hM E.hW (hd a)) (ArtinGalois.A9.lz W i t a + w) (by simp [ArtinGalois.A9.lz]; linarith)
      rw [← sh_sh hM hB] at this
      simpa only [sh, mul_assoc] using this
    simp only [ArtinGalois.A9.Θψ, Pi.sub_apply, sh_sh hM hB]
    refine ((norm_sub_le _ _).trans (add_le_add (part _ ?_) (part _ ?_))).trans (by nlinarith)
    · simp [ArtinGalois.A9.lυ]; linarith
    · simp [ArtinGalois.A9.lυ, ArtinGalois.A9.lα]; linarith

end ArtinGaloisProofs.A6Short
