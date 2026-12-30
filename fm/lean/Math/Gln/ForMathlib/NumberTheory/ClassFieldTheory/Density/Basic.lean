import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayLSeries.EulerProduct

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain Filter Topology AlgebraicNumberTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem hasBoundedErrorDensity_true : HasBoundedErrorDensity (fun _ : NonzeroPrime K => True) 1 := by
  obtain ⟨C, hC⟩ := boundedNearOne_logRayLSeries_sub (K := K) ⊤ 1 (by simp)
  obtain ⟨ρ, hρ, hz⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun s : ℝ => ‖((s : ℂ) - 1) * dedekindZeta K s‖) (𝓝[>] 1) (𝓝 ρ) := by
    refine ⟨dedekindZeta_residue K, dedekindZeta_residue_pos K, ?_⟩
    have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
    rwa [Complex.norm_real, Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] at this
  have hl := (Real.continuousAt_log hρ.ne').tendsto.comp hz
  refine ⟨C + (|Real.log ρ| + 1), ?_⟩
  filter_upwards [hC, hl.abs.eventually (eventually_le_nhds (lt_add_one _)),
    eventually_mem_nhdsWithin] with s h1 h2 (hs : 1 < s)
  have hL : rayLSeries (K := K) ⊤ 1 s = dedekindZeta K s := by
    rw [← tsum_idealAbsNorm_rpow_eq_dedekindZeta s hs, Complex.ofReal_tsum, rayLSeries]
    let e : {d : IdealGroup K // d ∈ coprimeIdeals ⊤ ∧ IsIntegralIdeal d} ≃ {d : IdealGroup K // IsIntegralIdeal d} :=
      Equiv.subtypeEquivRight fun d => ⟨And.right, fun h => ⟨(mem_coprimeIdeals ⊤ d).2 fun v hv =>
        (v.prime.not_dvd_one (Ideal.one_eq_top (R := 𝓞 K) ▸ hv)).elim, h⟩⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun d => ?_
    have : idealLift (1 : NonzeroPrime K → ℂˣ) d.1 = 1 := by simp [idealLift]
    simp [this, e]
  have hre : ‖dedekindZeta K s‖ = Real.exp (logRayLSeries (K := K) ⊤ 1 s).re := by
    rw [← hL, ← exp_logRayLSeries ⊤ 1 (by simp) s hs, Complex.norm_exp]
  have hlog : Real.log ‖((s : ℂ) - 1) * dedekindZeta K s‖ = (logRayLSeries (K := K) ⊤ 1 s).re - logPole s := by
    rw [norm_mul, hre, Real.log_mul _ (Real.exp_pos _).ne', Real.log_exp]
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        logPole, one_div, Real.log_inv]
      ring
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact norm_ne_zero_iff.2 (by linarith : s - 1 ≠ 0)
  rw [Function.comp_apply, hlog] at h2
  rw [zeroExtension_one, primeSum_primeIndicator] at h1
  simp only [Ideal.dvd_iff_le, top_le_iff, (HeightOneSpectrum.isPrime _).ne_top, not_false_eq_true] at h1
  rw [primeSum_primeIndicator]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have h3 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re, Complex.ofReal_re] at h3
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem HasBoundedErrorDensity.congr (p q : NonzeroPrime K → Prop) (δ : ℝ) (h : ∀ᶠ v in cofinite, p v ↔ q v) (hp : HasBoundedErrorDensity p δ) : HasBoundedErrorDensity q δ := by
  refine (hp.sub (boundedNearOne_primeSum_sub_of_eventually_eq (primeIndicator p) _ 1 (norm_primeIndicator_le q)
    (h.mono fun v hv => by simp only [primeIndicator_apply, hv]))).congr fun s _ => by ring

theorem HasBoundedErrorDensity.infinite (p : NonzeroPrime K → Prop) (δ : ℝ) (hδ : 0 < δ) (hp : HasBoundedErrorDensity p δ) : {v | p v}.Infinite := by
  intro hfin
  refine hδ.ne' (eq_zero_of_boundedNearOne_mul_logPole δ ?_)
  have hb : BoundedNearOne (primeSum (primeIndicator p)) := boundedNearOne_primeSum_of_finite _ (hfin.subset fun v hv => by
    by_contra h
    exact hv (if_neg h))
  exact BoundedNearOne.congr (BoundedNearOne.sub hb hp) fun s hs => by simp

theorem HasBoundedErrorDensity.unique (p : NonzeroPrime K → Prop) (δ δ' : ℝ) (hp : HasBoundedErrorDensity p δ) (hp' : HasBoundedErrorDensity p δ') : δ = δ' := by
  have := eq_zero_of_boundedNearOne_mul_logPole (δ - δ') (BoundedNearOne.congr (BoundedNearOne.sub hp' hp) fun s hs => by
    push_cast; ring)
  linarith

theorem HasBoundedErrorDensity.hasDirichletDensity (p : NonzeroPrime K → Prop) (δ : ℝ) (hp : HasBoundedErrorDensity p δ) : NumberField.Set.HasDirichletDensity {v | p v} δ := by
  have key : ∀ (q : NonzeroPrime K → Prop) (c : ℝ), HasBoundedErrorDensity q c → Tendsto
      (fun s => NumberField.Set.primeIdealZetaSum {v | q v} s / logPole s) (𝓝[>] 1) (𝓝 c) := by
    intro q c hq
    obtain ⟨C, hC⟩ := hq
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_logPole.const_div_atTop C)
    filter_upwards [hC, tendsto_logPole.eventually_gt_atTop 0] with s h1 h2
    rw [primeSum_primeIndicator, ← Complex.ofReal_sub, Complex.norm_real] at h1
    rw [div_sub' h2.ne', norm_div, Real.norm_of_nonneg h2.le, mul_comm]
    exact (div_le_div_iff_of_pos_right h2).2 h1
  have := (key p δ hp).div (key (fun _ => True) 1 hasBoundedErrorDensity_true) one_ne_zero
  rw [div_one, Set.ofPred_true] at this
  refine this.congr' ?_
  filter_upwards [tendsto_logPole.eventually_gt_atTop 0] with s h2
  exact div_div_div_cancel_right₀ h2.ne' _ _

theorem finsum_ite_one_eq_card {α : Type} (A : α → Prop) (h : {a | A a}.Finite) :
    (∑ᶠ a, if A a then (1 : ℂ) else 0) = (Nat.card {a // A a} : ℂ) := by
  rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset) (fun a ha => by simp_all)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun a ha => by simp_all)]
  simp only [Finset.sum_const, nsmul_one, Nat.cast_inj]
  exact (Nat.card_eq_card_finite_toFinset h).symm

variable (K) in
theorem HasBoundedErrorDensity.of_card_under_eq (q : NonzeroPrime L → Prop) (δ : ℝ) (hq : HasBoundedErrorDensity q δ) (p : NonzeroPrime K → Prop) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ᶠ v : NonzeroPrime K in cofinite,
      (Nat.card {w : NonzeroPrime L // (w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) ∧ q w} : ℂ) = c * primeIndicator p v) :
    HasBoundedErrorDensity p (δ / c) := by
  have h1 := boundedNearOne_primeSum_sub_finsum (K := K) (primeIndicator q) 1 (norm_primeIndicator_le q)
  have h2 : BoundedNearOne fun s => primeSum (fun v : NonzeroPrime K =>
      ∑ᶠ w : NonzeroPrime L, if w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 then primeIndicator q w else 0) s
      - primeSum (fun v => (c : ℂ) * primeIndicator p v) s := by
    refine boundedNearOne_primeSum_sub_of_eventually_eq _ _ (‖(c : ℂ)‖ * 1) (fun v => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_primeIndicator_le p v) (norm_nonneg _)
    · filter_upwards [h] with v hv
      rw [← hv, ← finsum_ite_one_eq_card _ ((finite_setOf_under_eq v).subset fun w hw => hw.1.1)]
      refine finsum_congr fun w => ?_
      simp only [primeIndicator_apply]
      split_ifs <;> simp_all
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  refine (BoundedNearOne.const_mul (c : ℂ)⁻¹ (hq.add ((h1.const_mul (-1)).add (h2.const_mul (-1))))).congr fun s _ => ?_
  rw [primeSum_const_mul]
  push_cast
  field_simp
  ring

end ClassFieldTheory
