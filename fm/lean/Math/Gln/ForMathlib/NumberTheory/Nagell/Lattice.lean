import Gln.ForMathlib.Complements
import Gln.ForMathlib.NumberTheory.CocompactLattice.Discrete

open Module MeasureTheory Metric

namespace Science.Nagell

private theorem riemann_sum_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {F : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hFm : MeasurableSet F) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x ∈ F, ‖x‖ ≤ δ) (f : E → ℝ) {A : NNReal}
    (hf : LipschitzWith A f) {ρ : ℝ} (hρ : ∀ x, ρ < ‖x‖ → f x = 0) :
    |μ.real F * ∑' v : L, f v - ∫ x, f x ∂μ| ≤ A * δ * μ.real (closedBall 0 (ρ + δ)) := by
  have : VAddInvariantMeasure L E μ := inferInstanceAs <| VAddInvariantMeasure L.toAddSubgroup E μ
  have hfin : μ F ≠ ⊤ :=
    ((measure_mono (t := closedBall 0 δ) fun x hx => by simpa using hδ x hx).trans_lt
      measure_closedBall_lt_top).ne
  have hfi : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun x hx => hρ x (by simpa using hx))
  set h : E → ℝ := (closedBall (0 : E) (ρ + δ)).indicator fun _ => 1 with hh
  have hhi : Integrable h μ :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have e1 := hF.integral_eq_tsum'' f hfi
  have e2 := hF.integral_eq_tsum'' h hhi
  have e3 : ∫ x, h x ∂μ = μ.real (closedBall 0 (ρ + δ)) := by
    rw [hh, integral_indicator measurableSet_closedBall]; simp
  have hS : {v : L | ‖(v : E)‖ ≤ ρ + 2 * δ}.Finite :=
    ((CocompactLattice.finite_inter_of_isBounded (L := L.toAddSubgroup) ‹_› isBounded_closedBall).preimage
      Subtype.val_injective.injOn).subset fun v hv => ⟨mem_closedBall_zero_iff.2 hv, v.2⟩
  have far : ∀ g : L, ¬ ‖(g : E)‖ ≤ ρ + 2 * δ → ∀ x ∈ F, ρ + δ < ‖(g : E) + x‖ := fun g hg x hx => by
    have := norm_sub_le ((g : E) + x) x
    rw [add_sub_cancel_right] at this
    linarith [hδ x hx, not_le.1 hg]
  have s1 : Summable fun g : L => f g := summable_of_hasFiniteSupport (hS.subset fun g hg => by
    by_contra hc
    have hc' : ¬ ‖(g : E)‖ ≤ ρ + 2 * δ := hc
    exact hg (hρ _ (by linarith [not_le.1 hc'])))
  have s2 : Summable fun g : L => ∫ x in F, f (g +ᵥ x) ∂μ := summable_of_hasFiniteSupport (hS.subset fun g hg => by
    by_contra hc
    exact hg (setIntegral_eq_zero_of_forall_eq_zero fun x hx => hρ _ (by
      have := far g hc x hx
      change ρ < ‖(g : E) + x‖
      linarith)))
  have s3 : Summable fun g : L => ∫ x in F, h (g +ᵥ x) ∂μ := summable_of_hasFiniteSupport (hS.subset fun g hg => by
    by_contra hc
    exact hg (setIntegral_eq_zero_of_forall_eq_zero fun x hx => Set.indicator_of_notMem (by
      have := far g hc x hx
      change ¬ ((g : E) + x ∈ closedBall (0 : E) (ρ + δ))
      simpa using this) _))
  have key : ∀ g : L, ‖μ.real F * f g - ∫ x in F, f (g +ᵥ x) ∂μ‖ ≤ A * δ * ∫ x in F, h (g +ᵥ x) ∂μ := by
    intro g
    have i1 : IntegrableOn (fun x => f ((g : E) + x)) F μ := (hfi.comp_add_left _).integrableOn
    have i2 : IntegrableOn (fun x => h ((g : E) + x)) F μ := (hhi.comp_add_left _).integrableOn
    have : μ.real F * f g - ∫ x in F, f (g +ᵥ x) ∂μ = ∫ x in F, (f g - f ((g : E) + x)) ∂μ := by
      have i0 : IntegrableOn (fun _ => f g) F μ := integrableOn_const hfin
      rw [integral_sub i0 i1]; simp; rfl
    rw [this, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i2.const_mul _) ?_
    refine (ae_restrict_iff' hFm).2 (Filter.Eventually.of_forall fun x hx => ?_)
    change ‖f g - f ((g : E) + x)‖ ≤ A * δ * h ((g : E) + x)
    by_cases hm : (g : E) + x ∈ closedBall (0 : E) (ρ + δ)
    · rw [hh, Set.indicator_of_mem hm, mul_one, ← dist_eq_norm]
      refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ A.2)
      simpa using hδ x hx
    · have hm' : ρ + δ < ‖(g : E) + x‖ := by simpa using hm
      have := norm_add_le (g : E) x
      rw [hρ _ (by linarith [hδ x hx]), hρ _ (by linarith), hh, Set.indicator_of_notMem hm]
      simp
  rw [e1, ← e3, e2, ← tsum_mul_left, ← (s1.mul_left _).tsum_sub s2, ← tsum_mul_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (s3.mul_left _).hasSum key

theorem exists_lattice_sum_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (R : ℝ) :
    ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧ ∀ (φ : E → ℝ) (A : NNReal), LipschitzWith A φ → (∀ x, R < ‖x‖ → φ x = 0) →
      ∀ t : ℝ, 1 ≤ t → |V * ∑' v : L, φ (t⁻¹ • (v : E)) - t ^ finrank ℝ E * ∫ x, φ x ∂μ| ≤
        C * A * t ^ finrank ℝ E / t := by
  set b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have hF := ZSpan.isAddFundamentalDomain b μ
  rw [Basis.ofZLatticeBasis_span] at hF
  set F := ZSpan.fundamentalDomain b
  obtain ⟨δ, hδ0, hδ⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_pos_norm_le
  have hV : 0 < μ.real F := ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  refine ⟨μ.real F, δ * μ.real (closedBall 0 (|R| + δ)), hV, by positivity, fun φ A hφ hR t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have hL : LipschitzWith (A * ‖t⁻¹‖₊) fun x => φ (t⁻¹ • x) := hφ.comp (lipschitzWith_smul t⁻¹)
  have h := riemann_sum_bound μ L hF (ZSpan.fundamentalDomain_measurableSet b) hδ0.le hδ _ hL
    (ρ := t * |R|) fun x hx => hR _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg t0.le, ← div_eq_inv_mul, lt_div_iff₀ t0]
      nlinarith [le_abs_self R])
  rw [Measure.integral_comp_inv_smul_of_nonneg μ φ t0.le, smul_eq_mul] at h
  have hb : μ.real (closedBall 0 (t * |R| + δ)) ≤ t ^ finrank ℝ E * μ.real (closedBall 0 (|R| + δ)) := by
    refine (measureReal_mono (closedBall_subset_closedBall (show _ ≤ t * (|R| + δ) by nlinarith))
      measure_closedBall_lt_top.ne).trans (le_of_eq ?_)
    rw [measureReal_def, Measure.addHaar_closedBall_mul_of_pos μ 0 t0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_))
  simp only [NNReal.coe_mul, coe_nnnorm, norm_inv, Real.norm_of_nonneg t0.le]
  field_simp

theorem lattice_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (φ : E → ℝ) {A : NNReal} (hφ : LipschitzWith A φ)
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    ∃ c C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |∑' v : L, φ (t⁻¹ • (v : E)) - c * t ^ finrank ℝ E| ≤ C * t ^ finrank ℝ E / t := by
  borelize E
  obtain ⟨V, C, hV, -, H⟩ := exists_lattice_sum_sub_integral_le Measure.addHaar L R
  refine ⟨(∫ x, φ x ∂Measure.addHaar) / V, C * A / V, fun t ht => ?_⟩
  have e : ∑' v : L, φ (t⁻¹ • (v : E)) - (∫ x, φ x ∂Measure.addHaar) / V * t ^ finrank ℝ E =
      (V * ∑' v : L, φ (t⁻¹ • (v : E)) - t ^ finrank ℝ E * ∫ x, φ x ∂Measure.addHaar) / V := by
    field_simp
  rw [e, abs_div, abs_of_pos hV, div_le_iff₀ hV]
  refine (H φ A hφ hR t ht).trans (le_of_eq ?_)
  field_simp

end Science.Nagell
