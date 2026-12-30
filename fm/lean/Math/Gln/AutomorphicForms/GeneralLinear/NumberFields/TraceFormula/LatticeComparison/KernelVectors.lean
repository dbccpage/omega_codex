import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.FundamentalDomainUnfolding

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h : G → ℂ}

theorem Side.ker_cont (hs : Side j m D h) : Continuous fun p : G × G => ker j h p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds p.1
  obtain ⟨L', hL', hy⟩ := exists_compact_mem_nhds p.2
  have hF := hs.disc _ ((hL.mul hs.cont.2).mul hL'.inv)
  have hc := hs.cont.1
  refine (show Continuous fun q : G × G => ∑ γ ∈ hF.toFinset, conj (h (q.1⁻¹ * j γ * q.2)) by fun_prop).continuousAt.congr ?_
  filter_upwards [prod_mem_nhds hx hy] with q hq
  refine (tsum_eq_sum fun γ hγ => ?_).symm
  by_contra h0
  refine hγ (hF.mem_toFinset.2 ⟨_, Set.mul_mem_mul hq.1 (subset_tsupport _ (by simpa using h0)), _, Set.inv_mem_inv.2 hq.2, ?_⟩)
  simp [mul_assoc]

theorem Side.ker_bound (hs : Side j m D h) {L : Set G} (hL : IsCompact L) :
    ∃ C : NNReal, ∀ x ∈ L, ∀ y, ∑' γ, ‖h (x⁻¹ * j γ * y)‖ₑ ≤ C := by
  have hK := hL.mul hs.cont.2
  have hF := hs.disc _ (hK.mul hK.inv)
  obtain ⟨z, hz⟩ := hs.cont.1.norm.exists_forall_ge_of_hasCompactSupport hs.cont.2.norm
  refine ⟨hF.toFinset.card • ‖h z‖₊, fun x hx y => ?_⟩
  by_cases h0 : ∀ γ, h (x⁻¹ * j γ * y) = 0
  · simp [h0]
  obtain ⟨δ, hδ⟩ := not_forall.1 h0
  rw [← (Equiv.mulRight δ).tsum_eq, tsum_eq_sum (s := hF.toFinset) fun γ hγ => ?_]
  · refine (Finset.sum_le_card_nsmul _ _ ‖h z‖ₑ fun γ _ => ?_).trans_eq (by simp [enorm])
    exact ENNReal.coe_le_coe.2 (hz _)
  by_contra h1
  refine hγ (hF.mem_toFinset.2 ⟨_, Set.mul_mem_mul hx (subset_tsupport _ (by simpa using h1)), _,
    Set.inv_mem_inv.2 (Set.mul_mem_mul hx (subset_tsupport _ hδ)), ?_⟩)
  simp [mul_assoc]

theorem ker_left (γ : Λ) (x y : G) : ker j h (j γ * x) y = ker j h x y := by
  unfold ker
  rw [← (Equiv.mulLeft γ).tsum_eq]
  simp [mul_assoc]

theorem ker_right (γ : Λ) (x y : G) : ker j h x (j γ * y) = ker j h x y := by
  unfold ker
  rw [← (Equiv.mulRight γ).tsum_eq fun δ => conj (h (x⁻¹ * j δ * y))]
  simp [mul_assoc]

theorem Side.vec (hs : Side j m D h) : ∃ (K : G → Lp ℂ 2 (m.restrict D)) (C : ℝ), Continuous K ∧ (∀ x, ‖K x‖ ≤ C) ∧
    ∀ x, Rep j (K x) (ker j h x) := by
  obtain ⟨C, hC⟩ := hs.bdd
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  have c1 : ∀ x, Continuous (ker j h x) := fun x => hs.ker_cont.comp (.prodMk_right x)
  have c2 : ∀ y, Continuous (ker j h · y) := fun y => hs.ker_cont.comp (.prodMk_left y)
  have hm : ∀ x, MemLp (ker j h x) 2 (m.restrict D) := fun x => (hC x).trans_lt ENNReal.coe_lt_top
  refine ⟨fun x => (hm x).toLp _, C, continuous_iff_continuousAt.2 fun z => ?_, fun x => ?_,
    fun x => ⟨(c1 x).measurable, fun γ => ker_right γ x, (hm x).coeFn_toLp⟩⟩
  · obtain ⟨L, hL, hz⟩ := exists_compact_mem_nhds z
    obtain ⟨M, hM⟩ := hs.ker_bound hL
    have hb : ∀ x ∈ L, ∀ y, ‖ker j h x y‖ ≤ M := fun x hx y =>
      ENNReal.coe_le_coe.1 (show ‖ker j h x y‖ₑ ≤ M from enorm_tsum_le_tsum_enorm.trans (by simpa [enorm] using hM x hx y))
    have e : ∀ x, ‖(hm x).toLp _ - (hm z).toLp _‖ =
        √(RCLike.re (∫ y in D, ⟪ker j h x y - ker j h z y, ker j h x y - ker j h z y⟫_ℂ ∂m)) := fun x => by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), L2.inner_def, ← MemLp.toLp_sub]
      congr 2
      exact integral_congr_ae (((hm x).sub (hm z)).coeFn_toLp.mono fun y hy => by simp only [hy]; rfl)
    have c : ContinuousAt (fun x => ∫ y in D, ⟪ker j h x y - ker j h z y, ker j h x y - ker j h z y⟫_ℂ ∂m) z := by
      refine continuousAt_of_dominated (bound := fun _ => (M + M) * (M + M)) (.of_forall fun x => Continuous.aestronglyMeasurable (by fun_prop))
        ?_ (integrable_const _) (.of_forall fun y => Continuous.continuousAt (by fun_prop))
      filter_upwards [hz] with x hx
      refine .of_forall fun y => (norm_inner_le_norm _ _).trans (mul_self_le_mul_self (norm_nonneg _) ?_)
      exact (norm_sub_le _ _).trans (add_le_add (hb x hx y) (hb z (mem_of_mem_nhds hz) y))
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [e]
    simpa [Function.comp_def] using (RCLike.continuous_re.continuousAt.comp c).sqrt.tendsto
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal C.2 (by simpa using hC x)

theorem Side.pair (hs : Side j m D h) {k u : Lp ℂ 2 (m.restrict D)} {f : G → ℂ} {x : G} (hk : Rep j k (ker j h x)) (hu : Rep j u f) :
    Integrable (fun g => h g * f (x * g)) m ∧ ⟪k, u⟫_ℂ = ∫ g, h g * f (x * g) ∂m := by
  have := hs.haar.1
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  obtain ⟨M, hM⟩ := hs.ker_bound (isCompact_singleton (x := x))
  have hh := hs.cont.1.measurable
  have hf := hu.1
  have h1 : Integrable f (m.restrict D) := ((Lp.memLp u).integrable one_le_two).congr hu.2.2
  have fin : ∑' γ, ∫⁻ y in D, ‖h (x⁻¹ * j γ * y) * f y‖ₑ ∂m < ∞ := by
    rw [← lintegral_tsum fun γ => Measurable.aemeasurable (by fun_prop)]
    refine lt_of_le_of_lt (lintegral_mono (g := fun y => M * ‖f y‖ₑ) fun y => ?_) ?_
    · simp only [enorm_mul, ENNReal.tsum_mul_right]
      gcongr
      exact hM x rfl y
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top h1.2
  have h2 : Integrable (fun y => h (x⁻¹ * y) * f y) m := ⟨Measurable.aestronglyMeasurable (by fun_prop), by
    rw [HasFiniteIntegral, hs.exact.unfold.1]
    simpa only [hu.2.1, mul_assoc] using fin⟩
  refine ⟨by simpa using h2.comp_mul_left x, ?_⟩
  rw [← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_cancel_left]
  rw [hs.exact.unfold.2.1 _ h2]
  simp only [hu.2.1, ← mul_assoc]
  rw [← integral_tsum (fun γ => Measurable.aestronglyMeasurable (by fun_prop)) fin.ne, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk.2.2, hu.2.2] with y e1 e2
  rw [e1, e2, tsum_mul_right, ker, ← Complex.conj_tsum]
  simp [mul_comm]

end GeneralLinearForms.JacquetLanglandsSteinberg
