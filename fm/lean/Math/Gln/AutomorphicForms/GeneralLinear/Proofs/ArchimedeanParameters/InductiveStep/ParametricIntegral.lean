import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Poles

open Filter Complex MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace GeneralLinearForms.Proofs₂.InductiveParametricIntegral
open GeneralLinearForms.ArchimedeanParameters

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]

theorem meas (l : Measure X) (S : Set X) (hS : IsCompact S) (f : X → ℂ) (hf : ContinuousOn f S) : AEStronglyMeasurable f (l.restrict S) :=
  hf.aestronglyMeasurable hS.isClosed.measurableSet

theorem integrable_const_restrict_of_lt_top (l : Measure X) (S : Set X) (hl : l S < ⊤) (C : ℝ) : Integrable (fun _ : X => C) (l.restrict S) := by
  haveI : IsFiniteMeasure (l.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hl⟩
  exact integrable_const C

theorem main : St_par := by
  intro X Y _ _ _ _ l S U K hS hl hU hK hd
  have sub : ∀ (y : Y) (s : ℂ), y ∈ U → ContinuousOn (fun x => K x y s) S := by
    intro y s hy
    exact hK.comp (f := fun x : X => (x, y, s)) (by fun_prop) fun x hx => ⟨hx, hy, Set.mem_univ _⟩
  constructor
  · intro p₀ hp₀
    refine tendsto_of_seq_tendsto fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 hu2
    rw [← tendsto_add_atTop_iff_nat N]
    have hu1' : Tendsto (fun n => u (n + N)) atTop (𝓝 p₀) := (tendsto_add_atTop_iff_nat N).2 hu1
    have hin : ∀ n, u (n + N) ∈ U ×ˢ (Set.univ : Set ℂ) := fun n => hN _ (Nat.le_add_left _ _)
    have hc : IsCompact (insert p₀ (Set.range fun n => u (n + N))) := hu1'.isCompact_insert_range
    have hsub : insert p₀ (Set.range fun n => u (n + N)) ⊆ U ×ˢ (Set.univ : Set ℂ) := by
      rintro p (rfl | ⟨n, rfl⟩)
      · exact hp₀
      · exact hin n
    obtain ⟨C, hC⟩ := (hS.prod hc).exists_bound_of_continuousOn (f := fun q : X × Y × ℂ => K q.1 q.2.1 q.2.2)
      (hK.mono fun q hq => ⟨hq.1, hsub hq.2⟩)
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => meas l S hS _ (sub _ _ (hin n).1)) (integrable_const_restrict_of_lt_top l S hl C) (fun n => ?_) ?_
    · refine (ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      exact hC (x, u (n + N)) ⟨hx, Or.inr ⟨n, rfl⟩⟩
    · refine (ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have hcw : ContinuousWithinAt (fun q : X × Y × ℂ => K q.1 q.2.1 q.2.2) (S ×ˢ U ×ˢ Set.univ) (x, p₀) := hK (x, p₀) ⟨hx, hp₀⟩
      have ht : Tendsto (fun n => ((x, u (n + N)) : X × Y × ℂ)) atTop (𝓝[S ×ˢ U ×ˢ Set.univ] (x, p₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hu1', Eventually.of_forall fun n => ⟨hx, hin n⟩⟩
      exact hcw.tendsto.comp ht
  · intro y hy s₀
    have hc : IsCompact (S ×ˢ (({y} : Set Y) ×ˢ closedBall s₀ 2)) := hS.prod (isCompact_singleton.prod (isCompact_closedBall s₀ 2))
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun q : X × Y × ℂ => K q.1 q.2.1 q.2.2)
      (hK.mono fun q hq => ⟨hq.1, by rw [Set.mem_singleton_iff.1 hq.2.1]; exact hy, Set.mem_univ _⟩)
    have hb : ∀ x ∈ S, ∀ s ∈ ball s₀ 1, ‖deriv (K x y) s‖ ≤ C := by
      intro x hx s hs
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1) (C := C) one_pos ((hd x hx y hy).diffContOnCl) fun z hz => by
        refine hC (x, y, z) ⟨hx, rfl, ?_⟩
        rw [mem_closedBall]
        have h1 : dist z s = 1 := hz
        have h2 : dist s s₀ < 1 := hs
        linarith [dist_triangle z s s₀]
      simpa using this
    have hm : AEStronglyMeasurable (fun x => deriv (K x y) s₀) (l.restrict S) := by
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun (n : ℕ) x => ((n : ℂ) + 1) * (K x y (s₀ + ((n : ℂ) + 1)⁻¹) - K x y s₀)) (fun n => ?_) ?_
      · exact ((meas l S hS _ (sub y _ hy)).sub (meas l S hS _ (sub y _ hy))).const_mul _
      · refine (ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
        have hda := ((hd x hx y hy) s₀).hasDerivAt
        have h1 := hda.tendsto_slope_zero
        have h2 : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ : ℂ)) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
          · have : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
              simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            have h3 := (Complex.continuous_ofReal.tendsto 0).comp this
            rw [Complex.ofReal_zero] at h3
            refine h3.congr fun n => ?_
            simp only [Function.comp]; push_cast; rfl
          · exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
        have h3 := h1.comp h2
        refine h3.congr fun n => ?_
        simp [Function.comp, smul_eq_mul]
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := l.restrict S) (F := fun s x => K x y s) (F' := fun s x => deriv (K x y) s) (x₀ := s₀) (s := ball s₀ 1) (bound := fun _ => C)
      (ball_mem_nhds s₀ one_pos) (Eventually.of_forall fun s => meas l S hS _ (sub y s hy))
      ((integrable_const_restrict_of_lt_top l S hl C).mono' (meas l S hS _ (sub y s₀ hy)) ((ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx =>
        hC (x, y, s₀) ⟨hx, rfl, mem_closedBall_self (by norm_num)⟩)))
      hm ((ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx s hs => hb x hx s hs)) (integrable_const_restrict_of_lt_top l S hl C)
      ((ae_restrict_iff' hS.isClosed.measurableSet).2 (Eventually.of_forall fun x hx s _ => ((hd x hx y hy) s).hasDerivAt))
    exact this.2.differentiableAt

end GeneralLinearForms.Proofs₂.InductiveParametricIntegral
