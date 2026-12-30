import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private def cv (w : ℂ) : V := ![w.im, w.re]

private theorem zz_I_smul_cv (r : ℝ) (w : ℂ) : zz Complex.I (r • cv w) = r * w := by
  apply Complex.ext <;> simp [zz, cv]

private theorem cv_mul_exp_eq_rot_dg (ε s : ℝ) :
    cv ((ε + ε * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * s)) = rot (2 * Real.pi * s) (dg ε) := by
  have h : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  generalize 2 * Real.pi * s = θ
  funext k
  fin_cases k <;>
    simp [cv, dg, rot, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

private theorem np {v : V} (h : ¬ Lat 1 v) : ¬ Pole v := fun hp => h fun k => by
  obtain ⟨m, hm⟩ := hp k
  fin_cases k
  · exact ⟨2 * m, by simp at hm ⊢; linarith⟩
  · exact ⟨2 * m + 1, by simp at hm ⊢; linarith⟩

private theorem nv0 : ¬ Lat 1 v0 := fun h => by
  obtain ⟨m, hm⟩ := h 0
  have h2 : (2 : ℝ) = 3 * m := by simp [v0, dg] at hm; linarith
  have h3 : (2 : ℤ) = 3 * m := by exact_mod_cast h2
  omega

private theorem loc_t (e : El) : ∃ l : ℂ, l ≠ 0 ∧ ∀ r : ℝ,
    Tendsto (fun w => (e.W I (v0 + r • cv w) - e.W I v0) / w) (𝓝[≠] 0) (𝓝 (r * l)) := by
  obtain ⟨u, R, hR, hc, hn, hf⟩ := e.pillowcaseCoordinate₂.loc1 v0 nv0
  refine ⟨u 0, hn 0 (Metric.mem_ball_self hR), fun r => ?_⟩
  have hcv : Tendsto (fun w => r • cv w) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun w => r • cv w := by
      refine Continuous.const_smul (continuous_pi fun k => ?_) r
      fin_cases k
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    refine (this.tendsto' 0 0 ?_).mono_left nhdsWithin_le_nhds
    funext k; fin_cases k <;> simp [cv]
  have hu := ((hc.continuousAt (Metric.ball_mem_nhds 0 hR)).tendsto.comp hcv).const_mul (r : ℂ)
  refine hu.congr' ?_
  filter_upwards [hcv.eventually (Metric.ball_mem_nhds 0 hR), self_mem_nhdsWithin] with w hw hw0
  have hw0 : w ≠ 0 := hw0
  have hz := zz_I_smul_cv r w
  by_cases h0 : r • cv w = 0
  · rw [h0] at hz
    have : (r : ℂ) = 0 := by
      have : (r : ℂ) * w = 0 := by rw [← hz]; simp [zz]
      exact (mul_eq_zero.1 this).resolve_right hw0
    simp [h0, this]
  · rw [hf _ hw h0, hz]; simp only [Function.comp, zpow_one]; field_simp; ring

private def arc (e : El) {K : Type} (ρ : K ↪ ℚ) (w : ℂ) : Fin 3 ⊕ K → ℂ :=
  Sum.elim (fun k => e.W I (ep k)) fun i => e.W I (v0 + (ρ i : ℝ) • cv w)

private theorem Asy_arc_cnt (e : El) {K : Type} (ρ : K ↪ ℚ) :
    ModuliFrameLemmas.IsAsymptoticToMonomials (arc e ρ) (cnt [Set.range Sum.inr] 1) := by
  obtain ⟨l, hl, ht⟩ := loc_t e
  obtain ⟨c, hc, -⟩ := e.cov.rep Unit ⟨(I, fun _ => v0), fun _ => nv0, fun _ _ h => (h rfl).elim⟩
  have hi := c.2
  rw [hc] at hi
  have h0 : ∀ r : ℝ, Tendsto (fun w => e.W I (v0 + r • cv w)) (𝓝[≠] 0) (𝓝 (e.W I v0)) := fun r => by
    have := ((ht r).mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))).add_const (e.W I v0)
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : w ≠ 0 := hw
    simp only [id]; field_simp; ring
  rintro (i | i) (j | j) hij
  · refine ⟨e.W I (ep i) - e.W I (ep j), sub_ne_zero.2 fun h => hij ?_, by simp [arc, cnt]⟩
    have := @hi (.inl i) (.inl j) h
    rw [Sum.inl.inj this]
  · refine ⟨e.W I (ep i) - e.W I v0, sub_ne_zero.2 fun h => ?_, ?_⟩
    · cases @hi (.inl i) (.inr ()) h
    · simpa [arc, cnt] using (h0 (ρ j)).const_sub (e.W I (ep i))
  · refine ⟨e.W I v0 - e.W I (ep j), sub_ne_zero.2 fun h => ?_, ?_⟩
    · cases @hi (.inr ()) (.inl j) h
    · simpa [arc, cnt] using (h0 (ρ i)).sub_const (e.W I (ep j))
  · refine ⟨_, ?_, ((ht (ρ i)).sub (ht (ρ j))).congr fun w => ?_⟩
    · rw [← sub_mul]
      refine mul_ne_zero (sub_ne_zero.2 fun h => hij ?_) hl
      rw [ρ.injective (by exact_mod_cast h : ρ i = ρ j)]
    · simp [arc, cnt]; ring

theorem uniformizationSecond_holds : uniformizationStatement2 := by
  intro l e K _ ρ φ hφ
  obtain ⟨δ, hδ, hA⟩ := l.p3.arc _ _ _ (Asy_arc_cnt e ρ)
  have hL : Lam [(Set.range Sum.inr : Set (Fin 3 ⊕ K))] := by
    intro A hA B hB
    rw [List.mem_singleton] at hA hB
    exact Or.inl (hA.trans hB.symm).le
  obtain ⟨o, ho⟩ := ((l.p3.ord _).1 _ hL).1
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε
  rintro w _ hw ⟨τ, hτ, rfl⟩
  have hr := fun s => e.cov.rep K (φ (τ s))
  choose c hc hm using hr
  have hc' : ∀ s, (c s).1 =
      arc e ρ ((ε + ε * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) := fun s => by
    rw [hc]
    funext i
    cases i <;> simp only [arc, Sum.elim_inl, Sum.elim_inr, (hφ _).1, (hφ _).2, (hτ s).1, (hτ s).2, cv_mul_exp_eq_rot_dg]
  have hcc : Continuous c := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    cases i with
    | inl k => exact continuous_const.congr fun s => by simp only [Function.comp, hc']; rfl
    | inr i =>
      have h1 : Continuous fun s => ((φ (τ s)).1.1, (φ (τ s)).1.2 i) := by fun_prop
      exact (e.pillowcaseCoordinate₂.cont.comp_continuous h1 fun s => np ((φ (τ s)).2.1 i)).congr fun s => by
        simp only [Function.comp, hc]; rfl
  have h10 : c 1 = c 0 := Subtype.ext (by rw [hc', hc']; simp [Complex.exp_two_pi_mul_I])
  let γ : Path (c 0) (c 0) := ⟨⟨c, hcc⟩, rfl, h10⟩
  have hn : ‖(ε + ε * Complex.I : ℂ)‖ < δ := by
    refine (norm_add_le _ _).trans_lt ?_
    simp [abs_of_pos hε.1]; linarith [hε.2]
  have hz : (ε + ε * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; exact hε.1.ne' this
  obtain ⟨g, hg, hγ⟩ := (hA _ _ γ hz hn hc').1 o _ 0 hL ho fun _ _ _ => (zero_add _).symm
  have hT := (((l.p3.fr _ o _).2.2 g hg.1).1 _ (ho _ (List.mem_singleton_self _))).2
  have hw0 : w = τ 0 := by
    refine Subtype.ext (Prod.ext (by rw [hw.1, (hτ 0).1]) (funext fun _ => ?_))
    rw [hw.2, (hτ 0).2]
    funext k; fin_cases k <;> simp [rot, dg]
  have h2 : e.w (profinitePathMap φ (curveClass₂ τ)) = g (Set.range Sum.inr) := by
    rw [← mul_one (g _)]
    refine Eq.trans ?_ hγ
    rw [El.w, curveClass₂, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ hm
  rw [h2, hw0, hm]
  exact hT

end PadicSections.GrothendieckTeichmullerTheory.R
