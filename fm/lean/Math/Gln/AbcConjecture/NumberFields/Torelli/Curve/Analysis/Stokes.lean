import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace AbcNumberFields.Torelli.StokesSingularPoints

private lemma hasResC_zero {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 1 f z) : HasResC f z 0 := by
  apply hasResC_of_tendsto
  · exact nhdsWithin_le_nhds ((h.eventually (by simp)).mono fun u hu => hu.continuousAt)
  · have : Tendsto (fun u => (u - z) * f u) (𝓝 z) (𝓝 ((z - z) * f z)) :=
      (continuous_id.sub continuous_const).continuousAt.mul h.continuousAt
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

private lemma integral_delBar_chart {S : Surf} {c : S.C → ℂ} (R : S.C)
    (hs : tsupport c ⊆ (chartAt ℂ R).source) (hc : ∀ Q, Q ≠ R → S.SurfaceContDiffAt 1 1 0 c Q)
    (hi : S.AreaIntegrable (S.delBar₂ 1 c)) {r : ℂ} (hr : HasResC (S.rd 1 0 c R) (S.pt R) r) :
    S.int (S.delBar₂ 1 c) = -π * r := by
  classical
  set e := chartAt ℂ R with he
  have hU : IsOpen e.target := e.open_target
  have hK : IsCompact (e '' tsupport c) :=
    (isClosed_tsupport c).isCompact.image_of_continuousOn (e.continuousOn.mono hs)
  have hKU : e '' tsupport c ⊆ e.target := by
    rintro _ ⟨Q, hQ, rfl⟩; exact e.map_source (hs hQ)
  have hloc : ∀ z ∈ e.target, e (S.loc R z) = z := fun z hz => e.right_inv hz
  let f : ℂ → ℂ := fun z => if z ∈ e.target then S.rd 1 0 c R z else 0
  have hf0 : ∀ z ∉ e '' tsupport c, f z = 0 := by
    intro z hz
    simp only [f]
    split_ifs with h
    · have h1 : S.loc R z ∉ tsupport c := fun h' => hz ⟨_, h', hloc z h⟩
      simp [Surf.rd, Surf.pull, image_eq_zero_of_notMem_tsupport h1]
    · rfl
  have hfU : ∀ z ∈ e.target, f =ᶠ[𝓝 z] S.rd 1 0 c R := fun z hz =>
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by simp [f, hw]
  have hfK : ∀ z ∉ e '' tsupport c, f =ᶠ[𝓝 z] 0 := fun z hz =>
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hf0 w hw
  have hcd : ∀ u, u ≠ S.pt R → ContDiffAt ℝ 1 f u := by
    intro u hu
    by_cases huU : u ∈ e.target
    · have hne : S.loc R u ≠ R := by
        intro h; apply hu; rw [← hloc u huU, h]; rfl
      have h1 := ((Surf.param_loc R).surfaceContDiffAt_iff_contDiffAt_pull huU).1 (hc _ hne)
      exact (by exact_mod_cast h1 : ContDiffAt ℝ 1 (S.rd 1 0 c R) u).congr_of_eventuallyEq (hfU u huU)
    · exact contDiffAt_const.congr_of_eventuallyEq (hfK u fun h => huU (hKU h))
  have hdzb : dzBar f = e.target.indicator (S.pull 1 1 (S.delBar₂ 1 c) (S.loc R)) := by
    funext u
    by_cases huU : u ∈ e.target
    · rw [indicator_of_mem huU, dzBar_congr (hfU u huU), (Surf.param_loc R).pull_delBar huU]; rfl
    · rw [indicator_of_notMem huU, dzBar_congr (hfK u fun h => huU (hKU h))]
      exact dzBar_const 0
  have hcs : HasCompactSupport f := HasCompactSupport.intro hK hf0
  have hint : Integrable (dzBar f) := by
    rw [hdzb, integrable_indicator_iff hU.measurableSet]
    exact ((Surf.param_loc R).integrableOn_iff hU.measurableSet subset_rfl (S.delBar₂ 1 c)).1
      (Integrable.integrableOn hi)
  have hrf : HasResC f (S.pt R) r :=
    hr.congr ((hfU _ (Surf.pt_mem R)).symm.filter_mono nhdsWithin_le_nhds)
  have h0 : ∀ Q ∉ S.loc R '' e.target, S.delBar₂ 1 c Q = 0 := by
    intro Q hQ
    have hsrc : S.loc R '' e.target = e.source := e.symm_image_target_eq_source
    rw [hsrc] at hQ
    have h1 : c =ᶠ[𝓝 Q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hQ (hs h)
    rw [Surf.delBar_congr₂ h1]
    exact Surf.HolAt.zero.delBar_eq_zero_of_holAt
  rw [(Surf.param_loc R).int_eq h0, ← integral_indicator hU.measurableSet, ← hdzb]
  exact integral_dzBar_pole hcd hcs hint hrf

private lemma int_delBar_eq_zero_of_contDiff {S : Surf} {b : S.C → ℂ} (hb : ∀ Q, S.SurfaceContDiffAt 1 1 0 b Q) :
    S.int (S.delBar₂ 1 b) = 0 := by
  classical
  obtain ⟨T, χ, hsm, -, hsum, hsupp⟩ := S.exists_partition (fun R => (chartAt ℂ R).source)
    (fun R => (chartAt ℂ R).open_source.mem_nhds (mem_chart_source ℂ R))
  have hpc : ∀ R Q, S.SurfaceContDiffAt 1 1 0 (fun Q => (χ R Q : ℂ) * b Q) Q := fun R Q =>
    ((hsm R Q).surfaceContDiffAt_of_smoothAt 1).fun_mul (hb Q)
  have hpi : ∀ R, S.AreaIntegrable (S.delBar₂ 1 fun Q => (χ R Q : ℂ) * b Q) := fun R =>
    Surf.areaIntegrable_of_surfaceContDiffAt fun Q => (hpc R Q).delBar_surfaceContDiffAt
  have hb' : ∀ Q, b Q = ∑ R ∈ T, (χ R Q : ℂ) * b Q := by
    intro Q; rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  have hdelb : S.delBar₂ 1 b = fun Q => ∑ R ∈ T, S.delBar₂ 1 (fun Q => (χ R Q : ℂ) * b Q) Q := by
    funext Q
    rw [Surf.delBar_congr₂ (Eventually.of_forall hb' : b =ᶠ[𝓝 Q] _)]
    exact Surf.delBar_sum₂ T _ fun R _ => hpc R Q
  rw [hdelb, Surf.int_sum _ _ fun R _ => hpi R]
  refine Finset.sum_eq_zero fun R _ => ?_
  have hs : tsupport (fun Q => (χ R Q : ℂ) * b Q) ⊆ (chartAt ℂ R).source :=
    (closure_mono (Function.support_subset_iff'.2 fun Q hQ => by
      rw [Function.notMem_support] at hQ; simp [hQ])).trans (hsupp R)
  have := integral_delBar_chart R hs (fun Q _ => hpc R Q) (hpi R) (hasResC_zero (hpc R R))
  simpa using this

end AbcNumberFields.Torelli.StokesSingularPoints

namespace AbcNumberFields.Torelli

theorem surfaceStokesLemmas_holds : SurfaceStokesLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro S a T hc hi r hr
  classical
  have hbump : ∀ P, ∃ χ : S.C → ℝ, (∀ Q, S.SmoothAt 0 0 (fun Q => (χ Q : ℂ)) Q) ∧
      (∀ Q, χ Q ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ Q in 𝓝 P, χ Q = 1) ∧
      tsupport χ ⊆ (chartAt ℂ P).source ∩ ((T : Set S.C) \ {P})ᶜ := by
    intro P
    obtain ⟨χ, h1, h2, h3, h4⟩ := S.exists_bump (K := {P})
      (O := (chartAt ℂ P).source ∩ ((T : Set S.C) \ {P})ᶜ) isClosed_singleton
      ((chartAt ℂ P).open_source.inter (T.finite_toSet.sdiff.isClosed.isOpen_compl))
      (by simp [mem_chart_source])
    exact ⟨χ, h1, h2, by simpa using h3, h4⟩
  choose χ hχs hχI hχ1 hχsupp using hbump
  have hχc : ∀ P Q, S.SurfaceContDiffAt 1 0 0 (fun Q => (χ P Q : ℂ)) Q := fun P Q => (hχs P Q).surfaceContDiffAt_of_smoothAt 1
  have hχ0 : ∀ P Q, Q ∈ T → Q ≠ P → ∀ᶠ Q' in 𝓝 Q, χ P Q' = 0 := fun P Q hQ hne =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => ((hχsupp P h).2) ⟨hQ, hne⟩
  have hdχ : ∀ P Q (k : ℝ), (∀ᶠ Q' in 𝓝 Q, χ P Q' = k) →
      ∀ᶠ Q' in 𝓝 Q, S.delBar₂ 0 (fun Q => (χ P Q : ℂ)) Q' = 0 := by
    intro P Q k h
    refine h.eventually_nhds.mono fun Q' hQ' => ?_
    rw [Surf.delBar_congr₂ (hQ'.mono fun Q'' h'' => by simp [h''] : (fun Q => (χ P Q : ℂ)) =ᶠ[𝓝 Q'] fun _ => (k : ℂ))]
    exact (Surf.HolAt.const (k : ℂ)).delBar_eq_zero_of_holAt
  have hcC : ∀ P Q, Q ≠ P → S.SurfaceContDiffAt 1 1 0 (fun Q => (χ P Q : ℂ) * a Q) Q := by
    intro P Q hne
    by_cases hQ : Q ∈ T
    · exact Surf.SurfaceContDiffAt.zero.congr ((hχ0 P Q hQ hne).mono fun Q' h => by simp [h])
    · exact (hχc P Q).fun_mul (hc Q hQ)
  have hbC : ∀ Q, S.SurfaceContDiffAt 1 1 0 (fun Q => (1 - ∑ P ∈ T, (χ P Q : ℂ)) * a Q) Q := by
    intro Q
    by_cases hQ : Q ∈ T
    · refine Surf.SurfaceContDiffAt.zero.congr ?_
      have h1 : ∀ᶠ Q' in 𝓝 Q, ∀ P ∈ T.erase Q, χ P Q' = 0 :=
        (Filter.eventually_all_finset _).2 fun P hP => hχ0 P Q hQ (Finset.ne_of_mem_erase hP).symm
      filter_upwards [h1, hχ1 Q] with Q' h1 h2
      rw [Finset.sum_eq_single_of_mem Q hQ fun P hP hne => by
        simp [h1 P (Finset.mem_erase.2 ⟨hne, hP⟩)]]
      simp [h2]
    · exact ((Surf.SurfaceContDiffAt.const 1).sub (Surf.SurfaceContDiffAt.sum T _ fun P _ => hχc P Q)).fun_mul (hc Q hQ)
  have hbI : S.AreaIntegrable (S.delBar₂ 1 fun Q => (1 - ∑ P ∈ T, (χ P Q : ℂ)) * a Q) :=
    Surf.areaIntegrable_of_surfaceContDiffAt fun Q => (hbC Q).delBar_surfaceContDiffAt
  have hcI : ∀ P, S.AreaIntegrable (S.delBar₂ 1 fun Q => (χ P Q : ℂ) * a Q) := by
    intro P
    have hprod : ∀ Q, S.SurfaceContDiffAt 0 1 1 (fun Q => S.delBar₂ 0 (fun Q => (χ P Q : ℂ)) Q * a Q) Q := by
      intro Q
      by_cases hQ : Q ∈ T
      · refine Surf.SurfaceContDiffAt.zero.congr ?_
        have h1 : ∀ᶠ Q' in 𝓝 Q, S.delBar₂ 0 (fun Q => (χ P Q : ℂ)) Q' = 0 := by
          by_cases hPQ : Q = P
          · subst hPQ; exact hdχ Q Q 1 (hχ1 Q)
          · exact hdχ P Q 0 (hχ0 P Q hQ hPQ)
        exact h1.mono fun Q' h => by simp [h]
      · have := ((hχc P Q).delBar_surfaceContDiffAt (n := 0)).mul ((hc Q hQ).of_le (zero_le_one))
        simpa using this
    have hχm : AEStronglyMeasurable (fun Q => (χ P Q : ℂ)) S.area :=
      (continuous_iff_continuousAt.2 fun Q => (hχc P Q).continuousAt).aestronglyMeasurable
    have hsumI := (Surf.areaIntegrable_of_surfaceContDiffAt hprod).add (hi.fun_mul hχm (A := 1) fun Q => by
      have h := hχI P Q
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩)
    refine hsumI.congr ((T.eventually_cofinite_notMem).mono fun Q hQ => ?_)
    have := Surf.delBar_mul₂ (p := 0) (p' := 1) (hχc P Q) (hc Q hQ)
    rw [zero_add] at this
    exact this.symm
  have hdec : ∀ Q, a Q = ∑ P ∈ T, (χ P Q : ℂ) * a Q + (1 - ∑ P ∈ T, (χ P Q : ℂ)) * a Q := by
    intro Q; rw [← Finset.sum_mul]; ring
  have hdelb : S.delBar₂ 1 a =ᶠ[cofinite] fun Q => ∑ P ∈ T, S.delBar₂ 1 (fun Q => (χ P Q : ℂ) * a Q) Q +
      S.delBar₂ 1 (fun Q => (1 - ∑ P ∈ T, (χ P Q : ℂ)) * a Q) Q := by
    refine (T.eventually_cofinite_notMem).mono fun Q hQ => ?_
    rw [Surf.delBar_congr₂ (Eventually.of_forall hdec : a =ᶠ[𝓝 Q] _),
      Surf.delBar_add (Surf.SurfaceContDiffAt.sum T _ fun P _ => (hχc P Q).fun_mul (hc Q hQ)) (hbC Q),
      Surf.delBar_sum₂ T _ fun P _ => (hχc P Q).fun_mul (hc Q hQ)]
  have hpole : ∀ P ∈ T, S.int (S.delBar₂ 1 fun Q => (χ P Q : ℂ) * a Q) = -π * r P := by
    intro P hP
    have hs : tsupport (fun Q => (χ P Q : ℂ) * a Q) ⊆ (chartAt ℂ P).source :=
      (closure_mono (Function.support_subset_iff'.2 fun Q hQ => by
        rw [Function.notMem_support] at hQ; simp [hQ])).trans ((hχsupp P).trans inter_subset_left)
    have hac : a =ᶠ[𝓝 P] fun Q => (χ P Q : ℂ) * a Q := (hχ1 P).mono fun Q h => by simp [h]
    exact StokesSingularPoints.integral_delBar_chart P hs (hcC P) (hcI P)
      ((hr P hP).congr ((Surf.chartCoeff_congr hac).filter_mono nhdsWithin_le_nhds))
  rw [Surf.int_congr hdelb, Surf.int_add (Surf.AreaIntegrable.sum T _ fun P _ => hcI P) hbI,
    Surf.int_sum T _ fun P _ => hcI P, StokesSingularPoints.int_delBar_eq_zero_of_contDiff hbC, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl hpole

end AbcNumberFields.Torelli
