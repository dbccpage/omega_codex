import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology
open scoped Classical

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem cov_t2 (hc : Cov S Y p) : T2Space Y := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  by_cases h : p y₁ = p y₂
  · exact hc.cov.isSeparatedMap y₁ y₂ h hne
  · obtain ⟨u, v, hu, hv, h1, h2, huv⟩ := t2_separation h
    exact ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage hc.cov.continuous, hv.preimage hc.cov.continuous,
      h1, h2, huv.preimage p⟩

theorem cutoff_one (hc : Cov S Y p) (b : Base S) (Z' : Set ℂ) (hZ' : Z'.Finite)
    (hbZ : (b : ℂ) ∉ Z') (c : Y → ℂ) :
    ∃ T : Y → ℂ, SmoothY p T ∧ (∃ K : Set Y, IsCompact K ∧ Function.support T ⊆ K) ∧
      (∀ y : Y, p y = b → ∀ᶠ y' in 𝓝 y, T y' = c y) ∧
      (∀ y : Y, ((p y : Base S) : ℂ) ∈ Z' → ∀ᶠ y' in 𝓝 y, T y' = 0) := by
  obtain ⟨hdisc, U, hbU, hU, hpU, H, hH⟩ := hc.cov b
  have := hdisc
  have : Finite (p ⁻¹' {b}) := (hc.fib b).to_subtype
  have hpc : Continuous (fun y : Y => ((p y : Base S) : ℂ)) :=
    continuous_subtype_val.comp hc.cov.continuous
  obtain ⟨t, ht, htU⟩ := isOpen_induced_iff.mp hU
  have hSo : IsOpen Sᶜ := hc.fin.isClosed.isOpen_compl
  have hO : IsOpen (t ∩ Sᶜ ∩ Z'ᶜ) := (ht.inter hSo).inter hZ'.isClosed.isOpen_compl
  have hbt : b ∈ Subtype.val ⁻¹' t := by rw [htU]; exact hbU
  have hbO : (b : ℂ) ∈ t ∩ Sᶜ ∩ Z'ᶜ := ⟨⟨hbt, b.2⟩, hbZ⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO _ hbO
  let f : ContDiffBump (b : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hmemU : ∀ w (hw : w ∈ ball (b : ℂ) r), (⟨w, (hrO hw).1.2⟩ : Base S) ∈ U := by
    intro w hw
    rw [← htU]; exact (hrO hw).1.1
  have hcl : closedBall (b : ℂ) (r / 2) ⊆ ball (b : ℂ) r := closedBall_subset_ball (by linarith)
  let b' : U := ⟨b, hbU⟩
  let T : Y → ℂ := fun y' => if h : y' ∈ p ⁻¹' U then
      c (H.symm (b', (H ⟨y', h⟩).2) : Y) * ((f ((p y' : Base S) : ℂ) : ℝ) : ℂ) else 0
  have hT0 : ∀ y', ((p y' : Base S) : ℂ) ∉ closedBall (b : ℂ) (r / 2) → T y' = 0 := by
    intro y' hy'
    have h0 : f ((p y' : Base S) : ℂ) = 0 := by
      by_contra h0
      exact hy' (ball_subset_closedBall (by rw [← f.support_eq]; exact h0))
    simp only [T]
    split_ifs <;> simp [h0]
  have hA : ∀ i, IsOpen (Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) : Set Y) := by
    intro i
    exact hpU.isOpenMap_subtype_val _ ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
  have hTA : ∀ i y' (_ : y' ∈ Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i}))),
      T y' = c (H.symm (b', i) : Y) * ((f ((p y' : Base S) : ℂ) : ℝ) : ℂ) := by
    rintro i y' ⟨q, hq, rfl⟩
    have h : (q : Y) ∈ p ⁻¹' U := q.2
    have hq2 : (H ⟨(q : Y), h⟩).2 = i := hq.2
    simp only [T]
    rw [dif_pos h, hq2]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  ·
    rintro V s ⟨hV, -, hs, hps⟩
    refine fun w hw => ContDiffAt.contDiffWithinAt ?_
    have hsw : ContinuousAt s w := hs.continuousAt (hV.mem_nhds hw)
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => ((f z : ℝ) : ℂ)) := by
      have := Complex.ofRealCLM.contDiff.comp (f.contDiff (n := ⊤))
      simpa [Function.comp_def] using this
    by_cases hin : s w ∈ p ⁻¹' U
    · set i := (H ⟨s w, hin⟩).2 with hi
      have hmem : s w ∈ Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) :=
        ⟨⟨s w, hin⟩, ⟨Set.mem_univ _, rfl⟩, rfl⟩
      refine ContDiffAt.congr_of_eventuallyEq
        ((contDiffAt_const (c := c (H.symm (b', i) : Y))).mul hφ.contDiffAt) ?_
      filter_upwards [hsw.preimage_mem_nhds ((hA i).mem_nhds hmem), hV.mem_nhds hw] with w' h1 h2
      show T (s w') = c (H.symm (b', i) : Y) * ((f w' : ℝ) : ℂ)
      rw [hTA i _ h1, hps w' h2]
    · have hwb : w ∉ closedBall (b : ℂ) (r / 2) := by
        intro hwc
        apply hin
        have hwU := hmemU w (hcl hwc)
        have hpw : p (s w) = ⟨w, (hrO (hcl hwc)).1.2⟩ := Subtype.ext (hps w hw)
        show p (s w) ∈ U
        rw [hpw]; exact hwU
      refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ))) ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hwb, hV.mem_nhds hw] with w' h1 h2
      show T (s w') = 0
      exact hT0 _ (by rw [hps w' h2]; exact h1)
  ·
    let e : U → ℂ := fun u => ((u : Base S) : ℂ)
    have he : Topology.IsInducing e :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    have hKb : IsCompact (e ⁻¹' closedBall (b : ℂ) (r / 2)) := by
      refine he.isCompact_preimage' (isCompact_closedBall _ _) ?_
      intro w hw
      exact ⟨⟨⟨w, (hrO (hcl hw)).1.2⟩, hmemU w (hcl hw)⟩, rfl⟩
    refine ⟨Subtype.val '' (H.symm '' ((e ⁻¹' closedBall (b : ℂ) (r / 2)) ×ˢ Set.univ)),
      ((hKb.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val, ?_⟩
    intro y' hy'
    by_cases hb : ((p y' : Base S) : ℂ) ∈ closedBall (b : ℂ) (r / 2)
    · have h : y' ∈ p ⁻¹' U := by
        by_contra h
        exact hy' (by simp only [T]; rw [dif_neg h])
      refine ⟨⟨y', h⟩, ⟨H ⟨y', h⟩, ⟨?_, Set.mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show (((H ⟨y', h⟩).1 : Base S) : ℂ) ∈ closedBall (b : ℂ) (r / 2)
      rw [hH]; exact hb
    · exact absurd (hT0 y' hb) hy'
  ·
    intro y hy
    have hin : y ∈ p ⁻¹' U := by
      show p y ∈ U
      rw [hy]; exact hbU
    set i := (H ⟨y, hin⟩).2 with hi
    have hmem : y ∈ Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) :=
      ⟨⟨y, hin⟩, ⟨Set.mem_univ _, rfl⟩, rfl⟩
    have hHy : H ⟨y, hin⟩ = (b', i) := Prod.ext (Subtype.ext ((hH _).trans hy)) rfl
    have hyi : (H.symm (b', i) : Y) = y := by rw [← hHy, H.symm_apply_apply]
    have hball : ∀ᶠ y' in 𝓝 y, ((p y' : Base S) : ℂ) ∈ ball (b : ℂ) (r / 4) :=
      hpc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
        rw [hy, Metric.mem_ball, dist_self]; positivity))
    filter_upwards [(hA i).mem_nhds hmem, hball] with y' h1 h2
    rw [hTA i y' h1, hyi, f.one_of_mem_closedBall (ball_subset_closedBall h2)]
    simp
  ·
    intro y hy
    have hyb : ((p y : Base S) : ℂ) ∉ closedBall (b : ℂ) (r / 2) := fun h => (hrO (hcl h)).2 hy
    filter_upwards [hpc.continuousAt.preimage_mem_nhds
      (isClosed_closedBall.isOpen_compl.mem_nhds hyb)] with y' h
    exact hT0 y' h

end NonPolarizableAndCovers

end
