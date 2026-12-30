import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology Set
open scoped Classical

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem t2Space_of_cov (hc : Cov S Y p) : T2Space Y := by
  refine ⟨fun y1 y2 hne => ?_⟩
  by_cases h : p y1 = p y2
  · exact hc.cov.isSeparatedMap y1 y2 h hne
  · obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := t2_separation h
    exact ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage hc.cov.continuous, hv.preimage hc.cov.continuous,
      h1, h2, hd.preimage p⟩

theorem isLocSec_eventuallyEq_of_eq (hc : Cov S Y p) {V V' : Set ℂ} {s s' : ℂ → Y} (hs : IsLocSec p V s)
    (hs' : IsLocSec p V' s') {z : ℂ} (hz : z ∈ V) (hz' : z ∈ V') (he : s z = s' z) :
    s =ᶠ[𝓝 z] s' := by
  obtain ⟨e, hye, hpe⟩ := hc.cov.isLocalHomeomorph (s z)
  have c1 : ContinuousAt s z := hs.2.2.1.continuousAt (hs.1.mem_nhds hz)
  have c2 : ContinuousAt s' z := hs'.2.2.1.continuousAt (hs'.1.mem_nhds hz')
  have e1 : ∀ᶠ w in 𝓝 z, s w ∈ e.source := c1.preimage_mem_nhds (e.open_source.mem_nhds hye)
  have e2 : ∀ᶠ w in 𝓝 z, s' w ∈ e.source :=
    c2.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← he]; exact hye))
  filter_upwards [e1, e2, hs.1.mem_nhds hz, hs'.1.mem_nhds hz'] with w h1 h2 h3 h4
  have hp : p (s w) = p (s' w) := Subtype.ext ((hs.2.2.2 w h3).trans (hs'.2.2.2 w h4).symm)
  rw [hpe] at hp
  exact e.injOn h1 h2 hp

def basePointOverOrDefault (b0 : Base S) (z : ℂ) : Base S := if h : z ∈ S then b0 else ⟨z, h⟩

theorem basePointOverOrDefault_val (b0 : Base S) (b : Base S) : basePointOverOrDefault b0 (b : ℂ) = b := by
  unfold basePointOverOrDefault; rw [dif_neg b.2]

theorem basePointOverOrDefault_cont (hS : S.Finite) (b0 : Base S) {z : ℂ} (hz : z ∉ S) :
    ContinuousAt (basePointOverOrDefault b0) z := by
  have hO : IsOpen {w : ℂ | w ∉ S} := hS.isClosed.isOpen_compl
  have hind : IsInducing (Subtype.val : Base S → ℂ) := ⟨rfl⟩
  rw [hind.continuousAt_iff]
  have : (Subtype.val ∘ basePointOverOrDefault b0) =ᶠ[𝓝 z] id := by
    filter_upwards [hO.mem_nhds hz] with w hw
    have hw' : w ∉ S := hw
    simp [basePointOverOrDefault, hw']
  exact continuousAt_id.congr this.symm

theorem exists_isLocSec_image_subset (hc : Cov S Y p) {W : Set Y} (hW : IsOpen W) {y : Y} (hy : y ∈ W) :
    ∃ V s, IsLocSec p V s ∧ ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y ∧ s '' V ⊆ W := by
  obtain ⟨e, hye, hpe⟩ := hc.cov.isLocalHomeomorph y
  have hpe' : ∀ x, p x = e x := fun x => by rw [hpe]
  have hO : IsOpen {w : ℂ | w ∉ S} := hc.fin.isClosed.isOpen_compl
  have hTo : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  refine ⟨Subtype.val '' (e.target ∩ e.symm ⁻¹' W), fun z => e.symm (basePointOverOrDefault (p y) z),
    ⟨hO.isOpenMap_subtype_val _ hTo, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨b, -, rfl⟩
    exact b.2
  · rintro z ⟨b, hb, rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (f := basePointOverOrDefault (p y)) _ (basePointOverOrDefault_cont hc.fin (p y) b.2)
    rw [basePointOverOrDefault_val]
    exact e.continuousAt_symm hb.1
  · rintro z ⟨b, hb, rfl⟩
    show ((p (e.symm (basePointOverOrDefault (p y) b)) : Base S) : ℂ) = b
    rw [basePointOverOrDefault_val, hpe', e.right_inv hb.1]
  · refine ⟨p y, ⟨?_, ?_⟩, rfl⟩
    · rw [hpe']; exact e.map_source hye
    · show e.symm (p y) ∈ W
      rw [hpe', e.left_inv hye]; exact hy
  · show e.symm (basePointOverOrDefault (p y) (p y)) = y
    rw [basePointOverOrDefault_val, hpe', e.left_inv hye]
  · rintro _ ⟨z, ⟨b, hb, rfl⟩, rfl⟩
    show e.symm (basePointOverOrDefault (p y) b) ∈ W
    rw [basePointOverOrDefault_val]
    exact hb.2

def sheetTestFunction (p : Y → Base S) (V : Set ℂ) (s : ℂ → Y) (φ : ℂ → ℂ) (y : Y) : ℂ :=
  if y ∈ s '' V then φ (p y) else 0

theorem sheetTestFunction_apply_section {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s) (φ : ℂ → ℂ) {w : ℂ}
    (hw : w ∈ V) : sheetTestFunction p V s φ (s w) = φ w := by
  unfold sheetTestFunction; rw [if_pos (mem_image_of_mem s hw), hs.2.2.2 w hw]

theorem sheetTestFunction_comp_eventuallyEq (hc : Cov S Y p) {V V' : Set ℂ} {s s' : ℂ → Y} (hs : IsLocSec p V s)
    (hs' : IsLocSec p V' s') (φ : ℂ → ℂ) {z : ℂ} (hz : z ∈ V) (hz' : z ∈ V') (he : s z = s' z) :
    (sheetTestFunction p V s φ ∘ s') =ᶠ[𝓝 z] φ := by
  filter_upwards [isLocSec_eventuallyEq_of_eq hc hs hs' hz hz' he, hs.1.mem_nhds hz] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h1, sheetTestFunction_apply_section hs φ h2]

theorem sheetTestFunction_comp_eventuallyEq_zero (hc : Cov S Y p) {V V' : Set ℂ} {s s' : ℂ → Y} (hs : IsLocSec p V s)
    (hs' : IsLocSec p V' s') {φ : ℂ → ℂ} (hφV : tsupport φ ⊆ V) {z : ℂ} (hz' : z ∈ V')
    (hne : ¬ (z ∈ V ∧ s z = s' z)) :
    (sheetTestFunction p V s φ ∘ s') =ᶠ[𝓝 z] 0 := by
  have := t2Space_of_cov hc
  by_cases ht : z ∈ tsupport φ
  · have hz : z ∈ V := hφV ht
    have hne' : s z ≠ s' z := fun h => hne ⟨hz, h⟩
    obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := t2_separation hne'
    have c1 : ContinuousAt s z := hs.2.2.1.continuousAt (hs.1.mem_nhds hz)
    have c2 : ContinuousAt s' z := hs'.2.2.1.continuousAt (hs'.1.mem_nhds hz')
    filter_upwards [c1.preimage_mem_nhds (hu.mem_nhds h1), c2.preimage_mem_nhds (hv.mem_nhds h2),
      hs'.1.mem_nhds hz'] with w hw1 hw2 hw3
    simp only [Function.comp_apply, Pi.zero_apply]
    unfold sheetTestFunction
    rw [if_neg]
    rintro ⟨w', hw', hsw⟩
    have hww : w' = w := by
      have := congrArg (fun y => ((p y : Base S) : ℂ)) hsw
      rwa [hs.2.2.2 w' hw', hs'.2.2.2 w hw3] at this
    subst hww
    have hw2' : s' w' ∈ v := hw2
    rw [← hsw] at hw2'
    exact Set.disjoint_left.mp hd hw1 hw2'
  · rw [notMem_tsupport_iff_eventuallyEq] at ht
    filter_upwards [ht, hs'.1.mem_nhds hz'] with w h1 h2
    simp only [Function.comp_apply, Pi.zero_apply]
    unfold sheetTestFunction
    split_ifs
    · rw [hs'.2.2.2 w h2]; simpa using h1
    · rfl

theorem dbar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  unfold dbar; rw [h.fderiv_eq]

theorem dbar_zero {f : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] 0) : dbar f z = 0 := by
  rw [dbar_congr_of_eventuallyEq h]; unfold dbar; simp

theorem smooth_sheetTestFunction (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    {φ : ℂ → ℂ} (hφ : Smooth φ) (hφV : tsupport φ ⊆ V) : SmoothY p (sheetTestFunction p V s φ) := by
  intro V' s' hs' z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases h : z ∈ V ∧ s z = s' z
  · exact hφ.contDiffAt.congr_of_eventuallyEq (sheetTestFunction_comp_eventuallyEq hc hs hs' φ h.1 hz h.2)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (sheetTestFunction_comp_eventuallyEq_zero hc hs hs' hφV hz h)

theorem hasCompactSupport_sheetTestFunction (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    {φ : ℂ → ℂ} (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    HasCompactSupport (sheetTestFunction p V s φ) ∧ tsupport (sheetTestFunction p V s φ) ⊆ s '' V := by
  have := t2Space_of_cov hc
  have hK : IsCompact (s '' tsupport φ) := IsCompact.image_of_continuousOn hφc (hs.2.2.1.mono hφV)
  have hsub : Function.support (sheetTestFunction p V s φ) ⊆ s '' tsupport φ := by
    rw [Function.support_subset_iff']
    intro y hy
    unfold sheetTestFunction
    split_ifs with h
    · obtain ⟨w, hw, rfl⟩ := h
      rw [hs.2.2.2 w hw]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hy (mem_image_of_mem s ht))
    · rfl
  have ht : tsupport (sheetTestFunction p V s φ) ⊆ s '' tsupport φ := closure_minimal hsub hK.isClosed
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans (image_mono hφV)⟩

theorem dbarOnCover_sheetTestFunction (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    {φ : ℂ → ℂ} (hφV : tsupport φ ⊆ V) (y : Y) :
    dbarOnCover p (sheetTestFunction p V s φ) y =
      if (((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y) then dbar φ (p y) else 0 := by
  unfold dbarOnCover
  by_cases h1 : ∃ V' s', IsLocSec p V' s' ∧ ((p y : Base S) : ℂ) ∈ V' ∧ s' (p y) = y
  · rw [dif_pos h1]
    obtain ⟨hV's', hyV', hsy⟩ := Classical.choose_spec (Classical.choose_spec h1)
    by_cases h2 : ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y
    · rw [if_pos h2]
      exact dbar_congr_of_eventuallyEq (sheetTestFunction_comp_eventuallyEq hc hs hV's' φ h2.1 hyV' (h2.2.trans hsy.symm))
    · rw [if_neg h2]
      refine dbar_zero (sheetTestFunction_comp_eventuallyEq_zero hc hs hV's' hφV hyV' ?_)
      rw [hsy]; exact h2
  · rw [dif_neg h1]
    by_cases h2 : ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y
    · exact absurd ⟨V, s, hs, h2.1, h2.2⟩ h1
    · rw [if_neg h2]

theorem fibreTrace_mul_dbarOnCover_sheetTestFunction (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    {φ : ℂ → ℂ} (hφV : tsupport φ ⊆ V) (F : Y → ℂ) (z : ℂ) :
    fibreTrace₂ p (fun y => F y * dbarOnCover p (sheetTestFunction p V s φ) y) z = F (s z) * dbar φ z := by
  have h0 : z ∉ V → dbar φ z = 0 := fun hz =>
    dbar_zero (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hz (hφV ht)))
  unfold fibreTrace₂
  by_cases hS : z ∈ S
  · rw [dif_pos hS, h0 (fun hV => (Set.eq_empty_iff_forall_notMem.mp hs.2.1 z) ⟨hV, hS⟩), mul_zero]
  · rw [dif_neg hS]
    have key : ∀ y ∈ p ⁻¹' {(⟨z, hS⟩ : Base S)},
        F y * dbarOnCover p (sheetTestFunction p V s φ) y = if (z ∈ V ∧ s z = y) then F y * dbar φ z else 0 := by
      intro y hy
      have hpy : ((p y : Base S) : ℂ) = z := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hy; rw [hy]
      rw [dbarOnCover_sheetTestFunction hc hs hφV y, hpy]
      split_ifs <;> simp
    by_cases hV : z ∈ V
    · have hmem : s z ∈ p ⁻¹' {(⟨z, hS⟩ : Base S)} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff]; exact Subtype.ext (hs.2.2.2 z hV)
      rw [finsum_mem_def, finsum_eq_single _ (s z), Set.indicator_of_mem hmem]
      · rw [key _ hmem, if_pos ⟨hV, rfl⟩]
      · intro y hy
        by_cases hm : y ∈ p ⁻¹' {(⟨z, hS⟩ : Base S)}
        · rw [Set.indicator_of_mem hm]
          rw [key _ hm, if_neg (fun h => hy h.2.symm)]
        · rw [Set.indicator_of_notMem hm]
    · rw [h0 hV, mul_zero]
      exact finsum_mem_eq_zero_of_forall_eq_zero (fun y hy => by rw [key y hy, if_neg (fun h => hV h.1)])

theorem integral_comp_section_mul_dbar_eq_zero (hc : Cov S Y p) {W : Set Y} {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    (hsW : s '' V ⊆ W) (F : Y → ℂ)
    (h : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a → tsupport a ⊆ W →
      ∫ z, fibreTrace₂ p (fun y => F y * dbarOnCover p a y) z = 0)
    (φ : ℂ → ℂ) (hφ : Smooth φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∫ z, (F ∘ s) z * dbar φ z = 0 := by
  have hsupp := hasCompactSupport_sheetTestFunction hc hs hφc hφV
  have := h (sheetTestFunction p V s φ) (smooth_sheetTestFunction hc hs hφ hφV) hsupp.1 (hsupp.2.trans hsW)
  simp_rw [fibreTrace_mul_dbarOnCover_sheetTestFunction hc hs hφV F] at this
  exact this

theorem section_comp_proj_eventuallyEq_id (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s) {z : ℂ}
    (hz : z ∈ V) : (fun y' => s ((p y' : Base S) : ℂ)) =ᶠ[𝓝 (s z)] id := by
  obtain ⟨e, hye, hpe⟩ := hc.cov.isLocalHomeomorph (s z)
  have hpe' : ∀ x, p x = e x := fun x => by rw [hpe]
  have hcp : Continuous (fun y' : Y => ((p y' : Base S) : ℂ)) :=
    continuous_subtype_val.comp hc.cov.continuous
  have hpz : ((p (s z) : Base S) : ℂ) = z := hs.2.2.2 z hz
  have c1 : ContinuousAt (fun y' => s ((p y' : Base S) : ℂ)) (s z) := by
    show ContinuousAt (s ∘ fun y' : Y => ((p y' : Base S) : ℂ)) (s z)
    apply ContinuousAt.comp _ hcp.continuousAt
    rw [hpz]; exact hs.2.2.1.continuousAt (hs.1.mem_nhds hz)
  have e1 : ∀ᶠ y' in 𝓝 (s z), s ((p y' : Base S) : ℂ) ∈ e.source := by
    apply c1.preimage_mem_nhds
    show e.source ∈ 𝓝 (s ((p (s z) : Base S) : ℂ))
    rw [hpz]; exact e.open_source.mem_nhds hye
  have e2 : ∀ᶠ y' in 𝓝 (s z), ((p y' : Base S) : ℂ) ∈ V := by
    apply hcp.continuousAt.preimage_mem_nhds
    show V ∈ 𝓝 ((p (s z) : Base S) : ℂ)
    rw [hpz]; exact hs.1.mem_nhds hz
  filter_upwards [e1, e2, e.open_source.mem_nhds hye] with y' h1 h2 h3
  have hp : e (s ((p y' : Base S) : ℂ)) = e y' := by
    rw [← hpe', ← hpe']; exact Subtype.ext (hs.2.2.2 _ h2)
  exact e.injOn h1 h3 hp

theorem weyl_Y_of
    (hW1 : ∀ (G : Set ℂ), IsOpen G → ∀ (F : ℂ → ℂ), LocallyIntegrableOn F G →
      (∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G →
        ∫ z, F z * dbar a z = 0) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g G ∧ F =ᵐ[volume.restrict G] g)
    (hc : Cov S Y p) (W : Set Y) (hW : IsOpen W) (F : Y → ℂ) (hF : LocIntY p W F)
    (h : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a → tsupport a ⊆ W →
      ∫ z, fibreTrace₂ p (fun y => F y * dbarOnCover p a y) z = 0) :
    ∃ f : Y → ℂ, IsHolomorphicOnCover p W f ∧
      ∀ V s, IsLocSec p V s → s '' V ⊆ W → F ∘ s =ᵐ[volume.restrict V] f ∘ s := by
  have stepA : ∀ V s, IsLocSec p V s → s '' V ⊆ W →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ F ∘ s =ᵐ[volume.restrict V] g :=
    fun V s hs hsW => hW1 V hs.1 (F ∘ s) (hF V s hs hsW) (integral_comp_section_mul_dbar_eq_zero hc hs hsW F h)
  choose g hg using stepA
  choose Vy sy hsec using fun y (hy : y ∈ W) => exists_isLocSec_image_subset hc hW hy
  let f : Y → ℂ := fun y =>
    if hy : y ∈ W then g (Vy y hy) (sy y hy) (hsec y hy).1 (hsec y hy).2.2.2 (p y) else 0
  have hfd : ∀ y (hy : y ∈ W),
      f y = g (Vy y hy) (sy y hy) (hsec y hy).1 (hsec y hy).2.2.2 (p y) := fun y hy => dif_pos hy
  have K : ∀ V s (hs : IsLocSec p V s) (hsW : s '' V ⊆ W), ∀ z ∈ V,
      f (s z) = g V s hs hsW z := by
    intro V s hs hsW z hz
    have hyW : s z ∈ W := hsW (mem_image_of_mem s hz)
    have hpz : ((p (s z) : Base S) : ℂ) = z := hs.2.2.2 z hz
    obtain ⟨hs', hz', hss, hsW'⟩ := hsec (s z) hyW
    rw [hfd _ hyW]
    show g (Vy (s z) hyW) (sy (s z) hyW) hs' hsW' ((p (s z) : Base S) : ℂ) = g V s hs hsW z
    rw [hpz]
    rw [hpz] at hz' hss
    have hag := isLocSec_eventuallyEq_of_eq hc hs hs' hz hz' hss.symm
    obtain ⟨N, hN, hNo, hzN⟩ :=
      _root_.eventually_nhds_iff.mp (hag.and ((hs.1.inter hs'.1).mem_nhds ⟨hz, hz'⟩))
    have hNV : N ⊆ V := fun w hw => (hN w hw).2.1
    have hNV' : N ⊆ Vy (s z) hyW := fun w hw => (hN w hw).2.2
    have a1 : g V s hs hsW =ᵐ[volume.restrict N] F ∘ s :=
      Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hNV (hg V s hs hsW).2 :
        F ∘ s =ᵐ[volume.restrict N] g V s hs hsW)
    have a2 : F ∘ sy (s z) hyW =ᵐ[volume.restrict N] g _ _ hs' hsW' :=
      ae_restrict_of_ae_restrict_of_subset hNV' (hg _ _ hs' hsW').2
    have a3 : F ∘ s =ᵐ[volume.restrict N] F ∘ sy (s z) hyW :=
      ae_restrict_of_forall_mem hNo.measurableSet (fun w hw => by simp [(hN w hw).1])
    have := Measure.eqOn_open_of_ae_eq (a1.trans (a3.trans a2)) hNo
      ((hg V s hs hsW).1.continuousOn.mono hNV) ((hg _ _ hs' hsW').1.continuousOn.mono hNV')
    exact (this hzN).symm
  refine ⟨f, ⟨hW, ?_, ?_⟩, ?_⟩
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    obtain ⟨hs', hz', hss, hsW'⟩ := hsec y hy
    have hret := section_comp_proj_eventuallyEq_id hc hs' hz'
    rw [hss] at hret
    have hcp : ContinuousAt (fun y' : Y => ((p y' : Base S) : ℂ)) y :=
      (continuous_subtype_val.comp hc.cov.continuous).continuousAt
    have hev : ∀ᶠ y' in 𝓝 y, ((p y' : Base S) : ℂ) ∈ Vy y hy :=
      hcp.preimage_mem_nhds (hs'.1.mem_nhds hz')
    have hgc : ContinuousAt (g (Vy y hy) (sy y hy) hs' hsW') ((p y : Base S) : ℂ) :=
      ((hg _ _ hs' hsW').1.differentiableAt (hs'.1.mem_nhds hz')).continuousAt
    refine (ContinuousAt.comp (g := g (Vy y hy) (sy y hy) hs' hsW')
      (f := fun y' : Y => ((p y' : Base S) : ℂ)) hgc hcp).congr ?_
    filter_upwards [hret, hev] with y' h1 h2
    have h1' : sy y hy ((p y' : Base S) : ℂ) = y' := h1
    simp only [Function.comp_apply]
    rw [← K _ _ hs' hsW' _ h2, h1']
  · intro V s hs hsW
    exact (hg V s hs hsW).1.congr (fun z hz => K V s hs hsW z hz)
  · intro V s hs hsW
    exact (hg V s hs hsW).2.trans
      (ae_restrict_of_forall_mem hs.1.measurableSet (fun z hz => (K V s hs hsW z hz).symm))

end NonPolarizableAndCovers

end
