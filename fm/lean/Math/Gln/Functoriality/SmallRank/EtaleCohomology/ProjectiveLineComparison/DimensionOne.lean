import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.TautnessMayerVietoris
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.LocalSheets
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PlaceValues
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.CircleCocycles
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.InverseLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.SphereCharts
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X]

theorem tube (Y : Set X) (hY : IsClosed Y) (h : X → ℝ) (hh : ContinuousOn h Y) (s : ℝ) (O : Set X)
    (hO : IsOpen O) (hs : Y ∩ h ⁻¹' {s} ⊆ O) : ∃ ε > 0, Y ∩ h ⁻¹' Ioo (s - ε) (s + ε) ⊆ O := by
  have hK : IsCompact (h '' (Y ∩ Oᶜ)) :=
    ((hY.inter hO.isClosed_compl).isCompact).image_of_continuousOn (hh.mono inter_subset_left)
  have hns : s ∉ h '' (Y ∩ Oᶜ) := by
    rintro ⟨p, ⟨hp1, hp2⟩, hp3⟩; exact hp2 (hs ⟨hp1, hp3⟩)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl s hns
  refine ⟨ε, hε, fun p ⟨hp1, hp2⟩ => ?_⟩
  by_contra hpO
  have : h p ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; simp only [mem_preimage, mem_Ioo] at hp2
    constructor <;> linarith [hp2.1, hp2.2]
  exact hb this ⟨p, ⟨hp1, hpO⟩, rfl⟩

theorem pullback_slab_eq_zero_of_slice (hTA : CohomologyTautness Λ) (Y : Set X) (hY : IsClosed Y) (h : X → ℝ) (hh : ContinuousOn h Y) {q : ℤ}
    (c : ConstantCohomology M X q) (hs : ∀ s, plb (incl (Y ∩ h ⁻¹' {s})) c = 0) (s : ℝ) :
    ∃ ε > 0, ∀ u v, s - ε < u → v < s + ε → plb (incl (Y ∩ h ⁻¹' Icc u v)) c = 0 := by
  obtain ⟨U, hU, hSU, hP⟩ := near hTA _ (hh.preimage_isClosed_of_isClosed hY isClosed_singleton) c (hs s)
  obtain ⟨ε, hε, hsub⟩ := tube Y hY h hh s U hU hSU
  refine ⟨ε, hε, fun u v hu hv => hP _ (hh.preimage_isClosed_of_isClosed hY isClosed_Icc) ?_⟩
  rintro p ⟨hp1, hp2⟩
  simp only [mem_preimage, mem_Icc] at hp2
  exact hsub ⟨hp1, by simp only [mem_preimage, mem_Ioo]; constructor <;> linarith [hp2.1, hp2.2]⟩

theorem pullback_incl_eq_zero_of_finite (h0 : CohDimTotallyDisconnected Λ) (S : Set X) (hS : S.Finite) {q : ℤ} (hq : 0 < q) (c : ConstantCohomology M X q) :
    plb (incl S) c = 0 := by
  haveI : CHaus S := CHaus.closed hS.isClosed
  haveI : Finite S := hS.to_subtype
  exact cohomology_eq_zero_of_totallyDisconnected h0 S hq _

theorem cd1 (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ) (Y : Type) [TopologicalSpace Y] [CHaus Y]
    (g : C(Y, ℝ)) (hg : ∀ a, (g ⁻¹' {a}).Finite) : CohomologicalDimLE Y Λ 1 := by
  let T := Set.range g
  haveI : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_range g.continuous)
  haveI : CHaus T := {}
  let φ : C(Y, T) := ⟨fun t => ⟨g t, t, rfl⟩, g.continuous.subtype_mk _⟩
  let ι : C(T, Fin 1 → ℝ) := ⟨fun p => fun _ => p.1, continuous_pi fun _ => continuous_subtype_val⟩
  have hι : Function.Injective ι := fun p p' hp => Subtype.ext (congrFun hp 0)
  have exists_place_above₆ : ∀ p : T, CohomologicalDimLE (φ ⁻¹' {p} : Set Y) Λ 0 := by
    intro p
    have hfin : (φ ⁻¹' {p} : Set Y).Finite :=
      (hg p.1).subset fun t ht => by
        simp only [mem_preimage, mem_singleton_iff] at ht ⊢; rw [← ht]; rfl
    haveI : CHaus (φ ⁻¹' {p} : Set Y) := CHaus.closed hfin.isClosed
    haveI : Finite (φ ⁻¹' {p} : Set Y) := hfin.to_subtype
    exact h0 _
  exact h2 T Y φ 1 0 (h1 T 1 ι hι) exists_place_above₆
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X] (Z : C(X, OnePoint ℂ))

def seg (c₀ d : ℂ) (s : ℝ) : ℂ := c₀ + (s : ℂ) * d

theorem seg_cont (c₀ d : ℂ) : Continuous (seg c₀ d) := by unfold seg; fun_prop

def SegmentPreimage (c₀ d : ℂ) : Set X := {t | ∃ s ∈ Icc (0 : ℝ) 1, Z t = ((seg c₀ d s : ℂ) : OnePoint ℂ)}

theorem isClosed_segmentPreimage (c₀ d : ℂ) : IsClosed (SegmentPreimage Z c₀ d) := by
  have : SegmentPreimage Z c₀ d = Z ⁻¹' ((fun s => ((seg c₀ d s : ℂ) : OnePoint ℂ)) '' Icc 0 1) := by
    ext t; simp only [SegmentPreimage, mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩
  rw [this]
  exact (isCompact_Icc.image (OnePoint.continuous_coe.comp (seg_cont c₀ d))).isClosed.preimage Z.continuous

theorem SegmentParametrisation.clamp (s r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |r - max 0 (min s 1)| ≤ |r - s| := by
  obtain ⟨h0, h1⟩ := hr
  rcases le_total s 0 with hs | hs
  · rw [min_eq_left (by linarith), max_eq_left hs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total s 1 with hs' | hs'
    · rw [min_eq_left hs', max_eq_right hs]
    · rw [min_eq_right hs', max_eq_right zero_le_one, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

theorem SegmentParametrisation.param (c₀ d : ℂ) (hd : d ≠ 0) (s : ℝ) : ((seg c₀ d s - c₀) / d).re = s := by
  unfold seg; rw [add_sub_cancel_left, mul_div_assoc, div_self hd, mul_one, Complex.ofReal_re]

variable {Z}

theorem SegmentParametrisation.eq_seg_of_mem_segmentPreimage {c₀ d : ℂ} (hd : d ≠ 0) (p : SegmentPreimage Z c₀ d) :
    Z p.1 = ((seg c₀ d ((fin (Z p.1) - c₀) / d).re : ℂ) : OnePoint ℂ) ∧ ((fin (Z p.1) - c₀) / d).re ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨s, hs, h⟩ := p.2
  rw [h, fin_coe, SegmentParametrisation.param c₀ d hd]; exact ⟨rfl, hs⟩

theorem g1 (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) (h0 : CohDimTotallyDisconnected Λ) (hF : ∀ w, (Z ⁻¹' {w}).Finite) {R : Set ℂ} {N : ℕ}
    (hT : LocTriv Z R N) (c₀ d : ℂ) (hR : ∀ s ∈ Icc (0 : ℝ) 1, seg c₀ d s ∉ R) (S : Set X) (hS : S = SegmentPreimage Z c₀ d)
    (η : ConstantCohomology M S 1) : η = 0 := by
  subst hS
  haveI : CHaus (SegmentPreimage Z c₀ d) := CHaus.closed (isClosed_segmentPreimage Z c₀ d)
  by_cases hd : d = 0
  · have hfin : (SegmentPreimage Z c₀ d).Finite := (hF (c₀ : OnePoint ℂ)).subset fun t ⟨s, _, h⟩ => by
      simp only [mem_preimage, mem_singleton_iff]; rw [h, seg, hd, mul_zero, add_zero]
    haveI : Finite (SegmentPreimage Z c₀ d) := hfin.to_subtype
    exact cohomology_eq_zero_of_totallyDisconnected h0 _ one_pos η
  let g : C(SegmentPreimage Z c₀ d, ℝ) := ⟨fun p => ((fin (Z p.1) - c₀) / d).re, by
    have := (fin_contOn Z (SegmentPreimage Z c₀ d) fun t ⟨s, _, h⟩ => by rw [h]; exact OnePoint.coe_ne_infty _).restrict
    exact Complex.continuous_re.comp ((this.sub continuous_const).div_const d)⟩
  have hg : ∀ p, Z p.1 = ((seg c₀ d (g p) : ℂ) : OnePoint ℂ) ∧ g p ∈ Icc (0 : ℝ) 1 := SegmentParametrisation.eq_seg_of_mem_segmentPreimage hd
  have hfs : ∀ b, ((univ : Set (SegmentPreimage Z c₀ d)) ∩ g ⁻¹' {b}).Finite := fun b =>
    ((hF ((seg c₀ d b : ℂ) : OnePoint ℂ)).preimage Subtype.val_injective.injOn).subset fun p hp => by
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at hp ⊢; rw [← hp.2]; exact (hg p).1
  have key := pullback_incl_eq_zero_of_slabGluingHypothesis (q := 0) hMV (univ : Set (SegmentPreimage Z c₀ d)) isClosed_univ g g.continuous.continuousOn η ∅
    finite_empty (fun s => by
      obtain ⟨ε₁, hε₁, hs₁⟩ := pullback_slab_eq_zero_of_slice hTA univ isClosed_univ g g.continuous.continuousOn η
        (fun b => pullback_incl_eq_zero_of_finite h0 _ (hfs b) one_pos η) s
      set s' := max 0 (min s 1)
      have hs'R : seg c₀ d s' ∉ R := hR s' ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      obtain ⟨U, hU, σ, hσc, hσz, hσu⟩ := hT _ hs'R
      obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhds_iff.1 ((seg_cont c₀ d).continuousAt.preimage_mem_nhds hU)
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u v hu hv huv => ⟨hs₁ u v (by linarith [min_le_left ε₁ ε₂])
        (by linarith [min_le_left ε₁ ε₂]), fun a hau hav _ Q hQ hQe η₀ => ?_⟩⟩
      subst hQe
      have hin : ∀ r ∈ Icc (0 : ℝ) 1, u ≤ r → r ≤ v → seg c₀ d r ∈ U := fun r hr h1 h2 => hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        refine lt_of_le_of_lt (SegmentParametrisation.clamp s r hr) ?_
        rw [abs_lt]; constructor <;> linarith [min_le_right ε₁ ε₂])
      by_cases ha : a ∈ Icc (0 : ℝ) 1
      · have hsegA : seg c₀ d a ∈ U := hin a ha hau hav
        let P := ((univ : Set (SegmentPreimage Z c₀ d)) ∩ g ⁻¹' Icc u v : Set (SegmentPreimage Z c₀ d))
        let w : C(P, U) := ⟨fun p => ⟨seg c₀ d (g p.1), hin _ (hg p.1).2 p.2.2.1 p.2.2.2⟩,
          ((seg_cont c₀ d).comp (g.continuous.comp continuous_subtype_val)).subtype_mk _⟩
        let e : C(P, X) := ⟨fun p => p.1.1, by fun_prop⟩
        have hu : ∀ p, ∃! k, σ k (w p) = e p := fun p => hσu p.1.1 (w p) (hg p.1).1
        have hk := idx_cont σ hσc w e hu
        have hFg : ∀ j, g ⟨σ j ⟨seg c₀ d a, hsegA⟩, ⟨a, ha, hσz _ _⟩⟩ = a := fun j => by
          show ((fin (Z (σ j ⟨seg c₀ d a, hsegA⟩)) - c₀) / d).re = a
          rw [hσz, fin_coe, SegmentParametrisation.param c₀ d hd]
        let F : Fin N → ((univ : Set (SegmentPreimage Z c₀ d)) ∩ g ⁻¹' {a} : Set (SegmentPreimage Z c₀ d)) := fun j =>
          ⟨⟨σ j ⟨seg c₀ d a, hsegA⟩, ⟨a, ha, hσz _ _⟩⟩, mem_univ _, hFg j⟩
        let r : C(P, ((univ : Set (SegmentPreimage Z c₀ d)) ∩ g ⁻¹' {a} : Set (SegmentPreimage Z c₀ d))) :=
          ⟨fun p => F ((hu p).exists.choose), (continuous_of_discreteTopology (f := F)).comp hk⟩
        refine ⟨plb r η₀, ?_⟩
        rw [← cohomologyPullback_comp]
        have hid : r.comp (sinc hQ) = ContinuousMap.id _ := by
          refine ContinuousMap.ext fun q => Subtype.ext (Subtype.ext ?_)
          have hq : g q.1 = a := q.2.2
          have hw : w (sinc hQ q) = ⟨seg c₀ d a, hsegA⟩ := Subtype.ext (by
            show seg c₀ d (g q.1) = seg c₀ d a; rw [hq])
          have := (hu (sinc hQ q)).exists.choose_spec
          exact (congrArg (σ (hu (sinc hQ q)).exists.choose) hw.symm).trans this
        rw [hid, cohomologyPullback_id]
      · haveI : IsEmpty ((univ : Set (SegmentPreimage Z c₀ d)) ∩ g ⁻¹' {a} : Set (SegmentPreimage Z c₀ d)) :=
          ⟨fun p => ha (by have := p.2.2; simp only [mem_preimage, mem_singleton_iff] at this; rw [← this]; exact (hg p.1).2)⟩
        exact ⟨0, by rw [hc_empty η₀, cohomologyPullback_zero]⟩)
  have : ContinuousMap.id (SegmentPreimage Z c₀ d) = (incl univ).comp ⟨fun p => ⟨p, mem_univ p⟩, by fun_prop⟩ := rfl
  rw [← cohomologyPullback_id η, this, cohomologyPullback_comp, key, cohomologyPullback_zero]
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set Complex
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X] (Z : C(X, OnePoint ℂ))

def BoxPreimage (x₀ x₁ y₀ y₁ : ℝ) : Set X := {t | ∃ w : ℂ, Z t = (w : OnePoint ℂ) ∧ w.re ∈ Icc x₀ x₁ ∧ w.im ∈ Icc y₀ y₁}

theorem isClosed_boxPreimage (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (BoxPreimage Z x₀ x₁ y₀ y₁) := by
  have : BoxPreimage Z x₀ x₁ y₀ y₁ = Z ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) := by
    ext t; simp only [BoxPreimage, mem_ofPred_eq, mem_preimage, mem_image, mem_reProdIm]
    exact ⟨fun ⟨w, h, h1, h2⟩ => ⟨w, ⟨h1, h2⟩, h.symm⟩, fun ⟨w, ⟨h1, h2⟩, h⟩ => ⟨w, h.symm, h1, h2⟩⟩
  rw [this]
  exact ((isCompact_Icc.reProdIm isCompact_Icc).image OnePoint.continuous_coe).isClosed.preimage Z.continuous

theorem seg_re (c₀ d : ℂ) (s : ℝ) : (seg c₀ d s).re = c₀.re + s * d.re := by simp [seg]
theorem seg_im (c₀ d : ℂ) (s : ℝ) : (seg c₀ d s).im = c₀.im + s * d.im := by simp [seg]

theorem BoxBoundarySegments.mem_horizontal_segment_iff (lo hi b : ℝ) (hlh : lo ≤ hi) (w : ℂ) :
    (w.re ∈ Icc lo hi ∧ w.im = b) ↔ ∃ s ∈ Icc (0 : ℝ) 1, w = seg (lo + b * I) (hi - lo) s := by
  have e1 : (lo + b * I).re = lo := by simp
  have e2 : (lo + b * I).im = b := by simp
  have e3 : ((hi : ℂ) - lo).re = hi - lo := by simp
  have e4 : ((hi : ℂ) - lo).im = 0 := by simp
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases eq_or_lt_of_le hlh with he | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ext ?_ ?_⟩
      · rw [seg_re, e1, e3]; linarith
      · rw [seg_im, e2, e4]; linarith
    · refine ⟨(w.re - lo) / (hi - lo), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
      · rw [seg_re, e1, e3, div_mul_cancel₀ _ (by linarith)]; ring
      · rw [seg_im, e2, e4]; linarith
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [seg_re, seg_im, e1, e2, e3, e4]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩

theorem BoxBoundarySegments.mem_vertical_segment_iff (lo hi a : ℝ) (hlh : lo ≤ hi) (w : ℂ) :
    (w.im ∈ Icc lo hi ∧ w.re = a) ↔ ∃ s ∈ Icc (0 : ℝ) 1, w = seg (a + lo * I) ((hi - lo) * I) s := by
  have e1 : (a + lo * I).re = a := by simp
  have e2 : (a + lo * I).im = lo := by simp
  have e3 : (((hi : ℂ) - lo) * I).re = 0 := by simp
  have e4 : (((hi : ℂ) - lo) * I).im = hi - lo := by simp
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases eq_or_lt_of_le hlh with he | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ext ?_ ?_⟩
      · rw [seg_re, e1, e3]; linarith
      · rw [seg_im, e2, e4]; linarith
    · refine ⟨(w.im - lo) / (hi - lo), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
      · rw [seg_re, e1, e3]; linarith
      · rw [seg_im, e2, e4, div_mul_cancel₀ _ (by linarith)]; ring
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [seg_re, seg_im, e1, e2, e3, e4]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩

variable {Z}

theorem BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage {x₀ x₁ y₀ y₁ : ℝ} {t : X} (ht : t ∈ BoxPreimage Z x₀ x₁ y₀ y₁) :
    Z t = ((fin (Z t) : ℂ) : OnePoint ℂ) ∧ (fin (Z t)).re ∈ Icc x₀ x₁ ∧ (fin (Z t)).im ∈ Icc y₀ y₁ := by
  obtain ⟨w, h, h1, h2⟩ := ht; rw [h, fin_coe]; exact ⟨rfl, h1, h2⟩

theorem g2 (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ)
    (hF : ∀ w, (Z ⁻¹' {w}).Finite) {R : Set ℂ} {N : ℕ} (hRf : R.Finite) (hT : LocTriv Z R N)
    (x₀ x₁ y₀ y₁ : ℝ) (c : ConstantCohomology M X 2) : plb (incl (BoxPreimage Z x₀ x₁ y₀ y₁)) c = 0 := by
  have hBc : IsClosed (BoxPreimage Z x₀ x₁ y₀ y₁) := isClosed_boxPreimage Z _ _ _ _
  have hfinB : ∀ t ∈ BoxPreimage Z x₀ x₁ y₀ y₁, Z t ≠ OnePoint.infty := fun t ht => by
    rw [(BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage ht).1]; exact OnePoint.coe_ne_infty _
  let hre : X → ℝ := fun t => (fin (Z t)).re
  let him : X → ℝ := fun t => (fin (Z t)).im
  have hreC : ContinuousOn hre (BoxPreimage Z x₀ x₁ y₀ y₁) :=
    Complex.continuous_re.comp_continuousOn (fin_contOn Z _ hfinB)
  have himC : ContinuousOn him (BoxPreimage Z x₀ x₁ y₀ y₁) :=
    Complex.continuous_im.comp_continuousOn (fin_contOn Z _ hfinB)
  have hslice : ∀ u v b, plb (incl (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v ∩ him ⁻¹' {b})) c = 0 := by
    intro u v b
    have hSc : IsClosed (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v ∩ him ⁻¹' {b}) :=
      (himC.mono inter_subset_left).preimage_isClosed_of_isClosed
        (hreC.preimage_isClosed_of_isClosed hBc isClosed_Icc) isClosed_singleton
    haveI : CHaus (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v ∩ him ⁻¹' {b} : Set X) := CHaus.closed hSc
    have hcd := cd1 (Λ := Λ) h0 h1 h2 (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v ∩ him ⁻¹' {b} : Set X)
      ⟨fun p => hre p.1, (hreC.mono fun t ht => ht.1.1).restrict⟩ (fun a => by
        refine ((hF (((a : ℂ) + b * I : ℂ) : OnePoint ℂ)).preimage Subtype.val_injective.injOn).subset ?_
        intro p hp
        simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk] at hp ⊢
        rw [(BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage p.2.1.1).1]
        congr 1
        have hpa : (fin (Z p.1)).re = a := hp
        have hpb : (fin (Z p.1)).im = b := p.2.2
        exact Complex.ext (by simp [hpa]) (by simp [hpb]))
    exact @Subsingleton.elim _ (hcd _ 2 (by norm_num)) _ 0
  have hinner : ∀ u v, plb (incl (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v)) c = 0 := by
    intro u v
    have hYc : IsClosed (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v) := hreC.preimage_isClosed_of_isClosed hBc isClosed_Icc
    refine pullback_incl_eq_zero_of_slabGluingHypothesis (q := 1) hMV _ hYc him (himC.mono inter_subset_left) c (Complex.im '' R) (hRf.image _)
      (fun s => ?_)
    obtain ⟨ε, hε, hs⟩ := pullback_slab_eq_zero_of_slice hTA _ hYc him (himC.mono inter_subset_left) c (hslice u v) s
    refine ⟨ε, hε, fun u' v' hu' hv' _ => ⟨hs u' v' hu' hv', fun b _ _ hb S hS hSe η => ⟨0, ?_⟩⟩⟩
    rw [cohomologyPullback_zero]
    subst hSe
    by_cases hne : max u x₀ ≤ min v x₁ ∧ b ∈ Icc y₀ y₁
    · refine g1 hMV hTA h0 hF hT (((max u x₀ : ℝ) : ℂ) + b * I) (((min v x₁ : ℝ) : ℂ) - ((max u x₀ : ℝ) : ℂ)) (fun s hs hmem => hb
        ⟨_, hmem, ((BoxBoundarySegments.mem_horizontal_segment_iff (max u x₀) (min v x₁) b hne.1 _).2 ⟨s, hs, rfl⟩).2⟩) _ ?_ η
      ext t; constructor
      · rintro ⟨⟨htB, htuv⟩, htb⟩
        obtain ⟨hz, hr, _⟩ := BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage htB
        have htuv' : (fin (Z t)).re ∈ Icc u v := htuv
        have htb' : (fin (Z t)).im = b := htb
        obtain ⟨s, hs, hw⟩ := (BoxBoundarySegments.mem_horizontal_segment_iff (max u x₀) (min v x₁) b hne.1 (fin (Z t))).1
          ⟨⟨max_le htuv'.1 hr.1, le_min htuv'.2 hr.2⟩, htb'⟩
        exact ⟨s, hs, by rw [hz, hw]⟩
      · rintro ⟨s, hs, hz⟩
        have hw := (BoxBoundarySegments.mem_horizontal_segment_iff (max u x₀) (min v x₁) b hne.1 _).2 ⟨s, hs, rfl⟩
        have hf : fin (Z t) = seg (((max u x₀ : ℝ) : ℂ) + b * I) (((min v x₁ : ℝ) : ℂ) - ((max u x₀ : ℝ) : ℂ)) s := by
          rw [hz, fin_coe]
        refine ⟨⟨⟨_, hz, ⟨le_trans (le_max_right _ _) hw.1.1, le_trans hw.1.2 (min_le_right _ _)⟩,
          by rw [hw.2]; exact hne.2⟩, ?_⟩, ?_⟩
        · show (fin (Z t)).re ∈ Icc u v
          rw [hf]; exact ⟨le_trans (le_max_left _ _) hw.1.1, le_trans hw.1.2 (min_le_left _ _)⟩
        · show (fin (Z t)).im = b
          rw [hf]; exact hw.2
    · haveI : IsEmpty (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' Icc u v ∩ him ⁻¹' {b} : Set X) := ⟨fun p => hne (by
        obtain ⟨⟨htB, htuv⟩, htb⟩ := p.2
        obtain ⟨_, hr, hi'⟩ := BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage htB
        have htuv' : (fin (Z p.1)).re ∈ Icc u v := htuv
        have htb' : (fin (Z p.1)).im = b := htb
        exact ⟨le_trans (max_le htuv'.1 hr.1) (le_min htuv'.2 hr.2), by rw [← htb']; exact hi'⟩)⟩
      exact hc_empty η
  refine pullback_incl_eq_zero_of_slabGluingHypothesis (q := 1) hMV _ hBc hre hreC c (Complex.re '' R) (hRf.image _)
    (fun s => ⟨1, one_pos, fun u v _ _ _ => ⟨hinner u v, fun a _ _ ha S hS hSe η => ⟨0, ?_⟩⟩⟩)
  rw [cohomologyPullback_zero]
  subst hSe
  by_cases hne : y₀ ≤ y₁ ∧ a ∈ Icc x₀ x₁
  · refine g1 hMV hTA h0 hF hT ((a : ℂ) + y₀ * I) (((y₁ : ℂ) - y₀) * I) (fun s hs hmem => ha
      ⟨_, hmem, ((BoxBoundarySegments.mem_vertical_segment_iff y₀ y₁ a hne.1 _).2 ⟨s, hs, rfl⟩).2⟩) _ ?_ η
    ext t; constructor
    · rintro ⟨htB, hta⟩
      obtain ⟨hz, _, hi'⟩ := BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage htB
      obtain ⟨s, hs, hw⟩ := (BoxBoundarySegments.mem_vertical_segment_iff y₀ y₁ a hne.1 (fin (Z t))).1 ⟨hi', hta⟩
      exact ⟨s, hs, by rw [hz, hw]⟩
    · rintro ⟨s, hs, hz⟩
      have hw := (BoxBoundarySegments.mem_vertical_segment_iff y₀ y₁ a hne.1 _).2 ⟨s, hs, rfl⟩
      have hf : fin (Z t) = seg ((a : ℂ) + y₀ * I) (((y₁ : ℂ) - y₀) * I) s := by rw [hz, fin_coe]
      refine ⟨⟨_, hz, by rw [hw.2]; exact hne.2, hw.1⟩, ?_⟩
      show (fin (Z t)).re = a; rw [hf]; exact hw.2
  · haveI : IsEmpty (BoxPreimage Z x₀ x₁ y₀ y₁ ∩ hre ⁻¹' {a} : Set X) := ⟨fun p => hne (by
      obtain ⟨htB, hta⟩ := p.2
      obtain ⟨_, hr, hi'⟩ := BoxBoundarySegments.fin_mem_box_of_mem_boxPreimage htB
      have hta' : (fin (Z p.1)).re = a := hta
      exact ⟨le_trans hi'.1 hi'.2, by rw [← hta']; exact hr⟩)⟩
    exact hc_empty η
end UniformisedCohomology
end
end
section
open Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]

theorem MobiusCoordinate.ne (z₀ : ℂ) : zc K - algebraMap ℂ K z₀ ≠ 0 := by
  rw [sub_ne_zero, zc, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) K]
  intro h
  have h' := (algebraMap (RatFunc ℂ) K).injective h
  have hC : algebraMap ℂ (RatFunc ℂ) z₀ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z₀) := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ), Polynomial.algebraMap_eq]
  rw [← RatFunc.algebraMap_X, hC] at h'
  exact Polynomial.X_ne_C z₀ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) h')

def zeta (z₀ : ℂ) : C(Pl K, OnePoint ℂ) :=
  ⟨fun t => t.val (zc K - algebraMap ℂ K z₀)⁻¹, (continuous_apply _).comp continuous_subtype_val⟩

theorem zeta_eq (z₀ : ℂ) (t : Pl K) : zeta z₀ t = mobiusInversion z₀ t.z := place_val_inv_sub_eq_mobius t _ z₀ (MobiusCoordinate.ne z₀)

theorem zeta_fin (hZ : ∀ c : OnePoint ℂ, {t : Pl K | t.z = c}.Finite) (z₀ : ℂ) (v : OnePoint ℂ) :
    ((zeta z₀ : Pl K → OnePoint ℂ) ⁻¹' {v}).Finite := by
  have : ((zeta z₀ : Pl K → OnePoint ℂ) ⁻¹' {v}) = (fun t : Pl K => t.z) ⁻¹' (mobiusInversion z₀ ⁻¹' {v}) := by
    ext t; simp only [mem_preimage, mem_singleton_iff, zeta_eq]
  rw [this]
  exact (Set.subsingleton_singleton.preimage (mobius_injective z₀)).finite.preimage' fun w _ => hZ w

theorem MobiusCoordinate.mobius_add_inv (z₀ u : ℂ) (hu : u ≠ 0) : mobiusInversion z₀ ((z₀ + u⁻¹ : ℂ) : OnePoint ℂ) = (u : OnePoint ℂ) := by
  show sphereInv ((z₀ + u⁻¹ - z₀ : ℂ) : OnePoint ℂ) = _
  rw [add_sub_cancel_left]
  show (if u⁻¹ = 0 then OnePoint.infty else ((u⁻¹⁻¹ : ℂ) : OnePoint ℂ)) = _
  rw [if_neg (inv_ne_zero hu), inv_inv]

theorem zeta_triv (z₀ : ℂ) (R : Set ℂ) (N : ℕ) (hT : LocTriv (fun t : Pl K => t.z) R N) :
    LocTriv (zeta (K := K) z₀) ({0} ∪ (fun r => (r - z₀)⁻¹) '' R) N := by
  intro c hc
  have hc0 : c ≠ 0 := fun h => hc (Or.inl h)
  have hc' : z₀ + c⁻¹ ∉ R := fun h => hc (Or.inr ⟨_, h, by show (z₀ + c⁻¹ - z₀)⁻¹ = c; rw [add_sub_cancel_left, inv_inv]⟩)
  obtain ⟨U', hU', σ, hσc, hσz, hσu⟩ := hT _ hc'
  have hg : ContinuousAt (fun u : ℂ => z₀ + u⁻¹) c := continuousAt_const.add (continuousAt_inv₀ hc0)
  let U : Set ℂ := {u | u ≠ 0 ∧ z₀ + u⁻¹ ∈ U'}
  have hU : U ∈ nhds c := Filter.inter_mem (isOpen_ne.mem_nhds hc0) (hg.preimage_mem_nhds hU')
  let e : U → U' := fun u => ⟨z₀ + (u : ℂ)⁻¹, u.2.2⟩
  have he : Continuous e :=
    (continuous_const.add (continuous_subtype_val.inv₀ fun u => u.2.1)).subtype_mk _
  refine ⟨U, hU, fun k u => σ k (e u), fun k => (hσc k).comp he, fun k u => ?_, fun t u ht => ?_⟩
  · show zeta z₀ (σ k (e u)) = _
    rw [zeta_eq, show (σ k (e u)).z = ((e u : ℂ) : OnePoint ℂ) from hσz k (e u)]; exact MobiusCoordinate.mobius_add_inv z₀ u u.2.1
  · have : t.z = (((e u : ℂ)) : OnePoint ℂ) := by
      apply mobius_injective z₀; rw [← zeta_eq, ht]; exact (MobiusCoordinate.mobius_add_inv z₀ u u.2.1).symm
    exact hσu t (e u) this
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}

variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] in
def coordinateMap : C(Pl K, OnePoint ℂ) := ⟨fun t => t.z, (continuous_apply _).comp continuous_subtype_val⟩

theorem pow_infty {K' : Type} [Field K'] [Algebra ℂ K'] (t : Pl K') (a : K') (ha : a ≠ 0)
    (h : t.val a = OnePoint.infty) (m : ℕ) (hm : 0 < m) : t.val (a ^ m) = OnePoint.infty := by
  have h1 : t.val a⁻¹ = ((0 : ℂ) : OnePoint ℂ) := by
    show t.1 a⁻¹ = _; rw [t.2.inv a ha, show t.1 a = OnePoint.infty from h]; rfl
  have h2 := place_val_pow₂ t a⁻¹ 0 h1 m
  rw [zero_pow hm.ne'] at h2
  have h3 := t.2.inv (a⁻¹ ^ m) (pow_ne_zero _ (inv_ne_zero ha))
  have he : (a⁻¹ ^ m)⁻¹ = a ^ m := by rw [inv_pow, inv_inv]
  rw [he] at h3
  show t.1 (a ^ m) = _
  rw [h3]; unfold Pl.val at h2; rw [h2]
  show (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = _
  rw [if_pos rfl]

theorem CircleParametrisation.circ_cont {Y : Type} [TopologicalSpace Y] (g : Y → ℂ) (hg : Continuous g) (h : ∀ y, ‖g y‖ = 1) :
    Continuous fun y => (⟨g y, mem_sphere_zero_iff_norm.2 (h y)⟩ : Circle) :=
  hg.subtype_mk _

section
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]

theorem CircleParametrisation.norm_circ (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (v : Circle) : ‖(z₀ + r * (v : ℂ)) - z₀‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem coverKill (n : ℕ) (hCK : CircleKill Λ n) {m : ℕ} (hnm : n ∣ m) (hm : 0 < m) [CHaus (Pl K)] (z₀ : ℂ)
    {N : ℕ} {U' : Set ℂ} (σ : Fin N → U' → Pl K) (hσc : ∀ k, Continuous (σ k))
    (hσz : ∀ k u, (σ k u).z = ((u : ℂ) : OnePoint ℂ))
    (hσu : ∀ (t : Pl K) (u : U'), t.z = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t)
    (r : ℝ) (hr : 0 < r) (hrU : Metric.closedBall z₀ r ⊆ U')
    {K' : Type} [Field K'] [Algebra ℂ K'] (f : K →ₐ[ℂ] K') (w' : K') (hw : w' ^ m = f (zc K - algebraMap ℂ K z₀))
    (η : ConstantCohomology M (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r : Set (Pl K)) 1) :
    plb (restrictToPreimage₂ ⟨plMap f, plMap_cont f⟩ (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r)) η = 0 := by
  have hmemU : ∀ v : Circle, z₀ + r * (v : ℂ) ∈ U' := fun v =>
    hrU (by rw [Metric.mem_closedBall, dist_eq_norm, CircleParametrisation.norm_circ z₀ r hr v])
  have hmemS : ∀ k (v : Circle), σ k ⟨z₀ + r * v, hmemU v⟩ ∈ (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) := fun k v =>
    ⟨Or.inr ⟨_, hσz k _, (CircleParametrisation.norm_circ z₀ r hr v).ge⟩, ⟨_, hσz k _, (CircleParametrisation.norm_circ z₀ r hr v).le⟩⟩
  let Γ : C(Fin N × Circle, (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r : Set (Pl K))) :=
    ⟨fun p => ⟨σ p.1 ⟨z₀ + r * p.2, hmemU p.2⟩, hmemS p.1 p.2⟩, by
      refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun k => ?_) _
      exact (hσc k).comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩
  let φ : C(Pl K', Pl K) := ⟨plMap f, plMap_cont f⟩
  have hne0 : zc K - algebraMap ℂ K z₀ ≠ 0 := MobiusCoordinate.ne z₀
  have hw0 : w' ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hw; exact hne0 ((f : K →+* K').injective (by rw [map_zero]; exact hw.symm))
  have hW : ∀ t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')), ∃ w₁ ω : ℂ,
      (φ t.1).z = (w₁ : OnePoint ℂ) ∧ ‖w₁ - z₀‖ = r ∧ t.1.val w' = (ω : OnePoint ℂ) ∧ ω ^ m = w₁ - z₀ := by
    intro t
    obtain ⟨w₁, hz, hn⟩ := out_inter (coordinateMap K) z₀ r (φ t.1) t.2
    have hz' : (φ t.1).z = (w₁ : OnePoint ℂ) := hz
    have hv : t.1.val (w' ^ m) = ((w₁ - z₀ : ℂ) : OnePoint ℂ) := by
      rw [hw]
      show (φ t.1).val (zc K - algebraMap ℂ K z₀) = _
      rw [place_val_sub_const]
      show ((φ t.1).z).elim _ _ = _
      rw [hz']; rfl
    have hfin : t.1.val w' ≠ OnePoint.infty := fun h => by
      rw [pow_infty _ _ hw0 h m hm] at hv; exact OnePoint.coe_ne_infty _ hv.symm
    obtain ⟨ω, hω⟩ := OnePoint.ne_infty_iff_exists.1 hfin
    refine ⟨w₁, ω, hz', hn, hω.symm, ?_⟩
    have := place_val_pow₂ t.1 w' ω hω.symm m
    rw [hv] at this; exact (OnePoint.coe_injective this).symm
  have hW' : ∀ t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')),
      (φ t.1).z = ((fin (φ t.1).z : ℂ) : OnePoint ℂ) ∧ ‖fin (φ t.1).z - z₀‖ = r ∧
      t.1.val w' = ((fin (t.1.val w') : ℂ) : OnePoint ℂ) ∧ fin (t.1.val w') ^ m = fin (φ t.1).z - z₀ := by
    intro t
    obtain ⟨w₁, ω, h1, h2, h3, h4⟩ := hW t
    rw [h1, h3, fin_coe, fin_coe]; exact ⟨rfl, h2, rfl, h4⟩
  set ρ := r ^ (1 / (m : ℝ)) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hr _
  have hρm : ρ ^ m = r := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hnorm : ∀ t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')), ‖fin (t.1.val w')‖ = ρ := by
    intro t
    refine (pow_left_inj₀ (norm_nonneg _) hρ.le hm.ne').1 ?_
    rw [← norm_pow, (hW' t).2.2.2, (hW' t).2.1, hρm]
  have cw₁ : Continuous fun t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')) => fin (φ t.1).z :=
    (fin_contOn ((coordinateMap K).comp φ) _ fun t ht => by
      show (φ t).z ≠ OnePoint.infty
      rw [(hW' ⟨t, ht⟩).1]; exact OnePoint.coe_ne_infty _).restrict
  have cω : Continuous fun t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')) => fin (t.1.val w') :=
    (fin_contOn ⟨fun t : Pl K' => t.val w', (continuous_apply w').comp continuous_subtype_val⟩ _ fun t ht => by
      show t.val w' ≠ OnePoint.infty
      rw [(hW' ⟨t, ht⟩).2.2.1]; exact OnePoint.coe_ne_infty _).restrict
  let wU : C((φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')), U') :=
    ⟨fun t => ⟨fin (φ t.1).z, hrU (by rw [Metric.mem_closedBall, dist_eq_norm, (hW' t).2.1])⟩, cw₁.subtype_mk _⟩
  let e : C((φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')), Pl K) :=
    ⟨fun t => φ t.1, φ.continuous.comp continuous_subtype_val⟩
  have hu : ∀ t, ∃! k, σ k (wU t) = e t := fun t => hσu (φ t.1) (wU t) (hW' t).1
  have hk := idx_cont σ hσc wU e hu
  let Θ : C((φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')), Fin N × Circle) :=
    ⟨fun t => ((hu t).exists.choose, ⟨fin (t.1.val w') / ρ, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm t, div_self hρ.ne'])⟩),
      hk.prodMk (CircleParametrisation.circ_cont (fun t : (φ ⁻¹' (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) : Set (Pl K')) => fin (t.1.val w') / (ρ : ℂ)) (cω.div_const _) fun t => by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm t, div_self hρ.ne'])⟩
  have hfac : restrictToPreimage₂ φ (Out (coordinateMap K) z₀ r ∩ ClosedDiscPreimage (coordinateMap K) z₀ r) = Γ.comp ((circlesPowerMap N m).comp Θ) := by
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    have hpt : z₀ + r * (((⟨fin (t.1.val w') / ρ, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm t, div_self hρ.ne'])⟩ : Circle) ^ m :
        Circle) : ℂ) = fin (φ t.1).z := by
      show z₀ + r * (fin (t.1.val w') / ρ) ^ m = _
      rw [div_pow, (hW' t).2.2.2, ← Complex.ofReal_pow, hρm]
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp; ring
    exact ((congrArg (σ (hu t).exists.choose) (Subtype.ext hpt)).trans (hu t).exists.choose_spec).symm
  rw [hfac, cohomologyPullback_comp, cohomologyPullback_comp, hCK M N m hnm, cohomologyPullback_zero]
end
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}

theorem BoxExterior.out_subset_boxPreimage {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) : Out (coordinateMap K) z₀ r ⊆ BoxPreimage (zeta z₀) (-(1 / r)) (1 / r) (-(1 / r)) (1 / r) := by
  have hb : ∀ u : ℂ, ‖u‖ ≤ 1 / r → u.re ∈ Icc (-(1 / r)) (1 / r) ∧ u.im ∈ Icc (-(1 / r)) (1 / r) := fun u hu =>
    ⟨abs_le.1 (le_trans (Complex.abs_re_le_norm u) hu), abs_le.1 (le_trans (Complex.abs_im_le_norm u) hu)⟩
  rintro t (h | ⟨w, hw, hr'⟩)
  · refine ⟨0, ?_, hb 0 (by rw [norm_zero]; positivity)⟩
    rw [zeta_eq, show t.z = OnePoint.infty from h]; rfl
  · have hne : w - z₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hr'; linarith
    refine ⟨(w - z₀)⁻¹, ?_, hb _ ?_⟩
    · rw [zeta_eq, show t.z = (w : OnePoint ℂ) from hw]
      show (if w - z₀ = 0 then OnePoint.infty else (((w - z₀)⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [if_neg hne]
    · rw [norm_inv, one_div]; exact inv_anti₀ hr hr'

theorem BoxExterior.fl (n : ℕ) [Tor Λ n] (hC : PlacesCompactHausdorff) (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ)
    (h2 : CohDimFibreBound Λ) (hCK : CircleKill Λ n)
    (hCov : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StCov K)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K)
    {L : Type} [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]
    [Algebra.IsAlgebraic (RatFunc ℂ) L] [IsAlgClosed L] (E : Lvl L) (c : ConstantCohomology M (Pl E.1) 2) :
    ∃ (E' : Lvl L) (h : E ≤ E'), plb (lρ E E' h) c = 0 := by
  haveI := hC E.1
  obtain ⟨R, hsec, -⟩ := hCov E.1
  have hT : LocTriv (fun t : Pl E.1 => t.z) (R : Set ℂ) (Module.finrank (RatFunc ℂ) E.1) := fun c hc => hsec c hc
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset R
  obtain ⟨U', hU', σ, hσc, hσz, hσu⟩ := hT z₀ hz₀
  have exists_place_above₆ : ((coordinateMap E.1 : Pl E.1 → OnePoint ℂ) ⁻¹' {(z₀ : OnePoint ℂ)}).Finite := (hZ E.1).2 _
  obtain ⟨O, hO, hfO, hOP⟩ := near hTA _ exists_place_above₆.isClosed c (pullback_incl_eq_zero_of_finite h0 _ exists_place_above₆ (by norm_num) c)
  obtain ⟨r₁, hr₁, hr₁O⟩ := exists_closedDisc_preimage_subset (coordinateMap E.1) z₀ O hO hfO
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.mem_nhds_iff.1 hU'
  set r := min r₁ (r₂ / 2) with hrdef
  have hr : 0 < r := lt_min hr₁ (by positivity)
  have hrU : Metric.closedBall z₀ r ⊆ U' := fun x hx => hr₂U (by
    rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith [min_le_right r₁ (r₂ / 2)])
  have hcB : plb (incl (ClosedDiscPreimage (coordinateMap E.1) z₀ r)) c = 0 :=
    hOP _ (isClosed_closedDiscPreimage _ _ _) fun t ⟨w, hw, hwr⟩ => hr₁O t ⟨w, hw, le_trans hwr (min_le_left _ _)⟩
  have hcA : plb (incl (Out (coordinateMap E.1) z₀ r)) c = 0 :=
    pullback_incl_eq_zero_of_subset (BoxExterior.out_subset_boxPreimage z₀ r hr) c (g2 hMV hTA h0 h1 h2 (zeta_fin (hZ E.1).2 z₀)
      (((Set.finite_singleton (0 : ℂ)).union (R.finite_toSet.image _))) (zeta_triv z₀ _ _ hT) _ _ _ _ c)
  have hn : 0 < n := Nat.pos_of_ne_zero (Tor.ne (Λ := Λ))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc ℂ) L RatFunc.X - algebraMap ℂ L z₀) hn
  let E' : Lvl L := ⟨E.1 ⊔ (lvl1 w).1, inferInstance⟩
  have h : E ≤ E' := show E.1 ≤ E.1 ⊔ (lvl1 w).1 from le_sup_left
  haveI := hC E'.1
  let w' : E'.1 := ⟨w, (show (lvl1 w).1 ≤ E'.1 from le_sup_right) (mem_lvl1 w)⟩
  have hw' : w' ^ n = ((IntermediateField.inclusion h).restrictScalars ℂ) (zc E.1 - algebraMap ℂ E.1 z₀) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hw
  refine ⟨E', h, mvCov hMV _ _ (out_closed _ _ _) (isClosed_closedDiscPreimage _ _ _) (out_union _ _ _) 1 c hcA hcB (lρ E E' h)
    fun η => coverKill n hCK (dvd_refl n) hn z₀ σ hσc hσz hσu r hr hrU _ w' hw' η⟩
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false

theorem placeSpaceHTwoVanishing_holds (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous) (hCO : InverseLimitContinuity Λ)
    (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ) (hH1c : ConstantCoeffHOne Λ)
    (hCov : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StCov K)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K) : PlaceSpaceHTwoVanishing Λ n := by
  intro L _ _ hL M
  obtain ⟨_, _, _⟩ := fnFld_alg L hL
  haveI : IsAlgClosed L := hL.1
  haveI := hC L
  haveI : ∀ E : Lvl L, CHaus (Pl E.1) := fun E => hC E.1
  have key : ∀ c : ConstantCohomology M (Pl L) 2, c = 0 := by
    intro c
    obtain ⟨E, c', hc'⟩ := hCO (Pl L) (Lvl L) (fun E => Pl E.1) (lπ hR) (fun E E' h => lρ E E' h)
      (lπ_surj hR) (fun E E' h => lρ_comp hR E E' h) (fun t t' h => lπ_sep hR t t' h) M 2 c
    obtain ⟨E', h, hE'⟩ := BoxExterior.fl n hC hMV hTA h0 h1 h2 (circleKill Λ n hH1c) hCov hZ E c'
    have hc'' : plb (lπ hR E) c' = c := hc'
    rw [← hc'', ← lρ_comp hR E E' h, cohomologyPullback_comp, hE', cohomologyPullback_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem stTopo (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous) (hCO : InverseLimitContinuity Λ)
    (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) (hH0 : ConstantCoeffHZero Λ) (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ) (hH1c : ConstantCoeffHOne Λ)
    (hCov : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StCov K)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K)
    (hK : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StConnK K) (hH1L : PlaceSpaceHOneVanishing Λ n) : PlaceSpaceAcyclic Λ n :=
  placeSpaceAcyclic_of Λ n hC hH0 (stConnL hC hR hK) (placeSpaceCohDimTwo_of_cohDim Λ hC hR hZ h0 h1 h2) hH1L
    (placeSpaceHTwoVanishing_holds Λ n hC hR hCO hMV hTA h0 h1 h2 hH1c hCov hZ)
end UniformisedCohomology
end
end
