import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem eq_self_of_fibrewise_of_fixed {E Y : Type} [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] {f : E → Y}
    (hl : ∀ x, ∃ U ∈ 𝓝 x, Set.InjOn f U) {φ : E → E} (hc : Continuous φ) (hf : ∀ x, f (φ x) = f x)
    {a : E} (ha : φ a = a) (x : E) : φ x = x := by
  have h : IsClopen {x | φ x = x} := by
    refine ⟨isClosed_eq hc continuous_id, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    obtain ⟨U, hU, hi⟩ := hl y
    have hy' : φ y = y := hy
    have h2 : φ ⁻¹' U ∈ 𝓝 y := hc.continuousAt.preimage_mem_nhds (by rwa [hy'])
    filter_upwards [hU, h2] with z h1 h2 using hi h2 h1 (hf z)
  have := h.eq_univ ⟨a, ha⟩
  exact (Set.eq_univ_iff_forall.1 this) x

theorem isCoveringMap_of_fibres_transitive {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [T2Space E]
    [PreconnectedSpace E] {f : E → Y} (hc : Continuous f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) (hl : ∀ x, ∃ U ∈ 𝓝 x, Set.InjOn f U)
    (ht : ∀ x y, f x = f y → ∃ φ : E → E, Continuous φ ∧ (∀ z, f (φ z) = f z) ∧ φ x = y) :
    IsCoveringMap f := by
  let S : Subgroup (Equiv.Perm E) :=
    { carrier := {φ | Continuous φ ∧ Continuous φ.symm ∧ ∀ z, f (φ z) = f z}
      one_mem' := ⟨continuous_id, continuous_id, fun _ => rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨ha.1.comp hb.1, hb.2.1.comp ha.2.1,
        fun z => (ha.2.2 (b z)).trans (hb.2.2 z)⟩
      inv_mem' := fun {a} ha => ⟨ha.2.1, ha.1, fun z => by
        have := ha.2.2 (a.symm z)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm⟩ }
  have : IsQuotientCoveringMap f S :=
    { toIsQuotientMap := ho.isQuotientMap hc hs
      continuous_const_smul := fun g => g.2.1
      apply_eq_iff_mem_orbit := by
        intro x y
        constructor
        · intro h
          obtain ⟨φ, c1, f1, e1⟩ := ht x y h
          obtain ⟨ψ, c2, f2, e2⟩ := ht y x h.symm
          refine ⟨⟨⟨ψ, φ, ?_, ?_⟩, c2, c1, f2⟩, e2⟩
          · exact eq_self_of_fibrewise_of_fixed hl (c1.comp c2) (fun z => (f1 _).trans (f2 z)) (a := y)
              (by simp [e1, e2])
          · exact eq_self_of_fibrewise_of_fixed hl (c2.comp c1) (fun z => (f2 _).trans (f1 z)) (a := x)
              (by simp [e1, e2])
        · rintro ⟨g, rfl⟩
          exact g.2.2.2 y
      disjoint := by
        intro e
        obtain ⟨U, hU, hi⟩ := hl e
        refine ⟨U, hU, ?_⟩
        rintro g ⟨_, ⟨u, hu, rfl⟩, hu'⟩
        exact Subtype.ext (Equiv.ext (eq_self_of_fibrewise_of_fixed hl g.2.1 g.2.2.2 (hi hu' hu (g.2.2.2 u)))) }
  exact this.isCoveringMap

theorem lat_add₂ {n : ℤ} {v w : V} (h : Lat n v) (h' : Lat n w) : Lat n (v + w) := fun k => by
  obtain ⟨a, ha⟩ := h k
  obtain ⟨b, hb⟩ := h' k
  exact ⟨a + b, by simp [ha, hb, mul_add]⟩

theorem lat_neg₂ {n : ℤ} {v : V} (h : Lat n v) : Lat n (-v) := fun k => by
  obtain ⟨a, ha⟩ := h k
  exact ⟨-a, by simp [ha]⟩

theorem isClosed_setOf_lat (n : ℤ) : IsClosed {v : V | Lat n v} := by
  have h : IsClosed (((↑) : ℤ → ℝ) '' Set.range (fun m : ℤ => n * m)) :=
    Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have : {v : V | Lat n v} = ⋂ k, (fun v : V => v k) ⁻¹'
      (((↑) : ℤ → ℝ) '' Set.range (fun m : ℤ => n * m)) := by
    ext v
    simp only [Lat, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_image,
      Set.mem_range, exists_exists_eq_and]
    simp only [eq_comm]
  rw [this]
  exact isClosed_iInter fun k => h.preimage (continuous_apply k)

theorem eventually_not_lat {α : Type} {l : Filter α} {f : α → V} {v : V} {n : ℤ} (h : Tendsto f l (𝓝 v))
    (hv : ¬ Lat n v) : ∀ᶠ a in l, ¬ Lat n (f a) :=
  h.eventually ((isClosed_setOf_lat n).isOpen_compl.mem_nhds hv)

theorem exists_mem_Icc_lat_two_sub (v : V) : ∃ w ∈ Set.Icc (0 : V) 2, Lat 2 (v - w) := by
  refine ⟨fun k => 2 * Int.fract (v k / 2), ⟨fun k => ?_, fun k => ?_⟩, fun k => ⟨⌊v k / 2⌋, ?_⟩⟩
  · have := Int.fract_nonneg (v k / 2)
    simp only [Pi.zero_apply]; linarith
  · have := Int.fract_lt_one (v k / 2)
    show _ ≤ (2 : ℝ)
    linarith
  · have := Int.floor_add_fract (v k / 2)
    simp only [Pi.sub_apply]; push_cast; linarith

theorem continuousAt_pillowcase_of_not_pole {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (τ : ℍ) {v : V} (hv : ¬ Pole v) :
    ContinuousAt (fun x : ℍ × V => W x.1 x.2) (τ, v) :=
  hA.cont.continuousAt (eventually_not_lat (continuous_snd.sub continuous_const).continuousAt hv)

theorem eventually_exists_pillowcase_eq {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (τ : ℍ) {v : V} (hv : ¬ Pole v) {S : Set V}
    (hS : S ∈ 𝓝 v) : ∀ᶠ p : ℍ × ℂ in 𝓝 (τ, W τ v), ∃ u ∈ S, W p.1 u = p.2 := by
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨p, hp, hn⟩ := exists_seq_forall_of_frequently hc
  have h1 : ∀ n, ∃ w ∈ Set.Icc (0 : V) 2, ¬ Pole w ∧ W (p n).1 w = (p n).2 := fun n => by
    obtain ⟨a, ha, e⟩ := hA.surj (p n).1 (p n).2
    obtain ⟨w, hw, hl⟩ := exists_mem_Icc_lat_two_sub a
    have hw' : ¬ Pole w := fun h => ha (by
      have := lat_add₂ hl h
      rwa [sub_add_sub_cancel] at this)
    exact ⟨w, hw, hw', ((hA.eq_iff _ _ _ ha hw').2 (Or.inl hl)).symm.trans e⟩
  choose w hw hw' e using h1
  obtain ⟨a, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hw
  have hq := hp.comp hφ.tendsto_atTop
  have t1 : Tendsto (fun n => ((p (φ n)).1, w (φ n))) atTop (𝓝 (τ, a)) :=
    ((continuous_fst.tendsto _).comp hq).prodMk_nhds ht
  have t2 : Tendsto (fun n => W (p (φ n)).1 (w (φ n))) atTop (𝓝 (W τ v)) := by
    simp only [e]
    exact (continuous_snd.tendsto _).comp hq
  by_cases ha : Pole a
  · have t3 := (hA.inf τ a ha).comp (tendsto_nhdsWithin_iff.2 ⟨t1, Eventually.of_forall fun n => hw' _⟩)
    exact t2.not_tendsto (disjoint_nhds_cocompact _) t3
  have t3 := (continuousAt_pillowcase_of_not_pole hA τ ha).tendsto.comp t1
  have e3 : W τ v = W τ a := tendsto_nhds_unique t2 t3
  have key : ∀ u : ℕ → V, Tendsto u atTop (𝓝 v) →
      (∀ n, Lat 2 (u n - w (φ n)) ∨ Lat 2 (u n + w (φ n))) → False := fun u hu hl => by
    obtain ⟨n, h1, h2⟩ := ((hu.eventually hS).and (eventually_not_lat (hu.sub_const _) hv)).exists
    exact hn (φ n) ⟨u n, h1, ((hA.eq_iff _ _ _ h2 (hw' _)).2 (hl n)).trans (e _)⟩
  rcases (hA.eq_iff τ v a hv ha).1 e3 with h | h
  · refine key (fun n => (v - a) + w (φ n)) ?_ fun n => Or.inl (by simpa using h)
    simpa using ht.const_add (v - a)
  · refine key (fun n => (v + a) - w (φ n)) ?_ fun n => Or.inr (by simpa using h)
    simpa using ht.const_sub (v + a)

end PadicSections.GrothendieckTeichmullerTheory.R
