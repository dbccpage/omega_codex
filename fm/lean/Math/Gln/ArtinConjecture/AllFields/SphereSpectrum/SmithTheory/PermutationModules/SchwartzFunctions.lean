import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
open Function Topology TopologicalSpace ArtinAllFields.Cx.Ind
open scoped Classical
variable {R Z Z₀ : Type} [CommRing R] [TopologicalSpace Z] [TopologicalSpace Z₀]

variable (Z) in
theorem countable_compactOpen [SecondCountableTopology Z] : {V : Set Z | IsCompact V ∧ IsOpen V}.Countable := by
  have := (countable_countableBasis Z).to_subtype
  refine (Set.countable_range fun s : Finset (countableBasis Z) => ⋃₀ (Subtype.val '' (s : Set (countableBasis Z)))).mono fun V h => ?_
  obtain ⟨s, hs⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _ (isBasis_countableBasis Z) V h.1 h.2
  exact ⟨s, hs.symm⟩

variable (R) in
theorem schwartz_free_inducedCoefficientModule [SecondCountableTopology Z] [T2Space Z] {D : Type} {lat : Z → D} (lc : IsLocallyConstant lat)
    (cpt : ∀ x, IsCompact {z | lat z = x}) : Module.Free R (OrientedSphereDiagram.schwartzFunctions₃ R Z) := by
  obtain ⟨V, hV⟩ := (countable_compactOpen Z).exists_eq_range ⟨∅, by simp⟩
  let q (n : ℕ) (z : Z) : D × Finset ℕ := (lat z, {k ∈ Finset.range n | z ∈ V k})
  have eq (n x y) : q n x = q n y ↔ lat x = lat y ∧ ∀ k < n, x ∈ V k ↔ y ∈ V k := by simp [q, Finset.ext_iff]
  have fin (n T) (h : (lat '' T).Finite) : (q n '' T).Finite := (h.prod (Finset.range n).powerset.finite_toSet).subset <| by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz, rfl⟩, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
  have ql (n : ℕ) : IsLocallyConstant (q n) := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    simp only [eq]
    refine (lc.eventually_eq z).and ((Set.finite_Iio n).eventually_all.2 fun k _ => ?_)
    have c := hV.ge ⟨k, rfl⟩
    by_cases m : z ∈ V k
    · exact (c.2.eventually_mem m).mono fun _ h => iff_of_true h m
    · exact (c.1.isClosed.isOpen_compl.eventually_mem m).mono fun _ h => iff_of_false h m
  obtain ⟨B, l, -, h⟩ := tree (R := R) q (fun m n le x y => by simpa only [eq] using And.imp_right fun h k hk => h k (hk.trans_le le))
    (fun m n T h => fin n T (by simpa only [Set.image_image] using h.image Prod.fst)) ∅ .univ
  obtain ⟨inj, surj⟩ := h R
  let _ := Classical.decEq (D × Finset ℕ)
  refine .of_equiv (LinearEquiv.ofBijective ((comb (W := R) fun (k : B) y => if q (l k) y = q (l k) k then (1 : R) else 0).codRestrict
    (OrientedSphereDiagram.schwartzFunctions₃ R Z) fun w => ?_) ⟨(injective_iff_map_eq_zero _).2 fun w h => inj w fun y _ => congrFun (congrArg Subtype.val h) y, fun f => ?_⟩)
  · induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single k w =>
      rw [comb_single]
      exact ⟨(ql _).comp fun x => (if x = q (l k) k then (1 : R) else 0) • w, .intro (cpt (lat k)) fun y (hy : lat y ≠ _) => by simp [eq, hy]⟩
  · obtain ⟨n, hn⟩ : ∃ n, ∀ m ∈ Set.range f.1 \ {0}, ∃ k < n, V k = f.1 ⁻¹' {m} := by
      refine Filter.Eventually.exists (f := .atTop) (((OrientedSphereDiagram.finite_range f.2.1 f.2.2).subset fun _ h => h.1).eventually_all.2 fun m hm => ?_)
      obtain ⟨k, hk⟩ := hV.le ⟨OrientedSphereDiagram.isCompact_fiber f.2.1 f.2.2 hm.2, f.2.1 _⟩
      exact (Filter.eventually_gt_atTop k).mono fun n h => ⟨k, h, hk⟩
    have c (x y) (e : q n x = q n y) (ne : f.1 y ≠ 0) : f.1 x = f.1 y := by
      obtain ⟨k, hk, h⟩ := hn _ ⟨⟨y, rfl⟩, ne⟩
      simpa [h] using ((eq _ _ _).1 e).2 k hk
    let _ : TopologicalSpace D := ⊥
    have : DiscreteTopology D := ⟨rfl⟩
    obtain ⟨w, hw⟩ := surj n f ⟨fun x y e => by have := c x y e; have := c y x e.symm; grind,
      fin _ _ ((f.2.2.image lc.continuous).finite_of_discrete.subset (Set.image_mono subset_closure)), by simp⟩
    exact ⟨w, Subtype.ext (funext fun y => hw y trivial)⟩

theorem exists_extend [TotallySeparatedSpace Z] [WeaklyLocallyCompactSpace Z] {e : Z₀ → Z} (he : IsInducing e) {f} (hf : f ∈ OrientedSphereDiagram.schwartzFunctions₃ R Z₀) :
    ∃ g ∈ OrientedSphereDiagram.schwartzFunctions₃ R Z, ∀ z, g (e z) = f z := by
  have (m : R) (ne : m ≠ 0) : ∃ V, IsCompact V ∧ IsOpen V ∧ ∀ z, e z ∈ V ↔ f z = m := by
    obtain ⟨U, o, hU⟩ := he.isOpen_iff.1 (hf.1 {m})
    obtain ⟨V, c, o, a, b⟩ : ∃ V, IsCompact V ∧ IsOpen V ∧ V ⊆ U ∧ e '' (f ⁻¹' {m}) ⊆ V := by
      refine ((OrientedSphereDiagram.isCompact_fiber hf.1 hf.2 ne).image he.continuous).induction_on (p := fun s => ∃ V, IsCompact V ∧ IsOpen V ∧ V ⊆ U ∧ s ⊆ V)
        ⟨∅, by simp⟩ (fun s t h ⟨V, c, o, a, b⟩ => ⟨V, c, o, a, h.trans b⟩)
        (fun s t ⟨V, c, o, a, b⟩ ⟨V', c', o', a', b'⟩ => ⟨_, c.union c', o.union o', Set.union_subset a a', Set.union_subset_union b b'⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨C, n, s, c⟩ := local_compact_nhds (o.mem_nhds (hU.ge hz))
      obtain ⟨V, cl, m, s'⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 n
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (cl.2.mem_nhds m), V, c.of_isClosed_subset cl.1 s', cl.2, s'.trans s, le_rfl⟩
    exact ⟨V, c, o, fun z => ⟨fun h => hU.le (a h), fun h => b ⟨z, h, rfl⟩⟩⟩
  choose! V c o h using this
  refine ⟨∑ m ∈ (OrientedSphereDiagram.finite_range hf.1 hf.2).toFinset, m • (V m).indicator 1, Submodule.sum_mem _ fun m _ => ?_, fun z => ?_⟩
  · obtain rfl | ne := eq_or_ne m 0
    · simp
    · exact Submodule.smul_mem _ _ (OrientedSphereDiagram.indicator_mem_schwartz (c m ne) (o m ne))
  · have (m : R) : m * (V m).indicator 1 (e z) = if f z = m then m else 0 := by
      obtain rfl | ne := eq_or_ne m 0
      · simp
      · simp [Set.indicator, h m ne]
    simp [this]

end ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
