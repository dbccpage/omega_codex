import Mathlib
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Pointwise Topology
namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (IsCc)

variable {Z X : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]

omit [T2Space Z] in
theorem exists_openSubgroup_subset {V : Set Z} (hV : V ∈ 𝓝 (1 : Z)) : ∃ W : OpenSubgroup Z, (W : Set Z) ⊆ V := by
  obtain ⟨U, hUV, hUo, h1⟩ := mem_nhds_iff.1 hV
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1
  exact ⟨H.toOpenSubgroup, fun z hz => hUV (hH hz)⟩

omit [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X] in
theorem coset_isClopen (Z' : OpenSubgroup Z) (c : Z ⧸ (Z' : Subgroup Z)) :
    IsClopen ((QuotientGroup.mk : Z → Z ⧸ (Z' : Subgroup Z)) ⁻¹' {c}) := by
  have : DiscreteTopology (Z ⧸ (Z' : Subgroup Z)) := QuotientGroup.discreteTopology Z'.isOpen
  exact (isClopen_discrete {c}).preimage QuotientGroup.continuous_mk

omit [T2Space Z] in
theorem exists_openSubgroup_of_isClopen {U : Set Z} (hU : IsClopen U) : ∃ W : OpenSubgroup Z, ∀ z ∈ U, ∀ w ∈ W, z * w ∈ U := by
  obtain ⟨V, hV, hUV⟩ := compact_open_separated_mul_right hU.1.isCompact hU.2 subset_rfl
  obtain ⟨W, hW⟩ := exists_openSubgroup_subset hV
  exact ⟨W, fun z hz w hw => hUV (Set.mul_mem_mul hz (hW hw))⟩

omit [T2Space Z] in
theorem exists_openSubgroup_inv {B : Type} [Zero B] {f : X → B} (hf : IsCc f) :
    ∃ W : OpenSubgroup Z, ∀ z ∈ W, ∀ x, f (z • x) = f x := by
  set C := tsupport f
  have hC : IsCompact C := hf.compact
  set K := (fun q : Z × X => q.1 • q.2) '' (Set.univ ×ˢ C)
  have hK : IsCompact K := (isCompact_univ.prod hC).image continuous_smul
  have hP : ∀ y ∈ K, ∀ᶠ q : Z × X in 𝓝 ((1 : Z), y), f (q.1 • q.2) = f q.2 := by
    intro y _
    have h1 : ∀ᶠ q : Z × X in 𝓝 ((1 : Z), y), f (q.1 • q.2) = f y := by
      have hc : Filter.Tendsto (fun q : Z × X => q.1 • q.2) (𝓝 ((1 : Z), y)) (𝓝 y) := by
        simpa using (continuous_smul (M := Z) (X := X)).tendsto ((1 : Z), y)
      exact hc.eventually (hf.smooth.eventually_eq y)
    have h2 : ∀ᶠ q : Z × X in 𝓝 ((1 : Z), y), f q.2 = f y :=
      (continuous_snd.tendsto ((1 : Z), y)).eventually (hf.smooth.eventually_eq y)
    filter_upwards [h1, h2] with q a b using a.trans b.symm
  have hev := hK.eventually_forall_of_forall_eventually (P := fun (z : Z) (y : X) => f (z • y) = f y) hP
  obtain ⟨W, hW⟩ := exists_openSubgroup_subset hev
  refine ⟨W, fun z hz x => ?_⟩
  by_cases hx : x ∈ K
  · exact hW hz x hx
  · have hx1 : x ∉ C := fun h => hx ⟨(1, x), ⟨Set.mem_univ _, h⟩, one_smul Z x⟩
    have hx2 : z • x ∉ C := fun h => hx ⟨(z⁻¹, z • x), ⟨Set.mem_univ _, h⟩, by simp⟩
    rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2]

theorem exists_good [T2Space X] [TotallyDisconnectedSpace X] [LocallyCompactSpace X] (free : ∀ (z : Z) (x : X), z • x = x → z = 1)
    (Z' : OpenSubgroup Z) (x : X) : ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ IsCompact V ∧ (∀ z ∈ Z', ∀ v ∈ V, z • v ∈ V) ∧
      ∀ v ∈ V, ∀ c : Z, c • v ∈ V → c ∈ Z' := by
  set Kc : Set Z := (Z' : Set Z)ᶜ
  have hKc : IsCompact Kc := Z'.isOpen.isClosed_compl.isCompact
  set A := (fun c : Z => c • x) '' Kc
  have hA : IsCompact A := hKc.image (continuous_id.smul continuous_const)
  have hxA : Disjoint ({x} : Set X) A := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨c, hc, hcx⟩
    exact hc (by rw [free c x hcx]; exact Z'.one_mem)
  obtain ⟨O, O', hO, hO', hxO, hAO', hOO'⟩ := SeparatedNhds.of_isCompact_isCompact isCompact_singleton hA hxA
  have hP : ∀ c ∈ Kc, ∀ᶠ q : X × Z in 𝓝 (x, c), q.2 • q.1 ∈ O' := by
    intro c hc
    have hcont : Continuous fun q : X × Z => q.2 • q.1 := continuous_snd.smul continuous_fst
    exact hcont.continuousAt.preimage_mem_nhds (hO'.mem_nhds (hAO' ⟨c, hc, rfl⟩))
  have hev := hKc.eventually_forall_of_forall_eventually (P := fun (u : X) (c : Z) => c • u ∈ O') hP
  have hN : O ∩ {u | ∀ c ∈ Kc, c • u ∈ O'} ∈ 𝓝 x := Filter.inter_mem (hO.mem_nhds (hxO rfl)) hev
  obtain ⟨s, hs, hsN, hsc⟩ := local_compact_nhds hN
  obtain ⟨U, hU, hxU, hUs⟩ := (loc_compact_Haus_tot_disc_of_zero_dim (H := X)).mem_nhds_iff.1 (interior_mem_nhds.2 hs)
  have hUs' : U ⊆ s := hUs.trans interior_subset
  have hUc : IsCompact U := hsc.of_isClosed_subset hU.1 hUs'
  have hZc : IsCompact (Z' : Set Z) := Z'.isClosed.isCompact
  refine ⟨(Z' : Set Z) • U, ⟨1, Z'.one_mem, x, hxU, one_smul Z x⟩, hU.2.smul_left, ?_, ?_, ?_⟩
  · rw [← Set.image2_smul, ← Set.image_prod]; exact (hZc.prod hUc).image continuous_smul
  · rintro z hz _ ⟨w, hw, u, hu, rfl⟩
    exact ⟨z * w, Z'.mul_mem hz hw, u, hu, mul_smul z w u⟩
  · rintro _ ⟨w, hw, u, hu, rfl⟩ c ⟨w', hw', u', hu', he⟩
    by_contra hc
    have hc' : w'⁻¹ * c * w ∈ Kc := fun h => hc (by
      have := Z'.mul_mem (Z'.mul_mem hw' h) (Z'.inv_mem hw)
      simpa [mul_assoc] using this)
    have h1 : (w'⁻¹ * c * w) • u = u' := by
      rw [mul_smul, mul_smul, ← he, ← mul_smul, inv_mul_cancel, one_smul]
    have h2 := (hsN (hUs' hu)).2 _ hc'
    rw [h1] at h2
    exact Set.disjoint_left.1 hOO' (hsN (hUs' hu')).1 h2

end ArtinAllFieldsProofs.GroupRingCharacterSeparation
