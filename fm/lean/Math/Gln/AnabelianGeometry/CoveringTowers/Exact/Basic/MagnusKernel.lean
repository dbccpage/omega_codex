import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Characters
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Surface

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters

section Centralizer

variable {p : ℕ} {E : Type} [Group E] {U U' N N' : Subgroup E} [N.Normal] [N'.Normal] {c : E}

theorem mem_centralizerModulo : c ∈ centralizerModulo U N ↔ ∀ x ∈ U, c * x * c⁻¹ * x⁻¹ ∈ N := by
  simp only [centralizerModulo, Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Subgroup.coe_map,
    Set.forall_mem_image]
  refine forall₂_congr fun x _ => ?_
  rw [← QuotientGroup.eq_one_iff, eq_comm]
  exact commutatorElement_eq_one_iff_mul_comm.symm

theorem le_centralizerModulo_iff : U' ≤ centralizerModulo U N ↔ ⁅U', U⁆ ≤ N :=
  (forall₂_congr fun _ _ => mem_centralizerModulo).trans Subgroup.commutator_le.symm

variable (U N) in
theorem le_centralizerModulo : N ≤ centralizerModulo U N :=
  le_centralizerModulo_iff.2 (Subgroup.commutator_le_left N U)

theorem centralizerModulo_mono (hU : U' ≤ U) (hN : N ≤ N') :
    centralizerModulo U N ≤ centralizerModulo U' N' :=
  fun _ hc => mem_centralizerModulo.2 fun x hx => hN (mem_centralizerModulo.1 hc x (hU hx))

instance centralizerModulo_normal [h : U.Normal] : (centralizerModulo U N).Normal :=
  have := h.map _ (QuotientGroup.mk'_surjective N)
  Subgroup.normal_comap _

variable [TopologicalSpace E] [IsTopologicalGroup E]

variable (U) in
theorem isClosed_centralizerModulo (hN : IsClosed (N : Set E)) :
    IsClosed (centralizerModulo U N : Set E) := by
  have : (centralizerModulo U N : Set E) = ⋂ x ∈ U, (fun c => c * x * c⁻¹ * x⁻¹) ⁻¹' N := by
    ext; simp [mem_centralizerModulo]
  rw [this]
  exact isClosed_biInter fun x _ => hN.preimage (by fun_prop)

theorem isOpen_centralizerModulo [CompactSpace E] [TotallyDisconnectedSpace E] [U.Normal]
    (h : IsOpenIn N U) : IsOpen (centralizerModulo U N : Set E) := by
  obtain ⟨O, hO⟩ := h.exists_openNormal_commutator_le
  exact Subgroup.isOpen_mono (le_centralizerModulo_iff.2 hO) O.isOpen

variable (p U) in
theorem isClosed_normalFrattini : IsClosed (normalFrattini p U : Set E) :=
  Subgroup.isClosed_topologicalClosure _

theorem normalFrattini_mono (h : U' ≤ U) : normalFrattini p U' ≤ normalFrattini p U :=
  closure_mono (Subgroup.normalClosure_mono
    (Set.union_subset_union (Subgroup.commutator_mono h h) (Set.image_mono h)))

variable (p U) in
theorem normalFrattini_eq [U.Normal] : normalFrattini p U = proPFrattini p U := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
    (Set.union_subset (commutator_le_proPFrattini U) ?_)) (isClosed_proPFrattini U))
    ((proPFrattini_le_iff (isClosed_normalFrattini p U)).2 ⟨fun x hx => ?_, fun x hx => ?_⟩)
  · exact Set.image_subset_iff.2 fun _ => pow_mem_proPFrattini
  · exact subset_closure (Subgroup.subset_normalClosure (.inr ⟨x, hx, rfl⟩))
  · exact subset_closure (Subgroup.subset_normalClosure (.inl hx))

theorem normalFrattini_le [U.Normal] (hU : IsClosed (U : Set E)) : normalFrattini p U ≤ U :=
  (normalFrattini_eq p U).trans_le (proPFrattini_le hU)

end Centralizer

variable {p g : ℕ} {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G)
  {W W' : Subgroup Φ.group} {c : Φ.group}

instance magnusKernel_normal : (magnusKernel Φ W).Normal := centralizerModulo_normal

theorem isClosed_magnusKernel (W : Subgroup Φ.group) : IsClosed (magnusKernel Φ W : Set Φ.group) :=
  isClosed_centralizerModulo _ (isClosed_normalFrattini p W)

instance compactSpace_magnusKernel : CompactSpace (magnusKernel Φ W) :=
  Tower.Profinite.compactSpace_of_isClosed (isClosed_magnusKernel Φ W)

variable {Φ}

theorem magnusKernel_mono (h : W' ≤ W) : magnusKernel Φ W' ≤ magnusKernel Φ W :=
  centralizerModulo_mono le_rfl (normalFrattini_mono h)

theorem mem_magnusKernel [W.Normal] :
    c ∈ magnusKernel Φ W ↔ ∀ x ∈ Φ.kernel, c * x * c⁻¹ * x⁻¹ ∈ proPFrattini p W := by
  rw [magnusKernel, mem_centralizerModulo, normalFrattini_eq]

theorem proPFrattini_le_magnusKernel [W.Normal] : proPFrattini p W ≤ magnusKernel Φ W :=
  (normalFrattini_eq p W).ge.trans (le_centralizerModulo _ _)

theorem magnusKernel_le_centralizerModulo [W.Normal] (hW : IsClosed (W : Set Φ.group)) :
    magnusKernel Φ W ≤ centralizerModulo Φ.kernel W :=
  centralizerModulo_mono le_rfl (normalFrattini_le hW)

theorem layerAction_of_mem_magnusKernel (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1)) :
    layerAction Φ c = .id _ :=
  (layerAction_eq_id_iff_commutator_mem Φ).2
    (mem_centralizerModulo.1 (magnusKernel_le_centralizerModulo (isClosed_derived_kernel Φ 1) hc))

theorem act_of_mem_magnusKernel_of_le [W.Normal] (hW : IsClosed (W : Set Φ.group)) (h : W ≤ Φ.kernel)
    (hc : c ∈ magnusKernel Φ W) (s : Characters p W) : act c s = s :=
  s.act_eq_self_iff_mem_ker.2 fun x hx => s.proPFrattini_le_ker hW (mem_magnusKernel.1 hc x (h hx))

theorem act_of_mem_magnusKernel (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1)) (s : DualModule Φ) :
    act c s = s :=
  act_of_mem_magnusKernel_of_le (isClosed_derived_kernel Φ 1) (derived_kernel_le Φ 1) hc s

end MainClauses.AnabelianReciprocity.Tower.Exact
