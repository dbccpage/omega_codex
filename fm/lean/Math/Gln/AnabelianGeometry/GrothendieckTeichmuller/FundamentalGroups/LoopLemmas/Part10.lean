import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.Group
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

private lemma exists_mul_of_mem_sup_of_normalizes {G : Type} [Group G] (Th Q : Subgroup G)
    (hQ : ∀ g ∈ Th, ∀ p ∈ Q, g * p * g⁻¹ ∈ Q) {x : G} (hx : x ∈ Th ⊔ Q) :
    ∃ t ∈ Th, ∃ p ∈ Q, x = t * p := by
  let K : Subgroup G :=
    { carrier := {x | ∃ t ∈ Th, ∃ p ∈ Q, x = t * p}
      one_mem' := ⟨1, Th.one_mem, 1, Q.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t1, ht1, p1, hp1, rfl⟩ ⟨t2, ht2, p2, hp2, rfl⟩
        refine ⟨t1 * t2, Th.mul_mem ht1 ht2, t2⁻¹ * p1 * t2 * p2, Q.mul_mem ?_ hp2, by group⟩
        simpa using hQ t2⁻¹ (Th.inv_mem ht2) p1 hp1
      inv_mem' := by
        rintro _ ⟨t, ht, p, hp, rfl⟩
        exact ⟨t⁻¹, Th.inv_mem ht, t * p⁻¹ * t⁻¹, hQ t ht _ (Q.inv_mem hp), by group⟩ }
  have hle : Th ⊔ Q ≤ K := sup_le (fun t ht => ⟨t, ht, 1, Q.one_mem, by simp⟩)
    (fun p hp => ⟨1, Th.one_mem, p, hp, by simp⟩)
  exact hle hx

theorem exists_cj_of_forall_openNormalSubgroup (G : ProfiniteGrp.{0}) {D : Type} [Finite D] (Th P : Subgroup G) (hTh : IsClosed (Th : Set G))
    (hP : ∀ g ∈ Th, ∀ p ∈ P, g * p * g⁻¹ ∈ P) (s : G) (r : D → G)
    (h : ∀ W : OpenNormalSubgroup G, ∃ i, IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) (r i) s) : ∃ i, IsConjugateIn Th s (r i) := by
  let _ : TopologicalSpace D := ⊥
  have _ : DiscreteTopology D := ⟨rfl⟩
  have h1 : ∀ W : OpenNormalSubgroup G, ∃ i, ∃ t ∈ Th, ∃ p ∈ (W : Set G),
      r i = (t * p) * s * (t * p)⁻¹ := by
    intro W
    obtain ⟨i, g, hg, hgi⟩ := h W
    obtain ⟨t, ht, p, hp, rfl⟩ := exists_mul_of_mem_sup_of_normalizes Th (P ⊓ W.toSubgroup)
      (fun g hg p hp => ⟨hP g hg p hp.1, W.isNormal'.conj_mem p hp.2 g⟩) hg
    exact ⟨i, t, ht, p, hp.2, hgi⟩
  let F : OpenNormalSubgroup G → Set (D × G × G) := fun W =>
    {x | x.2.1 ∈ Th ∧ x.2.2 ∈ (W : Set G) ∧ r x.1 = (x.2.1 * x.2.2) * s * (x.2.1 * x.2.2)⁻¹}
  have hcl : ∀ W, IsClosed (F W) := by
    intro W
    refine IsClosed.inter (hTh.preimage (continuous_fst.comp continuous_snd))
      (IsClosed.inter ((W.toOpenSubgroup.isClosed).preimage (continuous_snd.comp continuous_snd))
        (isClosed_eq ?_ ?_))
    · exact (continuous_of_discreteTopology (f := r)).comp continuous_fst
    · fun_prop
  have _ : Nonempty (OpenNormalSubgroup G) := by
    obtain ⟨H, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
      isOpen_univ (Set.mem_univ _)
    exact ⟨H⟩
  have hdir : Directed (· ⊇ ·) F := fun a b =>
    ⟨a ⊓ b, fun x hx => ⟨hx.1, (inf_le_left : a ⊓ b ≤ a) hx.2.1, hx.2.2⟩,
      fun x hx => ⟨hx.1, (inf_le_right : a ⊓ b ≤ b) hx.2.1, hx.2.2⟩⟩
  have hne : ∀ W, (F W).Nonempty := by
    intro W
    obtain ⟨i, t, ht, p, hp, he⟩ := h1 W
    exact ⟨(i, t, p), ht, hp, he⟩
  obtain ⟨⟨i, t, p⟩, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne
    (fun W => (hcl W).isCompact) hcl
  have hx' : ∀ W, (i, t, p) ∈ F W := Set.mem_iInter.mp hx
  have hp1 : p = 1 := by
    by_contra hne1
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
      (isOpen_compl_singleton (x := p)) (Set.mem_compl_singleton_iff.mpr (Ne.symm hne1))
    exact hH (hx' H).2.1 rfl
  have ht : t ∈ Th := (hx' (Classical.arbitrary _)).1
  have hr : r i = (t * p) * s * (t * p)⁻¹ := (hx' (Classical.arbitrary _)).2.2
  refine ⟨i, t⁻¹, Th.inv_mem ht, ?_⟩
  rw [hr, hp1]
  group

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
