import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open Filter Topology
open scoped Pointwise

private theorem sh_cov {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (N : Subgroup E) (W : Subgroup E)
    (hN : IsCompact (N : Set E)) (hW : IsOpen (W : Set E)) :
    ∃ t : Finset E, ∀ x ∈ N, ∃ a ∈ t, a ∈ N ∧ a⁻¹ * x ∈ W := by
  classical
  obtain ⟨t, ht⟩ := hN.elim_finite_subcover (fun a : N => (fun x => a.1⁻¹ * x) ⁻¹' (W : Set E))
    (fun a => hW.preimage (continuous_const.mul continuous_id))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by simp [W.one_mem]⟩)
  refine ⟨t.image Subtype.val, fun x hx => ?_⟩
  obtain ⟨a, ha, hm⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨a.1, Finset.mem_image_of_mem _ ha, a.2, hm⟩

theorem sh_holds : ShrinkingClaim := by
  intro E _ _ _ N A V cN cA nA hV hAN
  classical
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  have nW : W.toSubgroup.Normal := W.isNormal'
  have oW : IsOpen (W.toSubgroup : Set E) := W.isOpen'
  have nA' : (A ⊓ W.toSubgroup).Normal := inferInstance
  let B : Subgroup E := (A ⊓ W.toSubgroup) ⊔ (N ⊓ W.toSubgroup)
  have cB : (B : Set E) = ((A ⊓ W.toSubgroup : Subgroup E) : Set E) * ((N ⊓ W.toSubgroup : Subgroup E) : Set E) :=
    Subgroup.normal_mul _ _
  have sub : (B : Set E) ⊆ ((A : Set E) ∩ V) * ((N : Set E) ∩ V) := by
    rw [cB]
    exact Set.mul_subset_mul (fun x hx => ⟨hx.1, interior_subset (hW hx.2)⟩) (fun x hx => ⟨hx.1, interior_subset (hW hx.2)⟩)
  have clW : IsClosed (W.toSubgroup : Set E) := W.toOpenSubgroup.isClosed
  have clB : IsClosed (B : Set E) := by
    rw [cB]
    exact ((cA.inter clW).isCompact.mul (cN.inter clW).isCompact).isClosed
  obtain ⟨s, hs⟩ := sh_cov A W.toSubgroup cA.isCompact oW
  obtain ⟨t, ht⟩ := sh_cov N W.toSubgroup cN.isCompact oW
  obtain ⟨u, hu⟩ := (isCompact_univ (X := E)).elim_finite_subcover (fun e : E => (fun x => e⁻¹ * x) ⁻¹' interior ((A : Set E) * N))
    (fun e => isOpen_interior.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simpa using mem_interior_iff_mem_nhds.2 hAN⟩)
  have fi : B.FiniteIndex := by
    refine Subgroup.finiteIndex_of_leftCoset_cover_const (s := u ×ˢ s ×ˢ t) (g := fun q : E × E × E => q.1 * q.2.1 * q.2.2) ?_
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 (hu (Set.mem_univ x))
    obtain ⟨a', ha', n', hn', eq⟩ := Set.mem_mul.1 (interior_subset hm)
    obtain ⟨a, has, haA, haw⟩ := hs a' ha'
    obtain ⟨n, hnt, hnN, hnw⟩ := ht n' hn'
    refine Set.mem_iUnion₂.2 ⟨(e, a, n), by simp [he, has, hnt], ?_⟩
    rw [mem_leftCoset_iff]
    have e1 : (e * a * n)⁻¹ * x = (n⁻¹ * (a⁻¹ * a') * n⁻¹⁻¹) * (n⁻¹ * n') := by
      have : x = e * (a' * n') := by rw [eq]; group
      rw [this]; group
    rw [e1]
    exact B.mul_mem (Subgroup.mem_sup_left (nA'.conj_mem _ ⟨A.mul_mem (A.inv_mem haA) ha', haw⟩ _))
      (Subgroup.mem_sup_right ⟨N.mul_mem (N.inv_mem hnN) hn', hnw⟩)
  exact mem_of_superset ((B.isOpen_of_isClosed_of_finiteIndex clB).mem_nhds B.one_mem) sub

theorem sh_of : ShrinkingClaim := sh_holds

theorem sh_member : (((⊥ : Subgroup Unit) : Set Unit) ∩ Set.univ) * (((⊤ : Subgroup Unit) : Set Unit) ∩ Set.univ) ∈ 𝓝 (1 : Unit) :=
  haveI : Pf Unit := {}
  sh_holds Unit ⊤ ⊥ Set.univ isClosed_univ (isClosed_discrete _) inferInstance univ_mem (by simp)
end ProPGrothendieck.MotivicMarkedExtensions
