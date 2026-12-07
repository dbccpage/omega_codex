import Topology50

open SymbolGame.Topology

namespace Reasoning.GradeOne.ConstructiveTopology

-- OWE-4600
theorem benchmark_41_43 :
    (type_of% @SymbolGame.Topology.thm_41_preimage_id) ∧
    (type_of% @SymbolGame.Topology.thm_42_preimage_comp) ∧
    (type_of% @SymbolGame.Topology.thm_43_hausdorff_disjoint_nbds) :=
  ⟨@SymbolGame.Topology.thm_41_preimage_id,
   @SymbolGame.Topology.thm_42_preimage_comp,
   @SymbolGame.Topology.thm_43_hausdorff_disjoint_nbds⟩

-- OWE-4602
theorem benchmark_45_50 :
    (type_of% @SymbolGame.Topology.thm_45_closure_subset_union) ∧
    (type_of% @SymbolGame.Topology.thm_46_interior_inter_subset) ∧
    (type_of% @SymbolGame.Topology.thm_47_preimage_inter) ∧
    (type_of% @SymbolGame.Topology.thm_48_preimage_union) ∧
    (type_of% @SymbolGame.Topology.thm_49_preimage_compl) ∧
    (type_of% @SymbolGame.Topology.thm_50_frontier_closed_subset) :=
  ⟨@SymbolGame.Topology.thm_45_closure_subset_union,
   @SymbolGame.Topology.thm_46_interior_inter_subset,
   @SymbolGame.Topology.thm_47_preimage_inter,
   @SymbolGame.Topology.thm_48_preimage_union,
   @SymbolGame.Topology.thm_49_preimage_compl,
   @SymbolGame.Topology.thm_50_frontier_closed_subset⟩

/-- The finite-subcover formulation, with arbitrary families of open subsets. -/
def CompactSet {α : Type} [TopologicalSpace α] (s : Set α) : Prop :=
  ∀ (family : Set α → Prop), (∀ u, family u → isOpen u) →
    (∀ x, s x → ∃ u, family u ∧ u x) →
    ∃ xs : List (Set α), (∀ u, List.Mem u xs → family u) ∧
      ∀ x, s x → ∃ u, List.Mem u xs ∧ u x

-- OWE-4600
private theorem separate_finite {α : Type} [t : TopologicalSpace α] (x : α)
    (vs : List (Set α)) (sep : ∀ v, List.Mem v vs →
        ∃ u, isOpen u ∧ u x ∧ ∀ z, u z → ¬ v z) :
    ∃ w, isOpen w ∧ w x ∧ ∀ v, List.Mem v vs → ∀ z, w z → ¬ v z := by
  induction vs with
  | nil => exact ⟨Set.univ,t.isOpen_univ,True.intro,fun _ h => nomatch h⟩
  | cons a as ih =>
    obtain ⟨u,hu,hx,hd⟩ := sep a (.head _)
    obtain ⟨v,hv,hy,hds⟩ := ih fun b hb => sep b (.tail _ hb)
    refine ⟨Set.inter u v,t.isOpen_inter _ _ hu hv,⟨hx,hy⟩,?_⟩
    intro b hb z hz
    cases hb with
    | head => exact hd z hz.1
    | tail _ h => exact hds b h z hz.2

-- OWE-4600
theorem compact_hausdorff_closed {α : Type} [t : TopologicalSpace α]
    (H : IsHausdorff α) (k : Set α) (hc : CompactSet k) : isClosed k := by
  let opens : Set (Set α) := fun u => isOpen u ∧ ∀ z, u z → ¬ k z
  have eqn : Set.compl k = Set.sUnion opens := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      let fam : Set α → Prop := fun v => isOpen v ∧
        ∃ u, isOpen u ∧ u x ∧ ∀ z, u z → ¬ v z
      have covers : ∀ y, k y → ∃ v, fam v ∧ v y := by
        intro y hy
        obtain ⟨u,v,hu,hv,hxu,hyv,disj⟩ := H x y (fun e => hx (e ▸ hy))
        refine ⟨v,⟨hv,u,hu,hxu,?_⟩,hyv⟩
        intro z zu zv
        have both : (Set.inter u v) z := ⟨zu,zv⟩
        rw [disj] at both
        exact both
      obtain ⟨vs,sub,cov⟩ := hc fam (fun _ h => h.1) covers
      obtain ⟨w,hw,hxw,dj⟩ := separate_finite x vs (fun v hv => (sub v hv).2)
      refine ⟨w,⟨hw,?_⟩,hxw⟩
      intro y hwy hy
      obtain ⟨v,hv,vy⟩ := cov y hy
      exact dj v hv y hwy vy
    · exact fun ⟨_,⟨_,h⟩,hx⟩ => h x hx
  unfold isClosed
  rw [eqn]
  exact t.isOpen_sUnion _ fun _ h => h.1

-- OWE-4602
theorem compact_finite_union {α : Type} [TopologicalSpace α] (a b : Set α)
    (ha : CompactSet a) (hb : CompactSet b) : CompactSet (Set.union a b) := by
  intro F hF cov
  obtain ⟨us,hu,cu⟩ := ha F hF (fun x hx => cov x (.inl hx))
  obtain ⟨vs,hv,cv⟩ := hb F hF (fun x hx => cov x (.inr hx))
  refine ⟨us++vs,fun u h => (List.mem_append.mp h).elim (hu u) (hv u),?_⟩
  intro x hx
  cases hx with
  | inl h => obtain ⟨u,hh,ux⟩ := cu x h; exact ⟨u,List.mem_append_left _ hh,ux⟩
  | inr h => obtain ⟨v,hh,vx⟩ := cv x h; exact ⟨v,List.mem_append_right _ hh,vx⟩

-- OWE-4602
theorem connected_surjective_image {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (onto : ∀ b, ∃ a, f a = b) (hc : IsConnected α) :
    IsConnected β := by
  intro u v hu hv cover disj
  have pre (w : Set β) (h : Set.preimage f w = Set.univ) : w = Set.univ := by
    apply Set.ext
    intro b
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨fun _ => True.intro,fun _ => (congrFun h a).mpr True.intro⟩
  have c : Set.union (Set.preimage f u) (Set.preimage f v) = Set.univ :=
    Set.ext fun a => ⟨fun _ => True.intro,fun _ => (congrFun cover (f a)).mpr True.intro⟩
  have d : Set.inter (Set.preimage f u) (Set.preimage f v) = Set.empty :=
    Set.ext fun a => ⟨fun h => (congrFun disj (f a)).mp h,fun h => False.elim h⟩
  exact (hc _ _ (hf u hu) (hf v hv) c d).elim (fun h => .inl (pre u h)) (fun h => .inr (pre v h))


-- OWE-4598
private theorem continuous_constant {α β : Type} [t : TopologicalSpace α]
    [TopologicalSpace β] (b : β) : Continuous (fun _ : α => b) := by
  intro u _
  let opens : Set (Set α) := fun v => v = Set.univ ∧ u b
  have eqn : Set.preimage (fun _ : α => b) u = Set.sUnion opens := by
    apply Set.ext
    intro x
    exact ⟨fun h => ⟨Set.univ,⟨rfl,h⟩,True.intro⟩,fun ⟨_,h,_⟩ => h.2⟩
  rw [eqn]
  apply t.isOpen_sUnion
  intro v hv
  rw [hv.1]
  exact t.isOpen_univ

-- OWE-4598
theorem benchmark_24_39 :
    (type_of% @SymbolGame.Topology.thm_24_continuous_const) ∧
    (type_of% @SymbolGame.Topology.thm_25_continuous_closed_preimage) ∧
    (type_of% @SymbolGame.Topology.thm_26_closure_union_left) ∧
    (type_of% @SymbolGame.Topology.thm_27_closure_union_right) ∧
    (type_of% @SymbolGame.Topology.thm_28_interior_inter_left) ∧
    (type_of% @SymbolGame.Topology.thm_29_interior_inter_right) ∧
    (type_of% @SymbolGame.Topology.thm_30_dense_closure_univ) ∧
    (type_of% @SymbolGame.Topology.thm_31_univ_isDense) ∧
    (type_of% @SymbolGame.Topology.thm_32_closure_empty) ∧
    (type_of% @SymbolGame.Topology.thm_33_interior_empty) ∧
    (type_of% @SymbolGame.Topology.thm_34_interior_univ) ∧
    (type_of% @SymbolGame.Topology.thm_35_closure_univ) ∧
    (type_of% @SymbolGame.Topology.thm_36_frontier_empty) ∧
    (type_of% @SymbolGame.Topology.thm_37_frontier_univ) ∧
    (type_of% @SymbolGame.Topology.thm_38_isHomeo_refl) ∧
    (type_of% @SymbolGame.Topology.thm_39_isHomeo_symm) :=
  ⟨@continuous_constant,
   @SymbolGame.Topology.thm_25_continuous_closed_preimage,
   @SymbolGame.Topology.thm_26_closure_union_left,
   @SymbolGame.Topology.thm_27_closure_union_right,
   @SymbolGame.Topology.thm_28_interior_inter_left,
   @SymbolGame.Topology.thm_29_interior_inter_right,
   @SymbolGame.Topology.thm_30_dense_closure_univ,
   @SymbolGame.Topology.thm_31_univ_isDense,
   @SymbolGame.Topology.thm_32_closure_empty,
   @SymbolGame.Topology.thm_33_interior_empty,
   @SymbolGame.Topology.thm_34_interior_univ,
   @SymbolGame.Topology.thm_35_closure_univ,
   @SymbolGame.Topology.thm_36_frontier_empty,
   @SymbolGame.Topology.thm_37_frontier_univ,
   @SymbolGame.Topology.thm_38_isHomeo_refl,
   @SymbolGame.Topology.thm_39_isHomeo_symm⟩

/-- Relative opens are inverse images of ambient opens along the inclusion. -/
def relativeOpen {α : Type} [TopologicalSpace α] (s : Set α) (u : Set {x // s x}) :=
  ∃ v : Set α, isOpen v ∧ u = Set.preimage Subtype.val v

-- OWE-4598
theorem relative_open_preimage {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (s : Set α) (f : β → {x // s x}) (h : Continuous (fun z => (f z).val))
    (u : Set {x // s x}) (hu : relativeOpen s u) : isOpen (Set.preimage f u) := by
  obtain ⟨v,hv,rfl⟩ := hu
  exact h v hv

-- OWE-4598
theorem product_rectangle_preimage {α β γ : Type} [t : TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] (f : α → β) (g : α → γ)
    (hf : Continuous f) (hg : Continuous g) (u : Set β) (v : Set γ)
    (hu : isOpen u) (hv : isOpen v) : isOpen (fun z => u (f z) ∧ v (g z)) :=
  t.isOpen_inter (Set.preimage f u) (Set.preimage g v) (hf u hu) (hg v hv)


-- OWE-4598
theorem compact_singleton {α : Type} [TopologicalSpace α] (a : α) :
    Reasoning.GradeOne.ConstructiveTopology.CompactSet (fun x => x=a) := by
  intro F _ cov
  obtain ⟨u,hu,ua⟩ := cov a rfl
  refine ⟨[u],?_,?_⟩
  · intro v hv
    cases hv with
    | head => exact hu
    | tail _ h => nomatch h
  · intro x hx
    exact ⟨u,.head [],hx ▸ ua⟩

end Reasoning.GradeOne.ConstructiveTopology
