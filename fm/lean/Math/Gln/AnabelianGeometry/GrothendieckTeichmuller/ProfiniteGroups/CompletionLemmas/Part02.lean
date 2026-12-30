import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

private theorem comm_tgt (h : P1.All) {G A ι : Type} [Group G] [TopologicalSpace G] [IsProfiniteGroup G]
    [CommGroup A] [TopologicalSpace A] [IsProfiniteGroup A] [Finite ι] (y : ι → G) (d : ι → (G →ₜ* ProfiniteInt₃))
    (h1 : ∀ i, d i (y i) = zi 1) (h0 : ∀ i k, i ≠ k → d i (y k) = 1) (q : G →ₜ* A)
    (p : G) (hp : p ∈ cl (Set.range y)) (hd : ∀ i, d i p = 1) : q p = 1 := by
  classical
  have := Fintype.ofFinite ι
  let e : ι → (G →ₜ* A) := fun i => (Hat.lift (zpowersHom A (q (y i)))).comp (d i)
  have he : ∀ i s, e i s = Hat.lift (zpowersHom A (q (y i))) (d i s) := fun _ _ => rfl
  let g : G →ₜ* A :=
    { toFun := fun s => ∏ i, e i s
      map_one' := by simp only [map_one, Finset.prod_const_one]
      map_mul' := fun a b => by simp only [map_mul, Finset.prod_mul_distrib]
      continuous_toFun := continuous_finset_prod _ fun i _ => (e i).continuous }
  have hg : ∀ s, g s = ∏ i, e i s := fun _ => rfl
  have key := (h.cl G A).2.2.1 q g (Set.range y) 1 (by
    rintro _ ⟨k, rfl⟩
    rw [hg, Finset.prod_eq_single k]
    · rw [he, h1, zi, Hat.lift_of]; simp
    · intro i _ hi
      rw [he, h0 i k hi, map_one]
    · simp) p hp
  rw [key, hg]
  simp only [he, hd, map_one, Finset.prod_const_one, inv_one, mul_one]

private theorem core (h : P1.All) {G ι : Type} [Group G] [TopologicalSpace G] [IsProfiniteGroup G]
    [Finite ι] (y : ι → G) (d : ι → (G →ₜ* ProfiniteInt₃))
    (h1 : ∀ i, d i (y i) = zi 1) (h0 : ∀ i k, i ≠ k → d i (y k) = 1)
    (p : G) (hp : p ∈ cl (Set.range y)) : p ∈ dr (⊤ : Subgroup G) ↔ ∀ i, d i p = 1 := by
  constructor
  · intro hq i
    have : dr (⊤ : Subgroup G) ≤ (d i).toMonoidHom.ker := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.commutator_le]
        intro a _ b _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact h.zh.1 _ _
      · exact isClosed_eq (d i).continuous continuous_const
    exact this hq
  · intro hd
    have hn : (dr (⊤ : Subgroup G)).Normal := Subgroup.is_normal_topologicalClosure _
    have hq : IsProfiniteGroup (G ⧸ dr (⊤ : Subgroup G)) :=
      h.quo G _ (Subgroup.isClosed_topologicalClosure _)
    let q : G →ₜ* G ⧸ dr (⊤ : Subgroup G) :=
      { QuotientGroup.mk' _ with continuous_toFun := QuotientGroup.continuous_mk }
    have hc : ∀ a b : G ⧸ dr (⊤ : Subgroup G), a * b = b * a := by
      intro a b
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))
    let cg : CommGroup (G ⧸ dr (⊤ : Subgroup G)) :=
      { (inferInstance : Group (G ⧸ dr (⊤ : Subgroup G))) with mul_comm := hc }
    exact (QuotientGroup.eq_one_iff _).1
      (@comm_tgt h G _ ι _ _ _ cg _ hq _ y d h1 h0 q p hp hd)

theorem free_abelianization_of (h : P1.All) (hf : FreenessUniversalProperty₂) : AbelianisationByDegrees := by
  intro P ι _ _ _ _ x d h1 h0 p
  have hcl : IsClosed (cl (Set.range x) : Set P) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace (cl (Set.range x)) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : IsProfiniteGroup (cl (Set.range x)) := {}
  have hx : ∀ i, x i ∈ cl (Set.range x) := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  let y : ι → cl (Set.range x) := fun i => ⟨x i, hx i⟩
  let f : cl (Set.range x) →ₜ* P :=
    { (cl (Set.range x)).subtype with continuous_toFun := continuous_subtype_val }
  have hi : Function.Injective f := Subtype.val_injective
  have hp : p ∈ cl (Set.range y) := by
    have e := (h.cl _ P).1 f (Set.range y)
    rw [← Set.range_comp] at e
    have : f p ∈ f '' cl (Set.range y) := by rw [e]; exact p.2
    exact hi.mem_set_image.1 this
  rw [← core h y d (fun i => h1 i _) (fun i k hk => h0 i k _ hk) p hp]
  have e := (h.cl _ P).2.1 f ⊤ isClosed_univ
  have e2 : Subgroup.map f.toMonoidHom ⊤ = cl (Set.range x) := by
    rw [← MonoidHom.range_eq_map]
    exact Subgroup.range_subtype _
  rw [e2] at e
  have e3 : f p ∈ f '' dr (⊤ : Subgroup (cl (Set.range x))) ↔ p ∈ dr ⊤ := hi.mem_set_image
  rw [← e3, e]
  exact Iff.rfl

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
