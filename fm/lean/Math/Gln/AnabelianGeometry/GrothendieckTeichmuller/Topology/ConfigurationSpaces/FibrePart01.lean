import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem umap_apply_ucls (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

private theorem discretePathMap_mem_discretePathClasses₂ (f : C(X, Y)) {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) :
    umap f g ∈ DiscretePathClasses (f x) (f y) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨_, (umap_apply_ucls f p).symm⟩

private theorem discretePathMap_section (p : C(X, Y)) (s : C(Y, X)) (h : ∀ y, p (s y) = y) (g : PathGroupoidUniversalGroup Y) :
    umap p (umap s g) = g := by
  have e : p.comp s = ContinuousMap.id Y := ContinuousMap.ext h
  have a : (umap p).comp (umap s) = umap (p.comp s) :=
    PresentedGroup.ext (rels := pRel Y) fun a => by
      change umap p (umap s (discretePathClass a.2.2)) = umap _ (discretePathClass a.2.2)
      rw [umap_apply_ucls, umap_apply_ucls, umap_apply_ucls]; rfl
  have b : umap (ContinuousMap.id Y) = MonoidHom.id _ :=
    PresentedGroup.ext (rels := pRel Y) fun a => by
      change umap _ (discretePathClass a.2.2) = discretePathClass a.2.2
      rw [umap_apply_ucls]; rfl
  exact DFunLike.congr_fun (a.trans (e ▸ b)) g

private theorem gm_of (f : C(X, Y)) (g : PathGroupoidUniversalGroup X) : profinitePathMap f (Hat.of g) = Hat.of (umap f g) :=
  Hat.lift_of _ _

private theorem completion_map_of_apply {G H : Type} [Group G] [Group H] (f : G →* H) (g : G) :
    Hat.map f (Hat.of g) = Hat.of (f g) := Hat.lift_of _ _

private theorem of_mem {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) : Hat.of g ∈ P x y := by
  obtain ⟨p, rfl⟩ := h
  exact cls_mem p

private theorem im_closed (f : C(X, Y)) (x y : X) : IsClosed (profinitePathMap f '' P x y) :=
  ((P.compact x y).image (profinitePathMap f).continuous).isClosed

private theorem compl_of {G : Type} [Group G] (e : G →* G) (h : ∀ g, e (e g) = e g) :
    e.ker.IsComplement' e.range := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro _ h1 ⟨g, rfl⟩
    rw [← h g]; exact h1
  · refine eq_univ_of_forall fun g => ⟨g * (e g)⁻¹, ?_, e g, ⟨g, rfl⟩, by simp⟩
    simp [h]

private theorem inj_base (hPiHat : PiHat) (hUBas : UBas) (hLEX : P1.CompletionLeftExact)
    (i : C(X, Y)) (p : C(Y, Z)) (s : C(Z, Y)) (hs : ∀ z, p (s z) = z) (u : X)
    (hu : s (p (i u)) = i u) (hfg : Group.FG (DiscreteFundamentalGroup u))
    (hb : BijOn (umap i) (DiscretePathClasses u u) {g ∈ DiscretePathClasses (i u) (i u) | umap p g = 1}) :
    InjOn (profinitePathMap i) (P u u) := by
  have mX : ∀ g, g ∈ DiscreteFundamentalGroup u ↔ g ∈ DiscretePathClasses u u := fun g => by rw [← (hUBas X).1 u]; rfl
  have mY : ∀ g, g ∈ DiscreteFundamentalGroup (i u) ↔ g ∈ DiscretePathClasses (i u) (i u) := fun g => by rw [← (hUBas Y).1 _]; rfl
  let f : DiscreteFundamentalGroup u →* DiscreteFundamentalGroup (i u) := ((umap i).comp (DiscreteFundamentalGroup u).subtype).codRestrict _
    fun g => (mY _).2 (discretePathMap_mem_discretePathClasses₂ i ((mX _).1 g.2))
  let e : DiscreteFundamentalGroup (i u) →* DiscreteFundamentalGroup (i u) :=
    (((umap s).comp (umap p)).comp (DiscreteFundamentalGroup (i u)).subtype).codRestrict _ fun g => (mY _).2 (by
      have := discretePathMap_mem_discretePathClasses₂ s (discretePathMap_mem_discretePathClasses₂ p ((mY _).1 g.2))
      rwa [hu] at this)
  have he : ∀ g, e (e g) = e g := fun g => Subtype.ext (congrArg (umap s) (discretePathMap_section p s hs _))
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (hb.injOn ((mX _).1 a.2) ((mX _).1 b.2) (congrArg Subtype.val h))
  have hr : f.range = e.ker := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      refine Subtype.ext ?_
      change umap s (umap p (umap i a.1)) = 1
      rw [(hb.mapsTo ((mX _).1 a.2)).2, map_one]
    · intro h
      have h1 : umap s (umap p g.1) = 1 := congrArg Subtype.val h
      have h2 : umap p g.1 = 1 := by rw [← discretePathMap_section p s hs (umap p g.1), h1, map_one]
      obtain ⟨a, ha, e⟩ := hb.surjOn ⟨(mY _).1 g.2, h2⟩
      exact ⟨⟨a, (mX _).2 ha⟩, Subtype.ext e⟩
  have hF := hLEX _ _ f hf (Or.inr (Or.inr ⟨hfg, hr ▸ inferInstance,
    Or.inl ⟨e.range, hr ▸ compl_of e he⟩⟩))
  have sq : ∀ h, profinitePathMap i (Hat.map (DiscreteFundamentalGroup u).subtype h) =
      Hat.map (DiscreteFundamentalGroup (i u)).subtype (Hat.map f h) := fun h =>
    congrFun (Hat.ext ((profinitePathMap i).continuous.comp (Hat.map (DiscreteFundamentalGroup u).subtype).continuous)
      ((Hat.map (DiscreteFundamentalGroup (i u)).subtype).continuous.comp (Hat.map f).continuous) fun x => by
        change profinitePathMap i (Hat.map (DiscreteFundamentalGroup u).subtype (Hat.of x)) =
          Hat.map (DiscreteFundamentalGroup (i u)).subtype (Hat.map f (Hat.of x))
        rw [completion_map_of_apply, completion_map_of_apply, completion_map_of_apply, gm_of]; rfl) h
  rw [← (hPiHat X u).2]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [sq, sq] at h
  rw [hF ((hPiHat Y _).1 h)]

private theorem surjOn_profinitePathMap_ker (hKerCl : KerCl) (hPiHat : PiHat) (hUBas : UBas)
    (i : C(X, Y)) (p : C(Y, Z)) (u : X)
    (hp : SurjOn (umap p) (DiscretePathClasses (i u) (i u)) (DiscretePathClasses (p (i u)) (p (i u))))
    (hb : SurjOn (umap i) (DiscretePathClasses u u) {g ∈ DiscretePathClasses (i u) (i u) | umap p g = 1}) :
    SurjOn (profinitePathMap i) (P u u) {g ∈ P (i u) (i u) | profinitePathMap p g = 1} := by
  have e : (DiscreteFundamentalGroup (i u)).map (umap p) = DiscreteFundamentalGroup (p (i u)) := by
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, (hUBas Y).1, (hUBas Z).1]
    exact Subset.antisymm (by rintro _ ⟨g, hg, rfl⟩; exact discretePathMap_mem_discretePathClasses₂ p hg) hp
  have k := (hKerCl Y _ (umap p) (i u)).2 (by rw [e]; exact (hPiHat Z _).1)
  refine k.subset.trans (closure_minimal ?_ (im_closed i u u))
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨a, ha, rfl⟩ := hb hg
  exact ⟨_, of_mem ha, gm_of i a⟩
end

theorem fibration_profinite_of (hFibD : FibD) (hFrD : FreenessFact2) (hKerCl : KerCl) (hPiHat : PiHat) (hFar : Far) (hUBas : UBas) (hLEX : P1.CompletionLeftExact) (hREX : P1.RightExactCompletion) :
    Fib := by
  intro Z I _ _ a
  obtain ⟨d1, d2⟩ := hFibD Z I a
  refine ⟨fun v w => P.ind (im_closed _ v w) fun q => ?_, fun z u v => ?_⟩
  · obtain ⟨g, hg, e⟩ := d1 v w ⟨q, rfl⟩
    exact ⟨_, of_mem hg, by rw [gm_of, e]; rfl⟩
  obtain ⟨s, hs⟩ := hFar Z I a
  let o : PuncturedLine (a z) := ⟨(s z).1.2, by have := (s z).2; rwa [(hs z).1] at this⟩
  have ho : s (PuncturedLineFamily.pr a (PuncturedLineFamily.fib a z o)) = PuncturedLineFamily.fib a z o :=
    Subtype.ext (Prod.ext (hs z).1 rfl)
  have hfg : Group.FG (DiscreteFundamentalGroup o) := by
    have m : ∀ g, g ∈ DiscreteFundamentalGroup o ↔ g ∈ DiscretePathClasses o o := fun g => by rw [← (hUBas _).1 o]; rfl
    have b := hFrD I (a z) o o
    have hb : Function.Bijective ((fw (a z)).comp (DiscreteFundamentalGroup o).subtype) :=
      ⟨fun x y h => Subtype.ext (b.injOn ((m _).1 x.2) ((m _).1 y.2) h), fun w => by
        obtain ⟨g, hg, e⟩ := b.surjOn (mem_univ w)
        exact ⟨⟨g, (m _).2 hg⟩, e⟩⟩
    exact Group.fg_of_surjective (f := (MulEquiv.ofBijective _ hb).symm.toMonoidHom)
      (MulEquiv.ofBijective _ hb).symm.surjective
  have hi := inj_base hPiHat hUBas hLEX _ _ s (fun z => (hs z).1) o ho hfg (d2 z o o)
  have hj := surjOn_profinitePathMap_ker hKerCl hPiHat hUBas _ _ o (d1 _ _) (d2 z o o).surjOn
  have k : ∀ g, profinitePathMap (PuncturedLineFamily.pr a) (profinitePathMap (PuncturedLineFamily.fib a z) g) = 1 := fun g => by
    rw [← profinitePathMap_comp]; exact gmap_eq_one_of_const _ z (fun _ => rfl) g
  obtain ⟨α', hα', -⟩ := (hFrD I (a z) o u).surjOn (mem_univ 1)
  obtain ⟨β', hβ', -⟩ := (hFrD I (a z) o v).surjOn (mem_univ 1)
  have hα := of_mem hα'
  have hβ := of_mem hβ'
  generalize Hat.of α' = α at hα
  generalize Hat.of β' = β at hβ
  refine ⟨fun g hg => ⟨P.map _ hg, k g⟩, fun g hg g' hg' h => ?_, fun g hg => ?_⟩
  · have := hi (P.mul (P.inv hβ) (P.mul hg hα)) (P.mul (P.inv hβ) (P.mul hg' hα))
      (by simp only [map_mul, h])
    exact mul_right_cancel (mul_left_cancel this)
  · obtain ⟨c, hc, e⟩ := hj ⟨P.mul (P.map _ (P.inv hβ)) (P.mul hg.1 (P.map _ hα)), by
      rw [map_mul, map_mul, k, k, hg.2, one_mul, one_mul]⟩
    refine ⟨_, P.mul hβ (P.mul hc (P.inv hα)), ?_⟩
    rw [map_mul, map_mul, e, map_inv, map_inv]; group

end PadicSections.GrothendieckTeichmullerTheory.T
