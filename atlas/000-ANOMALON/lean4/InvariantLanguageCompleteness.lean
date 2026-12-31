import Mathlib

namespace FixedLanguage

open Set TopologicalSpace

variable {X : Type*}

structure Language (X : Type*) where
  sets : Set (Set X)
  top_mem : univ ∈ sets
  neg_mem : ∀ {s}, s ∈ sets → sᶜ ∈ sets
  meet_mem : ∀ {s t}, s ∈ sets → t ∈ sets → s ∩ t ∈ sets

theorem Language.bot_mem (L : Language X) : ∅ ∈ L.sets := by
  simpa using L.neg_mem L.top_mem

theorem Language.join_mem (L : Language X) {s t : Set X}
    (hs : s ∈ L.sets) (ht : t ∈ L.sets) : s ∪ t ∈ L.sets := by
  simpa [Set.compl_inter] using L.neg_mem (L.meet_mem (L.neg_mem hs) (L.neg_mem ht))

abbrev Reach (R : X → X → Prop) := Relation.ReflTransGen R

def Stable (R : X → X → Prop) (s : Set X) :=
  ∀ ⦃a b⦄, a ∈ s → R a b → b ∈ s

def Certificate (R : X → X → Prop) (L : Language X) (x y : X) :=
  ∃ s ∈ L.sets, Stable R s ∧ x ∈ s ∧ y ∉ s

def Complete (R : X → X → Prop) (L : Language X) :=
  ∀ x y, ¬ Reach R x y → Certificate R L x y

theorem propagate {R : X → X → Prop} {s : Set X} (h : Stable R s) :
    Stable (Reach R) s := by
  intro x y hx hr
  induction hr with
  | refl => exact hx
  | tail _ e ih => exact h ih e

theorem certificate_sound {R : X → X → Prop} {L : Language X} {x y}
    (h : Certificate R L x y) : ¬ Reach R x y := by
  obtain ⟨_,_,hs,hx,hy⟩ := h
  exact fun r => hy (propagate hs hx r)

theorem flatten_reach {R : X → X → Prop} {x y} :
    Reach (Reach R) x y ↔ Reach R x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans e
  · exact Relation.ReflTransGen.single

theorem complete_reach_iff (R : X → X → Prop) (L : Language X) :
    Complete (Reach R) L ↔ Complete R L := by
  constructor
  · intro h x y hn
    obtain ⟨s,hl,hs,hx,hy⟩ := h x y (fun e => hn (flatten_reach.mp e))
    exact ⟨s,hl,fun _ _ a b => hs a (.single b),hx,hy⟩
  · intro h x y hn
    obtain ⟨s,hl,hs,hx,hy⟩ := h x y (fun e => hn (.single e))
    exact ⟨s,hl,propagate hs,hx,hy⟩

theorem complete_converse {R : X → X → Prop} {L : Language X}
    (h : Complete R L) : Complete (Function.swap R) L := by
  classical
  intro x y hn
  obtain ⟨s,hl,hs,hy,hx⟩ := h y x (fun e => hn e.swap)
  exact ⟨sᶜ,L.neg_mem hl,fun _ _ ha e hb => ha (hs hb e),hx,fun k => k hy⟩

/-- Abstract transitions allow unrelated representatives on consecutive steps. -/
def AbstractStep {D : Type*} (R : X → X → Prop) (q : X → D) (i j : D) :=
  ∃ a b, q a = i ∧ q b = j ∧ R a b

theorem abstract_reach {D : Type*} {R : X → X → Prop} (q : X → D) {x y}
    (h : Reach R x y) : Reach (AbstractStep R q) (q x) (q y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨_,_,rfl,rfl,e⟩

def Observable {D : Type*} (L : Language X) (q : X → D) :=
  ∀ u : Set D, q ⁻¹' u ∈ L.sets

private theorem observable_bit (L : Language X) {s : Set X} (hs : s ∈ L.sets)
    [DecidablePred (· ∈ s)] : Observable L (fun x => decide (x ∈ s)) := by
  intro u
  by_cases a : true ∈ u <;> by_cases b : false ∈ u
  · convert L.top_mem using 1
    ext x
    by_cases h : x ∈ s <;> simp [h,a,b]
  · convert hs using 1
    ext x
    by_cases h : x ∈ s <;> simp [h,a,b]
  · convert L.neg_mem hs using 1
    ext x
    by_cases h : x ∈ s <;> simp [h,a,b]
  · convert L.bot_mem using 1
    ext x
    by_cases h : x ∈ s <;> simp [h,a,b]

/-- Set-to-set version, valid even for nonclosed and noncompact sets. -/
theorem group_criterion (R : X → X → Prop) (L : Language X) (A B : Set X) :
    (∃ s ∈ L.sets, Stable R s ∧ A ⊆ s ∧ B ⊆ sᶜ) ↔
    ∃ (D : Type) (_ : Fintype D) (q : X → D), Observable L q ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ Reach (AbstractStep R q) (q a) (q b) := by
  classical
  constructor
  · rintro ⟨s,hl,hs,ha,hb⟩
    let q := fun x => decide (x ∈ s)
    have st : Stable (AbstractStep R q) ({true} : Set Bool) := by
      rintro _ _ hi ⟨a,b,rfl,rfl,e⟩
      have h : a ∈ s := of_decide_eq_true (Set.mem_singleton_iff.mp hi)
      exact Set.mem_singleton_iff.mpr (decide_eq_true (hs h e))
    refine ⟨Bool,inferInstance,q,observable_bit L hl,?_⟩
    intro a aA b bB walk
    have h : q a ∈ ({true} : Set Bool) := by simp [q,ha aA]
    exact hb bB (of_decide_eq_true (Set.mem_singleton_iff.mp (propagate st h walk)))
  · rintro ⟨D,_,q,obs,blocked⟩
    let U : Set D := {j | ∃ a ∈ A, Reach (AbstractStep R q) (q a) j}
    refine ⟨q ⁻¹' U,obs U,?_,?_,?_⟩
    · rintro x y ⟨a,ha,walk⟩ e
      exact ⟨a,ha,walk.tail ⟨x,y,rfl,rfl,e⟩⟩
    · exact fun a ha => ⟨a,ha,.refl⟩
    · rintro b hb ⟨a,ha,walk⟩
      exact blocked a ha b hb walk

theorem finite_observation_iff (R : X → X → Prop) (L : Language X) :
    Complete R L ↔ ∀ x y,
      (∀ (D : Type) [Fintype D] (q : X → D), Observable L q →
        Reach (AbstractStep R q) (q x) (q y)) → Reach R x y := by
  classical
  constructor
  · intro h x y all
    by_contra no
    obtain ⟨s,hl,hs,hx,hy⟩ := h x y no
    obtain ⟨D,d,q,obs,blocked⟩ := (group_criterion R L {x} {y}).mp
      ⟨s,hl,hs,Set.singleton_subset_iff.mpr hx,Set.singleton_subset_iff.mpr hy⟩
    exact blocked x rfl y rfl (@all D d q obs)
  · intro h x y no
    have ex : ∃ (D : Type) (_ : Fintype D) (q : X → D), Observable L q ∧
        ¬ Reach (AbstractStep R q) (q x) (q y) := by
      by_contra! bad
      exact no (h x y (fun D d q obs => bad D d q obs))
    obtain ⟨D,d,q,obs,bad⟩ := ex
    obtain ⟨s,hl,hs,hx,hy⟩ := (group_criterion R L {x} {y}).mpr
      ⟨D,d,q,obs,by simpa using bad⟩
    exact ⟨s,hl,hs,hx rfl,hy rfl⟩

section Topology

variable [TopologicalSpace X]

theorem language_basis (L : Language X)
    (gen : ‹TopologicalSpace X› = generateFrom L.sets) : IsTopologicalBasis L.sets := by
  simpa [L.top_mem] using
    (isTopologicalBasis_of_subbasis_of_inter gen (fun _ hs _ ht => L.meet_mem hs ht))

theorem language_clopen {L : Language X} (basis : IsTopologicalBasis L.sets)
    {s} (hs : s ∈ L.sets) : IsClopen s :=
  ⟨isOpen_compl_iff.mp (basis.isOpen (L.neg_mem hs)),basis.isOpen hs⟩

def Graph (R : X → X → Prop) : Set (X × X) := {p | R p.1 p.2}

theorem reach_closed {R : X → X → Prop} {L : Language X}
    (basis : IsTopologicalBasis L.sets) (complete : Complete R L) :
    IsClosed (Graph (Reach R)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ hn
  obtain ⟨s,hl,hs,hx,hy⟩ := complete x y hn
  have nb := ((basis.isOpen hl).prod (basis.isOpen (L.neg_mem hl))).mem_nhds
    (show (x,y) ∈ s ×ˢ sᶜ from ⟨hx,hy⟩)
  exact Filter.mem_of_superset nb (by
    rintro ⟨a,b⟩ ⟨ha,hb⟩ walk
    exact hb (propagate hs ha walk))

private theorem finite_union_mem {D : Type*} (L : Language X)
    (s : Finset D) (f : D → Set X) (h : ∀ i ∈ s, f i ∈ L.sets) :
    (⋃ i ∈ s, f i) ∈ L.sets := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.bot_mem
  | insert a s _ ih =>
    simpa using L.join_mem (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem compact_language {L : Language X} (basis : IsTopologicalBasis L.sets)
    {s : Set X} (hc : IsCompact s) (ho : IsOpen s) : s ∈ L.sets := by
  classical
  obtain ⟨t,eq⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open
    L.sets basis s hc ho
  rw [eq]
  simpa only [Set.sUnion_image,Finset.mem_coe] using
    finite_union_mem L t (fun i : L.sets => i.val) (fun i _ => i.property)

def Post (R : X → X → Prop) (s : Set X) : Set X := {y | ∃ x ∈ s, R x y}

private def stage (R : X → X → Prop) (s : Set X) : ℕ → Set X
  | 0 => s
  | n+1 => stage R s n ∪ Post R (stage R s n)

private theorem stage_union (R : X → X → Prop) (s : Set X) :
    Post (Reach R) s = ⋃ n, stage R s n := by
  ext y
  constructor
  · rintro ⟨x,hx,walk⟩
    apply Set.mem_iUnion.mpr
    induction walk with
    | refl => exact ⟨0,hx⟩
    | tail _ e ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,Or.inr ⟨_,hn,e⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h; clear h
    induction n generalizing y with
    | zero => exact ⟨y,hn,.refl⟩
    | succ n ih =>
      rcases hn with hn | ⟨z,hz,e⟩
      · exact ih _ hn
      · obtain ⟨x,hx,w⟩ := ih _ hz
        exact ⟨x,hx,w.tail e⟩

/-- Only the reflexively padded one-step image needs to preserve openness. -/
theorem compact_sufficiency [CompactSpace X] {R : X → X → Prop} {L : Language X}
    (basis : IsTopologicalBasis L.sets) (closed : IsClosed (Graph (Reach R)))
    (stepOpen : ∀ s : Set X, IsOpen s → IsOpen (s ∪ Post R s)) : Complete R L := by
  intro x y no
  have past : IsClosed {z | Reach R z y} :=
    closed.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨s,hl,hx,avoid⟩ := basis.isOpen_iff.mp past.isOpen_compl x no
  let u := Post (Reach R) s
  have uopen : IsOpen u := by
    change IsOpen (Post (Reach R) s)
    rw [stage_union]
    apply isOpen_iUnion
    intro n
    induction n with
    | zero => exact basis.isOpen hl
    | succ _ ih => exact stepOpen _ ih
  have uclosed : IsClosed u := by
    have eq : u = Prod.snd '' ((Prod.fst ⁻¹' s) ∩ Graph (Reach R)) := by
      ext z
      constructor
      · rintro ⟨a,ha,w⟩
        exact ⟨(a,z),⟨ha,w⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,⟨ha,w⟩,rfl⟩
        exact ⟨a,ha,w⟩
    rw [eq]
    exact isClosedMap_snd_of_compactSpace _
      (((language_clopen basis hl).isClosed.preimage continuous_fst).inter closed)
  refine ⟨u,compact_language basis uclosed.isCompact uopen,?_,⟨x,hx,.refl⟩,?_⟩
  · rintro a b ⟨z,hz,w⟩ e
    exact ⟨z,hz,w.tail e⟩
  · rintro ⟨z,hz,w⟩
    exact avoid hz w

theorem compact_same_language [CompactSpace X] {L M : Language X}
    (b : IsTopologicalBasis L.sets) (c : IsTopologicalBasis M.sets) :
    L.sets = M.sets := by
  apply Set.Subset.antisymm
  · intro s hs
    exact compact_language c (language_clopen b hs).isClosed.isCompact (b.isOpen hs)
  · intro s hs
    exact compact_language b (language_clopen c hs).isClosed.isCompact (c.isOpen hs)

def clopens (X : Type*) [TopologicalSpace X] : Language X where
  sets := {s | IsClopen s}
  top_mem := isClopen_univ
  neg_mem := fun h => h.compl
  meet_mem := fun h k => h.inter k

end Topology

abbrev Cantor := ℕ → Bool

def kernelStep (x y : Cantor) := Real.fromBinary x = Real.fromBinary y

theorem kernel_reach (x y : Cantor) : Reach kernelStep x y ↔ kernelStep x y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih => exact Eq.trans ih e
  · exact Relation.ReflTransGen.single

theorem cantor_countermodel :
    CompactSpace Cantor ∧
    (inferInstance : TopologicalSpace Cantor) = generateFrom (clopens Cantor).sets ∧
    IsClosed (Graph (Reach kernelStep)) ∧ ¬ Complete kernelStep (clopens Cantor) := by
  classical
  refine ⟨inferInstance,(loc_compact_Haus_tot_disc_of_zero_dim).eq_generateFrom,?_,?_⟩
  · have eq : Graph (Reach kernelStep) =
        {p : Cantor × Cantor | Real.fromBinary p.1 = Real.fromBinary p.2} :=
      Set.ext (fun p => kernel_reach p.1 p.2)
    rw [eq]
    exact isClosed_eq (Real.fromBinary_continuous.comp continuous_fst)
      (Real.fromBinary_continuous.comp continuous_snd)
  · intro complete
    obtain ⟨x,hx⟩ := Real.fromBinary_surjective 0
    obtain ⟨y,hy⟩ := Real.fromBinary_surjective 1
    have no : ¬ Reach kernelStep x y := by
      intro w
      have eq : Real.fromBinary x = Real.fromBinary y := (kernel_reach ..).mp w
      rw [hx,hy] at eq
      exact zero_ne_one eq
    obtain ⟨s,hs,stable,sx,sy⟩ := complete x y no
    change IsClopen s at hs
    let f := Real.fromBinary
    have co : (f '' s)ᶜ = f '' sᶜ := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha⟩ := Real.fromBinary_surjective z
        exact ⟨a,fun h => hz ⟨a,h,ha⟩,ha⟩
      · rintro ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
        exact ha (stable hb eq)
    have cl : IsClopen (f '' s) := by
      constructor
      · exact (hs.isClosed.isCompact.image Real.fromBinary_continuous).isClosed
      · apply isClosed_compl_iff.mp
        rw [co]
        exact (hs.compl.isClosed.isCompact.image Real.fromBinary_continuous).isClosed
    have all := cl.eq_univ ⟨f x,x,sx,rfl⟩
    have mem : f y ∈ f '' s := by rw [all]; trivial
    obtain ⟨b,hb,eq⟩ := mem
    exact sy (stable hb eq)

def finiteCofinite (X : Type*) : Language X where
  sets := {s | s.Finite ∨ sᶜ.Finite}
  top_mem := Or.inr (by simp)
  neg_mem := by
    intro s hs
    rcases hs with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  meet_mem := by
    intro s t hs ht
    rcases hs with h | h
    · exact Or.inl (h.subset Set.inter_subset_left)
    rcases ht with k | k
    · exact Or.inl (k.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_inter]; exact h.union k)

def successor {A : Type*} [Add A] [One A] (x y : A) := y = x+1

theorem nat_walk {x y : ℕ} (h : x ≤ y) : Reach successor x y := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.tail rfl

theorem nat_complete : Complete successor (finiteCofinite ℕ) := by
  intro x y no
  refine ⟨Ici x,Or.inr ?_,?_,Set.mem_Ici.2 le_rfl,fun le => no (nat_walk le)⟩
  · simpa using (Set.finite_Iio x)
  · intro a b ha e
    change x ≤ a at ha
    change b = a+1 at e
    change x ≤ b
    omega

theorem int_walk_iff (x y : ℤ) : Reach successor x y ↔ x ≤ y := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => unfold successor at e; omega
  · intro h
    apply Int.le.elim h
    intro n eq
    subst y
    induction n with
    | zero => simpa using (Relation.ReflTransGen.refl : Reach successor x x)
    | succ n ih => exact (ih (by omega)).tail (by simp [successor,add_assoc])

theorem int_incomplete : ¬ Complete successor (finiteCofinite ℤ) := by
  intro h
  obtain ⟨s,hl,hs,ha,hb⟩ := h 1 0 (by rw [int_walk_iff]; decide)
  rcases hl with fin | fin
  · apply Set.Ici_infinite (1 : ℤ)
    exact fin.subset (fun z hz => propagate hs ha ((int_walk_iff ..).mpr hz))
  · apply Set.Iic_infinite (0 : ℤ)
    exact fin.subset (fun z hz hzs => hb (propagate hs hzs ((int_walk_iff ..).mpr hz)))

def allSets (X : Type*) : Language X :=
  ⟨univ,trivial,fun _ => trivial,fun _ _ => trivial⟩

theorem unrestricted (R : X → X → Prop) : Complete R (allSets X) :=
  fun x _ no => ⟨{y | Reach R x y},trivial,fun _ _ h e => h.tail e,.refl,no⟩

theorem equal_topologies_not_enough :
    generateFrom (finiteCofinite ℤ).sets = generateFrom (allSets ℤ).sets ∧
    Complete successor (allSets ℤ) ∧ ¬ Complete successor (finiteCofinite ℤ) := by
  have disc (L : Language ℤ) (sing : ∀ x : ℤ, {x} ∈ L.sets) :
      generateFrom L.sets = ⊥ :=
    eq_bot_of_singletons_open (t := generateFrom L.sets)
      (fun x => TopologicalSpace.GenerateOpen.basic _ (sing x))
  exact ⟨(disc (finiteCofinite ℤ) (fun x => Or.inl (Set.finite_singleton x))).trans
    (disc (allSets ℤ) (fun _ => trivial)).symm,unrestricted _,int_incomplete⟩

theorem empty_carrier [IsEmpty X] (R : X → X → Prop) (L : Language X) :
    Complete R L := fun x => isEmptyElim x

theorem total_complete (R : X → X → Prop) (L : Language X) (h : ∀ x y, R x y) :
    Complete R L := fun x y no => (no (.single (h x y))).elim

theorem trivial_language_iff (R : X → X → Prop) (L : Language X)
    (h : ∀ s ∈ L.sets, s = ∅ ∨ s = univ) :
    Complete R L ↔ ∀ x y, Reach R x y := by
  classical
  constructor
  · intro c x y
    by_contra no
    obtain ⟨s,hl,_,hx,hy⟩ := c x y no
    rcases h s hl with rfl | rfl
    · exact hx
    · exact hy trivial
  · exact fun c x y no => (no (c x y)).elim

theorem empty_walk {x y : X} : Reach (fun _ _ : X => False) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e _ => exact e.elim
  · rintro rfl
    exact .refl

theorem empty_steps_iff (L : Language X) :
    Complete (fun _ _ : X => False) L ↔ ∀ x y : X, x ≠ y →
      ∃ s ∈ L.sets, x ∈ s ∧ y ∉ s := by
  constructor
  · intro c x y ne
    obtain ⟨s,h,_,hx,hy⟩ := c x y (fun w => ne (empty_walk.mp w))
    exact ⟨s,h,hx,hy⟩
  · intro c x y no
    obtain ⟨s,h,hx,hy⟩ := c x y (fun e => no (empty_walk.mpr e))
    exact ⟨s,h,fun _ _ _ e => e.elim,hx,hy⟩

def coarse : Language (Option Bool) where
  sets := {s | (some true ∈ s ↔ some false ∈ s)}
  top_mem := Iff.rfl
  neg_mem := fun h => not_congr h
  meet_mem := fun h k => and_congr h k

theorem one_start_not_global :
    (∀ y, ¬ Reach (fun _ _ : Option Bool => False) none y →
      Certificate (fun _ _ => False) coarse none y) ∧
    ¬ Complete (fun _ _ => False) coarse := by
  constructor
  · intro y no
    refine ⟨{none},by simp [coarse],fun _ _ _ e => e.elim,rfl,?_⟩
    intro hy
    exact no (empty_walk.mpr (Set.mem_singleton_iff.mp hy).symm)
  · intro h
    obtain ⟨s,hl,ht,hf⟩ := (empty_steps_iff coarse).mp h (some true) (some false) (by decide)
    exact hf (hl.mp ht)

section Search

variable [Fintype X] [DecidableEq X]

def test (r : X → X → Bool) (x y : X) (s : Finset X) : Bool :=
  decide (x ∈ s ∧ y ∉ s ∧ ∀ a b, a ∈ s → r a b = true → b ∈ s)

def search (r : X → X → Bool) (menu : List (Finset X)) (x y : X) :=
  menu.find? (test r x y)

theorem test_spec (r : X → X → Bool) (x y : X) (s : Finset X) :
    test r x y s = true ↔ x ∈ s ∧ y ∉ s ∧ Stable (fun a b => r a b = true) (↑s : Set X) := by
  simp only [test,decide_eq_true_eq]
  constructor
  · exact fun ⟨hx,hy,h⟩ => ⟨hx,hy,fun a b => h a b⟩
  · exact fun ⟨hx,hy,h⟩ => ⟨hx,hy,fun a b => @h a b⟩

theorem search_sound {r : X → X → Bool} {menu : List (Finset X)} {x y s}
    (h : search r menu x y = some s) :
    s ∈ menu ∧ x ∈ s ∧ y ∉ s ∧ Stable (fun a b => r a b = true) (↑s : Set X) :=
  ⟨List.mem_of_find?_eq_some h,(test_spec ..).mp (List.find?_some h)⟩

theorem search_none_iff (r : X → X → Bool) (menu : List (Finset X)) (x y : X) :
    search r menu x y = none ↔ ¬ ∃ s ∈ menu, x ∈ s ∧ y ∉ s ∧
      Stable (fun a b => r a b = true) (↑s : Set X) := by
  simp only [search,List.find?_eq_none,test_spec,not_exists,not_and]

end Search

#print axioms finite_observation_iff
#print axioms group_criterion
#print axioms reach_closed
#print axioms compact_sufficiency
#print axioms cantor_countermodel
#print axioms complete_converse
#print axioms nat_complete
#print axioms int_incomplete
#print axioms equal_topologies_not_enough
#print axioms search_none_iff

end FixedLanguage
