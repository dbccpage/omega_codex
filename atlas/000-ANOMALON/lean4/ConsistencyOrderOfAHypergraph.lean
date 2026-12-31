import Mathlib

namespace ConsistencyOrder

variable {I V : Type} [DecidableEq I] [DecidableEq V]

abbrev Shape (I V : Type) := I → Finset V

/-- `none` outside the union is allowed, including when the domain is empty. -/
abbrev Val (V D : Type) := V → Option D

def Agree {D : Type} (e : Finset V) (a b : Val V D) :=
  ∀ x ∈ e, a x = b x

theorem agree_refl {D : Type} (e : Finset V) (a : Val V D) : Agree e a a :=
  fun _ _ => rfl

theorem agree_symm {D : Type} {e : Finset V} {a b : Val V D} (h : Agree e a b) :
    Agree e b a := fun x hx => (h x hx).symm

theorem agree_trans {D : Type} {e : Finset V} {a b c : Val V D}
    (h : Agree e a b) (k : Agree e b c) : Agree e a c :=
  fun x hx => (h x hx).trans (k x hx)

/-- A relation is represented by its cylinder of ambient valuations. -/
structure Family (E : Shape I V) (D : Type) where
  accepts : I → Val V D → Prop
  localize : ∀ i a b, Agree (E i) a b → accepts i a → accepts i b
  definedOn : ∀ i a, accepts i a → ∀ x ∈ E i, ∃ d, a x = some d
  live : ∀ i, ∃ a, accepts i a

def fromRows {D : Type} (E : Shape I V) (R : (i : I) → (↥(E i) → D) → Prop)
    (hne : ∀ i, ∃ r, R i r) : Family E D where
  accepts i a := ∃ r, R i r ∧ ∀ x : ↥(E i), a x = some (r x)
  localize := by
    rintro i a b h ⟨r,hr,ha⟩
    exact ⟨r,hr,fun x => (h x x.property).symm.trans (ha x)⟩
  definedOn := by
    rintro i a ⟨r,_,hr⟩ x hx
    exact ⟨_,hr ⟨x,hx⟩⟩
  live := by
    intro i
    obtain ⟨r,hr⟩ := hne i
    refine ⟨fun x => if h : x ∈ E i then some (r ⟨x,h⟩) else none,r,hr,?_⟩
    intro x
    simp [x.property]

variable {D : Type} {E : Shape I V}

def Consistent (F : Family E D) (s : Finset I) :=
  ∀ i ∈ s, ∀ a, F.accepts i a →
    ∃ b, Agree (E i) a b ∧ ∀ j ∈ s, F.accepts j b

/-- Exact projection semantics, without requiring a chosen amalgamating relation. -/
theorem joint_relation_iff (F : Family E D) (s : Finset I) :
    Consistent F s ↔ ∃ J : Set (Val V D), ∀ i ∈ s, ∀ a,
      F.accepts i a ↔ ∃ b ∈ J, Agree (E i) a b := by
  constructor
  · intro h
    refine ⟨{b | ∀ j ∈ s, F.accepts j b},?_⟩
    intro i hi a
    constructor
    · intro ha
      obtain ⟨b,hab,hb⟩ := h i hi a ha
      exact ⟨b,hb,hab⟩
    · rintro ⟨b,hb,hab⟩
      exact F.localize i b a (agree_symm hab) (hb i hi)
  · rintro ⟨J,hJ⟩ i hi a ha
    obtain ⟨b,hb,hab⟩ := (hJ i hi a).mp ha
    exact ⟨b,hab,fun j hj => (hJ j hj b).mpr ⟨b,hb,agree_refl _ _⟩⟩

theorem one_sided_always (F : Family E D) (s : Finset I) :
    ∃ J : Set (Val V D), ∀ i ∈ s, ∀ a, F.accepts i a →
      ∃ b ∈ J, Agree (E i) a b :=
  ⟨Set.univ,fun _ _ a _ => ⟨a,Set.mem_univ _,agree_refl _ _⟩⟩

def Local (F : Family E D) (s : Finset I) (k : ℕ) :=
  ∀ t ⊆ s, t.card ≤ k → Consistent F t

theorem consistent_mono {F : Family E D} {s t : Finset I} (sub : t ⊆ s)
    (h : Consistent F s) : Consistent F t := by
  intro i hi a ha
  obtain ⟨b,hab,hb⟩ := h i (sub hi) a ha
  exact ⟨b,hab,fun j hj => hb j (sub hj)⟩

theorem local_mono {F : Family E D} {s t : Finset I} {j k : ℕ}
    (sub : t ⊆ s) (le : j ≤ k) (h : Local F s k) : Local F t j :=
  fun u hu n => h u (hu.trans sub) (n.trans le)

def Decides (E : Shape I V) (s : Finset I) (k : ℕ) :=
  ∀ (D : Type) [Fintype D] (F : Family E D), Local F s k → Consistent F s

theorem card_decides (E : Shape I V) (s : Finset I) : Decides E s s.card :=
  fun _ _ _ h => h s le_rfl le_rfl

noncomputable def order (E : Shape I V) (s : Finset I) : ℕ := by
  classical
  exact Nat.find (show ∃ k, Decides E s k from ⟨_,card_decides E s⟩)

theorem order_decides (E : Shape I V) (s : Finset I) : Decides E s (order E s) := by
  classical
  exact Nat.find_spec (show ∃ k, Decides E s k from ⟨_,card_decides E s⟩)

theorem order_le_iff (E : Shape I V) (s : Finset I) (k : ℕ) :
    order E s ≤ k ↔ Decides E s k := by
  classical
  constructor
  · intro le D _ F h
    exact order_decides E s D F (local_mono le_rfl le h)
  · exact Nat.find_min' (show ∃ k, Decides E s k from ⟨_,card_decides E s⟩)

theorem order_le_card (E : Shape I V) (s : Finset I) : order E s ≤ s.card :=
  (order_le_iff ..).2 (card_decides E s)

theorem empty_order (E : Shape I V) : order E ∅ = 0 :=
  Nat.eq_zero_of_le_zero (order_le_card E ∅)

theorem singleton_order (E : Shape I V) (i : I) : order E {i} = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (order_le_iff ..).2
  intro D d F _ j hj a ha
  obtain rfl := Finset.mem_singleton.mp hj
  exact ⟨a,agree_refl _ _,by simpa using ha⟩

/-- The two groups have a common guard containing every cross-intersection. -/
def Guards (E : Shape I V) (s t : Finset I) (g : I) :=
  ∀ i ∈ s, ∀ j ∈ t, ∀ x ∈ E i, x ∈ E j → x ∈ E g

theorem glue {F : Family E D} {s t : Finset I} {g : I}
    (gs : g ∈ s) (gt : g ∈ t) (guard : Guards E s t g)
    (hs : Consistent F s) (ht : Consistent F t) : Consistent F (s ∪ t) := by
  classical
  intro i hi a ha
  have patch (b c : Val V D) (bc : Agree (E g) b c)
      (hb : ∀ j ∈ s, F.accepts j b) (hc : ∀ j ∈ t, F.accepts j c) :
      ∃ z, (∀ j ∈ s, Agree (E j) b z) ∧ (∀ j ∈ t, Agree (E j) c z) ∧
        ∀ j ∈ s ∪ t, F.accepts j z := by
    let z : Val V D := fun x => if ∃ j ∈ s, x ∈ E j then b x else c x
    have l : ∀ j ∈ s, Agree (E j) b z := by
      intro j hj x hx
      simp [z,show ∃ k ∈ s, x ∈ E k from ⟨j,hj,hx⟩]
    have r : ∀ j ∈ t, Agree (E j) c z := by
      intro j hj x hx
      by_cases h : ∃ k ∈ s, x ∈ E k
      · obtain ⟨k,hk,hxk⟩ := h
        exact ((bc x (guard k hk j hj x hxk hx)).symm).trans (l k hk x hxk)
      · simp [z,h]
    refine ⟨z,l,r,?_⟩
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact F.localize _ _ _ (l j h) (hb j h)
    · exact F.localize _ _ _ (r j h) (hc j h)
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨b,ab,hb⟩ := hs i hi a ha
    obtain ⟨c,bc,hc⟩ := ht g gt b (hb g gs)
    obtain ⟨z,l,_,hz⟩ := patch b c bc hb hc
    exact ⟨z,agree_trans ab (l i hi),hz⟩
  · obtain ⟨c,ac,hc⟩ := ht i hi a ha
    obtain ⟨b,cb,hb⟩ := hs g gs c (hc g gt)
    obtain ⟨z,_,r,hz⟩ := patch b c (agree_symm cb) hb hc
    exact ⟨z,agree_trans ac (r i hi),hz⟩

theorem order_glue_le {s t : Finset I} {g : I} (gs : g ∈ s) (gt : g ∈ t)
    (guard : Guards E s t g) : order E (s ∪ t) ≤ max (order E s) (order E t) := by
  apply (order_le_iff ..).2
  intro D d F h
  exact glue gs gt guard
    (order_decides E s D F (local_mono Finset.subset_union_left (le_max_left ..) h))
    (order_decides E t D F (local_mono Finset.subset_union_right (le_max_right ..) h))

/-- Building the list backwards from its ear removals. An isolated ear
    can use any remaining edge as its guard. -/
inductive Peelable (E : Shape I V) : Finset I → Prop
  | empty : Peelable E ∅
  | one (i : I) : Peelable E {i}
  | ear {s : Finset I} (i g : I) (fresh : i ∉ s) (hg : g ∈ s)
      (guard : ∀ j ∈ s, ∀ x ∈ E j, x ∈ E i → x ∈ E g)
      (rest : Peelable E s) : Peelable E (insert i s)

theorem peelable_order_le_two {s : Finset I} (h : Peelable E s) : order E s ≤ 2 := by
  induction h with
  | empty => simp [empty_order]
  | one i => simp [singleton_order]
  | @ear s i g fresh hg guard rest ih =>
    have he : Guards E s {i,g} g := by
      intro j hj k hk x hx hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact guard j hj x hx hy
      · exact hy
    have eqs : s ∪ {i,g} = insert i s := by
      ext k
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      by_cases hkg : k = g
      · subst k
        simp [hg]
      · tauto
    rw [← eqs]
    exact (order_glue_le hg (by simp) he).trans
      (max_le ih ((order_le_card E {i,g}).trans Finset.card_le_two))

theorem contained_edge_upper (s : Finset I) (i g : I) (hg : g ∈ s)
    (sub : E i ⊆ E g) : order E (insert i s) ≤ max (order E s) 2 := by
  have he : Guards E s {i,g} g := by
    intro j hj k hk x hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact sub hy
    · exact hy
  have eqs : s ∪ {i,g} = insert i s := by
    ext k
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    by_cases e : k = g
    · subst k
      simp [hg]
    · tauto
  rw [← eqs]
  exact (order_glue_le hg (by simp) he).trans
    (max_le_max_left _ ((order_le_card E {i,g}).trans Finset.card_le_two))

namespace Polygon

abbrev Pt (m : ℕ) := Fin (m+3)

def next {m : ℕ} (i : Pt m) : Pt m :=
  if h : i.val+1 < m+3 then ⟨i.val+1,h⟩ else 0

def edges (m : ℕ) (i : Pt m) : Finset (Pt m) := {i,next i}

def transition {m : ℕ} (i : Pt m) (b : Bool) :=
  if i.val+1 < m+3 then b else !b

private theorem next_ne {m : ℕ} (i : Pt m) : next i ≠ i := by
  intro e
  have h := congrArg Fin.val e
  unfold next at h
  split at h
  · change i.val+1 = i.val at h
    omega
  · change 0 = i.val at h
    omega

def twist (m : ℕ) : Family (edges m) Bool where
  accepts i a := ∃ b : Bool, a i = some b ∧ a (next i) = some (transition i b)
  localize := by
    rintro i a c h ⟨b,hl,hr⟩
    exact ⟨b,(h i (by simp [edges])).symm.trans hl,
      (h (next i) (by simp [edges])).symm.trans hr⟩
  definedOn := by
    rintro i a ⟨b,hl,hr⟩ x hx
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨_,hl⟩
    · exact ⟨_,hr⟩
  live := by
    intro i
    refine ⟨fun x => if x = i then some false else some (transition i false),false,?_,?_⟩
    · simp
    · simp [next_ne]

/-- A cut following `j`; changing the phase gives both rows on any uncut edge. -/
def phase {m : ℕ} (j : Pt m) (b : Bool) (x : Pt m) : Bool :=
  if x.val ≤ j.val then b else !b

theorem phase_step {m : ℕ} {j i : Pt m} (ne : i ≠ j) (b : Bool) :
    phase j b (next i) = transition i (phase j b i) := by
  have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val+1 < m+3
  · by_cases l : i.val ≤ j.val
    · have l' : i.val+1 ≤ j.val := by omega
      simp [phase,next,transition,h,l,l']
    · have l' : ¬ i.val+1 ≤ j.val := by omega
      simp [phase,next,transition,h,l,l']
  · have l : ¬ i.val ≤ j.val := by omega
    simp [phase,next,transition,h,l]

theorem proper_consistent {m : ℕ} {t : Finset (Pt m)} {j : Pt m} (out : j ∉ t) :
    Consistent (twist m) t := by
  rintro i hi a ⟨b,hl,hr⟩
  let c := if i.val ≤ j.val then b else !b
  have at_i : phase j c i = b := by
    by_cases h : i.val ≤ j.val <;> simp [phase,c,h]
  have allstep (k : Pt m) (hk : k ∈ t) := phase_step
    (show k ≠ j from fun e => out (e ▸ hk)) c
  refine ⟨fun x => some (phase j c x),?_,?_⟩
  · intro x hx
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa [at_i] using hl
    · simpa [allstep i hi,at_i] using hr
  · intro k hk
    exact ⟨phase j c k,rfl,congrArg some (allstep k hk)⟩

theorem almost (m : ℕ) : Local (twist m) Finset.univ (m+2) := by
  intro t _ ht
  have h : ∃ j : Pt m, j ∉ t := by
    by_contra! full
    have eqt : t = Finset.univ := Finset.eq_univ_of_forall full
    simp [eqt,Pt] at ht
  obtain ⟨j,hj⟩ := h
  exact proper_consistent hj

theorem impossible (m : ℕ) : ¬ Consistent (twist m) Finset.univ := by
  intro h
  obtain ⟨a,ha⟩ := (twist m).live 0
  obtain ⟨z,_,ok⟩ := h 0 (Finset.mem_univ _) a ha
  have flat (k : ℕ) (hk : k < m+3) : z (⟨k,hk⟩ : Pt m) = z 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Pt m := ⟨k,by omega⟩
      obtain ⟨b,hb,hs⟩ := ok i (Finset.mem_univ _)
      have step : next i = ⟨k+1,hk⟩ := by simp [next,i,hk]
      rw [step] at hs
      have eq : transition i b = b := by simp [transition,i,hk]
      rw [eq] at hs
      exact hs.trans (hb.symm.trans (ih (by omega)))
  let last : Pt m := ⟨m+2,by omega⟩
  obtain ⟨b,hb,hs⟩ := ok last (Finset.mem_univ _)
  have notlt : ¬ (m+2)+1 < m+3 := by omega
  have wrap : next last = 0 := by simp [next,last,notlt]
  have neg : transition last b = !b := by simp [transition,last,notlt]
  rw [wrap,neg] at hs
  have eq := (hb.symm.trans (flat (m+2) (by omega))).trans hs
  cases b <;> contradiction

theorem cycle_order (m : ℕ) : order (edges m) Finset.univ = m+3 := by
  have upper := order_le_card (edges m) Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin,Pt] at upper
  have lower : ¬ order (edges m) Finset.univ ≤ m+2 := by
    intro le
    exact impossible m (((order_le_iff ..).mp le) Bool (twist m) (almost m))
  omega

end Polygon

/-- A sunflower with repeated petals of size zero (one common vertex). -/
def common : Shape (Fin 3) Unit := fun _ => {()}

theorem common_order_le : order common Finset.univ ≤ 2 := by
  apply (order_le_iff ..).2
  intro D d F h i hi a ha
  refine ⟨a,agree_refl _ _,?_⟩
  intro j hj
  have pairOK := h {i,j} (Finset.subset_univ _) Finset.card_le_two
  obtain ⟨b,hab,hb⟩ := pairOK i (by simp) a ha
  exact F.localize j b a (agree_symm hab) (hb j (by simp))

theorem same_intersections_different_orders :
    (∀ i j : Fin 3, ((common i ∩ common j).Nonempty ↔
      (Polygon.edges 0 i ∩ Polygon.edges 0 j).Nonempty)) ∧
    order common Finset.univ ≠ order (Polygon.edges 0) Finset.univ := by
  constructor
  · decide
  · rw [Polygon.cycle_order]
    have := common_order_le
    omega

#print axioms joint_relation_iff
#print axioms order_le_iff
#print axioms order_le_card
#print axioms order_glue_le
#print axioms peelable_order_le_two
#print axioms contained_edge_upper
#print axioms Polygon.cycle_order
#print axioms same_intersections_different_orders

end ConsistencyOrder