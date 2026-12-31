import Init

set_option autoImplicit false

namespace InterfaceModes

variable {X Y Z A B C D : Type} {m n k : Nat}

abbrev Pred (X : Type) := X → Prop
def pre (f : X → Y) (q : Pred Y) : Pred X := fun x => q (f x)

structure Enum (X : Type) where
  items : List X
  full : ∀ x, x ∈ items

def pairs (l : List X) (r : List Y) := l.flatMap fun x => r.map (Prod.mk x)

@[simp] theorem mem_pairs {l : List X} {r : List Y} {z : X × Y} :
    z ∈ pairs l r ↔ z.1 ∈ l ∧ z.2 ∈ r := by
  cases z
  simp [pairs]

theorem flat_bound (l : List X) (f : X → List Y) (k : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem flat_length (l : List X) (f : X → List Y) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      h x (by simp),ih (fun y hy => h y (by simp [hy])),Nat.add_comm]

@[simp] theorem length_pairs (l : List X) (r : List Y) :
    (pairs l r).length = l.length * r.length := flat_length _ _ _ (by simp)

def Enum.prod (e : Enum X) (d : Enum Y) : Enum (X × Y) :=
  ⟨pairs e.items d.items,fun _ => mem_pairs.mpr ⟨e.full _,d.full _⟩⟩

def Enum.fin (n : Nat) : Enum (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

/-- A slot, an empty tuple, and binary concatenation generate finite heterogeneous inputs. -/
structure Grid (X : Type) where
  Box : Type
  hit : Box → Pred X
  atom : X → Box
  singleton : ∀ x y, hit (atom x) y ↔ y = x
  top : Box
  full : ∀ x, hit top x

abbrev slot (X : Type) : Grid X where
  Box := Pred X
  hit p := p
  atom x y := y = x
  singleton _ _ := Iff.rfl
  top _ := True
  full _ := trivial

abbrev nullary : Grid Unit where
  Box := Unit
  hit _ _ := True
  atom _ := ()
  singleton _ _ := iff_of_true trivial rfl
  top := ()
  full _ := trivial

abbrev Grid.prod (s : Grid X) (t : Grid Y) : Grid (X × Y) where
  Box := s.Box × t.Box
  hit b x := s.hit b.1 x.1 ∧ t.hit b.2 x.2
  atom x := (s.atom x.1,t.atom x.2)
  singleton x y := by simp [s.singleton,t.singleton,Prod.ext_iff]
  top := (s.top,t.top)
  full _ := ⟨s.full _,t.full _⟩

abbrev two (X Y : Type) := (slot X).prod (slot Y)
abbrev three (X Y B : Type) := (two X Y).prod (slot B)
abbrev Rect (X Y : Type) := Pred X × Pred Y

variable {s : Grid X} {t : Grid Y} {w : Pred X}

def Safe (s : Grid X) (w : Pred X) (b : s.Box) := ∀ x, s.hit b x → w x
def Covers (s : Grid X) (w : Pred X) (l : List s.Box) :=
  ∀ x, w x ↔ ∃ b ∈ l, s.hit b x
def Separate (s : Grid X) (l : List s.Box) :=
  l.Pairwise (fun a b => ∀ x, s.hit a x → s.hit b x → False)
def Valid (s : Grid X) (w : Pred X) (disjoint : Bool) (l : List s.Box) :=
  Covers s w l ∧ (disjoint = true → Separate s l)
def Budget (s : Grid X) (w : Pred X) (k : Nat) :=
  ∃ l, Covers s w l ∧ l.length ≤ k
def Least (s : Grid X) (w : Pred X) (d : Bool) (n : Nat) :=
  (∃ l, Valid s w d l ∧ l.length = n) ∧ ∀ l, Valid s w d l → n ≤ l.length
abbrev Modes (s : Grid X) (w : Pred X) := Least s w false
abbrev Partitions (s : Grid X) (w : Pred X) := Least s w true

theorem Covers.safe {l : List s.Box} (h : Covers s w l) {b} (hb : b ∈ l) :
    Safe s w b := fun x hx => (h x).mpr ⟨_,hb,hx⟩

theorem Covers.valid {l : List s.Box} (h : Covers s w l) : Valid s w false l :=
  ⟨h,by simp⟩

theorem Least.unique {d} (h : Least s w d m) (g : Least s w d n) : m = n := by
  obtain ⟨l,hl,rfl⟩ := h.1
  obtain ⟨r,hr,rfl⟩ := g.1
  exact Nat.le_antisymm (h.2 r hr) (g.2 l hl)

theorem modes_of_cover {l : List s.Box} (h : Covers s w l)
    (lo : ∀ r, Covers s w r → n ≤ r.length) (len : l.length = n) : Modes s w n :=
  ⟨⟨l,h.valid,len⟩,fun r hr => lo r hr.1⟩

theorem Least.budget {d} (h : Least s w d n) : Budget s w n := by
  obtain ⟨l,g,rfl⟩ := h.1
  exact ⟨l,g.1,Nat.le_refl _⟩

theorem budget_iff (h : Modes s w n) : Budget s w k ↔ n ≤ k := by
  constructor
  · rintro ⟨l,g,len⟩
    exact Nat.le_trans (h.2 l g.valid) len
  · intro le
    obtain ⟨l,g,rfl⟩ := h.1
    exact ⟨l,g.1,le⟩

theorem cover_le_partition (h : Modes s w n) (g : Partitions s w m) : n ≤ m :=
  (budget_iff h).mp g.budget

theorem least_nat {P : Nat → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ P j
    · obtain ⟨j,hj,g⟩ := e
      exact ih j hj g
    · exact ⟨i,hi,fun j g => Nat.le_of_not_gt fun lt => e ⟨j,lt,g⟩⟩

theorem thinning (l : List X) : ∃ r : List X, r.Nodup ∧ r.length ≤ l.length ∧
    ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨r,nd,len,mem⟩ := ih
    by_cases h : x ∈ r
    · refine ⟨r,nd,Nat.le_trans len (Nat.le_succ _),fun y => ?_⟩
      rw [List.mem_cons,← mem]
      exact ⟨Or.inr,fun g => g.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨x::r,List.nodup_cons.mpr ⟨h,nd⟩,Nat.succ_le_succ len,by simp [mem]⟩

theorem finite_valid (e : Enum X) (s : Grid X) (w : Pred X) (d : Bool) :
    ∃ l, Valid s w d l ∧ l.length ≤ e.items.length := by
  classical
  obtain ⟨l,nd,len,same⟩ := thinning (e.items.filter fun x => decide (w x))
  have mem (x) : x ∈ l ↔ w x := by simp [same,e.full]
  refine ⟨l.map s.atom,⟨fun x => ?_,fun _ => ?_⟩,?_⟩
  · constructor
    · exact fun hx => ⟨_,List.mem_map.mpr ⟨x,(mem x).mpr hx,rfl⟩,(s.singleton x x).mpr rfl⟩
    · rintro ⟨b,hb,hx⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact (s.singleton a x).mp hx ▸ (mem a).mp ha
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro x y ne z hx hy
    exact ne (((s.singleton x z).mp hx).symm.trans ((s.singleton y z).mp hy))
  · rw [List.length_map]
    exact Nat.le_trans len (List.length_filter_le _ _)

theorem least_exists (e : Enum X) (s : Grid X) (w : Pred X) (d : Bool) :
    ∃ n, Least s w d n := by
  obtain ⟨l,h,_⟩ := finite_valid e s w d
  obtain ⟨n,g,lo⟩ := least_nat (P := fun n => ∃ r, Valid s w d r ∧ r.length = n)
    ⟨_,l,h,rfl⟩
  exact ⟨n,g,fun r hr => lo _ ⟨r,hr,rfl⟩⟩

noncomputable def number (e : Enum X) (s : Grid X) (w : Pred X) (d : Bool := false) :=
  (least_exists e s w d).choose

theorem number_spec (e : Enum X) (s : Grid X) (w : Pred X) (d : Bool) :
    Least s w d (number e s w d) := (least_exists e s w d).choose_spec

theorem zero_iff (s : Grid X) (w : Pred X) (d : Bool) :
    Least s w d 0 ↔ ∀ x, ¬w x := by
  constructor
  · rintro ⟨⟨l,h,hl⟩,_⟩
    have e := List.eq_nil_of_length_eq_zero hl
    intro x hx
    obtain ⟨b,hb,_⟩ := (h.1 x).mp hx
    simp [e] at hb
  · intro h
    exact ⟨⟨[],⟨by simp [Covers,h],by simp [Separate]⟩,rfl⟩,fun _ _ => Nat.zero_le _⟩

theorem one_iff (s : Grid X) (w : Pred X) (d : Bool) :
    Least s w d 1 ↔ (∃ x, w x) ∧ ∃ b, ∀ x, w x ↔ s.hit b x := by
  classical
  constructor
  · intro h
    have someX : ∃ x, w x := Classical.byContradiction fun no =>
      Nat.one_ne_zero (h.unique ((zero_iff _ _ _).mpr (fun x hx => no ⟨x,hx⟩)))
    obtain ⟨l,hl,len⟩ := h.1
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨someX,b,by simpa [Covers] using hl.1⟩
  · rintro ⟨⟨x,hx⟩,b,h⟩
    refine ⟨⟨[b],⟨by simpa [Covers] using h,by simp [Separate]⟩,rfl⟩,fun l hl => ?_⟩
    obtain ⟨a,ha,_⟩ := (hl.1 x).mp hx
    exact List.length_pos_of_mem ha

theorem everything (s : Grid X) (d : Bool) (x : X) :
    Least s (fun _ => True) d 1 :=
  (one_iff ..).mpr ⟨⟨x,trivial⟩,s.top,fun y => iff_of_true trivial (s.full y)⟩

theorem empty_input (s : Grid X) (w : Pred X) (d : Bool) (empty : X → False) :
    Least s w d 0 := (zero_iff ..).mpr fun x => (empty x).elim

theorem unary (w : Pred X) : Budget (slot X) w 1 :=
  ⟨[w],by intro x; simp,Nat.le_refl _⟩

/- Weakness by product inclusion and by componentwise inclusion. -/
def Weakest (s : Grid X) (w : Pred X) (b : s.Box) :=
  Safe s w b ∧ ∀ a, Safe s w a → ∀ x, s.hit a x → s.hit b x

theorem weakest_iff (s : Grid X) (w : Pred X) (b : s.Box) :
    Weakest s w b ↔ ∀ x, w x ↔ s.hit b x := by
  constructor
  · intro h x
    exact ⟨fun hx => h.2 (s.atom x) (fun y hy => (s.singleton x y).mp hy ▸ hx)
      x ((s.singleton x x).mpr rfl),h.1 x⟩
  · intro h
    exact ⟨fun x => (h x).mpr,fun a ha x hx => (h x).mp (ha x hx)⟩

section Binary
variable {R : Pred (X × Y)}

def Cross (R : Pred (X × Y)) := ∀ p q, R p → R q → R (p.1,q.2)
def projections (R : Pred (X × Y)) : Rect X Y :=
  (fun x => ∃ y, R (x,y),fun y => ∃ x, R (x,y))

theorem cross_iff (R : Pred (X × Y)) :
    Cross R ↔ ∃ b, Weakest (two X Y) R b := by
  constructor
  · intro h
    refine ⟨projections R,(weakest_iff ..).mpr fun (x,y) =>
      ⟨fun hxy => ⟨⟨y,hxy⟩,⟨x,hxy⟩⟩,?_⟩⟩
    rintro ⟨⟨z,hz⟩,⟨a,ha⟩⟩
    exact h _ _ hz ha
  · rintro ⟨b,hb⟩ p q hp hq
    have eq := (weakest_iff ..).mp hb
    exact hb.1 _ ⟨((eq p).mp hp).1,((eq q).mp hq).2⟩

theorem binary_one_iff (R : Pred (X × Y)) (d : Bool) :
    Least (two X Y) R d 1 ↔ (∃ p, R p) ∧ Cross R := by
  rw [one_iff,cross_iff]
  simp only [weakest_iff]

theorem singleton_left (R : Pred (X × Y)) (h : ∀ a b : X, a = b) : Cross R := by
  rintro ⟨x,y⟩ ⟨a,b⟩ _ hq
  change R (x,b)
  rwa [h x a]

theorem singleton_right (R : Pred (X × Y)) (h : ∀ a b : Y, a = b) : Cross R := by
  rintro ⟨x,y⟩ ⟨a,b⟩ hp _
  change R (x,b)
  rwa [h b y]

def Below (a b : Rect X Y) := (∀ x, a.1 x → b.1 x) ∧ (∀ y, a.2 y → b.2 y)
def Greatest (R : Pred (X × Y)) (a : Rect X Y) :=
  Safe (two X Y) R a ∧ ∀ b, Safe (two X Y) R b → Below b a
def Maximal (R : Pred (X × Y)) (a : Rect X Y) :=
  Safe (two X Y) R a ∧ ∀ b, Safe (two X Y) R b → Below a b → Below b a

/-- Empty sides are legal. Both full × empty and empty × full are always safe. -/
theorem greatest_iff (R : Pred (X × Y)) : (∃ a, Greatest R a) ↔ ∀ p, R p := by
  constructor
  · rintro ⟨a,ha,h⟩ p
    exact ha p ⟨(h (fun _ => True,fun _ => False) (fun _ g => g.2.elim)).1 _ trivial,
      (h (fun _ => False,fun _ => True) (fun _ g => g.1.elim)).2 _ trivial⟩
  · exact fun h => ⟨(two X Y).top,fun p _ => h p,fun _ _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩

def left (R : Pred (X × Y)) (q : Pred Y) : Pred X := fun x => ∀ y, q y → R (x,y)
def right (R : Pred (X × Y)) (p : Pred X) : Pred Y := fun y => ∀ x, p x → R (x,y)
def Closed (R : Pred (X × Y)) (a : Rect X Y) :=
  a.1 = left R a.2 ∧ a.2 = right R a.1

theorem maximal_iff (R : Pred (X × Y)) (a : Rect X Y) : Maximal R a ↔ Closed R a := by
  constructor
  · rintro ⟨ha,h⟩
    have l : ∀ x, a.1 x → left R a.2 x := fun x hx y hy => ha (x,y) ⟨hx,hy⟩
    have r : ∀ y, a.2 y → right R a.1 y := fun y hy x hx => ha (x,y) ⟨hx,hy⟩
    have l' := (h (left R a.2,a.2) (fun p g => g.1 p.2 g.2) ⟨l,fun _ => id⟩).1
    have r' := (h (a.1,right R a.1) (fun p g => g.2 p.1 g.1) ⟨fun _ => id,r⟩).2
    exact ⟨funext fun x => propext ⟨l x,l' x⟩,funext fun y => propext ⟨r y,r' y⟩⟩
  · rintro ⟨l,r⟩
    refine ⟨fun p g => (show left R a.2 p.1 from l ▸ g.1) _ g.2,fun b hb ab => ⟨?_,?_⟩⟩
    · intro x hx
      rw [l]
      exact fun y hy => hb (x,y) ⟨hx,ab.2 y hy⟩
    · intro y hy
      rw [r]
      exact fun x hx => hb (x,y) ⟨ab.1 x hx,hy⟩

def close (R : Pred (X × Y)) (a : Rect X Y) : Rect X Y :=
  (left R a.2,right R (left R a.2))

theorem close_maximal (R : Pred (X × Y)) (a : Rect X Y) : Maximal R (close R a) := by
  apply (maximal_iff ..).mpr
  refine ⟨funext fun x => propext ⟨?_,?_⟩,rfl⟩
  · exact fun hx y hy => hy x hx
  · exact fun hx y hy => hx y (fun z hz => hz y hy)

theorem enlarge {a : Rect X Y} (h : Safe (two X Y) R a) : Below a (close R a) :=
  ⟨fun x hx y hy => h (x,y) ⟨hx,hy⟩,fun y hy _ hx => hx y hy⟩

theorem maximal_cover {l : List (Rect X Y)} (h : Covers (two X Y) R l) :
    ∃ r, Covers (two X Y) R r ∧ r.length = l.length ∧ ∀ b ∈ r, Maximal R b := by
  refine ⟨l.map (close R),fun p => ⟨?_,?_⟩,List.length_map _,?_⟩
  · intro hp
    obtain ⟨a,ha,g⟩ := (h p).mp hp
    have e := enlarge (h.safe ha)
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,e.1 _ g.1,e.2 _ g.2⟩
  · rintro ⟨b,hb,g⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact (close_maximal R a).1 p g
  · intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact close_maximal R a

end Binary

def Clash (s : Grid X) (w : Pred X) (x y : X) :=
  ∀ b, Safe s w b → s.hit b x → s.hit b y → False
def Fooling (s : Grid X) (w : Pred X) (l : List X) :=
  (∀ x ∈ l, w x) ∧ l.Pairwise (Clash s w)

theorem fooling_bound {l : List X} {r : List s.Box} (h : Fooling s w l)
    (g : Covers s w r) : l.length ≤ r.length := by
  classical
  have pick (x : {x // x ∈ l}) := (g x.val).mp (h.1 _ x.property)
  let f := fun x => (pick x).choose
  have spec (x) : f x ∈ r ∧ s.hit (f x) x.val := (pick x).choose_spec
  have sub : l.attach.map f ⊆ r := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact (spec x).1
  have pw : l.attach.Pairwise (fun x y => Clash s w x.val y.val) :=
    List.pairwise_map.mp (by simpa using h.2 : (l.attach.map Subtype.val).Pairwise (Clash s w))
  have nd : (l.attach.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ pw
    intro a b clash eq
    change f a = f b at eq
    exact clash _ (g.safe (spec b).1) (eq ▸ (spec a).2) (spec b).2
  simpa using nd.length_le_of_subset sub

theorem fooling_exact {l : List X} (h : Fooling s w l) (len : l.length = n)
    (g : Budget s w n) : Modes s w n := by
  obtain ⟨r,hr,le⟩ := g
  subst n
  exact modes_of_cover hr (fun _ h' => fooling_bound h h') (Nat.le_antisymm le (fooling_bound h hr))

theorem clash_iff (R : Pred (X × Y)) (p q : X × Y) (hp : R p) (hq : R q) :
    Clash (two X Y) R p q ↔ ¬(R (p.1,q.2) ∧ R (q.1,p.2)) := by
  constructor
  · rintro h ⟨a,b⟩
    refine h (fun x => x = p.1 ∨ x = q.1, fun y => y = p.2 ∨ y = q.2)
      ?_ ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inr rfl⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = p.1 ∨ x = q.1 at hx
    change y = p.2 ∨ y = q.2 at hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact hp
    · exact a
    · exact b
    · exact hq
  · exact fun no _ safe u v => no ⟨safe _ ⟨u.1,v.2⟩,safe _ ⟨v.1,u.2⟩⟩

theorem rows (e : Enum X) (R : Pred (X × Y)) : Budget (two X Y) R e.items.length := by
  let f := fun x : X => ((fun z => z = x),fun y => R (x,y))
  refine ⟨e.items.map f,fun (x,y) => ⟨fun h =>
    ⟨_,List.mem_map.mpr ⟨x,e.full x,rfl⟩,rfl,h⟩,?_⟩,by simp⟩
  rintro ⟨b,hb,h⟩
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
  have eq : x = z := h.1
  exact eq.symm ▸ (show R (z,y) from h.2)

def diagonal (X : Type) : Pred (X × X) := fun p => p.1 = p.2

theorem diagonal_fooling (l : List X) (nd : l.Nodup) :
    Fooling (two X X) (diagonal X) (l.map fun x => (x,x)) := by
  constructor
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    rfl
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro x y ne _ safe u v; exact ne (safe (x,y) ⟨u.1,v.2⟩)

theorem diagonal_modes (e : Enum X) (nd : e.items.Nodup) :
    Modes (two X X) (diagonal X) e.items.length :=
  fooling_exact (diagonal_fooling _ nd) (List.length_map _) (rows e _)

namespace Bits
def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def enum : (n : Nat) → Enum (Word n)
  | 0 => ⟨[()],fun x => List.Mem.head _⟩
  | n+1 => Enum.prod (X := Bool) ⟨[false,true],fun b => by cases b <;> simp⟩ (enum n)

theorem length (n) : (enum n).items.length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pairs [false,true] (enum n).items).length = _
    rw [length_pairs,ih,Nat.pow_succ,Nat.mul_comm]
    rfl

theorem distinct (n) : (enum n).items.Nodup := by
  induction n with
  | zero => change ([()] : List Unit).Nodup; simp
  | succ n ih =>
    change (pairs [false,true] (enum n).items).Nodup
    simp only [pairs,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have inj (b : Bool) : ((enum n).items.map (Prod.mk b)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) ih
    refine List.nodup_append.mpr ⟨inj _,inj _,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    cases eq

def equal : (n : Nat) → Word n × Word n → Bool
  | 0, _ => true
  | n+1, (x,y) => (x.1 == y.1) && equal n (x.2,y.2)

theorem equal_spec (n) (p : Word n × Word n) : equal n p = true ↔ p.1 = p.2 := by
  induction n with
  | zero => exact iff_of_true rfl (by change (_ : Unit) = _; rfl)
  | succ n ih =>
    change ((p.1.1 == p.2.1) && equal n (p.1.2,p.2.2)) = true ↔
      (p.1 : Bool × Word n) = p.2
    simp [ih]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem exponential (n) :
    Modes (two (Word n) (Word n)) (pre (equal n) (fun b => b = true)) (2^n) := by
  have eq : pre (equal n) (fun b => b = true) = diagonal (Word n) :=
    funext fun p => propext (equal_spec n p)
  rw [eq,← length n]
  exact diagonal_modes _ (distinct n)
end Bits

namespace Gap

def off (X : Type) : Pred (X × X) := fun p => p.1 ≠ p.2

theorem crossing {p q : X × X} (hp : off X p) (hq : off X q)
    (h : Clash (two X X) (off X) p q) :
    (p.1 = q.2 ∨ q.1 = p.2) ∧ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have a := (clash_iff _ _ _ hp hq).mp h
  unfold off at *
  simp only at a
  grind

theorem at_most_three {l : List (X × X)} (h : Fooling (two X X) (off X) l) :
    l.length ≤ 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,l⟩⟩⟩⟩ <;> try (solve | simp)
  obtain ⟨inW,pw⟩ := h
  have ha := inW a (by simp)
  have hb := inW b (by simp)
  have hc := inW c (by simp)
  have hd := inW d (by simp)
  simp only [List.pairwise_cons] at pw
  have ab := crossing ha hb (pw.1 b (by simp))
  have ac := crossing ha hc (pw.1 c (by simp))
  have ad := crossing ha hd (pw.1 d (by simp))
  have bc := crossing hb hc (pw.2.1 c (by simp))
  have bd := crossing hb hd (pw.2.1 d (by simp))
  have cd := crossing hc hd (pw.2.2.1 d (by simp))
  grind

abbrev I := Fin 4
abbrev Code := Bool × Bool × Bool
def chain : Code → Fin 3
  | (false,true,_) => 1
  | (_,false,true) => 2
  | _ => 0

def incl (a b : Code) :=
  (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧
    (a.2.2 = true → b.2.2 = true)

theorem comparable (a b : Code) (h : chain a = chain b) : incl a b ∨ incl b a := by
  rcases a with ⟨_|_,_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_,_|_⟩ <;>
    simp [incl,chain] at *

theorem four (a b c : Rect I I) (h : Covers (two I I) (off I) [a,b,c]) : False := by
  classical
  let code := fun x => (decide (a.1 x),decide (b.1 x),decide (c.1 x))
  have eq (x y : I) (le : incl (code x) (code y)) : x = y := by
    simp only [code,incl,decide_eq_true_eq] at le
    have xy := h (x,y)
    have yy := h (y,y)
    change x ≠ y ↔ ∃ r ∈ [a,b,c], r.1 x ∧ r.2 y at xy
    change y ≠ y ↔ ∃ r ∈ [a,b,c], r.1 y ∧ r.2 y at yy
    apply Classical.byContradiction
    intro ne
    obtain ⟨r,hr,l,u⟩ := xy.mp ne
    apply (yy.mpr ⟨r,hr,?_,u⟩) rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact le.1 l
    · exact le.2.1 l
    · exact le.2.2 l
  let f := fun x => chain (code x)
  have nd : ((List.finRange 4).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange 4)
    intro x y ne same
    exact ne ((comparable _ _ same).elim (eq x y) (fun e => (eq y x e).symm))
  have le := nd.length_le_of_subset (l₂ := List.finRange 3) (fun _ _ => List.mem_finRange _)
  simp at le

theorem exact_four : Modes (two I I) (off I) 4 := by
  obtain ⟨r,hr,len⟩ := rows (Enum.fin 4) (off I)
  have low (l) (h : Covers (two I I) (off I) l) : 4 ≤ l.length := by
    have e : ∃ b, b ∈ l := by
      obtain ⟨b,hb,_⟩ := (h (0,1)).mp (by change (0 : I) ≠ 1; decide)
      exact ⟨b,hb⟩
    rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨z,l⟩⟩⟩⟩
    · simp at e
    · exact (four a a a (by simpa [Covers] using h)).elim
    · exact (four a b b (by simpa [Covers] using h)).elim
    · exact (four a b c h).elim
    · simp
  exact modes_of_cover hr low (Nat.le_antisymm len (low r hr))

theorem gap {l : List (I × I)} (h : Fooling (two I I) (off I) l) :
    l.length < 4 ∧ Modes (two I I) (off I) 4 := ⟨Nat.lt_succ_of_le (at_most_three h),exact_four⟩

end Gap

/- Substitution consumes only predicates on leaves. -/
def composite (f : X × Y → Z) (g : Z × B → C) : (X × Y) × B → C :=
  fun p => g (f p.1,p.2)

def expand (l : List (Rect Z B)) (r : Rect Z B → List (Rect X Y)) :=
  l.flatMap fun a => (r a).map fun b => (b,a.2)

def cost (l : List (Rect Z B)) (r : Rect Z B → List (Rect X Y)) :=
  (l.map fun a => (r a).length).sum

theorem expand_length (l : List (Rect Z B)) (r : Rect Z B → List (Rect X Y)) :
    (expand l r).length = cost l r := by simp [expand,cost,List.length_flatMap]

section Composition
variable {f : X × Y → Z} {g : Z × B → C} {q : Pred C}
  {l : List (Rect Z B)} {r : Rect Z B → List (Rect X Y)}

theorem substitution (outer : Covers (two Z B) (pre g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (pre f a.1) (r a)) :
    Covers (three X Y B) (pre (composite f g) q) (expand l r) := by
  intro p
  constructor
  · intro hp
    obtain ⟨a,ha,ha₁,ha₂⟩ := (outer (f p.1,p.2)).mp hp
    obtain ⟨b,hb,hp'⟩ := (inner a ha p.1).mp ha₁
    exact ⟨(b,a.2),List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,hp',ha₂⟩
  · rintro ⟨c,hc,hp⟩
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (outer (f p.1,p.2)).mpr ⟨a,ha,(inner a ha p.1).mpr ⟨b,hb,hp.1⟩,hp.2⟩

theorem composition_bound (outer : Covers (two Z B) (pre g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (pre f a.1) (r a)) :
    Budget (three X Y B) (pre (composite f g) q) (cost l r) :=
  ⟨_,substitution outer inner,Nat.le_of_eq (expand_length ..)⟩

/-- With repetitions allowed among the three points, all monochromatic
coordinate recombinations must pass. No choice of local covers enters this test. -/
def Coloring (W : Pred ((X × Y) × B)) (k : Nat) :=
  ∃ c : {p // W p} → Fin k, ∀ u v z, c u = c v → c u = c z →
    W ((u.val.1.1,v.val.1.2),z.val.2)

theorem coloring_iff (W : Pred ((X × Y) × B)) (k : Nat) :
    Coloring W k ↔ Budget (three X Y B) W k := by
  constructor
  · rintro ⟨c,ok⟩
    let box := fun i : Fin k =>
      (((fun x => ∃ u, c u = i ∧ u.val.1.1 = x),
        (fun y => ∃ u, c u = i ∧ u.val.1.2 = y)),
        (fun b => ∃ u, c u = i ∧ u.val.2 = b))
    refine ⟨(List.finRange k).map box,fun p => ⟨?_,?_⟩,by simp⟩
    · intro hp
      let u := (⟨p,hp⟩ : {p // W p})
      exact ⟨box (c u),List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,
        ⟨⟨u,rfl,rfl⟩,⟨u,rfl,rfl⟩⟩,⟨u,rfl,rfl⟩⟩
    · rintro ⟨a,ha,h⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨⟨u,hu,ex⟩,⟨v,hv,ey⟩⟩,⟨z,hz,eb⟩⟩ := h
      have good := ok u v z (hu.trans hv.symm) (hu.trans hz.symm)
      rw [ex,ey,eb] at good
      exact good
  · rintro ⟨l,h,le⟩
    have witness (u : {p // W p}) : ∃ i : Fin l.length, (three X Y B).hit (l.get i) u.val := by
      obtain ⟨b,hb,g⟩ := (h _).mp u.property
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
      exact ⟨i,g⟩
    let f := fun u => (witness u).choose
    have hit (u) : (three X Y B).hit (l.get (f u)) u.val := (witness u).choose_spec
    refine ⟨fun u => Fin.castLE le (f u),fun u v z ev ez => ?_⟩
    have hv := hit v
    have hz := hit z
    rw [← show f u = f v from Fin.ext (congrArg (@Fin.val k) ev)] at hv
    rw [← show f u = f z from Fin.ext (congrArg (@Fin.val k) ez)] at hz
    exact h.safe (l.get_mem (f u)) _ ⟨⟨(hit u).1.1,hv.1.2⟩,hz.2⟩

theorem composition_exact_iff (outer : Covers (two Z B) (pre g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (pre f a.1) (r a)) :
    Modes (three X Y B) (pre (composite f g) q) (cost l r) ↔
    ∀ k, k < cost l r → ¬ Coloring (pre (composite f g) q) k := by
  constructor
  · intro h k lt c
    exact Nat.not_le_of_lt lt ((budget_iff h).mp ((coloring_iff ..).mp c))
  · intro h
    refine modes_of_cover (substitution outer inner) ?_ (expand_length ..)
    exact fun a ha => Nat.le_of_not_gt fun lt =>
      h _ lt ((coloring_iff ..).mpr ⟨a,ha,Nat.le_refl _⟩)

theorem composition_tight (outer : Covers (two Z B) (pre g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (pre f a.1) (r a))
    {ps} (h : Fooling (three X Y B) (pre (composite f g) q) ps)
    (size : ps.length = cost l r) :
    Modes (three X Y B) (pre (composite f g) q) (cost l r) :=
  fooling_exact h size (composition_bound outer inner)

end Composition

/- Demand propagation. An individual demand can use just the indicated local budgets. -/
theorem pull_cover {f : X → Y} {R : Pred Y} {l : List t.Box}
    (outer : Covers t R l)
    (inner : ∀ b ∈ l, Budget s (pre f (t.hit b)) k) :
    Budget s (pre f R) (l.length * k) := by
  let r := fun a : {b // b ∈ l} => (inner a.val a.property).choose
  have spec (a) : Covers s (pre f (t.hit a.val)) (r a) ∧ (r a).length ≤ k :=
    (inner _ a.property).choose_spec
  refine ⟨l.attach.flatMap r,fun x => ⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨b,hb,g⟩ := (outer (f x)).mp hx
    let a : {b // b ∈ l} := ⟨b,hb⟩
    obtain ⟨u,hu,hx'⟩ := ((spec a).1 x).mp g
    exact ⟨u,List.mem_flatMap.mpr ⟨a,List.mem_attach ..,hu⟩,hx'⟩
  · rintro ⟨u,hu,hx⟩
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hu
    exact (outer (f x)).mpr ⟨_,a.property,(spec a).1.safe ha x hx⟩
  · simpa using flat_bound l.attach r k (fun a _ => (spec a).2)

theorem tensor_budget {v : Pred Y} (a : Budget s w m) (b : Budget t v n) :
    Budget (s.prod t) (fun p => w p.1 ∧ v p.2) (m*n) := by
  obtain ⟨l,hl,ll⟩ := a
  obtain ⟨r,hr,lr⟩ := b
  refine ⟨pairs l r,fun p => ⟨?_,?_⟩,by rw [length_pairs]; exact Nat.mul_le_mul ll lr⟩
  · rintro ⟨u,v⟩
    obtain ⟨i,hi,gi⟩ := (hl _).mp u
    obtain ⟨j,hj,gj⟩ := (hr _).mp v
    exact ⟨(i,j),mem_pairs.mpr ⟨hi,hj⟩,gi,gj⟩
  · rintro ⟨z,hz,u,v⟩
    have h := mem_pairs.mp hz
    exact ⟨hl.safe h.1 _ u,hr.safe h.2 _ v⟩

def Lifts (s : Grid X) (t : Grid Y) (f : X → Y) (k : Nat) :=
  ∀ b, Budget s (pre f (t.hit b)) k

theorem serial {u : Grid Z} {f : X → Y} {g : Y → Z}
    (a : Lifts s t f m) (b : Lifts t u g n) : Lifts s u (g ∘ f) (n*m) := by
  intro c
  obtain ⟨l,hl,len⟩ := b c
  obtain ⟨r,hr,lr⟩ := pull_cover (s := s) (f := f) hl (fun i _ => a i)
  exact ⟨r,hr,Nat.le_trans lr (Nat.mul_le_mul_right _ len)⟩

theorem parallel {u : Grid A} {v : Grid B} {f : X → A} {g : Y → B}
    (a : Lifts s u f m) (b : Lifts t v g n) :
    Lifts (s.prod t) (u.prod v) (fun p => (f p.1,g p.2)) (m*n) :=
  fun c => tensor_budget (a c.1) (b c.2)

/-- Forests use disjoint input blocks. Joining wires costs no operation.
An operation counts once, independently of arity. -/
inductive Built (m : Nat) : {X Y : Type} → Grid X → Grid Y → (X → Y) → Nat → Prop where
  | wire {X : Type} (s : Grid X) : Built m s s id 0
  | gate {X Y : Type} {s : Grid X} {f : X → Y} :
      (∀ Q, Budget s (pre f Q) m) → Built m s (slot Y) f 1
  | beside {X Y A B : Type} {s : Grid X} {t : Grid Y} {u : Grid A} {v : Grid B} {f : X → A} {g : Y → B}
      {i j} : Built m s u f i → Built m t v g j →
        Built m (s.prod t) (u.prod v) (fun p => (f p.1,g p.2)) (i+j)
  | feed {X Y Z : Type} {s : Grid X} {t : Grid Y} {u : Grid Z} {f : X → Y} {g : Y → Z} {i j} :
      Built m s t f i → Built m t u g j → Built m s u (g ∘ f) (i+j)

theorem tree_bound {f : X → Y} (h : Built m s t f n) : Lifts s t f (m^n) := by
  induction h with
  | wire s =>
    intro b
    exact ⟨[b],by simp [Covers,pre],by simp⟩
  | gate h => rw [Nat.pow_one]; exact h
  | beside _ _ a b => rw [Nat.pow_add]; exact parallel a b
  | feed _ _ a b => rw [Nat.pow_add,Nat.mul_comm]; exact serial a b

theorem tree_modes {f : X → Y} (h : Built m s (slot Y) f n) (Q : Pred Y)
    (e : Enum X) : number e s (pre f Q) ≤ m^n :=
  (budget_iff (number_spec _ _ _ false)).mp (tree_bound h Q)

theorem flat_pairwise {l : List X} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → List Y) (pw : l.Pairwise R) (inside : ∀ x, (f x).Pairwise S)
    (between : ∀ x y, R x y → ∀ a ∈ f x, ∀ b ∈ f y, S a b) :
    (l.flatMap f).Pairwise S := by
  induction pw with
  | nil => simp
  | @cons x xs rel _ ih =>
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨inside x,ih,?_⟩
    intro a ha b hb
    obtain ⟨y,hy,g⟩ := List.mem_flatMap.mp hb
    exact between x y (rel y hy) a ha b g

namespace Paths

abbrev State (m : Nat) := Option (Fin m)
abbrev Edge (m : Nat) := Fin m × Fin m
def live (a : State m) := a.isSome = true

/-- A matching edge advances the state. For a singleton alphabet the gate is total. -/
def step (p : State m × Edge m) : State m :=
  if m = 1 ∨ p.1 = some p.2.1 then some p.2.2 else none

theorem mismatch (x y z : Fin m) (ne : x ≠ y) : step (some x,(y,z)) = none := by
  have h : m ≠ 1 := by
    intro h
    apply ne
    apply Fin.ext
    omega
  simp [step,ne,h]

theorem step_budget (Q : Pred (State m)) :
    Budget (two (State m) (Edge m)) (pre step Q) m := by
  let rect := fun i : Fin m =>
    ((fun a : State m => a = some i ∨ (a = none ∧ (m = 1 ∨ Q none))),
     (fun e : Edge m => Q (step (some i,e))))
  refine ⟨(List.finRange m).map rect,fun (a,e) => ⟨?_,?_⟩,by simp⟩
  · change Q (step (a,e)) → _
    intro h
    have mem (i) : rect i ∈ (List.finRange m).map rect := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    cases a with
    | some i => exact ⟨_,mem i,.inl rfl,h⟩
    | none =>
      by_cases one : m = 1
      · refine ⟨_,mem e.1,.inr ⟨rfl,.inl one⟩,?_⟩
        change Q (step (some e.1,e))
        simpa [step,one] using h
      have qn : Q none := by simpa [step,one] using h
      have other : ∃ i : Fin m, i ≠ e.1 := by
        have pos := e.1.isLt
        by_cases z : e.1.val = 0
        · exact ⟨⟨1,by omega⟩,fun eq => by have := congrArg Fin.val eq; simp [z] at this⟩
        · exact ⟨⟨0,by omega⟩,fun eq => z (congrArg Fin.val eq.symm)⟩
      obtain ⟨i,ne⟩ := other
      refine ⟨_,mem i,.inr ⟨rfl,.inr qn⟩,?_⟩
      change Q (step (some i,(e.1,e.2)))
      rwa [mismatch i _ _ ne]
  · rintro ⟨r,hr,g⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    change (a = some i ∨ a = none ∧ (m = 1 ∨ Q none)) ∧ Q (step (some i,e)) at g
    change Q (step (a,e))
    obtain ⟨a1,q⟩ := g
    rcases a1 with rfl | ⟨rfl,h⟩
    · exact q
    · by_cases one : m = 1
      · simpa [step,one] using q
      · simpa [step,one] using h.resolve_left one

structure Path (m n : Nat) where
  Input : Type
  finite : Enum Input
  grid : Grid Input
  run : Input → State m
  built : Built m grid (slot (State m)) run n
  pts : Fin m → List Input
  size : ∀ t, (pts t).length = m^n
  endsAt : ∀ t, ∀ x ∈ pts t, run x = some t
  conflict : ∀ t, (pts t).Pairwise (Clash grid (pre run live))

def start (m : Nat) : Path m 0 where
  Input := State m
  finite := ⟨none :: (List.finRange m).map some,fun a => by
    cases a with
    | none => simp
    | some i => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))⟩
  grid := slot _
  run := id
  built := .wire _
  pts t := [some t]
  size _ := by simp
  endsAt _ _ h := List.mem_singleton.mp h
  conflict _ := by simp

variable (P : Path m n)

def extendRun (x : P.Input × Edge m) := step (P.run x.1,x.2)
def block (t i : Fin m) := (P.pts i).map (fun x => (x,(i,t)))

theorem extend_live {x : P.Input} {e : Edge m} (h : live (extendRun P (x,e))) :
    live (P.run x) ∨ m = 1 := by
  cases eq : P.run x with
  | some _ => exact .inl rfl
  | none =>
    by_cases one : m = 1
    · exact .inr one
    · simp [extendRun,eq,step,one,live] at h

theorem inside (t i : Fin m) (many : m ≠ 1) :
    (block P t i).Pairwise (Clash (P.grid.prod (slot (Edge m))) (pre (extendRun P) live)) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (P.conflict i)
  intro x y old b safe u v
  exact old b.1 (fun z hz =>
    (extend_live P (x := z) (e := (i,t)) (safe (z,(i,t)) ⟨hz,u.2⟩)).resolve_right many) u.1 v.1

theorem conflict_step (t : Fin m) :
    ((List.finRange m).flatMap (block P t)).Pairwise
      (Clash (P.grid.prod (slot (Edge m))) (pre (extendRun P) live)) := by
  apply flat_pairwise _ (List.nodup_finRange m)
  · intro i
    by_cases one : m = 1
    · have len : (block P t i).length = 1 := by simp [block,P.size,one]
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp len
      rw [hx]; simp
    · exact inside P t i one
  · intro i j ne a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro r safe u v
    have pass : live (step (P.run x,(j,t))) := safe (x,(j,t)) ⟨u.1,v.2⟩
    rw [P.endsAt _ _ hx,mismatch _ _ _ ne] at pass
    cases pass

def advance : Path m (n+1) where
  Input := P.Input × Edge m
  finite := P.finite.prod ((Enum.fin m).prod (Enum.fin m))
  grid := P.grid.prod (slot (Edge m))
  run := extendRun P
  built := .feed (.beside P.built (.wire (slot (Edge m)))) (.gate step_budget)
  pts t := (List.finRange m).flatMap (block P t)
  size t := by
    rw [flat_length _ _ (m^n) (by simp [block,P.size]),List.length_finRange,Nat.pow_succ,Nat.mul_comm]
  endsAt t x hx := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    simp [extendRun,P.endsAt _ _ hz,step]
  conflict := conflict_step P

def path (m : Nat) : (n : Nat) → Path m n
  | 0 => start m
  | n+1 => advance (path m n)

theorem sharp (t : Fin m) :
    Modes P.grid (pre P.run live) (m^n) :=
  fooling_exact (l := P.pts t)
    ⟨fun x hx => by unfold pre; rw [P.endsAt t x hx]; rfl,P.conflict t⟩
    (P.size t) (tree_bound P.built live)

end Paths

theorem budget_zero {s : Grid X} {w : Pred X} (h : Budget s w 0) : Modes s w 0 := by
  obtain ⟨l,g,len⟩ := h
  exact modes_of_cover g (fun _ _ => Nat.zero_le _) (Nat.eq_zero_of_le_zero len)

theorem tree_sharp (m n : Nat) :
    ∃ (X : Type) (_ : Enum X) (s : Grid X) (f : X → Paths.State m) (Q : Pred (Paths.State m)),
      Built m s (slot (Paths.State m)) f n ∧ Modes s (pre f Q) (m^n) := by
  cases n with
  | zero =>
    exact ⟨_,(Paths.start m).finite,_,_,fun _ => True,(Paths.start m).built,
      everything _ false (none : Paths.State m)⟩
  | succ n =>
    let P := Paths.path m (n+1)
    refine ⟨_,P.finite,_,_,Paths.live,P.built,?_⟩
    by_cases pos : 0 < m
    · exact Paths.sharp P ⟨0,pos⟩
    have zero : m^(n+1) = 0 := by rw [Nat.pow_succ,show m = 0 by omega,Nat.mul_zero]
    have bound := tree_bound P.built Paths.live
    rw [zero] at bound ⊢
    exact budget_zero bound

theorem append_unit (s : Grid X) (w : Pred X) (h : Modes s w n) :
    Modes (s.prod (slot Unit)) (fun p => w p.1) n := by
  obtain ⟨l,hl,rfl⟩ := h.1
  let box := fun a : s.Box => (a,fun _ : Unit => True)
  have upper : Covers (s.prod (slot Unit)) (fun p => w p.1) (l.map box) := by
    intro p
    constructor
    · intro hp
      obtain ⟨b,hb,hp⟩ := (hl.1 _).mp hp
      exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,hp,trivial⟩
    · rintro ⟨a,ha,hp⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hl.1.safe hb _ hp.1
  refine modes_of_cover upper ?_ (List.length_map _)
  intro r hr
  classical
  let good := r.filter (fun a => decide (a.2 ()))
  have proj : Covers s w (good.map Prod.fst) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,hg⟩ := (hr (x,())).mp hx
      exact ⟨a.1,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hg.2⟩,rfl⟩,hg.1⟩
    · rintro ⟨b,hb,hx⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      obtain ⟨mem,test⟩ := List.mem_filter.mp ha
      exact hr.safe mem (x,()) ⟨hx,of_decide_eq_true test⟩
  have le := h.2 _ proj.valid
  rw [List.length_map] at le
  exact Nat.le_trans le (List.length_filter_le _ _)

namespace Countermodels

/-- Two gates with one mode each for their separately specified demands. -/
theorem unrelated (n : Nat) :
    ∃ (f : Fin (n+1) × Fin (n+1) → Fin (n+1) × Fin (n+1))
      (g : (Fin (n+1) × Fin (n+1)) × Unit → Fin (n+1) × Fin (n+1))
      (P Q : Pred (Fin (n+1) × Fin (n+1))),
    Modes (two _ _) (pre f P) 1 ∧ Modes (two _ _) (pre g Q) 1 ∧
      Modes (three _ _ _) (pre (composite f g) Q) (n+1) := by
  let I := Fin (n+1)
  let x : I := ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨id,Prod.fst,fun _ => True,diagonal I,everything _ false (x,x),?_,?_⟩
  · exact (one_iff ..).mpr ⟨⟨((x,x),()),rfl⟩,(diagonal I,fun _ => True),
      fun _ => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩⟩
  · have h := diagonal_modes (Enum.fin (n+1)) (List.nodup_finRange _)
    simp only [Enum.fin,List.length_finRange] at h
    exact append_unit _ _ h

theorem inner_collapse (n : Nat) :
    ∃ (f : Bits.Word n × Bits.Word n → Bool) (g : Bool × Unit → Bool),
      Modes (two _ _) (pre f (fun b => b = true)) (2^n) ∧
      Modes (three _ _ _) (pre (composite f g) (fun b => b = true)) 1 := by
  have ex : ∃ x : Bits.Word n, True := by
    cases he : (Bits.enum n).items with
    | nil =>
      have len := Bits.length n
      rw [he,List.length_nil] at len
      exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (show 0 < 2 by decide) (n := n))) len.symm)
    | cons x _ => exact ⟨x,trivial⟩
  obtain ⟨x,_⟩ := ex
  refine ⟨Bits.equal n,fun _ => true,Bits.exponential n,(one_iff ..).mpr
    ⟨⟨((x,x),()),rfl⟩,(three _ _ _).top,fun p => iff_of_true rfl ((three _ _ _).full p)⟩⟩

def gate (p : Option Bool × Bool) := decide (p.1 = none ∨ p.1 = some p.2)
def inner : Unit × Unit → Option Bool := fun _ => none
def yes : Pred Bool := fun b => b = true
def col (i : Bool) : Rect (Option Bool) Bool :=
  (fun a => a = none ∨ a = some i, fun b => b = i)
def outerBoxes := [col false,col true]
def subBoxes (_ : Rect (Option Bool) Bool) : List (Rect Unit Unit) := [(two Unit Unit).top]

theorem outer_cover : Covers (two _ _) (pre gate yes) outerBoxes := by
  rintro ⟨a,b⟩
  change yes (gate (a,b)) ↔ ∃ r ∈ [col false,col true], r.1 a ∧ r.2 b
  cases b <;> simp [gate,yes,col]

theorem outer_two : Modes (two _ _) (pre gate yes) 2 := by
  apply fooling_exact (l := [(some false,false),(some true,true)]) _ rfl
    ⟨outerBoxes,outer_cover,Nat.le_refl _⟩
  constructor
  · simp [pre,yes,gate]
  · simp
    refine (clash_iff (pre gate yes) (some false,false) (some true,true) rfl rfl).mpr ?_
    simp [pre,yes,gate]

theorem sub_optimal (a) (ha : a ∈ outerBoxes) :
    Covers (two _ _) (pre inner a.1) (subBoxes a) ∧ Modes (two _ _) (pre inner a.1) 1 := by
  have ok : a.1 none := by
    simp [outerBoxes] at ha
    rcases ha with rfl|rfl <;> exact .inl rfl
  have full (p) : pre inner a.1 p ↔ (two Unit Unit).hit (two Unit Unit).top p :=
    iff_of_true ok ((two Unit Unit).full p)
  exact ⟨fun p => by simpa [subBoxes] using full p,
    (one_iff ..).mpr ⟨⟨((),()),ok⟩,_,full⟩⟩

/-- Both local levels are optimal. Two nonempty lifted modes coincide. -/
theorem strict_substitution :
    Modes (two _ _) (pre gate yes) outerBoxes.length ∧
    (∀ a ∈ outerBoxes, Modes (two _ _) (pre inner a.1) (subBoxes a).length) ∧
    Covers (three _ _ _) (pre (composite inner gate) yes) (expand outerBoxes subBoxes) ∧
    cost outerBoxes subBoxes = 2 ∧ Modes (three _ _ _) (pre (composite inner gate) yes) 1 := by
  refine ⟨outer_two,fun a ha => (sub_optimal a ha).2,
    substitution outer_cover (fun a ha => (sub_optimal a ha).1),rfl,?_⟩
  have ok (p) : pre (composite inner gate) yes p := by simp [pre,composite,inner,gate,yes]
  exact (one_iff ..).mpr ⟨⟨(((),()),false),ok _⟩,(three Unit Unit Bool).top,
    fun p => iff_of_true (ok p) ((three Unit Unit Bool).full p)⟩

end Countermodels

/- Finite codes for all slot predicates and all products. -/
namespace Search

structure Codec (s : Grid X) where
  Code : Type
  pool : List Code
  decode : Code → s.Box
  test : Code → X → Bool
  correct : ∀ a x, test a x = true ↔ s.hit (decode a) x
  onto : ∀ b, ∃ a ∈ pool, decode a = b

def subsets : List X → List (List X)
  | [] => [[]]
  | x::l => let r := subsets l; r ++ r.map (x :: ·)

theorem filter_subset (l : List X) (p : X → Bool) : l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)

def basic [DecidableEq X] (e : Enum X) : Codec (slot X) where
  Code := List X
  pool := subsets e.items
  decode a x := x ∈ a
  test a x := decide (x ∈ a)
  correct _ _ := decide_eq_true_eq ..
    |>.to_iff
  onto p := by
    classical
    let f := fun x => decide (p x)
    exact ⟨_,filter_subset e.items f,funext fun x => propext (by simp [f,e.full])⟩

def emptyTuple : Codec nullary where
  Code := Unit
  pool := [()]
  decode _ := ()
  test _ _ := true
  correct _ _ := iff_of_true rfl trivial
  onto _ := ⟨(),List.Mem.head _,rfl⟩

def Codec.prod (a : Codec s) (b : Codec t) : Codec (s.prod t) where
  Code := a.Code × b.Code
  pool := pairs a.pool b.pool
  decode c := (a.decode c.1,b.decode c.2)
  test c x := a.test c.1 x.1 && b.test c.2 x.2
  correct c x := Bool.and_eq_true_iff.trans (and_congr (a.correct _ _) (b.correct _ _))
  onto z := by
    obtain ⟨i,hi,ei⟩ := a.onto z.1
    obtain ⟨j,hj,ej⟩ := b.onto z.2
    exact ⟨(i,j),mem_pairs.mpr ⟨hi,hj⟩,Prod.ext ei ej⟩

def pairTest (p : A → A → Bool) : List A → Bool
  | [] => true
  | x::l => l.all (p x) && pairTest p l

theorem pairTest_spec (p : A → A → Bool) (l : List A) :
    pairTest p l = true ↔ l.Pairwise (fun x y => p x y = true) := by
  induction l with
  | nil => simp [pairTest]
  | cons x l ih => simp [pairTest,List.all_eq_true,ih]

variable (e : Enum X) (a : Codec s) (p : X → Bool) (d : Bool)

def target (p : X → Bool) : Pred X := fun x => p x = true
def apart (b c : a.Code) : Bool := e.items.all fun x => !(a.test b x && a.test c x)

theorem apart_spec (b c : a.Code) :
    apart e a b c = true ↔ ∀ x, s.hit (a.decode b) x → s.hit (a.decode c) x → False := by
  rw [apart,List.all_eq_true]
  constructor
  · intro h x hb hc
    have f := h x (e.full x)
    simp [(a.correct _ _).mpr hb,(a.correct _ _).mpr hc] at f
  · intro h x _
    have no : ¬(a.test b x = true ∧ a.test c x = true) :=
      fun ⟨hb,hc⟩ => h x ((a.correct _ _).mp hb) ((a.correct _ _).mp hc)
    cases h₁ : a.test b x <;> cases h₂ : a.test c x <;> simp_all

def check (l : List a.Code) : Bool :=
  (e.items.all fun x => p x == l.any (fun b => a.test b x)) &&
    (!d || pairTest (apart e a) l)

theorem check_spec (l : List a.Code) :
    check e a p d l = true ↔ Valid s (target p) d (l.map a.decode) := by
  have sep : pairTest (apart e a) l = true ↔ Separate s (l.map a.decode) := by
    rw [pairTest_spec,Separate,List.pairwise_map]
    simp only [apart_spec]
  have cov (x : X) : (p x == l.any (fun b => a.test b x)) = true ↔
      (target p x ↔ ∃ b ∈ l.map a.decode, s.hit b x) := by
    rw [beq_iff_eq,Bool.eq_iff_iff,List.any_eq_true]
    unfold target
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨b,hb,g⟩
      exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,(a.correct _ _).mp g⟩
    · rintro ⟨b,hb,g⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact ⟨c,hc,(a.correct _ _).mpr g⟩
  rw [check,Bool.and_eq_true_iff,List.all_eq_true,Valid]
  exact and_congr ⟨fun h x => (cov x).mp (h x (e.full x)),fun h x _ => (cov x).mpr (h x)⟩
    (by cases d <;> simp [sep])

def words (pool : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => pool.flatMap fun x => (words pool k).map (x :: ·)

theorem word_length {pool : List A} {l : List A} (h : l ∈ words pool n) :
    l.length = n := by
  induction n generalizing l with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    simp [ih hr]

theorem word_complete (l : List s.Box) :
    ∃ r ∈ words a.pool l.length, r.map a.decode = l := by
  induction l with
  | nil => exact ⟨[],by simp [words],rfl⟩
  | cons b l ih =>
    obtain ⟨c,hc,rfl⟩ := a.onto b
    obtain ⟨r,hr,er⟩ := ih
    refine ⟨c::r,?_,by simp [er]⟩
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

def trial (k : Nat) := (words a.pool k).find? (check e a p d)

theorem trial_success {r} (h : trial e a p d k = some r) :
    Valid s (target p) d (r.map a.decode) ∧ r.length = k :=
  ⟨(check_spec ..).mp (List.find?_some h),word_length (List.mem_of_find?_eq_some h)⟩

theorem trial_failure (k) : trial e a p d k = none ↔
    ∀ l, Valid s (target p) d l → l.length ≠ k := by
  constructor
  · intro h l g len
    obtain ⟨r,hr,er⟩ := word_complete a l
    rw [len] at hr
    exact List.find?_eq_none.mp h r hr ((check_spec ..).mpr (er.symm ▸ g))
  · intro h
    cases eq : trial e a p d k with
    | none => rfl
    | some r =>
      obtain ⟨g,len⟩ := trial_success e a p d eq
      exact (h _ g (by simpa using len)).elim

/-- Fuel bounds the size of the cover, including the empty list. -/
def scan : Nat → Option (List a.Code)
  | 0 => trial e a p d 0
  | k+1 => match scan k with
    | some l => some l
    | none => trial e a p d (k+1)

theorem scan_spec (k) :
    (∀ r, scan e a p d k = some r →
      Valid s (target p) d (r.map a.decode) ∧ ∀ l, Valid s (target p) d l → r.length ≤ l.length) ∧
    (scan e a p d k = none → ∀ l, Valid s (target p) d l → k < l.length) := by
  induction k with
  | zero =>
    rw [scan]
    constructor
    · intro r h
      obtain ⟨g,len⟩ := trial_success e a p d h
      exact ⟨g,fun _ _ => by omega⟩
    · intro h l hl
      have := (trial_failure e a p d 0).mp h l hl
      omega
  | succ k ih =>
    rw [scan]
    cases eq : scan e a p d k with
    | some r =>
      simp only [Option.some.injEq,reduceCtorEq,false_implies,and_true]
      rintro _ rfl
      exact ih.1 r eq
    | none =>
      constructor
      · intro r h
        obtain ⟨g,len⟩ := trial_success e a p d h
        exact ⟨g,fun l hl => len.symm ▸ ih.2 eq l hl⟩
      · intro h l hl
        have := (trial_failure e a p d (k+1)).mp h l hl
        have := ih.2 eq l hl
        omega

def solve := (scan e a p d e.items.length).getD []

theorem solve_spec :
    Valid s (target p) d ((solve e a p d).map a.decode) ∧
    Least s (target p) d (solve e a p d).length := by
  have h := scan_spec e a p d e.items.length
  unfold solve
  cases eq : scan e a p d e.items.length with
  | none =>
    obtain ⟨l,hl,len⟩ := finite_valid e s (target p) d
    exact (Nat.not_lt_of_ge len (h.2 eq _ hl)).elim
  | some r =>
    obtain ⟨g,lo⟩ := h.1 _ eq
    exact ⟨g,⟨_,g,List.length_map _⟩,lo⟩

/-- An independent finite check of all shorter lengths. -/
def rejectBelow (k : Nat) : Bool :=
  (List.range k).all fun j => (trial e a p d j).isNone

theorem lower_certificate (k) :
    rejectBelow e a p d k = true ↔ ∀ l, Valid s (target p) d l → k ≤ l.length := by
  simp only [rejectBelow,List.all_eq_true,List.mem_range,Option.isNone_iff_eq_none,trial_failure]
  exact ⟨fun h l hl => Nat.le_of_not_gt fun lt => h _ lt l hl rfl,
    fun h _ lt l hl eq => Nat.not_lt_of_ge (h l hl) (eq.symm ▸ lt)⟩

theorem certified :
    check e a p d (solve e a p d) = true ∧
    rejectBelow e a p d (solve e a p d).length = true :=
  ⟨(check_spec ..).mpr (solve_spec e a p d).1,
    (lower_certificate ..).mpr (solve_spec e a p d).2.2⟩

end Search

namespace Search

theorem exact_test (e : Enum X) (a : Codec s) (p : X → Bool) (d : Bool) (k : Nat) :
    (solve e a p d).length = k ↔ Least s (target p) d k := by
  have h := (solve_spec e a p d).2
  exact ⟨fun eq => eq ▸ h,fun g => h.unique g⟩

theorem expansion_test (e : Enum ((X × Y) × B)) (a : Codec (three X Y B))
    (f : X × Y → Z) (g : Z × B → C) (q : C → Bool)
    (l : List (Rect Z B)) (r : Rect Z B → List (Rect X Y))
    (outer : Covers (two Z B) (pre g (target q)) l)
    (inner : ∀ b ∈ l, Covers (two X Y) (pre f b.1) (r b)) :
    rejectBelow e a (q ∘ composite f g) false (cost l r) = true ↔
      Modes (three X Y B) (pre (composite f g) (target q)) (cost l r) := by
  rw [lower_certificate]
  exact ⟨fun lo => modes_of_cover (substitution outer inner)
    (fun _ h => lo _ h.valid) (expand_length ..),fun h => h.2⟩

def booleans : Enum Bool := ⟨[false,true],fun b => by cases b <;> simp⟩
def board := booleans.prod booleans
def tiles := (basic booleans).prod (basic booleans)
def sameBit (p : Bool × Bool) := p.1 == p.2

example : (solve board tiles sameBit false).length = 2 ∧
    rejectBelow board tiles sameBit false 2 = true ∧
    rejectBelow board tiles sameBit false 3 = false := by decide

end Search

theorem row_partition (e : Enum X) (nd : e.items.Nodup) (R : Pred (X × Y)) :
    ∃ l, Valid (two X Y) R true l ∧ l.length = e.items.length := by
  let f := fun x : X => ((fun z => z = x),fun y => R (x,y))
  refine ⟨e.items.map f,⟨fun (x,y) => ⟨fun h =>
    ⟨_,List.mem_map.mpr ⟨x,e.full x,rfl⟩,rfl,h⟩,?_⟩,?_⟩,List.length_map _⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    have eq : x = z := h.1
    exact eq.symm ▸ (show R (z,y) from h.2)
  · intro _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro x y ne p u v
    exact ne ((show p.1 = x from u.1).symm.trans v.1)

namespace Overlap

abbrev I := Fin 3
def W (p : I × I) := (p.1 ≠ 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 1 ∧ p.2 ≠ 1)
def square (i : I) : Rect I I := (fun x => x ≠ i,fun y => y ≠ i)
def hit (r : Rect I I) (x y : I) := r.1 x ∧ r.2 y

theorem ordinary : Modes (two I I) W 2 := by
  refine fooling_exact (l := [(0,0),(1,1)]) ⟨?_,?_⟩ rfl
    ⟨[square 0,square 1],?_,Nat.le_refl _⟩
  · simp [W]
  · simp
    apply (clash_iff W _ _ (by simp [W]) (by simp [W])).mpr
    simp [W]
  · intro p
    change W p ↔ ∃ r ∈ [square 0,square 1], r.1 p.1 ∧ r.2 p.2
    simp [W,square]

theorem center (a b : Rect I I) (i j : I)
    (h : ∀ x y, W (x,y) → hit a x y ∨ hit b x y)
    (safe : Safe (two I I) W b) (corner : hit b j j)
    (bad : ¬ W (i,j)) (bad' : ¬ W (j,i)) (u : W (i,2)) (v : W (2,i)) :
    hit a 2 2 := by
  have first := (h i 2 u).resolve_right (fun g => bad (safe (i,j) ⟨g.1,corner.2⟩))
  have second := (h 2 i v).resolve_right (fun g => bad' (safe (j,i) ⟨corner.1,g.2⟩))
  exact ⟨second.1,first.2⟩

theorem impossible (a b : Rect I I) (h : Valid (two I I) W true [a,b]) : False := by
  have all (x y : I) (w : W (x,y)) : hit a x y ∨ hit b x y := by
    obtain ⟨r,hr,g⟩ := (h.1 _).mp w
    simp at hr
    rcases hr with rfl|rfl
    · exact .inl g
    · exact .inr g
  have sa : Safe (two I I) W a := h.1.safe (by simp)
  have sb : Safe (two I I) W b := h.1.safe (by simp)
  have apart := (List.pairwise_cons.mp (h.2 rfl)).1 b (by simp) (2,2)
  have flip := fun x y hw => (all x y hw).symm
  have no : ¬ W (0,1) := by simp [W]
  have rev : ¬ W (1,0) := by simp [W]
  rcases all 0 0 (by simp [W]) with u|u <;> rcases all 1 1 (by simp [W]) with v|v
  · exact no (sa _ ⟨u.1,v.2⟩)
  · exact apart (center _ _ _ _ all sb v no rev (by simp [W]) (by simp [W]))
      (center _ _ _ _ flip sa u rev no (by simp [W]) (by simp [W]))
  · exact apart (center _ _ _ _ all sb u rev no (by simp [W]) (by simp [W]))
      (center _ _ _ _ flip sa v no rev (by simp [W]) (by simp [W]))
  · exact no (sb _ ⟨u.1,v.2⟩)

theorem disjoint_three : Partitions (two I I) W 3 := by
  obtain ⟨l,h,len⟩ := row_partition (Enum.fin 3) (List.nodup_finRange _) W
  refine ⟨⟨l,h,by simpa [Enum.fin] using len⟩,?_⟩
  intro r hr
  have lo := ordinary.2 r hr.1.valid
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,r⟩⟩⟩
  · simp at lo
  · simp at lo
  · exact (impossible a b hr).elim
  · simp

theorem strict : Modes (two I I) W 2 ∧ Partitions (two I I) W 3 :=
  ⟨ordinary,disjoint_three⟩

end Overlap

namespace Profiles

def codes (n) := Search.words [false,true] n

theorem length (n) : (codes n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ([false,true].flatMap fun x => (codes n).map (x :: ·)).length = _
    rw [flat_length _ _ (2^n) (by simp [ih]),Nat.pow_succ,Nat.mul_comm]
    rfl

theorem complete (c : List Bool) : c ∈ codes c.length := by
  induction c with
  | nil => exact List.Mem.head _
  | cons b l ih =>
    unfold codes
    rw [List.length_cons,Search.words]
    exact List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨l,ih,rfl⟩⟩

theorem nonzero (n : Nat) :
    ∃ r : List (List Bool), r.Nodup ∧ r.length ≤ 2^n - 1 ∧
      ∀ c : List Bool, c.length = n → true ∈ c → c ∈ r := by
  let keep := fun c : List Bool => decide (true ∈ c)
  have lt : ((codes n).filter keep).length < (codes n).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨List.replicate n false,?_,by simp [keep,List.mem_replicate]⟩
    simpa using complete (List.replicate n false)
  rw [length] at lt
  obtain ⟨r,nd,len,mem⟩ := thinning ((codes n).filter keep)
  refine ⟨r,nd,by omega,fun c eq g => (mem c).mpr (List.mem_filter.mpr ⟨?_,decide_eq_true g⟩)⟩
  rw [← eq]
  exact complete c

theorem partition {R : Pred (X × Y)} {l : List (Rect X Y)} (h : Covers (two X Y) R l) :
    ∃ r, Valid (two X Y) R true r ∧ r.length ≤ 2^l.length - 1 := by
  classical
  obtain ⟨cs,nd,len,all⟩ := nonzero l.length
  let code := fun x : X => l.map fun b => decide (b.1 x)
  let box := fun c : List Bool =>
    ((fun x => code x = c),fun y => ∃ z, code z = c ∧ R (z,y))
  refine ⟨cs.map box,⟨fun (x,y) => ⟨?_,?_⟩,?_⟩,by simpa using len⟩
  · intro hp
    obtain ⟨b,hb,hg⟩ := (h _).mp hp
    have mem : code x ∈ cs := all _ (List.length_map _)
      (List.mem_map.mpr ⟨b,hb,decide_eq_true hg.1⟩)
    exact ⟨box (code x),List.mem_map_of_mem mem,rfl,x,rfl,hp⟩
  · rintro ⟨a,ha,g⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hx,z,hz,pass⟩ := g
    have eq : code z = code x := hz.trans hx.symm
    obtain ⟨b,hb,u,v⟩ := (h _).mp pass
    have same := List.map_eq_map_iff.mp eq b hb
    exact h.safe hb (x,y) ⟨of_decide_eq_true (same.symm.trans (decide_eq_true u)),v⟩
  · intro _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro c d ne p u v
    exact ne ((show code p.1 = c from u.1).symm.trans v.1)

theorem comparison {R : Pred (X × Y)} (h : Modes (two X Y) R m) (g : Partitions (two X Y) R n) :
    m ≤ n ∧ n ≤ 2^m - 1 := by
  obtain ⟨l,hl,rfl⟩ := h.1
  obtain ⟨r,hr,len⟩ := partition hl.1
  exact ⟨cover_le_partition h g,Nat.le_trans (g.2 _ hr) len⟩

end Profiles

namespace Partial

def accept (q : Pred Y) : Pred (Option Y)
  | none => False
  | some y => q y

def wp (f : X → Option Y) (q : Pred Y) := pre f (accept q)
def total (f : X → Y) := fun x => some (f x)
def bind (f : X → Option Y) (g : Y → Option Z) := fun x => (f x).bind g
def both (f : X → Option A) (g : Y → Option B) :=
  fun p : X × Y => (f p.1).bind fun a => (g p.2).map fun b => (a,b)
def plug (f : X × Y → Option Z) (g : Z × B → Option C) :=
  fun p : (X × Y) × B => (f p.1).bind fun z => g (z,p.2)

theorem success_iff (f : X → Option Y) (q : Pred Y) (x : X) :
    wp f q x ↔ ∃ y, f x = some y ∧ q y := by
  unfold wp pre
  cases f x <;> simp [accept]

theorem undefined_fails {f : X → Option Y} (q : Pred Y) {x} (h : f x = none) :
    ¬ wp f q x := by simp [wp,pre,h,accept]

theorem nowhere (s : Grid X) (q : Pred Y) (d : Bool) :
    Least s (wp (fun _ => none) q) d 0 :=
  (zero_iff ..).mpr fun _ => undefined_fails q rfl

theorem bind_wp (f : X → Option Y) (g : Y → Option Z) (q : Pred Z) :
    wp (bind f g) q = wp f (wp g q) := by
  funext x
  unfold wp pre bind
  cases f x <;> rfl

theorem both_wp (f : X → Option A) (g : Y → Option B) (u : Pred A) (v : Pred B) :
    wp (both f g) (fun z => u z.1 ∧ v z.2) =
    fun x => wp f u x.1 ∧ wp g v x.2 := by
  funext x
  apply propext
  unfold wp pre both
  cases f x.1 <;> cases g x.2 <;> simp [accept]

section
variable {f : X × Y → Option Z} {g : Z × B → Option C} {q : Pred C}
  {l : List (Rect Z B)} {r : Rect Z B → List (Rect X Y)}

theorem substitution (outer : Covers (two Z B) (wp g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (wp f a.1) (r a)) :
    Covers (three X Y B) (wp (plug f g) q) (expand l r) := by
  intro p
  have pass : wp (plug f g) q p ↔ ∃ z, f p.1 = some z ∧ wp g q (z,p.2) := by
    unfold wp pre plug
    cases f p.1 <;> simp [accept]
  rw [pass]
  constructor
  · rintro ⟨z,eq,gz⟩
    obtain ⟨a,ha,hz,hb⟩ := (outer _).mp gz
    have ok := (success_iff f a.1 p.1).mpr ⟨z,eq,hz⟩
    obtain ⟨u,hu,hx⟩ := (inner a ha p.1).mp ok
    exact ⟨(u,a.2),List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,hx,hb⟩
  · rintro ⟨c,hc,hp⟩
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,eq,hz⟩ := (success_iff ..).mp ((inner a ha).safe hb _ hp.1)
    exact ⟨z,eq,(outer (z,p.2)).mpr ⟨a,ha,hz,hp.2⟩⟩

theorem exact_iff (outer : Covers (two Z B) (wp g q) l)
    (inner : ∀ a ∈ l, Covers (two X Y) (wp f a.1) (r a)) :
    Modes (three X Y B) (wp (plug f g) q) (cost l r) ↔
      ∀ k, k < cost l r → ¬ Coloring (wp (plug f g) q) k := by
  constructor
  · intro h k lt c
    exact Nat.not_le_of_lt lt ((budget_iff h).mp ((coloring_iff ..).mp c))
  · intro h
    exact modes_of_cover (substitution outer inner)
      (fun a ha => Nat.le_of_not_gt fun lt =>
        h _ lt ((coloring_iff ..).mpr ⟨a,ha,Nat.le_refl _⟩)) (expand_length ..)
end

def Supports (s : Grid X) (t : Grid Y) (f : X → Option Y) (k : Nat) :=
  ∀ b, Budget s (wp f (t.hit b)) k

theorem serial {u : Grid Z} {f : X → Option Y} {g : Y → Option Z}
    (a : Supports s t f m) (b : Supports t u g n) : Supports s u (bind f g) (n*m) := by
  intro c
  rw [bind_wp]
  obtain ⟨l,hl,len⟩ := b c
  let r := fun i : {b // b ∈ l} => (a i.val).choose
  have spec (i) : Covers s (wp f (t.hit i.val)) (r i) ∧ (r i).length ≤ m :=
    (a i.val).choose_spec
  refine ⟨l.attach.flatMap r,fun x => ⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨y,eq,hy⟩ := (success_iff ..).mp hx
    obtain ⟨j,hj,h⟩ := (hl y).mp hy
    let i : {b // b ∈ l} := ⟨j,hj⟩
    obtain ⟨v,hv,hx'⟩ := ((spec i).1 x).mp ((success_iff ..).mpr ⟨y,eq,h⟩)
    exact ⟨v,List.mem_flatMap.mpr ⟨i,List.mem_attach ..,hv⟩,hx'⟩
  · rintro ⟨v,hv,hx⟩
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
    obtain ⟨y,eq,hy⟩ := (success_iff ..).mp ((spec i).1.safe hi x hx)
    exact (success_iff ..).mpr ⟨y,eq,hl.safe i.property _ hy⟩
  · have le := flat_bound l.attach r m (fun i _ => (spec i).2)
    rw [List.length_attach] at le
    exact Nat.le_trans le (Nat.mul_le_mul_right _ len)

theorem parallel {u : Grid A} {v : Grid B} {f : X → Option A} {g : Y → Option B}
    (a : Supports s u f m) (b : Supports t v g n) :
    Supports (s.prod t) (u.prod v) (both f g) (m*n) := by
  intro c
  change Budget _ (wp (both f g) (fun z => u.hit c.1 z.1 ∧ v.hit c.2 z.2)) _
  rw [both_wp]
  exact tensor_budget (a c.1) (b c.2)

inductive Tree (m : Nat) : {X Y : Type} → Grid X → Grid Y → (X → Option Y) → Nat → Prop where
  | pureTree {X Y : Type} {s : Grid X} {t : Grid Y} {f : X → Y} {i} :
      Built m s t f i → Tree m s t (total f) i
  | gate {X Y : Type} {s : Grid X} {f : X → Option Y} :
      (∀ Q, Budget s (wp f Q) m) → Tree m s (slot Y) f 1
  | beside {X Y A B : Type} {s : Grid X} {t : Grid Y} {u : Grid A} {v : Grid B}
      {f : X → Option A} {g : Y → Option B} {i j} :
      Tree m s u f i → Tree m t v g j → Tree m (s.prod t) (u.prod v) (both f g) (i+j)
  | feed {X Y Z : Type} {s : Grid X} {t : Grid Y} {u : Grid Z}
      {f : X → Option Y} {g : Y → Option Z} {i j} :
      Tree m s t f i → Tree m t u g j → Tree m s u (bind f g) (i+j)

theorem bound {f : X → Option Y} (h : Tree m s t f n) : Supports s t f (m^n) := by
  induction h with
  | pureTree h => exact tree_bound h
  | gate h => rw [Nat.pow_one]; exact h
  | beside _ _ a b => rw [Nat.pow_add]; exact parallel a b
  | feed _ _ a b => rw [Nat.pow_add,Nat.mul_comm]; exact serial a b

theorem sharp (m n : Nat) :
    ∃ (X : Type) (_ : Enum X) (s : Grid X) (f : X → Option (Paths.State m)) (Q : Pred (Paths.State m)),
      Tree m s (slot (Paths.State m)) f n ∧ Modes s (wp f Q) (m^n) := by
  obtain ⟨X,e,s,f,Q,t,h⟩ := tree_sharp m n
  exact ⟨X,e,s,total f,Q,.pureTree t,h⟩

end Partial

/- Disjoint substitution and bounds along just the demands actually propagated. -/
theorem disjoint_expansion {f : X × Y → Z} {g : Z × B → C} {q : Pred C}
    {l : List (Rect Z B)} {r : Rect Z B → List (Rect X Y)}
    (outer : Valid (two Z B) (pre g q) true l)
    (inner : ∀ b ∈ l, Valid (two X Y) (pre f b.1) true (r b)) :
    Valid (three X Y B) (pre (composite f g) q) true (expand l r) := by
  refine ⟨substitution outer.1 (fun b hb => (inner b hb).1),fun _ => ?_⟩
  have aux (xs : List (Rect Z B)) (sub : xs ⊆ l) (pw : Separate (two Z B) xs) :
      Separate (three X Y B) (expand xs r) := by
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      obtain ⟨rel,rest⟩ := List.pairwise_cons.mp pw
      have ha := inner a (sub (List.Mem.head _))
      have sub' : xs ⊆ l := fun _ h => sub (List.mem_cons_of_mem _ h)
      unfold Separate expand
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨List.pairwise_map.mpr ?_,ih sub' rest,?_⟩
      · apply List.Pairwise.imp _ (ha.2 rfl)
        intro i j no p x y
        exact no p.1 x.1 y.1
      · intro u hu v hv p up vp
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
        obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hv
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact rel b hb (f p.1,p.2) ⟨ha.1.safe hi _ up.1,up.2⟩
          ⟨(inner b (sub' hb)).1.safe hj _ vp.1,vp.2⟩
  exact aux l (fun _ h => h) (outer.2 rfl)

def Cap (s : Grid X) (w : Pred X) (d : Bool) (k : Nat) :=
  ∃ l, Valid s w d l ∧ l.length ≤ k

theorem Cap.product {v : Pred Y} {d : Bool} (a : Cap s w d m) (b : Cap t v d n) :
    Cap (s.prod t) (fun p => w p.1 ∧ v p.2) d (m*n) := by
  obtain ⟨l,hl,ll⟩ := a
  obtain ⟨r,hr,lr⟩ := b
  refine ⟨pairs l r,⟨fun p => ⟨?_,?_⟩,?_⟩,by rw [length_pairs]; exact Nat.mul_le_mul ll lr⟩
  · rintro ⟨u,v⟩
    obtain ⟨i,hi,gi⟩ := (hl.1 _).mp u
    obtain ⟨j,hj,gj⟩ := (hr.1 _).mp v
    exact ⟨(i,j),mem_pairs.mpr ⟨hi,hj⟩,gi,gj⟩
  · rintro ⟨z,hz,u,v⟩
    have h := mem_pairs.mp hz
    exact ⟨hl.1.safe h.1 _ u,hr.1.safe h.2 _ v⟩
  · intro eq
    apply flat_pairwise _ (hl.2 eq)
    · intro i
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (hr.2 eq)
      intro j k no p x y
      exact no p.2 x.2 y.2
    · intro i j no a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact fun p x y => no p.1 x.1 y.1

theorem Cap.pull {f : X → Y} {R : Pred Y} {l : List t.Box} {d : Bool}
    (outer : Valid t R d l)
    (inner : ∀ b ∈ l, Cap s (pre f (t.hit b)) d k) :
    Cap s (pre f R) d (l.length*k) := by
  let r := fun a : {b // b ∈ l} => (inner a.val a.property).choose
  have spec (a) : Valid s (pre f (t.hit a.val)) d (r a) ∧ (r a).length ≤ k :=
    (inner _ a.property).choose_spec
  refine ⟨l.attach.flatMap r,⟨fun x => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro hx
    obtain ⟨b,hb,g⟩ := (outer.1 (f x)).mp hx
    let a : {b // b ∈ l} := ⟨b,hb⟩
    obtain ⟨u,hu,hx'⟩ := ((spec a).1.1 x).mp g
    exact ⟨u,List.mem_flatMap.mpr ⟨a,List.mem_attach ..,hu⟩,hx'⟩
  · rintro ⟨u,hu,hx⟩
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hu
    exact (outer.1 (f x)).mpr ⟨_,a.property,(spec a).1.1.safe ha x hx⟩
  · intro eq
    have sep : Separate t (l.attach.map Subtype.val) := by simpa using outer.2 eq
    apply flat_pairwise r (List.pairwise_map.mp sep) (fun a => (spec a).1.2 eq)
    exact fun a b no _ hi _ hj x u v =>
      no (f x) ((spec a).1.1.safe hi x u) ((spec b).1.1.safe hj x v)
  · simpa using flat_bound l.attach r k (fun a _ => (spec a).2)

/-- A derivation records local covers. Only boxes in the chosen parent
cover generate subgoals. The same child operation is used for every such box. -/
inductive Local (m : Nat) (d : Bool) :
    {X Y : Type} → Grid X → (X → Y) → Pred Y → Nat → Prop where
  | wire {X : Type} (s : Grid X) (b : s.Box) : Local m d s id (s.hit b) 0
  | pair {X Y A B : Type} {s : Grid X} {t : Grid Y} {f : X → A} {g : Y → B}
      {P : Pred A} {Q : Pred B} {i j} :
      Local m d s f P i → Local m d t g Q j →
      Local m d (s.prod t) (fun x => (f x.1,g x.2)) (fun z => P z.1 ∧ Q z.2) (i+j)
  | node {X Y Z : Type} {s : Grid X} {t : Grid Y} {f : X → Y} {g : Y → Z}
      {Q : Pred Z} {l : List t.Box} {i} :
      Valid t (pre g Q) d l → l.length ≤ m →
      (∀ b ∈ l, Local m d s f (t.hit b) i) → Local m d s (g ∘ f) Q (i+1)

theorem local_bound {f : X → Y} {q : Pred Y} {d : Bool} (h : Local m d s f q n) :
    Cap s (pre f q) d (m^n) := by
  induction h with
  | wire s b => exact ⟨[b],⟨by simp [Covers,pre],by simp [Separate]⟩,by simp⟩
  | pair _ _ a b => rw [Nat.pow_add]; exact a.product b
  | node outer le _ ih =>
    obtain ⟨r,g,len⟩ := Cap.pull outer ih
    rw [Nat.pow_succ,Nat.mul_comm]
    exact ⟨r,g,Nat.le_trans len (Nat.mul_le_mul_right _ le)⟩

theorem local_example (d : Bool) :
    Local 1 d (two Bool Bool) (id : Bool × Bool → Bool × Bool) (fun _ => True) 1 := by
  let a := (two Bool Bool).top
  have v : Valid (two Bool Bool) (pre id (fun _ => True)) d [a] := by
    refine ⟨fun p => ?_,by simp [Separate]⟩
    exact ⟨fun _ => ⟨a,List.Mem.head _,(two Bool Bool).full p⟩,fun _ => trivial⟩
  exact Local.node (f := id) (i := 0) v (Nat.le_refl _) (fun b _ => .wire _ b)

/- Indexed products, including a family with no slots. -/
namespace Tuple

variable {I : Type} {F : I → Type}

abbrev Point (F : I → Type) := (i : I) → F i
abbrev Box (F : I → Type) := (i : I) → Pred (F i)

abbrev grid (F : I → Type) : Grid (Point F) where
  Box := Box F
  hit b x := ∀ i, b i (x i)
  atom x i v := v = x i
  singleton _ _ := ⟨fun h => funext h,fun h i => congrFun h i⟩
  top _ _ := True
  full _ _ := trivial

def Mixed (W : Pred (Point F)) :=
  ∀ x, (∀ i, ∃ y, W y ∧ y i = x i) → W x

theorem mixed_iff (W : Pred (Point F)) :
    Mixed W ↔ ∃ b, Weakest (grid F) W b := by
  constructor
  · intro h
    refine ⟨fun i z => ∃ y, W y ∧ y i = z,(weakest_iff ..).mpr ?_⟩
    exact fun x => ⟨fun hx i => ⟨x,hx,rfl⟩,h x⟩
  · rintro ⟨b,hb⟩ x hx
    apply hb.1
    intro i
    obtain ⟨y,hy,eq⟩ := hx i
    rw [← eq]
    exact ((weakest_iff ..).mp hb y).mp hy i

theorem one_mode_iff (W : Pred (Point F)) (d : Bool) :
    Least (grid F) W d 1 ↔ (∃ x, W x) ∧ Mixed W := by
  rw [one_iff,mixed_iff]
  simp only [weakest_iff]

theorem no_slots (empty : I → False) (W : Pred (Point F)) :
    Mixed W ↔ ∀ x, W x :=
  ⟨fun h x => h x (fun i => (empty i).elim),fun h x _ => h x⟩

def Extends (a b : Box F) := ∀ i v, a i v → b i v
def Max (W : Pred (Point F)) (a : Box F) :=
  Safe (grid F) W a ∧ ∀ b, Safe (grid F) W b → Extends a b → Extends b a

def Allowed (W : Pred (Point F)) (a : Box F) (i : I) (v : F i) :=
  ∀ x, x i = v → (∀ j, j ≠ i → a j (x j)) → W x

theorem closed_iff (W : Pred (Point F)) (a : Box F) :
    Max W a ↔ Safe (grid F) W a ∧ ∀ i v, a i v ↔ Allowed W a i v := by
  constructor
  · rintro ⟨safe,maximal⟩
    refine ⟨safe,fun i v => ⟨?_,?_⟩⟩
    · intro hv x eq rest
      apply safe x
      intro j
      by_cases h : j = i
      · subst j; rwa [eq]
      · exact rest j h
    · intro allow
      let b : Box F := fun j z => a j z ∨ Sigma.mk j z = (⟨i,v⟩ : Sigma F)
      have good : Safe (grid F) W b := by
        intro x hx
        rcases hx i with h|h
        · apply safe x
          intro j
          by_cases e : j = i
          · subst j; exact h
          · exact (hx j).resolve_right fun g => e (congrArg Sigma.fst g)
        · apply allow x (eq_of_heq (Sigma.mk.inj h).2)
          exact fun j ne => (hx j).resolve_right fun g => ne (congrArg Sigma.fst g)
      exact maximal b good (fun _ _ => .inl) i v (.inr rfl)
  · rintro ⟨safe,h⟩
    refine ⟨safe,fun b g le i v hv => (h i v).mpr ?_⟩
    intro x eq rest
    apply g x
    intro j
    by_cases e : j = i
    · subst j; rwa [eq]
    · exact le j _ (rest j e)

def entries (e : Enum I) (d : ∀ i, Enum (F i)) : Enum (Sigma F) where
  items := e.items.flatMap fun i => (d i).items.map (Sigma.mk i)
  full := fun ⟨i,v⟩ => List.mem_flatMap.mpr ⟨i,e.full i,List.mem_map.mpr ⟨v,(d i).full v,rfl⟩⟩

theorem grow (W : Pred (Point F)) (l : List (Sigma F)) (a : Box F) (h : Safe (grid F) W a) :
    ∃ b, Safe (grid F) W b ∧ Extends a b ∧
      ∀ c, Safe (grid F) W c → Extends b c → ∀ z ∈ l, c z.1 z.2 → b z.1 z.2 := by
  induction l generalizing a with
  | nil => exact ⟨a,h,fun _ _ => id,by simp⟩
  | cons z l ih =>
    by_cases can : ∃ b, Safe (grid F) W b ∧ Extends a b ∧ b z.1 z.2
    · obtain ⟨b,hb,ab,hz⟩ := can
      obtain ⟨v,hv,bv,stop⟩ := ih b hb
      refine ⟨v,hv,fun i x g => bv i x (ab i x g),fun c hc vc y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact fun _ => bv _ _ hz
      · exact stop c hc vc _ hy
    · obtain ⟨b,hb,ab,stop⟩ := ih a h
      refine ⟨b,hb,ab,fun c hc bc y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact fun hz => (can ⟨c,hc,fun i x g => bc i x (ab i x g),hz⟩).elim
      · exact stop c hc bc _ hy

theorem maximal_extension (e : Enum I) (d : ∀ i, Enum (F i)) {W : Pred (Point F)}
    {a : Box F} (h : Safe (grid F) W a) : ∃ b, Max W b ∧ Extends a b := by
  obtain ⟨b,hb,ab,stop⟩ := grow W (entries e d).items a h
  exact ⟨b,⟨hb,fun c hc bc i v => stop c hc bc ⟨i,v⟩ ((entries e d).full _)⟩,ab⟩

theorem maximal_cover (e : Enum I) (d : ∀ i, Enum (F i)) {W : Pred (Point F)}
    {l : List (Box F)} (h : Covers (grid F) W l) :
    ∃ r, Covers (grid F) W r ∧ r.length = l.length ∧ ∀ b ∈ r, Max W b := by
  have ex (z : {a // a ∈ l}) := maximal_extension e d (h.safe z.property)
  let f := fun z => (ex z).choose
  have spec (z) : Max W (f z) ∧ Extends z.val (f z) := (ex z).choose_spec
  have all (b) (hb : b ∈ l.attach.map f) : Max W b := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    exact (spec z).1
  refine ⟨l.attach.map f,fun x => ⟨?_,?_⟩,by simp,all⟩
  · intro hx
    obtain ⟨a,ha,g⟩ := (h x).mp hx
    let z : {a // a ∈ l} := ⟨a,ha⟩
    exact ⟨f z,List.mem_map_of_mem (List.mem_attach _ z),fun i => (spec z).2 i _ (g i)⟩
  · rintro ⟨b,hb,hx⟩
    exact (all b hb).1 x hx

end Tuple

/- Numeric bounds and an additive case independent of fooling-set sharpness. -/
noncomputable def selected (e : Enum X) (s : Grid X) (w : Pred X) :=
  (number_spec e s w false).1.choose

theorem selected_spec (e : Enum X) (s : Grid X) (w : Pred X) :
    Covers s w (selected e s w) ∧ (selected e s w).length = number e s w :=
  ⟨(number_spec e s w false).1.choose_spec.1.1,(number_spec e s w false).1.choose_spec.2⟩

theorem sum_bound (e : Enum (X × Y)) (d : Enum B) (f : X × Y → Z) (g : Z × B → C)
    (q : Pred C) (l : List (Rect Z B)) (h : Covers (two Z B) (pre g q) l) :
    number (e.prod d) (three X Y B) (pre (composite f g) q) ≤
      (l.map (fun a => number e (two X Y) (pre f a.1))).sum := by
  let r := fun a : Rect Z B => selected e (two X Y) (pre f a.1)
  have b := composition_bound (f := f) (r := r) h
    (fun _ _ => (selected_spec ..).1)
  have eq : cost l r = (l.map (fun a => number e (two X Y) (pre f a.1))).sum :=
    congrArg List.sum (List.map_congr_left fun _ _ => (selected_spec ..).2)
  rw [eq] at b
  exact (budget_iff (number_spec _ _ _ false)).mp b

namespace Fibers

def slice (W : Pred (A × B)) (b : B) : Pred A := fun x => W (x,b)
def Functional (W : Pred (A × B)) := ∀ x b c, W (x,b) → W (x,c) → b = c

theorem columns (W : Pred (A × B)) (d : Enum B) :
    Covers (two A B) W (d.items.map (fun b => (slice W b,fun y => y = b))) := by
  intro p
  constructor
  · intro hp
    exact ⟨_,List.mem_map.mpr ⟨p.2,d.full _,rfl⟩,hp,rfl⟩
  · rintro ⟨a,ha,g⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    have eq : p.2 = b := g.2
    exact (show W (p.1,p.2) by rw [eq]; exact g.1)

/-- Remove all boxes serving the first column before counting the rest. -/
theorem lower (e : Enum (X × Y)) {W : Pred ((X × Y) × B)} (det : Functional W)
    (bs : List B) (nd : bs.Nodup) (l : List (three X Y B).Box)
    (safe : ∀ a ∈ l, Safe (three X Y B) W a)
    (cov : ∀ b ∈ bs, ∀ x, W (x,b) → ∃ a ∈ l, (three X Y B).hit a (x,b)) :
    (bs.map (fun b => number e (two X Y) (slice W b))).sum ≤ l.length := by
  classical
  induction bs generalizing l with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    let p := fun a : (three X Y B).Box => decide (a.2 b)
    let yes := l.filter p
    let no := l.filter fun a => !(p a)
    have len : yes.length + no.length = l.length := by
      unfold yes no
      clear safe cov
      induction l with
      | nil => rfl
      | cons a l hl =>
        cases eq : p a <;> simp [eq,Nat.succ_add,← Nat.add_assoc,hl]
    have one : Covers (two X Y) (slice W b) (yes.map Prod.fst) := by
      intro x
      constructor
      · intro hx
        obtain ⟨a,ha,g⟩ := cov b (List.Mem.head _) x hx
        exact ⟨_,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true g.2⟩,rfl⟩,g.1⟩
      · rintro ⟨r,hr,g⟩
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hl,test⟩ := List.mem_filter.mp ha
        exact safe a hl (x,b) ⟨g,of_decide_eq_true test⟩
    have lo := (number_spec e _ _ false).2 _ one.valid
    rw [List.length_map] at lo
    have next : ∀ c ∈ bs, ∀ x, W (x,c) → ∃ a ∈ no, (three X Y B).hit a (x,c) := by
      intro c hc x hx
      obtain ⟨a,ha,g⟩ := cov c (List.mem_cons_of_mem _ hc) x hx
      have absent : ¬a.2 b := fun hb => fresh
        (det x c b hx (safe a ha (x,b) ⟨g.1,hb⟩) ▸ hc)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simp [p,absent]⟩,g⟩
    have tail := ih rest no (fun a ha => safe a (List.mem_filter.mp ha).1) next
    rw [List.map_cons,List.sum_cons,← len]
    exact Nat.add_le_add lo tail

theorem additive (e : Enum (X × Y)) (d : Enum B) (nd : d.items.Nodup)
    (f : X × Y → Z) (g : Z × B → C) (q : Pred C)
    (det : Functional (pre (composite f g) q)) :
    number (e.prod d) (three X Y B) (pre (composite f g) q) =
      (d.items.map (fun b => number e (two X Y) (pre f (slice (pre g q) b)))).sum := by
  apply Nat.le_antisymm
  · have h := sum_bound e d f g q _ (columns (pre g q) d)
    rw [List.map_map] at h
    exact h
  · obtain ⟨h,len⟩ := selected_spec (e.prod d) (three X Y B) (pre (composite f g) q)
    rw [← len]
    exact lower e det _ nd _ (fun _ ha => h.safe ha) (fun _ _ _ hx => (h _).mp hx)

theorem matching (e : Enum (X × Y)) (d : Enum Z) (nd : d.items.Nodup)
    (f : X × Y → Z) :
    Modes (three X Y Z) (fun p => f p.1 = p.2)
      (d.items.map (fun z => number e (two X Y) (fun x => f x = z))).sum := by
  have eq := additive e d nd f (id : Z × Z → Z × Z) (diagonal Z)
    (fun _ _ _ h h' => Eq.trans (Eq.symm h) h')
  have result := number_spec (e.prod d) (three X Y Z)
    (pre (composite f (id : Z × Z → Z × Z)) (diagonal Z)) false
  rw [eq] at result
  exact result

end Fibers

#print axioms least_exists
#print axioms number_spec
#print axioms zero_iff
#print axioms one_iff
#print axioms empty_input
#print axioms everything
#print axioms weakest_iff
#print axioms cross_iff
#print axioms binary_one_iff
#print axioms greatest_iff
#print axioms maximal_iff
#print axioms maximal_cover
#print axioms Tuple.mixed_iff
#print axioms Tuple.closed_iff
#print axioms Tuple.maximal_cover
#print axioms fooling_bound
#print axioms diagonal_modes
#print axioms Bits.exponential
#print axioms Gap.at_most_three
#print axioms Gap.exact_four
#print axioms Gap.gap
#print axioms substitution
#print axioms composition_bound
#print axioms coloring_iff
#print axioms composition_exact_iff
#print axioms composition_tight
#print axioms sum_bound
#print axioms Fibers.additive
#print axioms Fibers.matching
#print axioms tree_bound
#print axioms tree_modes
#print axioms Paths.step_budget
#print axioms Paths.sharp
#print axioms tree_sharp
#print axioms Countermodels.unrelated
#print axioms Countermodels.inner_collapse
#print axioms Countermodels.strict_substitution
#print axioms cover_le_partition
#print axioms Profiles.comparison
#print axioms Overlap.strict
#print axioms disjoint_expansion
#print axioms local_bound
#print axioms Partial.undefined_fails
#print axioms Partial.substitution
#print axioms Partial.exact_iff
#print axioms Partial.bound
#print axioms Partial.sharp
#print axioms Search.word_complete
#print axioms Search.check_spec
#print axioms Search.scan_spec
#print axioms Search.solve_spec
#print axioms Search.lower_certificate
#print axioms Search.certified
#print axioms Search.expansion_test

end InterfaceModes
