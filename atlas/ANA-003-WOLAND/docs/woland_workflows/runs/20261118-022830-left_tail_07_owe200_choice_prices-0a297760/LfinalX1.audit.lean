namespace LT7

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
  H : Type
  ends : Ends H

def Two (X : Type) := ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b
def BinarySelection := ∀ (I Y : Type) (R : I → Y → Prop),
  (∀ i, ∃ a b, a ≠ b ∧ ∀ y, R i y ↔ y = a ∨ y = b) →
  ∃ f : I → Y, ∀ i, R i (f i)
def U0FamilySection := ∀ (I : Type) (p : I → U0), Nonempty ((i : I) → (p i).H)
def UCAt (X Y : Type) := ∀ R : X → Y → Prop,
  (∀ x, ∃ y, R x y) → (∀ x y z, R x y → R x z → y = z) →
  ∃ f : X → Y, ∀ x, R x (f x)
def UniqueChoice := ∀ X Y, UCAt X Y
def UniqueChoiceBool := ∀ X, UCAt X Bool
def EM := ∀ P : Prop, P ∨ ¬ P
def DNE := ∀ P : Prop, (¬ ¬ P) → P
def WLEM := ∀ P : Prop, (¬ P) ∨ ¬ ¬ P
def Test (X : Type) (P : X → Prop) :=
  ∃ f : X → Bool, ∀ x, P x ↔ f x = true
def BoolComp := ∀ X P, Test X P
def PartialTests := ∀ X P, (∀ x, P x ∨ ¬ P x) → Test X P

theorem endsTwo {X} (e : Ends X) : Two X := by
  obtain ⟨a,c⟩ := e.oneOrbit
  exact ⟨a,e.swap a,Ne.symm (e.free a),c⟩

theorem coverAt {X} (e : Ends X) (a x : X) : x = a ∨ x = e.swap a := by
  obtain ⟨b,c⟩ := e.oneOrbit
  rcases c a with h | h
  · simpa only [h] using c x
  · rw [h,e.invol]
    exact (c x).symm

private theorem back {I} {F : I → Type} {i : I} {v : F i} {z : Sigma F}
    (h : z.1 = i) (k : z = ⟨i,v⟩) : (h ▸ z.2) = v := by
  subst z
  rfl

theorem binarySections (b : BinarySelection) {I : Type} (F : I → Type)
    (h : ∀ i, Two (F i)) : Nonempty ((i : I) → F i) := by
  obtain ⟨f,hf⟩ := b I (Sigma F) (fun i z => z.1 = i) (by
    intro i
    obtain ⟨a,c,n,k⟩ := h i
    refine ⟨⟨i,a⟩,⟨i,c⟩,fun t => n (back (F := F) (z := ⟨i,a⟩) rfl t),?_⟩
    intro ⟨j,v⟩
    constructor
    · intro e
      change j = i at e
      subst j
      rcases k v with l | l
      · exact Or.inl (congrArg (fun w : F i => Sigma.mk i w) l)
      · exact Or.inr (congrArg (fun w : F i => Sigma.mk i w) l)
    · intro e
      rcases e with l | l <;> exact congrArg Sigma.fst l)
  exact ⟨fun i => (hf i) ▸ (f i).2⟩

theorem binaryToSection (b : BinarySelection) : U0FamilySection :=
  fun _ p => binarySections b (fun i => (p i).H) (fun i => endsTwo (p i).ends)

theorem sectionToUC (s : U0FamilySection) : UniqueChoice := by
  intro I Y R ht hu
  let W (i : I) := {y // R i y}
  let e (i : I) : Ends (W i × Bool) := {
    swap := fun z => (z.1,!z.2)
    invol := by rintro ⟨z,b⟩; cases b <;> rfl
    free := by
      rintro ⟨z,b⟩ h
      have k := congrArg (fun t : W i × Bool => t.2) h
      cases b <;> cases k
    oneOrbit := by
      obtain ⟨a,ha⟩ := ht i
      refine ⟨(⟨a,ha⟩,false),?_⟩
      rintro ⟨z,b⟩
      have l : z = (⟨a,ha⟩ : W i) := Subtype.ext (hu i _ _ z.property ha)
      cases b
      · exact Or.inl (congrArg (fun v : W i => (v,false)) l)
      · exact Or.inr (congrArg (fun v : W i => (v,true)) l) }
  obtain ⟨f⟩ := s I (fun i => ⟨W i × Bool,e i⟩)
  exact ⟨fun i => (f i).1.val,fun i => (f i).1.property⟩

theorem binaryToUC (b : BinarySelection) : UniqueChoice :=
  sectionToUC (binaryToSection b)
theorem restrictUC (u : UniqueChoice) : UniqueChoiceBool := fun X => u X Bool

theorem thinSection (u : UniqueChoice) {I : Type} (F : I → Type)
    (ht : ∀ i, Nonempty (F i)) (hu : ∀ i (a b : F i), a = b) :
    Nonempty ((i : I) → F i) := by
  obtain ⟨f,hf⟩ := u I (Sigma F) (fun i z => z.1 = i) (by
    intro i
    obtain ⟨v⟩ := ht i
    exact ⟨⟨i,v⟩,rfl⟩) (by
    intro i ⟨j,v⟩ ⟨l,w⟩ ej el
    change j = i at ej
    change l = i at el
    subst j
    subst l
    exact congrArg (fun x : F i => Sigma.mk i x) (hu i v w))
  exact ⟨fun i => (hf i) ▸ (f i).2⟩

theorem otherPoint {X} (h : Two X) (x : X) :
    ∃ y, x ≠ y ∧ ∀ z, x ≠ z → z = y := by
  obtain ⟨a,b,n,c⟩ := h
  rcases c x with l | l
  · subst x
    exact ⟨b,n,fun z hz => (c z).resolve_left (Ne.symm hz)⟩
  · subst x
    exact ⟨a,Ne.symm n,fun z hz => (c z).resolve_right (Ne.symm hz)⟩

theorem uniformEnds (u : UniqueChoice) {I : Type} (F : I → Type)
    (h : ∀ i, Two (F i)) : Nonempty ((i : I) → Ends (F i)) := by
  let G (z : Sigma F) := {y : F z.1 // z.2 ≠ y}
  obtain ⟨f⟩ := thinSection u G (by
    intro z
    obtain ⟨y,n,_⟩ := otherPoint (h z.1) z.2
    exact ⟨⟨y,n⟩⟩) (by
    intro z a b
    obtain ⟨_,_,k⟩ := otherPoint (h z.1) z.2
    exact Subtype.ext ((k a.val a.property).trans (k b.val b.property).symm))
  let s (i : I) (x : F i) := (f ⟨i,x⟩).val
  have ne (i : I) (x : F i) : x ≠ s i x := (f ⟨i,x⟩).property
  have un (i : I) (x y : F i) (n : x ≠ y) : y = s i x := by
    obtain ⟨_,_,k⟩ := otherPoint (h i) x
    exact (k y n).trans (k _ (ne i x)).symm
  refine ⟨fun i => ⟨s i,fun x => (un i (s i x) x (Ne.symm (ne i x))).symm,
    fun x => Ne.symm (ne i x),?_⟩⟩
  obtain ⟨a,b,n,c⟩ := h i
  exact ⟨a,fun x => (c x).imp id (fun l => l.trans (un i a b n))⟩

theorem binaryFactor : BinarySelection ↔ UniqueChoice ∧ U0FamilySection := by
  constructor
  · exact fun b => ⟨binaryToUC b,binaryToSection b⟩
  · intro ⟨u,s⟩ I Y R h
    let F (i : I) := {y // R i y}
    obtain ⟨e⟩ := uniformEnds u F (by
      intro i
      obtain ⟨a,b,n,k⟩ := h i
      refine ⟨⟨a,(k a).2 (.inl rfl)⟩,⟨b,(k b).2 (.inr rfl)⟩,
        fun l => n (congrArg (fun t : F i => t.val) l),?_⟩
      intro z
      rcases (k z.val).1 z.property with l | l
      · exact Or.inl (Subtype.ext l)
      · exact Or.inr (Subtype.ext l))
    obtain ⟨f⟩ := s I (fun i => ⟨F i,e i⟩)
    exact ⟨fun i => (f i).val,fun i => (f i).property⟩

theorem binaryIffSection : BinarySelection ↔ U0FamilySection :=
  ⟨binaryToSection,fun s => binaryFactor.2 ⟨sectionToUC s,s⟩⟩

theorem partialIff : PartialTests ↔ UniqueChoiceBool := by
  constructor
  · intro t X R ht hu
    obtain ⟨f,hf⟩ := t X (fun x => R x true) (by
      intro x
      obtain ⟨v,hv⟩ := ht x
      cases v with
      | true => exact .inl hv
      | false => exact .inr (fun hh => Bool.noConfusion (hu x _ _ hv hh)))
    refine ⟨f,?_⟩
    intro x
    cases l : f x with
    | true => exact (hf x).2 l
    | false =>
      obtain ⟨v,hv⟩ := ht x
      cases v with
      | false => exact hv
      | true => exact Bool.noConfusion (l.symm.trans ((hf x).1 hv))
  · intro u X P cut
    let R (x : X) (b : Bool) := P x ↔ b = true
    apply u X R
    · intro x
      rcases cut x with h | h
      · exact ⟨true,fun _ => rfl,fun _ => h⟩
      · exact ⟨false,fun p => False.elim (h p),fun e => Bool.noConfusion e⟩
    · intro x b c hb hc
      change (P x ↔ b = true) at hb
      change (P x ↔ c = true) at hc
      cases b <;> cases c
      · rfl
      · exact hb.mp (hc.mpr rfl)
      · exact (hc.mp (hb.mpr rfl)).symm
      · rfl

theorem twoEqOr {X} (h : Two X) (x y : X) : x = y ∨ x ≠ y := by
  obtain ⟨a,b,n,c⟩ := h
  rcases c x with l | l <;> rcases c y with k | k
  · exact .inl (l.trans k.symm)
  · exact .inr (fun e => n (l.symm.trans (e.trans k)))
  · exact .inr (fun e => n (k.symm.trans (e.symm.trans l)))
  · exact .inl (l.trans k.symm)

theorem uniformEq (u : UniqueChoiceBool) {I : Type} (F : I → Type) (h : ∀ i, Two (F i)) :
    ∃ f : (i : I) → F i → F i → Bool, ∀ i x y, f i x y = true ↔ x = y := by
  obtain ⟨f,hf⟩ := partialIff.2 u (Sigma (fun i => F i × F i))
    (fun z => z.2.1 = z.2.2) (fun z => twoEqOr (h z.1) _ _)
  exact ⟨fun i x y => f ⟨i,(x,y)⟩,fun i x y => (hf ⟨i,(x,y)⟩).symm⟩

theorem compIff : BoolComp ↔ EM ∧ UniqueChoiceBool := by
  constructor
  · intro t
    refine ⟨?_,partialIff.1 (fun X P _ => t X P)⟩
    intro P
    obtain ⟨f,h⟩ := t Unit (fun _ => P)
    cases l : f () with
    | true => exact .inl ((h ()).2 l)
    | false => exact .inr (fun p => Bool.noConfusion (l.symm.trans ((h ()).1 p)))
  · exact fun ⟨e,u⟩ X P => partialIff.2 u X P (fun x => e (P x))

theorem dneIffEM : DNE ↔ EM := by
  constructor
  · intro d P
    exact d _ (fun k => k (.inr (fun p => k (.inl p))))
  · intro e P h
    exact (e P).resolve_right h

theorem emWeak (e : EM) : WLEM := fun P => e (¬ P)

structure Observer (X V : Type) where
  diff : X → X → V
  zero : V
  kernel : Equivalence (fun x y => diff x y = zero)

def Zero {X V} (o : Observer X V) (x y : X) := o.diff x y = o.zero
def OC := ∀ (X V : Type) (o : Observer X V) (x y z : X),
  ¬ Zero o x y → (¬ Zero o x z) ∨ ¬ Zero o z y
def OS := ∀ (X V : Type) (o : Observer X V) (x y : X),
  (¬ ¬ Zero o x y) → Zero o x y

private theorem trueTest (P : Prop) : (P = True) ↔ P :=
  ⟨fun e => Eq.mpr e True.intro,fun p => propext ⟨fun _ => True.intro,fun _ => p⟩⟩

def kernelObs {X : Type} (K : X → X → Prop) (e : Equivalence K) : Observer X Prop where
  diff := K
  zero := True
  kernel := ⟨fun x => (trueTest _).2 (e.refl x),
    fun h => (trueTest _).2 (e.symm ((trueTest _).1 h)),
    fun h k => (trueTest _).2 (e.trans ((trueTest _).1 h) ((trueTest _).1 k))⟩

theorem kernelTest {X : Type} (K : X → X → Prop) (e : Equivalence K) (x y : X) :
    Zero (kernelObs K e) x y ↔ K x y := trueTest _

private def propObs := kernelObs (@Eq Prop) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem observerCotrans : OC ↔ WLEM := by
  constructor
  · intro c P
    have ne : ¬ Zero propObs True False :=
      fun h => Eq.mp ((trueTest _).1 h : True = False) True.intro
    rcases c Prop Prop propObs True False P ne with l | r
    · exact .inl (fun p => l ((trueTest _).2
        (propext ⟨fun _ => p,fun _ => True.intro⟩ : True = P)))
    · exact .inr (fun n => r ((trueTest _).2
        (propext ⟨n,False.elim⟩ : P = False)))
  · intro w X V o x y z n
    rcases w (Zero o x z) with h | h
    · exact .inl h
    · exact .inr (fun k => h (fun l => n (o.kernel.trans l k)))

theorem observerStable : OS ↔ DNE := by
  constructor
  · intro s P nn
    have k := s Prop Prop propObs True P (fun n => nn (fun p =>
      n ((trueTest _).2 (propext ⟨fun _ => p,fun _ => True.intro⟩ : True = P))))
    exact Eq.mp ((trueTest _).1 k : True = P) True.intro
  · exact fun d _ _ _ _ _ => d _

structure Pt where
  X : Type
  a : X
  b : X
  r : X → X → Prop
  link : r a b

def orient (p : U0) (a : p.H) : Pt :=
  ⟨p.H,a,p.ends.swap a,fun x y => x = a ∧ y = p.ends.swap a,⟨rfl,rfl⟩⟩
def directed : Pt :=
  ⟨Bool,false,true,fun x y => x = false ∧ y = true,⟨rfl,rfl⟩⟩
def Hom (P Q : Pt) (f : P.X → Q.X) :=
  f P.a = Q.a ∧ f P.b = Q.b ∧ ∀ x y, P.r x y → Q.r (f x) (f y)
def Initial (P : Pt) := ∀ Q, ∃ f, Hom P Q f ∧ ∀ g, Hom P Q g → g = f
def localBill (P : Pt) :=
  ∃ r : P.X → Bool, r P.a = false ∧ r P.b = true ∧
    (∀ x, x = if r x then P.b else P.a) ∧
    ∀ x y, P.r x y ↔ r x = false ∧ r y = true

private theorem billOfRead (p : U0) (a : p.H) (r : p.H → Bool)
    (ha : r a = false) (hb : r (p.ends.swap a) = true) : localBill (orient p a) := by
  refine ⟨r,ha,hb,?_,?_⟩
  · intro x
    change x = if r x then p.ends.swap a else a
    rcases coverAt p.ends a x with l | l
    · simp [l,ha]
    · simp [l,hb]
  · intro x y
    change (x = a ∧ y = p.ends.swap a) ↔ r x = false ∧ r y = true
    constructor
    · rintro ⟨l,k⟩
      exact ⟨(congrArg r l).trans ha,(congrArg r k).trans hb⟩
    · rintro ⟨hx,hy⟩
      refine ⟨(coverAt p.ends a x).resolve_right (fun e => ?_),
        (coverAt p.ends a y).resolve_left (fun e => ?_)⟩
      · exact Bool.noConfusion (hx.symm.trans ((congrArg r e).trans hb))
      · exact Bool.noConfusion (hy.symm.trans ((congrArg r e).trans ha))

theorem localPrice (p : U0) (a : p.H) :
    localBill (orient p a) ↔ Nonempty (DecidableEq p.H) := by
  constructor
  · rintro ⟨r,_,_,decode,_⟩
    have inj (x y : p.H) (h : r x = r y) : x = y := by
      calc
        x = (if r x then p.ends.swap a else a) := decode x
        _ = (if r y then p.ends.swap a else a) := by rw [h]
        _ = y := (decode y).symm
    exact ⟨fun x y => if h : r x = r y then isTrue (inj x y h)
      else isFalse (fun k => h (congrArg r k))⟩
  · rintro ⟨d⟩
    letI : DecidableEq p.H := d
    let r (x : p.H) := if x = a then false else true
    exact billOfRead p a r (if_pos rfl) (if_neg (p.ends.free a))

theorem pointedPrice (p : U0) (a : p.H) :
    Initial (orient p a) ↔ localBill (orient p a) := by
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := h directed
    exact billOfRead p a f hf.1 hf.2.1
  · intro h Q
    obtain ⟨d⟩ := (localPrice p a).1 h
    letI : DecidableEq p.H := d
    let f (x : p.H) := if x = a then Q.a else Q.b
    have ha : f a = Q.a := if_pos rfl
    have hb : f (p.ends.swap a) = Q.b := if_neg (p.ends.free a)
    refine ⟨f,⟨ha,hb,?_⟩,?_⟩
    · intro x y hxy
      change x = a ∧ y = p.ends.swap a at hxy
      change Q.r (f x) (f y)
      rw [hxy.1,hxy.2,ha,hb]
      exact Q.link
    · intro g hg
      funext x
      rcases coverAt p.ends a x with e | e
      · exact ((congrArg g e).trans hg.1).trans ((congrArg f e).trans ha).symm
      · exact ((congrArg g e).trans hg.2.1).trans ((congrArg f e).trans hb).symm

def PerObject := ∀ p : U0, ∃ a, localBill (orient p a)
def Familial := ∀ (I : Type) (p : I → U0),
  ∃ f : (i : I) → (p i).H, ∀ i, localBill (orient (p i) (f i))

def DP := {P : Prop // P ∨ ¬ P}
def topD : DP := ⟨True,.inl True.intro⟩
def negD (x : DP) : DP := ⟨¬ x.val,x.property.elim
  (fun p => .inr (fun n => n p)) Or.inl⟩
def dpEnds : Ends DP where
  swap := negD
  invol := by
    intro x
    apply Subtype.ext
    exact propext ⟨fun nn => x.property.resolve_right nn,fun p n => n p⟩
  free := by
    intro x k
    have l : (¬ x.val) = x.val := congrArg (fun w : DP => w.val) k
    have n : ¬ x.val := fun p => (Eq.mpr l p) p
    exact n (Eq.mp l n)
  oneOrbit := by
    refine ⟨topD,?_⟩
    intro x
    rcases x.property with p | n
    · exact .inl (Subtype.ext (propext ⟨fun _ => True.intro,fun _ => p⟩))
    · exact .inr (Subtype.ext (propext ⟨fun v => False.elim (n v),
        fun k => False.elim (k True.intro)⟩))

private def bit {P : Prop} : Decidable P → Bool
  | .isTrue _ => true
  | .isFalse _ => false

private theorem bitSpec {P : Prop} (d : Decidable P) : P ↔ bit d = true := by
  cases d with
  | isTrue p => exact ⟨fun _ => rfl,fun _ => p⟩
  | isFalse n => exact ⟨fun p => False.elim (n p),fun e => Bool.noConfusion e⟩

theorem perPrice : PerObject ↔ UniqueChoiceBool := by
  constructor
  · intro t
    let p : U0 := ⟨DP,dpEnds⟩
    obtain ⟨a,ha⟩ := t p
    obtain ⟨d⟩ := (localPrice p a).1 ha
    apply partialIff.1
    intro X P dis
    let v (x : X) : DP := ⟨P x,dis x⟩
    refine ⟨fun x => bit (d (v x) topD),?_⟩
    intro x
    have k : P x ↔ v x = topD := by
      constructor
      · intro hp
        exact Subtype.ext ((trueTest _).2 hp)
      · intro l
        exact (trueTest _).1 (congrArg (fun w : DP => w.val) l)
    exact k.trans (bitSpec _)
  · intro u p
    obtain ⟨f,h⟩ := uniformEq u (fun _ : Unit => p.H) (fun _ => endsTwo p.ends)
    obtain ⟨a,_⟩ := p.ends.oneOrbit
    exact ⟨a,(localPrice p a).2 ⟨fun x y =>
      if k : f () x y = true then isTrue ((h () x y).1 k)
      else isFalse (fun e => k ((h () x y).2 e))⟩⟩

theorem familyPrice : Familial ↔ BinarySelection := by
  constructor
  · intro t
    apply binaryIffSection.2
    intro I p
    obtain ⟨f,_⟩ := t I p
    exact ⟨f⟩
  · intro b I p
    obtain ⟨f⟩ := binaryToSection b I p
    refine ⟨f,?_⟩
    intro i
    obtain ⟨a,h⟩ := perPrice.2 (restrictUC (binaryToUC b)) (p i)
    exact (localPrice (p i) (f i)).2 ((localPrice (p i) a).1 h)

structure Act (X : Type) where
  act : X → X
  invol : ∀ x, act (act x) = x

def triv (X : Type) : Act X := ⟨id,fun _ => rfl⟩
def flip : Act Bool := ⟨Bool.not,fun b => by cases b <;> rfl⟩
def MapOK {X Y} (a : Act X) (b : Act Y) (f : X → Y) :=
  ∀ x, f (a.act x) = b.act (f x)
def Inv {X Y} (a : Act X) (b : Act Y) (R : X → Y → Prop) :=
  ∀ x y, R (a.act x) (b.act y) ↔ R x y
def Selects {X Y} (a : Act X) (b : Act Y) (R : X → Y → Prop) (f : X → Y) :=
  MapOK a b f ∧ ∀ x, R x (f x)
def GU {X Y} (a : Act X) (b : Act Y) := ∀ R : X → Y → Prop,
  Inv a b R → (∀ x, ∃ y, R x y) → (∀ x y z, R x y → R x z → y = z) →
  ∃ f, Selects a b R f ∧ ∀ g, Selects a b R g → g = f

theorem graphLaw {X Y} (a : Act X) (b : Act Y) {R} (e : Inv a b R)
    (k : ∀ x y z, R x y → R x z → y = z) (f : X → Y) (h : ∀ x, R x (f x)) :
    Selects a b R f ∧ ∀ g, Selects a b R g → g = f :=
  ⟨⟨fun x => k _ _ _ (h _) ((e _ _).2 (h x)),h⟩,
    fun g hg => funext (fun x => k x _ _ (hg.2 x) (h x))⟩

theorem allGraphOfUC (u : UniqueChoice) {X Y} (a : Act X) (b : Act Y) : GU a b := by
  intro R e ht hu
  obtain ⟨f,h⟩ := u X Y R ht hu
  exact ⟨f,graphLaw a b e hu f h⟩

theorem finRows {Y : Type} : ∀ (n : Nat) (R : Fin n → Y → Prop),
    (∀ i, ∃ y, R i y) → ∃ f : Fin n → Y, ∀ i, R i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | n+1, R, ht => by
    obtain ⟨z,hz⟩ := ht 0
    obtain ⟨f,hf⟩ := finRows n (fun i => R i.succ) (fun i => ht i.succ)
    refine ⟨Fin.cases z f,?_⟩
    intro i
    exact Fin.cases (motive := fun j => R j (Fin.cases z f j))
      (by simpa using hz) (fun j => by simpa using hf j) i

theorem finiteSourceGraph {n Y} (a : Act (Fin n)) (b : Act Y) : GU a b := by
  intro R e ht hu
  obtain ⟨f,h⟩ := finRows n R ht
  exact ⟨f,graphLaw a b e hu f h⟩

private def search {Y : Type} (P : Y → Prop) (d : ∀ y, Decidable (P y)) :
    (l : List Y) → (∃ y, y ∈ l ∧ P y) → {y // P y}
  | [], h => False.elim (by obtain ⟨_,hy,_⟩ := h; cases hy)
  | z :: zs, h =>
    match d z with
    | .isTrue hz => ⟨z,hz⟩
    | .isFalse hz => search P d zs (by
        obtain ⟨y,hy,hp⟩ := h
        rcases List.mem_cons.mp hy with l | l
        · exact False.elim (hz (l ▸ hp))
        · exact ⟨y,l,hp⟩)

def FinTargetChoice := ∀ (X Y : Type) (a : Act X) (b : Act Y),
  DecidableEq Y → ∀ l : List Y, (∀ y, y ∈ l) → GU a b

theorem finiteTargetPrice : FinTargetChoice ↔ UniqueChoiceBool := by
  constructor
  · intro t X R ht hu
    have cov : ∀ b : Bool, b ∈ [false,true] := by intro b; cases b <;> simp
    obtain ⟨f,h,_⟩ := t X Bool (triv X) (triv Bool) inferInstance [false,true]
      cov R (fun _ _ => Iff.rfl) ht hu
    exact ⟨f,h.2⟩
  · intro u X Y a b d l cov R e ht hu
    let P (z : X × Y) := R z.1 z.2
    have cut : ∀ z, P z ∨ ¬ P z := by
      rintro ⟨x,y⟩
      obtain ⟨v,hv⟩ := ht x
      cases d v y with
      | isTrue k => exact .inl (show R x y from k ▸ hv)
      | isFalse k => exact .inr (fun hy => k (hu x _ _ hv hy))
    obtain ⟨test,spec⟩ := partialIff.2 u (X × Y) P cut
    let dec (x : X) (y : Y) : Decidable (R x y) :=
      if h : test (x,y) = true then isTrue ((spec (x,y)).2 h)
      else isFalse (fun r => h ((spec (x,y)).1 r))
    have hits (x : X) : ∃ y, y ∈ l ∧ R x y := by
      obtain ⟨y,hy⟩ := ht x
      exact ⟨y,cov y,hy⟩
    let pick (x : X) := search (R x) (dec x) l (hits x)
    exact ⟨fun x => (pick x).val,graphLaw a b e hu _ (fun x => (pick x).property)⟩

def full (_ : Unit) (_ : Bool) : Prop := True

theorem flipFree (b : Bool) : !b ≠ b := by cases b <;> intro e <;> cases e

theorem noMap : ¬ ∃ f : Unit → Bool, MapOK (triv Unit) flip f := by
  rintro ⟨f,h⟩
  exact flipFree (f ()) (h ()).symm

theorem flipFailure : Inv (triv Unit) flip full ∧
    (∀ i, ∃ a b : Bool, a ≠ b ∧ ∀ y, full i y ↔ y = a ∨ y = b) ∧
    ¬ ∃ f, Selects (triv Unit) flip full f := by
  refine ⟨fun _ _ => Iff.rfl,?_,fun ⟨f,h⟩ => noMap ⟨f,h.1⟩⟩
  intro i
  refine ⟨false,true,by decide,?_⟩
  intro y
  cases y <;> simp [full]

structure Bundle {I : Type} (a : Act I) where
  p : I → U0
  total : Act (Sigma (fun i => (p i).H))
  base : ∀ z, (total.act z).1 = a.act z.1
  partner : ∀ z, total.act ⟨z.1,(p z.1).ends.swap z.2⟩ =
    ⟨(total.act z).1,(p (total.act z).1).ends.swap (total.act z).2⟩

def GlobalSectionSchema := ∀ (I : Type) (a : Act I) (B : Bundle a),
  ∃ f : (i : I) → (B.p i).H, ∀ i, B.total.act ⟨i,f i⟩ = ⟨a.act i,f (a.act i)⟩

def pair : U0 := ⟨Bool,⟨flip.act,flip.invol,flipFree,⟨false,fun b => by
  cases b
  · exact .inl rfl
  · exact .inr rfl⟩⟩⟩

def flipFamily : Bundle (triv Unit) where
  p := fun _ => pair
  total := ⟨fun z => ⟨z.1,!z.2⟩,by rintro ⟨i,b⟩; cases b <;> rfl⟩
  base := fun _ => rfl
  partner := fun _ => rfl

theorem bundleFailure : ¬ GlobalSectionSchema := by
  intro h
  obtain ⟨f,hf⟩ := h Unit (triv Unit) flipFamily
  exact flipFree (f ()) (congrArg (fun z : Sigma (fun _ : Unit => Bool) => z.2) (hf ()))

def same (z y : Bool) := z = y ∨ z = !y

theorem sameAll (z y : Bool) : same z y := by
  cases z <;> cases y <;> simp [same]

def orbit : Setoid Bool where
  r := same
  iseqv := ⟨fun _ => sameAll _ _,fun _ => sameAll _ _,fun _ _ => sameAll _ _⟩

theorem quotientFailure :
    (∀ x y : Quotient orbit, x = y) ∧
    (∀ i, ∃ y, full i y ∧ ∀ z, full i z → same z y) ∧
    ¬ ∃ f, Selects (triv Unit) flip full f := by
  refine ⟨?_,fun _ => ⟨false,True.intro,fun _ _ => sameAll _ _⟩,flipFailure.2.2⟩
  intro x y
  refine Quotient.inductionOn x (fun a => ?_)
  exact Quotient.inductionOn y (fun b => Quotient.sound (sameAll a b))

def proj (_ : Bool) : Unit := ()

theorem coverLift : MapOK flip (triv Unit) proj ∧
    (∀ i : Unit, ∃ b : Bool, proj b = i) ∧
    ∃ s : Bool → Bool, MapOK flip flip s ∧ ∀ b, full (proj b) (s b) := by
  refine ⟨fun _ => rfl,?_,id,fun _ => rfl,fun _ => True.intro⟩
  intro i
  cases i
  exact ⟨false,rfl⟩

end LT7

#check LT7.endsTwo
#print axioms LT7.endsTwo
#check LT7.coverAt
#print axioms LT7.coverAt
#check LT7.binarySections
#print axioms LT7.binarySections
#check LT7.binaryToSection
#print axioms LT7.binaryToSection
#check LT7.sectionToUC
#print axioms LT7.sectionToUC
#check LT7.binaryToUC
#print axioms LT7.binaryToUC
#check LT7.restrictUC
#print axioms LT7.restrictUC
#check LT7.thinSection
#print axioms LT7.thinSection
#check LT7.otherPoint
#print axioms LT7.otherPoint
#check LT7.uniformEnds
#print axioms LT7.uniformEnds
#check LT7.binaryFactor
#print axioms LT7.binaryFactor
#check LT7.binaryIffSection
#print axioms LT7.binaryIffSection
#check LT7.partialIff
#print axioms LT7.partialIff
#check LT7.twoEqOr
#print axioms LT7.twoEqOr
#check LT7.uniformEq
#print axioms LT7.uniformEq
#check LT7.compIff
#print axioms LT7.compIff
#check LT7.dneIffEM
#print axioms LT7.dneIffEM
#check LT7.emWeak
#print axioms LT7.emWeak
#check LT7.kernelTest
#print axioms LT7.kernelTest
#check LT7.observerCotrans
#print axioms LT7.observerCotrans
#check LT7.observerStable
#print axioms LT7.observerStable
#check LT7.localPrice
#print axioms LT7.localPrice
#check LT7.pointedPrice
#print axioms LT7.pointedPrice
#check LT7.perPrice
#print axioms LT7.perPrice
#check LT7.familyPrice
#print axioms LT7.familyPrice
#check LT7.graphLaw
#print axioms LT7.graphLaw
#check LT7.allGraphOfUC
#print axioms LT7.allGraphOfUC
#check LT7.finRows
#print axioms LT7.finRows
#check LT7.finiteSourceGraph
#print axioms LT7.finiteSourceGraph
#check LT7.finiteTargetPrice
#print axioms LT7.finiteTargetPrice
#check LT7.flipFree
#print axioms LT7.flipFree
#check LT7.noMap
#print axioms LT7.noMap
#check LT7.flipFailure
#print axioms LT7.flipFailure
#check LT7.bundleFailure
#print axioms LT7.bundleFailure
#check LT7.sameAll
#print axioms LT7.sameAll
#check LT7.quotientFailure
#print axioms LT7.quotientFailure
#check LT7.coverLift
#print axioms LT7.coverLift
