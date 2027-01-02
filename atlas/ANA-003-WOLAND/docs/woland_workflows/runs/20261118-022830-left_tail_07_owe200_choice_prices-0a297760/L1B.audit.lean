namespace LT7

structure Ends (A : Type) where
  swap : A → A
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
  H : Type
  ends : Ends H

def Two (A : Type) := ∃ a b : A, a ≠ b ∧ ∀ x, x = a ∨ x = b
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
def WLEM := ∀ P : Prop, (¬ P) ∨ ¬ ¬ P
def DNE := ∀ P : Prop, (¬ ¬ P) → P
def Tests (X : Type) (P : X → Prop) :=
  ∃ f : X → Bool, ∀ x, P x ↔ f x = true
def BoolComp := ∀ X P, Tests X P

theorem twoEnds {A} (e : Ends A) : Two A := by
  obtain ⟨a,h⟩ := e.oneOrbit
  exact ⟨a,e.swap a,Ne.symm (e.free a),h⟩

theorem coverAt {A} (e : Ends A) (a x : A) : x = a ∨ x = e.swap a := by
  obtain ⟨b,h⟩ := e.oneOrbit
  rcases h a with k | k
  · simpa only [k] using h x
  · rcases h x with l | l
    · exact Or.inr (by rw [l,k,e.invol])
    · exact Or.inl (l.trans k.symm)

theorem binarySections (b : BinarySelection) {I : Type} (F : I → Type)
    (h : ∀ i, Two (F i)) : Nonempty ((i : I) → F i) := by
  obtain ⟨f,hf⟩ := b I (Sigma F) (fun i z => z.1 = i) (by
    intro i
    obtain ⟨a,c,n,k⟩ := h i
    refine ⟨⟨i,a⟩,⟨i,c⟩,?_,?_⟩
    · intro t
      cases t
      exact n rfl
    · intro ⟨j,y⟩
      constructor
      · intro t
        change j = i at t
        subst j
        rcases k y with l | l
        · exact Or.inl (by rw [l])
        · exact Or.inr (by rw [l])
      · intro t
        rcases t with l | l <;> exact congrArg Sigma.fst l)
  exact ⟨fun i => (hf i) ▸ (f i).2⟩

theorem binaryToSection (b : BinarySelection) : U0FamilySection :=
  fun _ p => binarySections b (fun i => (p i).H) (fun i => twoEnds (p i).ends)

theorem sectionToUC (s : U0FamilySection) : UniqueChoice := by
  intro I Y R ht hu
  let F (i : I) := {y // R i y} × Bool
  let e (i : I) : Ends (F i) := {
    swap := fun z => (z.1,!z.2)
    invol := by intro ⟨z,b⟩; cases b <;> rfl
    free := by intro ⟨z,b⟩ h; cases b <;> cases h
    oneOrbit := by
      obtain ⟨a,ha⟩ := ht i
      refine ⟨(⟨a,ha⟩,false),?_⟩
      intro ⟨z,b⟩
      have l : z = (⟨a,ha⟩ : {y // R i y}) := Subtype.ext (hu i _ _ z.2 ha)
      cases l
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl }
  obtain ⟨f⟩ := s I (fun i => ⟨F i,e i⟩)
  exact ⟨fun i => (f i).1.val, fun i => (f i).1.property⟩

theorem binaryToUC (b : BinarySelection) : UniqueChoice :=
  sectionToUC (binaryToSection b)
theorem restrictUC (u : UniqueChoice) : UniqueChoiceBool := fun X => u X Bool

theorem thinSection (u : UniqueChoice) {I : Type} (F : I → Type)
    (h : ∀ i, Nonempty (F i)) (k : ∀ i (a b : F i), a = b) :
    Nonempty ((i : I) → F i) := by
  obtain ⟨f,hf⟩ := u I (Sigma F) (fun i z => z.1 = i) (by
    intro i
    obtain ⟨a⟩ := h i
    exact ⟨⟨i,a⟩,rfl⟩) (by
    intro i ⟨j,a⟩ ⟨l,b⟩ h1 h2
    change j = i at h1
    change l = i at h2
    subst j
    subst l
    rw [k i a b])
  exact ⟨fun i => (hf i) ▸ (f i).2⟩

theorem otherPoint {A} (h : Two A) (x : A) :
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
    obtain ⟨y,_,k⟩ := otherPoint (h z.1) z.2
    exact Subtype.ext ((k a.val a.property).trans (k b.val b.property).symm))
  let s (i : I) (x : F i) := (f ⟨i,x⟩).val
  have ne (i) (x : F i) : x ≠ s i x := (f ⟨i,x⟩).property
  have uniq (i) (x y : F i) (l : x ≠ y) : y = s i x := by
    obtain ⟨z,_,k⟩ := otherPoint (h i) x
    exact (k y l).trans (k _ (ne i x)).symm
  refine ⟨fun i => ⟨s i,fun x => (uniq i _ x (Ne.symm (ne i x))).symm,
    fun x => Ne.symm (ne i x),?_⟩⟩
  obtain ⟨a,b,n,c⟩ := h i
  exact ⟨a,fun x => (c x).imp id (fun k => k.trans (uniq i a b n))⟩

theorem binaryFactor : BinarySelection ↔ UniqueChoice ∧ U0FamilySection := by
  constructor
  · exact fun b => ⟨binaryToUC b,binaryToSection b⟩
  · intro ⟨u,s⟩ I Y R h
    let F (i : I) := {y // R i y}
    obtain ⟨e⟩ := uniformEnds u F (by
      intro i
      obtain ⟨a,b,n,k⟩ := h i
      refine ⟨⟨a,(k a).2 (.inl rfl)⟩,⟨b,(k b).2 (.inr rfl)⟩,
        fun l => n (congrArg Subtype.val l),?_⟩
      intro z
      exact ((k z.val).1 z.property).imp Subtype.ext Subtype.ext)
    obtain ⟨f⟩ := s I (fun i => ⟨F i,e i⟩)
    exact ⟨fun i => (f i).val,fun i => (f i).property⟩

theorem binaryIffSection : BinarySelection ↔ U0FamilySection :=
  ⟨binaryToSection,fun s => binaryFactor.2 ⟨sectionToUC s,s⟩⟩

def PartialTests := ∀ (X : Type) (P : X → Prop), (∀ x, P x ∨ ¬ P x) → Tests X P

theorem partialIff : PartialTests ↔ UniqueChoiceBool := by
  constructor
  · intro t X R h k
    obtain ⟨f,hf⟩ := t X (fun x => R x true) (by
      intro x
      obtain ⟨b,hb⟩ := h x
      cases b with
      | true => exact .inl hb
      | false => exact .inr (fun ht => Bool.noConfusion (k x _ _ hb ht)))
    refine ⟨f,?_⟩
    intro x
    cases l : f x with
    | true => exact (hf x).2 l
    | false =>
      obtain ⟨b,hb⟩ := h x
      cases b with
      | false => exact hb
      | true => exact Bool.noConfusion (l.symm.trans ((hf x).1 hb))
  · intro u X P d
    let R (x : X) (b : Bool) := P x ↔ b = true
    exact u X R (by
      intro x
      rcases d x with h | h
      · exact ⟨true,fun_iff h⟩
      · exact ⟨false,⟨fun p => False.elim (h p),fun e => Bool.noConfusion e⟩⟩)
      (by
        intro x b c hb hc
        change (P x ↔ b = true) at hb
        change (P x ↔ c = true) at hc
        cases b <;> cases c
        · rfl
        · exact hb.mp (hc.mpr rfl)
        · exact (hc.mp (hb.mpr rfl)).symm
        · rfl)
where
  fun_iff {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ => rfl,fun _ => h⟩

theorem twoEqOr {A} (h : Two A) (x y : A) : x = y ∨ x ≠ y := by
  obtain ⟨a,b,n,c⟩ := h
  rcases c x with l | l <;> rcases c y with k | k <;> rw [l,k] <;>
    first | exact Or.inl rfl | exact Or.inr n | exact Or.inr (Ne.symm n)

theorem uniformEq (u : UniqueChoiceBool) {I : Type} (F : I → Type) (h : ∀ i, Two (F i)) :
    ∃ f : (i : I) → F i → F i → Bool, ∀ i x y, f i x y = true ↔ x = y := by
  obtain ⟨f,hf⟩ := partialIff.2 u (Sigma (fun i => F i × F i))
    (fun z => z.2.1 = z.2.2) (fun z => twoEqOr (h _) _ _)
  exact ⟨fun i x y => f ⟨i,(x,y)⟩,fun i x y => (hf ⟨i,(x,y)⟩).symm⟩

theorem compIff : BoolComp ↔ EM ∧ UniqueChoiceBool := by
  constructor
  · intro t
    constructor
    · intro P
      obtain ⟨f,h⟩ := t Unit (fun _ => P)
      cases l : f () with
      | true => exact .inl ((h ()).2 l)
      | false => exact .inr (fun p => Bool.noConfusion (l.symm.trans ((h ()).1 p)))
    · exact partialIff.mp (fun X P _ => t X P)
  · exact fun ⟨e,u⟩ X P => partialIff.2 u X P (fun x => e (P x))

theorem emIffDne : EM ↔ DNE := by
  constructor
  · intro e P h
    exact (e P).resolve_right h
  · intro d P
    exact d _ (fun k => k (.inr (fun p => k (.inl p))))

theorem emWeak (e : EM) : WLEM := fun P => e (¬ P)

def CotSchema := ∀ (A : Type) (Z : A → A → Prop), Equivalence Z →
  ∀ x y, ¬ Z x y → ∀ z, (¬ Z x z) ∨ ¬ Z z y
def StableSchema := ∀ (A : Type) (Z : A → A → Prop), Equivalence Z →
  ∀ x y, (¬ ¬ Z x y) → Z x y

theorem cotPrice : CotSchema ↔ WLEM := by
  constructor
  · intro c P
    have e : Equivalence (@Eq Prop) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    have n : True ≠ False := fun k => Eq.mp k True.intro
    rcases c Prop Eq e True False n P with h | h
    · exact Or.inl (fun p => h (propext ⟨fun _ => p,fun _ => True.intro⟩))
    · exact Or.inr (fun np => h (propext ⟨np,False.elim⟩))
  · intro w A Z e x y n z
    rcases w (Z x z) with h | h
    · exact .inl h
    · exact .inr (fun k => h (fun l => n (e.trans l k)))

theorem stablePrice : StableSchema ↔ DNE := by
  constructor
  · intro s P h
    have e : Equivalence (@Eq Prop) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    have k := s Prop Eq e True P (fun l => h (fun p =>
      l (propext ⟨fun _ => p,fun _ => True.intro⟩)))
    exact Eq.mp k True.intro
  · exact fun d _ _ _ _ _ => d _

structure Pt where
  A : Type
  a : A
  b : A
  rel : A → A → Prop
  link : rel a b

def orient (p : U0) (a : p.H) : Pt :=
  ⟨p.H,a,p.ends.swap a,fun x y => x = a ∧ y = p.ends.swap a,⟨rfl,rfl⟩⟩
def directed : Pt :=
  ⟨Bool,false,true,fun x y => x = false ∧ y = true,⟨rfl,rfl⟩⟩
def Hom (P Q : Pt) (f : P.A → Q.A) :=
  f P.a = Q.a ∧ f P.b = Q.b ∧ ∀ x y, P.rel x y → Q.rel (f x) (f y)
def Initial (P : Pt) := ∀ Q, ∃ f, Hom P Q f ∧ ∀ g, Hom P Q g → g = f
def localBill (P : Pt) := ∃ r, Hom P directed r

theorem localPrice (p : U0) (a : p.H) :
    localBill (orient p a) ↔ Nonempty (DecidableEq p.H) := by
  constructor
  · intro ⟨r,ha,hb,_⟩
    change r a = false at ha
    change r (p.ends.swap a) = true at hb
    have inj (x y : p.H) (h : r x = r y) : x = y := by
      rcases coverAt p.ends a x with l | l <;> rcases coverAt p.ends a y with k | k
      · exact l.trans k.symm
      · rw [l,k,ha,hb] at h; cases h
      · rw [l,k,ha,hb] at h; cases h
      · exact l.trans k.symm
    exact ⟨fun x y => if h : r x = r y then isTrue (inj x y h)
      else isFalse (fun k => h (congrArg r k))⟩
  · intro ⟨d⟩
    letI : DecidableEq p.H := d
    let r (x : p.H) := if x = a then false else true
    have ha : r a = false := by simp [r]
    have hb : r (p.ends.swap a) = true := by simp [r,p.ends.free a]
    exact ⟨r,ha,hb,fun _ _ ⟨l,k⟩ => ⟨(congrArg r l).trans ha,(congrArg r k).trans hb⟩⟩

theorem pointedPrice (p : U0) (a : p.H) :
    Initial (orient p a) ↔ localBill (orient p a) := by
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := h directed
    exact ⟨f,hf⟩
  · intro h Q
    obtain ⟨d⟩ := (localPrice p a).1 h
    letI : DecidableEq p.H := d
    let f (x : p.H) := if x = a then Q.a else Q.b
    have ha : f a = Q.a := by simp [f]
    have hb : f (p.ends.swap a) = Q.b := by simp [f,p.ends.free a]
    refine ⟨f,⟨ha,hb,?_⟩,?_⟩
    · intro x y ⟨l,k⟩
      change Q.rel (f x) (f y)
      rw [l,k,ha,hb]
      exact Q.link
    · intro g hg
      funext x
      rcases coverAt p.ends a x with l | l
      · rw [l]; exact hg.1.trans ha.symm
      · rw [l]; exact hg.2.1.trans hb.symm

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
    have l : (¬ x.val) = x.val := congrArg Subtype.val k
    have n : ¬ x.val := fun p => (Eq.mpr l p) p
    exact n (Eq.mp l n)
  oneOrbit := by
    refine ⟨topD,?_⟩
    intro x
    rcases x.property with p | n
    · exact .inl (Subtype.ext (propext ⟨fun _ => True.intro,fun _ => p⟩))
    · exact .inr (Subtype.ext (propext ⟨fun v => False.elim (n v),
        fun k => False.elim (k True.intro)⟩))

theorem perPrice : PerObject ↔ UniqueChoiceBool := by
  constructor
  · intro t
    obtain ⟨a,h⟩ := t ⟨DP,dpEnds⟩
    obtain ⟨d⟩ := (localPrice _ a).1 h
    letI : DecidableEq DP := d
    apply partialIff.1
    intro X P dis
    let v (x : X) : DP := ⟨P x,dis x⟩
    refine ⟨fun x => if v x = topD then true else false,?_⟩
    intro x
    by_cases k : v x = topD
    · have l : P x = True := congrArg Subtype.val k
      simp [k,l]
    · have n : ¬ P x := fun p => k (Subtype.ext
          (propext ⟨fun _ => True.intro,fun _ => p⟩))
      simp [k,n]
  · intro u p
    obtain ⟨f,h⟩ := uniformEq u (fun _ : Unit => p.H) (fun _ => twoEnds p.ends)
    obtain ⟨a,_⟩ := p.ends.oneOrbit
    exact ⟨a,(localPrice _ _).2 ⟨fun x y =>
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
    exact (localPrice _ _).2 ((localPrice _ a).1 h)

structure Action (X : Type) where
  act : X → X
  inv : ∀ x, act (act x) = x
def EquivMap {X Y} (a : Action X) (b : Action Y) (f : X → Y) :=
  ∀ x, f (a.act x) = b.act (f x)
def InvRel {X Y} (a : Action X) (b : Action Y) (R : X → Y → Prop) :=
  ∀ x y, R (a.act x) (b.act y) ↔ R x y

theorem commute {X Y} (a : Action X) (b : Action Y) {R} (e : InvRel a b R)
    (k : ∀ x y z, R x y → R x z → y = z) {f : X → Y} (h : ∀ x, R x (f x)) :
    EquivMap a b f := fun x => k _ _ _ (h _) ((e _ _).2 (h x))

theorem finSelect {Y : Type} : ∀ (n) (R : Fin n → Y → Prop),
    (∀ i, ∃ y, R i y) → ∃ f, ∀ i, R i (f i)
  | 0, _, _ => ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | n+1, R, h => by
    obtain ⟨z,hz⟩ := h 0
    obtain ⟨f,hf⟩ := finSelect n (fun i => R i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases z f,fun i =>
      Fin.cases (motive := fun j => R j (Fin.cases z f j)) hz (fun j => hf j) i⟩

theorem finiteGraph {n : Nat} {Y : Type} (a : Action (Fin n)) (b : Action Y)
    (R : Fin n → Y → Prop) (e : InvRel a b R) (h : ∀ x, ∃ y, R x y)
    (k : ∀ x y z, R x y → R x z → y = z) :
    ∃ f, (EquivMap a b f ∧ ∀ i, R i (f i)) ∧
      ∀ g, (EquivMap a b g ∧ ∀ i, R i (g i)) → g = f := by
  obtain ⟨f,hf⟩ := finSelect n R h
  exact ⟨f,⟨commute a b e k hf,hf⟩,fun g hg => funext (fun i => k i _ _ (hg.2 i) (hf i))⟩

def trivial : Action Unit := ⟨id,fun _ => rfl⟩
def flip : Action Bool := ⟨Bool.not,by intro b; cases b <;> rfl⟩
def full (_ : Unit) (_ : Bool) : Prop := True

theorem noSection : ¬ ∃ f : Unit → Bool, EquivMap trivial flip f := by
  intro ⟨f,h⟩
  have l : f () = !(f ()) := h ()
  cases k : f () <;> rw [k] at l <;> cases l

theorem flipFailure : InvRel trivial flip full ∧
    (∀ i, ∃ a b : Bool, a ≠ b ∧ ∀ y, full i y ↔ y = a ∨ y = b) ∧
    ¬ ∃ f, EquivMap trivial flip f ∧ ∀ i, full i (f i) := by
  refine ⟨fun _ _ => Iff.rfl,?_,fun ⟨f,h,_⟩ => noSection ⟨f,h⟩⟩
  intro i
  refine ⟨false,true,by decide,?_⟩
  intro y
  cases y <;> simp [full]

def orbitRel (x y : Bool) := x = y ∨ x = flip.act y
theorem sameOrbit (x y : Bool) : orbitRel x y := by
  cases x <;> cases y <;> decide +revert
def orbitSetoid : Setoid Bool where
  r := orbitRel
  iseqv := ⟨fun _ => sameOrbit _ _,fun _ => sameOrbit _ _,fun _ _ => sameOrbit _ _⟩

theorem quotientFailure :
    (∀ x y : Quotient orbitSetoid, x = y) ∧
    (∀ i, ∃ y, full i y ∧ ∀ z, full i z → orbitRel z y) ∧
    ¬ ∃ f, EquivMap trivial flip f ∧ ∀ i, full i (f i) := by
  refine ⟨?_,fun _ => ⟨false,True.intro,fun _ _ => sameOrbit _ _⟩,flipFailure.2.2⟩
  intro x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact Quotient.sound (sameOrbit a b)

end LT7

#check LT7.twoEnds
#print axioms LT7.twoEnds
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
#check LT7.emIffDne
#print axioms LT7.emIffDne
#check LT7.emWeak
#print axioms LT7.emWeak
#check LT7.cotPrice
#print axioms LT7.cotPrice
#check LT7.stablePrice
#print axioms LT7.stablePrice
#check LT7.localPrice
#print axioms LT7.localPrice
#check LT7.pointedPrice
#print axioms LT7.pointedPrice
#check LT7.perPrice
#print axioms LT7.perPrice
#check LT7.familyPrice
#print axioms LT7.familyPrice
#check LT7.commute
#print axioms LT7.commute
#check LT7.finSelect
#print axioms LT7.finSelect
#check LT7.finiteGraph
#print axioms LT7.finiteGraph
#check LT7.noSection
#print axioms LT7.noSection
#check LT7.flipFailure
#print axioms LT7.flipFailure
#check LT7.sameOrbit
#print axioms LT7.sameOrbit
#check LT7.quotientFailure
#print axioms LT7.quotientFailure
