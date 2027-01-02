The first obstruction is the map problem from one fixed point to one free orbit. It is **not** a failure of functional relations to commute with the actions.

My exact finite statement uses labelled carriers, counts relations (not isomorphism classes), and uses all functions satisfying the commutation equation as the selector class. For sizes \(1\le m\le2,\ 2\le n\le4\), over all pairs of involutions, the counts
\[
(\#\text{total single-valued},\ \#\text{two per row},\
 \#\text{two per row with no selector})
\]
are \((136,192,50)\). Each relation in the first count has exactly one equivariant selector. The minimum is for the obstruction task, with cost the pair of carrier sizes in componentwise order, not a minimum under an interpretation order on floor objects.

**Proof and scope.** If the target involution has \(s\) fixed points and \(t\) transpositions, there are \(q=\binom{s}{2}+t\) invariant two-subsets, of which \(t\) have no fixed point. A fixed input needs a fixed output; a free input orbit needs only one output at a representative, the other output then being prescribed. Thus the bad counts per target action are \(t\) for a singleton input, \(q^2-(q-t)^2\) for two fixed inputs, and zero for a free input pair. There are respectively \(1,3,6\) labelled single-transposition actions in target sizes \(2,3,4\), and three double-transposition actions in size 4. This gives bad counts \(2,6,42\) by target size. For a functional graph, its value at the translated input and the translate of its value are witnesses in the same row, hence equal.

For the core statements there is a useful strengthening: **`U0FamilySection` alone suffices**. Pad a singleton witness subtype with a `Bool` factor. It has a supplied flip without extracting its unique relational witness. A section projects to a choice function. In the other direction, unique choice on an ordinary sigma carrier gives dependent choice for propositionally inhabited subsingleton fibres. Apply this to the subtype of points different from the argument in a two-element fibre. This constructs the missing *function*, not just a proof that each point has a partner. Binary selection sections supplied two-element families by using disjoint rows in a sigma carrier.

In contrast, equality in each two-element fibre satisfies a **propositional** disjunction by case analysis under the two existential binders. The unique Boolean graph of these disjunctions on the sigma type of comparisons is enough for `UniqueChoiceBool`. There is no implicit conversion of a disjunction in `Prop` to a `Decidable` in `Type`.

For the reverse per-object price one can use a single test object: propositions supplied with \(P\lor\neg P\), with negation as swap. Its equality decider tests all such propositions against `True`. The directed orientation at an end has just the designated directed link; a read into the directed Boolean pair with the prescribed endpoint values is precisely the local readout test there. Any map out of the orientation is determined by its two endpoint values.

**OWE-200 audit.** The finite action result is an internal separation for the indicated action/map/graph interpretation. Over classical sets, invariant predicates have invariant complements (also in slices), and a total single-valued graph defines a function before imposing commutation. Thus even Boolean internal logic **and** unique choice do not fix binary selection in that interpretation. `BoolComp` for internal predicates uses the *trivial* action on the truth-value `Bool`; the failed target is a different object with underlying set `Bool`. For nondiscrete host truth values one should not assert host `EM` just because the carriers of an example are finite. The core construction below needs neither host `EM` nor decidability of relation membership for the finite-source functional-graph result. For unrestricted sources, the commutation proof still works given underlying graph extraction.

These are not a soundness or universe-interpretation theorem for the full Lean host. In particular the action example is **not** a Lean proof of `¬ (EM → UniqueChoice → BinarySelection)` for the unmodified host definitions. I do not settle external host nonderivability. No left-of-`U0` cost comparison or removal of host equality is involved.

Here are the replay files (not executions). Table entries in the test include both input actions when the input size is two.

```rust
fn add(a: usize, b: usize) -> usize { a.checked_add(b).expect("sum") }
fn mul(a: usize, b: usize) -> usize { a.checked_mul(b).expect("product") }
fn bit(i: usize) -> usize {
    1usize.checked_shl(u32::try_from(i).expect("shift size")).expect("bit")
}
fn maps(m: usize, n: usize) -> Vec<Vec<usize>> {
    let mut v = vec![Vec::new()];
    for _ in 0..m {
        let mut w = Vec::new();
        for x in v {
            for b in 0..n {
                let mut y = x.clone();
                y.push(b);
                w.push(y);
            }
        }
        v = w;
    }
    v
}
fn actions(n: usize) -> Vec<Vec<usize>> {
    maps(n,n).into_iter().filter(|a| (0..n).all(|x| a[a[x]] == x)).collect()
}
fn cell(m: usize, n: usize) -> [usize;3] {
    let fs = maps(m,n);
    let mut c = [0;3];
    for a in actions(m) {
        for b in actions(n) {
            let eq: Vec<_> = fs.iter().filter(|f|
                (0..m).all(|x| f[a[x]] == b[f[x]])).collect();
            for mask in 0..bit(mul(m,n)) {
                let r = |x,y| mask & bit(add(mul(x,n),y)) != 0;
                if !(0..m).all(|x| (0..n).all(|y| r(x,y) == r(a[x],b[y]))) {
                    continue;
                }
                let row = |x| (0..n).fold(0,|s,y| add(s,usize::from(r(x,y))));
                let one = (0..m).all(|x| row(x) == 1);
                let two = (0..m).all(|x| row(x) == 2);
                if !one && !two { continue; }
                let k = eq.iter().fold(0,|s,f|
                    add(s,usize::from((0..m).all(|x| r(x,f[x])))));
                if one {
                    assert_eq!(k,1);
                    c[0] = add(c[0],1);
                } else {
                    c[1] = add(c[1],1);
                    if k == 0 { c[2] = add(c[2],1); }
                }
            }
        }
    }
    c
}
#[test]
fn census() {
    assert_eq!(cell(1,2),[2,2,1]);
    assert_eq!(cell(1,3),[6,6,3]);
    assert_eq!(cell(1,4),[16,24,12]);
    assert_eq!(cell(2,2),[8,4,1]);
    assert_eq!(cell(2,3),[24,24,3]);
    assert_eq!(cell(2,4),[80,132,30]);
}
#[test]
fn controls() {
    let swap = [1usize,0];
    assert!(!maps(1,2).iter().any(|f| f[0] == swap[f[0]]));
    assert!(maps(2,2).iter().any(|f| (0..2).all(|i| f[swap[i]] == swap[f[i]])));
    assert_eq!(actions(1),vec![vec![0]]);
    assert_eq!(actions(4).len(),10);
}
```

The Lean text uses endpoint-preserving relation maps for initiality, and states the observer laws on zero kernels (equivalence relations). For difference observers the corresponding observer-schema identifications are also supplied results DER-90; the forward logical bounds only need the zero-kernel laws, and the reverse tests use propositional equality. The pointwise bill in the file is specialized to the directed orientation, not a characterization of arbitrary relations by their two endpoint readings.

```lean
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
```

Terms: the core proofs are proposed for `S0_lean_core_host` with at most `propext` and `Quot.sound`; uses of an actual floor object also take `U0_free_single_orbit`. The finite census supplies labelled involutions and ordinary finite enumeration. The Boolean internal interpretation takes classical ambient sets, not a new Lean axiom.

Statement500: Binary selection is equivalent to sectioning all small families of supplied free pairs, which already gives unique choice by padding singleton fibres. Boolean unique choice decides equality uniformly on propositional pairs. A fixed input cannot select in a free Boolean orbit, even though functional graphs commute with the actions. The labelled census has 50 bad two-per-row relations.

```json
{"verdict":"ESTABLISHED","claim_version":"v1","narrowing":null,"scope":"Constructive prices and factorizations; separation internal to the stated action interpretation; labelled census only at the requested sizes. No host independence theorem.","counterexample":null,"lean_theorems":["LT7.twoEnds","LT7.coverAt","LT7.binarySections","LT7.binaryToSection","LT7.sectionToUC","LT7.binaryToUC","LT7.restrictUC","LT7.thinSection","LT7.otherPoint","LT7.uniformEnds","LT7.binaryFactor","LT7.binaryIffSection","LT7.partialIff","LT7.twoEqOr","LT7.uniformEq","LT7.compIff","LT7.emIffDne","LT7.emWeak","LT7.cotPrice","LT7.stablePrice","LT7.localPrice","LT7.pointedPrice","LT7.perPrice","LT7.familyPrice","LT7.commute","LT7.finSelect","LT7.finiteGraph","LT7.noSection","LT7.flipFailure","LT7.sameOrbit","LT7.quotientFailure"],"terms":["S0_lean_core_host","U0_free_single_orbit for supplied objects","equivariant maps and invariant relations","classical ambient sets for Boolean internal semantics","labelled involutions for census"],"blockers":["Replay and independent statement matching not performed here.","No sound transfer from the action interpretation to full Lean host nonderivability."],"statement500":"Binary selection is equivalent to sectioning all small families of supplied free pairs, which already gives unique choice by padding singleton fibres. Boolean unique choice decides equality uniformly on propositional pairs. A fixed input cannot select in a free Boolean orbit, even though functional graphs commute with the actions. The labelled census has 50 bad two-per-row relations."}
```