import WitnessedDifference.FormerTwonessBoundary

/-!
# CodeUniverse: reflected Tarski-style universe of type formers and floor two-ness entry (DER-14200, OWE-201)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (`OWE-201`). `DER-401` (`TwonessSupply`), `DER-12100` (`FormerClosure`), and `DER-14101`
(`FormerTwonessBoundary`) classify one-point preservation through external predicates on `Type`
(`Formed X : Type → Prop`, `OneClosed : Type → Prop`). `OWE-201` notes that an external predicate
on `Type` is not yet an inductive universe of reflected type codes with a decoding map `El`
inside Lean 4.33.0 core.

Because Lean 4.33.0 core has no mutual induction-recursion, a closed Tarski-style universe over a
supplied floor carrier `F : Type` is represented by an indexed inductive code grammar
`UCode (F : Type) : Type → Type 1` bundled into `U (F : Type)` with decoding projection
`El : U F → Type`, closed under:
1. `empty`,
2. `unit`,
3. `floor` (the supplied floor carrier `F`),
4. `sigma` (`U.sigma a b` for `a : U F` and `b : El a → U F`),
5. `pi` (`U.pi a b` for `a : U F` and `b : El a → U F`),
6. `subtype` (`U.subtype a p` for `a : U F` and `p : El a → Prop`),
7. `quot` (`U.quot a r` for `a : U F` and `r : El a → El a → Prop`, plus `U.quotient` over `Setoid`),
8. `wType` (`U.wType a b` for `a : U F` and `b : El a → U F`, decoding to `WTree`),
together with derived `U.prod` and `U.arrow`.

Main results in this model:
1. **Explicit two-sided carrier equivalences (`CodeEquiv`):** Every former in `U F` (`empty`,
   `unit`, `floor`, `sigma`, `prod`, `pi`, `arrow`, `subtype`, `quot`, `quotient`, and `wType`)
   carries a choice-free `CodeEquiv (El c) HostCarrier` record (`toFun`, `invFun`, `left_inv`,
   `right_inv`), and an oriented decidable `Ends F` floor carries `CodeEquiv (El U.floor) Bool`.
2. **Internal floor-free closure (`NoFloor`, `FibreNoFloor`):** Structural induction on codes
   establishes `fibreNoFloor_atMostOne` and `noFloor_atMostOne : NoFloor c → AtMostOne (El c)`
   (hence zero injective `Bool → El c` maps and zero `Ends (El c)` structures), as well as
   `atMostOne_of_floor_atMostOne : AtMostOne F → ∀ c : U F, AtMostOne (El c)`.
3. **Internal characterization of two-ness across `U F`:** Across `U F`,
   `(∃ c : U F, ¬ AtMostOne (El c)) ↔ ¬ AtMostOne F` (`universe_nonSubsingleton_iff_floor`),
   `(∃ c : U F, Two (El c)) ↔ Two F` holds on every trichotomous floor `AtMostOne F ∨ Two F`
   (`universe_two_iff_floor_two`), every code `c : U F` with `Two (El c)` refutes `NoFloor c`
   and `FibreNoFloor c` (`two_code_refutes_noFloor`), and any `Ends F` structure makes
   `El U.floor`, `El (U.sigma U.floor ...)`, `El (U.pi U.unit ...)`, and `El (U.wType U.floor ...)`
   two-pointed (`floor_creates_twoness`) while guarded occurrences in `pi` domains and `wType`
   arities remain `AtMostOne`.

Scope (`OWE-201`). Inside `U F`, two-ness entry is completely governed by `.floor`. What stays
outside `U F` is an external metatheorem quantifying over arbitrary multi-constructor inductive
declarations added to an open Lean 4 environment.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.CodeUniverse

open Aleph.Unpointed (Ends)
open WitnessedDifference.FormerClosure (W Formed formed_atMostOne)
open WitnessedDifference.FormerTwonessBoundary
  (OneClosed BoolEmbeds)
open WitnessedDifference.TwonessSupply
  (AtMostOne Two atMostOne_quot)

/-! ## Well-founded trees and two-sided constructive equivalences -/

/-- Single-constructor well-founded trees decoded by `wType` codes in `U`. -/
inductive WTree (A : Type) (B : A → Type) : Type where
  | sup (a : A) (f : B a → WTree A B) : WTree A B

/-- Root shape projection on `WTree`. -/
def WTree.shape {A : Type} {B : A → Type} : WTree A B → A
  | .sup a _ => a

/-- Subtree family projection on `WTree`. -/
def WTree.children {A : Type} {B : A → Type} : (t : WTree A B) → B t.shape → WTree A B
  | .sup _ f => f

/-- Explicit two-sided equivalence between carriers in `Type` (zero choice). -/
structure CodeEquiv (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x : A, invFun (toFun x) = x
  right_inv : ∀ y : B, toFun (invFun y) = y

namespace CodeEquiv

def refl (A : Type) : CodeEquiv A A where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def symm {A B : Type} (e : CodeEquiv A B) : CodeEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {A B C : Type} (e1 : CodeEquiv A B) (e2 : CodeEquiv B C) : CodeEquiv A C where
  toFun := fun x => e2.toFun (e1.toFun x)
  invFun := fun z => e1.invFun (e2.invFun z)
  left_inv := fun x => by rw [e2.left_inv, e1.left_inv]
  right_inv := fun z => by rw [e1.right_inv, e2.right_inv]

theorem toFun_injective {A B : Type} (e : CodeEquiv A B) :
    ∀ x y : A, e.toFun x = e.toFun y → x = y := by
  intro x y h
  have hinv := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at hinv
  exact hinv

theorem invFun_injective {A B : Type} (e : CodeEquiv A B) :
    ∀ x y : B, e.invFun x = e.invFun y → x = y :=
  e.symm.toFun_injective

theorem preserves_atMostOne {A B : Type} (e : CodeEquiv A B) (hA : AtMostOne A) :
    AtMostOne B := by
  intro b1 b2
  rw [← e.right_inv b1, ← e.right_inv b2]
  exact congrArg e.toFun (hA (e.invFun b1) (e.invFun b2))

theorem atMostOne_iff {A B : Type} (e : CodeEquiv A B) :
    AtMostOne A ↔ AtMostOne B :=
  ⟨e.preserves_atMostOne, e.symm.preserves_atMostOne⟩

theorem two_iff {A B : Type} (e : CodeEquiv A B) :
    Two A ↔ Two B := by
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨e.toFun x, e.toFun y, fun heq => hxy (e.toFun_injective x y heq)⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨e.invFun u, e.invFun v, fun heq => huv (e.invFun_injective u v heq)⟩

end CodeEquiv

/-! ## Inductive code grammar `UCode`, universe `U`, and decoding `El` -/

/-- Inductive Tarski-style code derivations over a supplied floor carrier `F : Type`. -/
inductive UCode (F : Type) : Type → Type 1 where
  | empty : UCode F Empty
  | unit : UCode F Unit
  | floor : UCode F F
  | sigma {A : Type} {B : A → Type} :
      UCode F A → (∀ x : A, UCode F (B x)) → UCode F (Sigma B)
  | pi {A : Type} {B : A → Type} :
      UCode F A → (∀ x : A, UCode F (B x)) → UCode F (∀ x : A, B x)
  | subtype {A : Type} (p : A → Prop) :
      UCode F A → UCode F { x : A // p x }
  | quot {A : Type} (r : A → A → Prop) :
      UCode F A → UCode F (Quot r)
  | wType {A : Type} {B : A → Type} :
      UCode F A → (∀ x : A, UCode F (B x)) → UCode F (WTree A B)

/-- Bundled Tarski universe of codes over floor `F : Type`. -/
structure U (F : Type) : Type 1 where
  carrier : Type
  code : UCode F carrier

/-- Decoding map interpreting each code in `U F` as a host `Type`. -/
abbrev El {F : Type} (c : U F) : Type := c.carrier

namespace U

def empty {F : Type} : U F := ⟨Empty, .empty⟩

def unit {F : Type} : U F := ⟨Unit, .unit⟩

def floor {F : Type} : U F := ⟨F, .floor⟩

def sigma {F : Type} (a : U F) (b : El a → U F) : U F :=
  ⟨Sigma (fun x : El a => El (b x)), .sigma a.code (fun x => (b x).code)⟩

def pi {F : Type} (a : U F) (b : El a → U F) : U F :=
  ⟨∀ x : El a, El (b x), .pi a.code (fun x => (b x).code)⟩

def subtype {F : Type} (a : U F) (p : El a → Prop) : U F :=
  ⟨{ x : El a // p x }, .subtype p a.code⟩

def quot {F : Type} (a : U F) (r : El a → El a → Prop) : U F :=
  ⟨Quot r, .quot r a.code⟩

def quotient {F : Type} (a : U F) (s : Setoid (El a)) : U F :=
  quot a s.r

def wType {F : Type} (a : U F) (b : El a → U F) : U F :=
  ⟨WTree (El a) (fun x : El a => El (b x)), .wType a.code (fun x => (b x).code)⟩

/-- Binary product derived inside `U F` as non-dependent `sigma`. -/
def prod {F : Type} (a b : U F) : U F :=
  sigma a (fun _ => b)

/-- Function space derived inside `U F` as non-dependent `pi`. -/
def arrow {F : Type} (a b : U F) : U F :=
  pi a (fun _ => b)

end U

/-! ## Explicit `CodeEquiv` witnesses for every former -/

def equivEmpty {F : Type} : CodeEquiv (El (U.empty : U F)) Empty :=
  CodeEquiv.refl Empty

def equivUnit {F : Type} : CodeEquiv (El (U.unit : U F)) Unit :=
  CodeEquiv.refl Unit

def equivFloor {F : Type} : CodeEquiv (El (U.floor : U F)) F :=
  CodeEquiv.refl F

def equivSigma {F : Type} (a : U F) (b : El a → U F) :
    CodeEquiv (El (U.sigma a b)) (Σ x : El a, El (b x)) :=
  CodeEquiv.refl _

def equivProd {F : Type} (a b : U F) :
    CodeEquiv (El (U.prod a b)) (El a × El b) where
  toFun := fun ⟨x, y⟩ => (x, y)
  invFun := fun (x, y) => ⟨x, y⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun (_, _) => rfl

def equivPi {F : Type} (a : U F) (b : El a → U F) :
    CodeEquiv (El (U.pi a b)) (∀ x : El a, El (b x)) :=
  CodeEquiv.refl _

def equivArrow {F : Type} (a b : U F) :
    CodeEquiv (El (U.arrow a b)) (El a → El b) :=
  CodeEquiv.refl _

def equivSubtype {F : Type} (a : U F) (p : El a → Prop) :
    CodeEquiv (El (U.subtype a p)) { x : El a // p x } :=
  CodeEquiv.refl _

def equivQuot {F : Type} (a : U F) (r : El a → El a → Prop) :
    CodeEquiv (El (U.quot a r)) (Quot r) :=
  CodeEquiv.refl _

def equivQuotient {F : Type} (a : U F) (s : Setoid (El a)) :
    CodeEquiv (El (U.quotient a s)) (Quotient s) :=
  CodeEquiv.refl _

/-- Recursive conversion from `WTree` to `FormerClosure.W`. -/
def wTreeToW {A : Type} {B : A → Type} : WTree A B → W A B
  | .sup a f => .sup a (fun x => wTreeToW (f x))

/-- Recursive conversion from `FormerClosure.W` to `WTree`. -/
def wToWTree {A : Type} {B : A → Type} : W A B → WTree A B
  | .sup a f => .sup a (fun x => wToWTree (f x))

theorem wTreeToW_left_inv {A : Type} {B : A → Type} :
    ∀ t : WTree A B, wToWTree (wTreeToW t) = t
  | .sup a f => by
    dsimp only [wTreeToW, wToWTree]
    exact congrArg (WTree.sup a) (funext fun x => wTreeToW_left_inv (f x))

theorem wTreeToW_right_inv {A : Type} {B : A → Type} :
    ∀ t : W A B, wTreeToW (wToWTree t) = t
  | .sup a f => by
    dsimp only [wTreeToW, wToWTree]
    exact congrArg (W.sup a) (funext fun x => wTreeToW_right_inv (f x))

def equivW {F : Type} (a : U F) (b : El a → U F) :
    CodeEquiv (El (U.wType a b)) (W (El a) (fun x => El (b x))) where
  toFun := wTreeToW
  invFun := wToWTree
  left_inv := wTreeToW_left_inv
  right_inv := wTreeToW_right_inv

/-- Every former equivalence in `U F` satisfies both round-trip equations. -/
theorem former_equivalences_roundtrip {F : Type} (a b : U F)
    (fam : El a → U F) (p : El a → Prop) (r : El a → El a → Prop) :
    (∀ x : El (U.empty : U F), equivEmpty.invFun (equivEmpty.toFun x) = x) ∧
    (∀ x : El (U.unit : U F), equivUnit.invFun (equivUnit.toFun x) = x) ∧
    (∀ x : El (U.floor : U F), equivFloor.invFun (equivFloor.toFun x) = x) ∧
    (∀ x : El (U.prod a b), (equivProd a b).invFun ((equivProd a b).toFun x) = x) ∧
    (∀ x : El (U.sigma a fam), (equivSigma a fam).invFun ((equivSigma a fam).toFun x) = x) ∧
    (∀ x : El (U.pi a fam), (equivPi a fam).invFun ((equivPi a fam).toFun x) = x) ∧
    (∀ x : El (U.subtype a p), (equivSubtype a p).invFun ((equivSubtype a p).toFun x) = x) ∧
    (∀ x : El (U.quot a r), (equivQuot a r).invFun ((equivQuot a r).toFun x) = x) ∧
    (∀ x : El (U.wType a fam), (equivW a fam).invFun ((equivW a fam).toFun x) = x) :=
  ⟨equivEmpty.left_inv, equivUnit.left_inv, equivFloor.left_inv, (equivProd a b).left_inv,
   (equivSigma a fam).left_inv, (equivPi a fam).left_inv, (equivSubtype a p).left_inv,
   (equivQuot a r).left_inv, (equivW a fam).left_inv⟩

/-- Orienting a decidable `U0` floor (`Ends F`) at a chosen point `a0 : F` gives an explicit
`CodeEquiv` between `El U.floor` and `Bool`. -/
def equivFloorBoolOfDecidableEnds {F : Type} [DecidableEq F] (e : Ends F) (a0 : F) :
    CodeEquiv (El (U.floor : U F)) Bool where
  toFun := fun x : F => !(decide (x = a0))
  invFun := fun b => cond b (e.swap a0) a0
  left_inv := fun x : F => by
    obtain ⟨w, hw⟩ := e.oneOrbit
    have hcover : x = a0 ∨ x = e.swap a0 := by
      rcases hw a0 with ha0 | ha0 <;> rcases hw x with hx | hx
      · exact Or.inl (hx.trans ha0.symm)
      · exact Or.inr (hx.trans (congrArg e.swap ha0.symm))
      · refine Or.inr (hx.trans ?_)
        rw [ha0, e.invol]
      · exact Or.inl (hx.trans ha0.symm)
    rcases hcover with rfl | rfl
    · have hd : decide (x = x) = true := decide_eq_true rfl
      rw [hd]
      rfl
    · have hd : decide (e.swap a0 = a0) = false := decide_eq_false (e.free a0)
      rw [hd]
      rfl
  right_inv := fun b => by
    cases b
    · have hd : decide (a0 = a0) = true := decide_eq_true rfl
      change (!decide (a0 = a0)) = false
      rw [hd]
      rfl
    · have hd : decide (e.swap a0 = a0) = false := decide_eq_false (e.free a0)
      change (!decide (e.swap a0 = a0)) = true
      rw [hd]
      rfl

/-! ## Internal floor-free predicates and `AtMostOne` closure -/

/-- Strict syntactic absence of `.floor` anywhere in a code tree. -/
def UCode.NoFloor {F : Type} : {A : Type} → UCode F A → Prop
  | _, .empty => True
  | _, .unit => True
  | _, .floor => False
  | _, .sigma ca cb => UCode.NoFloor ca ∧ ∀ x, UCode.NoFloor (cb x)
  | _, .pi ca cb => UCode.NoFloor ca ∧ ∀ x, UCode.NoFloor (cb x)
  | _, .subtype _ ca => UCode.NoFloor ca
  | _, .quot _ ca => UCode.NoFloor ca
  | _, .wType ca cb => UCode.NoFloor ca ∧ ∀ x, UCode.NoFloor (cb x)

/-- Guarded absence of `.floor` in two-ness-active positions (`pi` domains and `wType` arities
may still mention `.floor` without creating two points). -/
def UCode.FibreNoFloor {F : Type} : {A : Type} → UCode F A → Prop
  | _, .empty => True
  | _, .unit => True
  | _, .floor => False
  | _, .sigma ca cb => UCode.FibreNoFloor ca ∧ ∀ x, UCode.FibreNoFloor (cb x)
  | _, .pi _ cb => ∀ x, UCode.FibreNoFloor (cb x)
  | _, .subtype _ ca => UCode.FibreNoFloor ca
  | _, .quot _ ca => UCode.FibreNoFloor ca
  | _, .wType ca _ => UCode.FibreNoFloor ca

/-- Internal floor-free predicate on bundled codes `U F`. -/
def NoFloor {F : Type} (c : U F) : Prop :=
  UCode.NoFloor c.code

/-- Guarded floor-free predicate on bundled codes `U F`. -/
def FibreNoFloor {F : Type} (c : U F) : Prop :=
  UCode.FibreNoFloor c.code

theorem ucode_noFloor_implies_fibreNoFloor {F : Type} {A : Type} (c : UCode F A) :
    UCode.NoFloor c → UCode.FibreNoFloor c := by
  induction c with
  | empty => exact fun _ => trivial
  | unit => exact fun _ => trivial
  | floor => exact False.elim
  | sigma _ _ iha ihb => exact fun ⟨ha, hb⟩ => ⟨iha ha, fun x => ihb x (hb x)⟩
  | pi _ _ _ ihb => exact fun ⟨_, hb⟩ => fun x => ihb x (hb x)
  | subtype _ _ iha => exact iha
  | quot _ _ iha => exact iha
  | wType _ _ iha _ => exact fun ⟨ha, _⟩ => iha ha

theorem noFloor_implies_fibreNoFloor {F : Type} {c : U F} (h : NoFloor c) :
    FibreNoFloor c :=
  ucode_noFloor_implies_fibreNoFloor c.code h

theorem atMostOne_wTree {A : Type} (B : A → Type) (hA : AtMostOne A) :
    AtMostOne (WTree A B) := by
  intro s
  induction s with
  | sup a f ih =>
    intro t
    cases t with
    | sup a' g =>
      have e : a = a' := hA a a'
      subst e
      exact congrArg (WTree.sup a) (funext fun x => ih x (g x))

/-- Every `FibreNoFloor` code decodes into Stage 1's `OneClosed` family (`DER-14101`). -/
theorem ucode_fibreNoFloor_oneClosed {F : Type} {A : Type} (c : UCode F A)
    (hf : UCode.FibreNoFloor c) : OneClosed A := by
  induction c with
  | empty => exact .empty
  | unit => exact .unit
  | floor => exact False.elim hf
  | sigma _ _ iha ihb =>
    exact .sigma _ (iha hf.1) (fun x => ihb x (hf.2 x))
  | pi _ _ _ ihb =>
    exact .pi _ _ (fun x => ihb x (hf x))
  | subtype p _ iha =>
    exact .subtype p (iha hf)
  | quot r _ iha =>
    exact .quot r (iha hf)
  | wType _ _ iha _ =>
    exact .onto wToWTree (fun t => ⟨wTreeToW t, wTreeToW_left_inv t⟩) (.wtype _ (iha hf))

theorem fibreNoFloor_in_oneClosed {F : Type} {c : U F} (hf : FibreNoFloor c) :
    OneClosed (El c) :=
  ucode_fibreNoFloor_oneClosed c.code hf

/-- Every code in `U F` decodes into `DER-12100`'s `Formed F` grammar. -/
theorem ucode_in_formed {F : Type} {A : Type} (c : UCode F A) : Formed F A := by
  induction c with
  | empty => exact .empty
  | unit => exact .unit
  | floor => exact .atom
  | sigma _ _ iha ihb => exact .sigma _ iha ihb
  | pi _ _ _ ihb => exact .pi _ _ ihb
  | subtype p _ iha => exact .subtype p iha
  | quot r _ iha => exact .quot r iha
  | wType _ _ iha _ =>
    exact .onto wToWTree (fun t => ⟨wTreeToW t, wTreeToW_left_inv t⟩) (.wtype _ iha)

theorem el_in_formed {F : Type} (c : U F) : Formed F (El c) :=
  ucode_in_formed c.code

/-- Direct structural induction on `UCode`: every `FibreNoFloor` code decodes to `AtMostOne`. -/
theorem fibreNoFloor_atMostOne {F : Type} {c : U F} (hf : FibreNoFloor c) :
    AtMostOne (El c) := by
  rcases c with ⟨A, code⟩
  change AtMostOne A
  induction code with
  | empty => exact fun x _ => Empty.elim x
  | unit => exact fun () () => rfl
  | floor => exact False.elim hf
  | sigma _ _ iha ihb =>
    intro ⟨x1, y1⟩ ⟨x2, y2⟩
    have hx : x1 = x2 := iha hf.1 x1 x2
    subst hx
    exact congrArg (Sigma.mk x1) (ihb x1 (hf.2 x1) y1 y2)
  | pi _ _ _ ihb =>
    exact fun f g => funext fun x => ihb x (hf x) (f x) (g x)
  | subtype _ _ iha =>
    exact fun u v => Subtype.ext (iha hf u.val v.val)
  | quot r _ iha =>
    exact atMostOne_quot (iha hf) r
  | wType _ _ iha _ =>
    exact atMostOne_wTree _ (iha hf)

/-- Internal floor-free theorem: every `NoFloor` code in `U F` decodes to a carrier with at
most one point, regardless of what `F` is. -/
theorem noFloor_atMostOne {F : Type} {c : U F} (hn : NoFloor c) :
    AtMostOne (El c) :=
  fibreNoFloor_atMostOne (noFloor_implies_fibreNoFloor hn)

theorem noFloor_no_bool_embeds {F : Type} {c : U F} (hn : NoFloor c) :
    ¬ BoolEmbeds (El c) := by
  rintro ⟨e, hinj⟩
  exact Bool.noConfusion (hinj false true (noFloor_atMostOne hn (e false) (e true)))

theorem noFloor_no_ends {F : Type} {c : U F} (hn : NoFloor c) :
    ¬ Nonempty (Ends (El c)) := by
  rintro ⟨e⟩
  obtain ⟨a, _⟩ := e.oneOrbit
  exact e.free a (noFloor_atMostOne hn (e.swap a) a)

/-- When the floor carrier `F` itself has at most one point, every code in `U F` decodes to a
carrier with at most one point. -/
theorem atMostOne_of_floor_atMostOne {F : Type} (hF : AtMostOne F) (c : U F) :
    AtMostOne (El c) :=
  formed_atMostOne hF (el_in_formed c)

/-! ## Exact two-ness entry at `U.floor` across `U F` -/

/-- Exact equivalence on `U.floor`: `Two (El U.floor)` coincides with `Two F`. -/
theorem floor_two_iff {F : Type} :
    Two (El (U.floor : U F)) ↔ Two F :=
  equivFloor.two_iff

/-- Any `Ends F` (`U0`) floor supplies two distinct points in `El U.floor`. -/
theorem floor_creates_twoness {F : Type} (hEnds : Nonempty (Ends F)) :
    Two (El (U.floor : U F)) := by
  rcases hEnds with ⟨e⟩
  obtain ⟨a, _⟩ := e.oneOrbit
  exact ⟨a, e.swap a, fun heq => e.free a heq.symm⟩

/-- Every code `c : U F` whose decoded carrier has two distinct points refutes `FibreNoFloor`
and `NoFloor`, and refutes `AtMostOne F`. -/
theorem two_code_refutes_noFloor {F : Type} {c : U F} (hTwo : Two (El c)) :
    ¬ FibreNoFloor c ∧ ¬ NoFloor c ∧ ¬ AtMostOne F := by
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    rcases hTwo with ⟨x, y, hxy⟩
    exact hxy (fibreNoFloor_atMostOne hf x y)
  · intro hn
    rcases hTwo with ⟨x, y, hxy⟩
    exact hxy (noFloor_atMostOne hn x y)
  · intro hF
    rcases hTwo with ⟨x, y, hxy⟩
    exact hxy (atMostOne_of_floor_atMostOne hF c x y)

/-- Constructive characterization of non-subsingleton decoded carriers across `U F`. -/
theorem universe_nonSubsingleton_iff_floor (F : Type) :
    (∃ c : U F, ¬ AtMostOne (El c)) ↔ ¬ AtMostOne F := by
  constructor
  · rintro ⟨c, hc⟩ hF
    exact hc (atMostOne_of_floor_atMostOne hF c)
  · intro hF
    exact ⟨U.floor, hF⟩

/-- On every trichotomous floor (`AtMostOne F ∨ Two F`, holding for `Empty`, `Unit`, `Bool`,
and every `Ends F`), a code in `U F` decodes to two distinct points iff `Two F` holds. -/
theorem universe_two_iff_floor_two {F : Type} (hTri : AtMostOne F ∨ Two F) :
    (∃ c : U F, Two (El c)) ↔ Two F := by
  constructor
  · rintro ⟨c, hTwo⟩
    rcases hTri with hOne | hTwoF
    · exact False.elim ((two_code_refutes_noFloor hTwo).2.2 hOne)
    · exact hTwoF
  · intro hTwoF
    exact ⟨U.floor, hTwoF⟩

/-- Active `floor` positions in `sigma`, `pi`, and `wType` propagate two-ness from `Ends F`. -/
theorem active_floor_positions_create_twoness {F : Type} (hEnds : Nonempty (Ends F)) :
    Two (El (U.sigma (U.floor : U F) (fun _ => U.unit))) ∧
    Two (El (U.pi (U.unit : U F) (fun _ => U.floor))) ∧
    Two (El (U.wType (U.floor : U F) (fun _ => U.empty))) := by
  rcases floor_creates_twoness hEnds with ⟨x, y, hxy⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨x, ()⟩, ⟨y, ()⟩, fun h => hxy (congrArg Sigma.fst h)⟩
  · exact ⟨fun _ => x, fun _ => y, fun h => hxy (congrFun h ())⟩
  · exact ⟨WTree.sup x Empty.elim, WTree.sup y Empty.elim,
      fun h => hxy (congrArg WTree.shape h)⟩

/-- Inactive `floor` positions (`pi` domain with `unit` fibre, `wType` arity with `unit` shape)
satisfy `FibreNoFloor` and keep `AtMostOne` even when `F` has two points. -/
theorem inactive_floor_positions_stay_atMostOne (F : Type) :
    AtMostOne (El (U.pi (U.floor : U F) (fun _ => U.unit))) ∧
    AtMostOne (El (U.wType (U.unit : U F) (fun _ => U.floor))) :=
  ⟨fibreNoFloor_atMostOne (fun _ => trivial),
   fibreNoFloor_atMostOne trivial⟩

end WitnessedDifference.CodeUniverse
