import WitnessedDifference.FormerClosure
import Research.UnnamedStructure.C2.UnnamedStructure

/-!
# FormerTwonessBoundary: one-point former closure vs two-ness entry boundaries (DER-14101, OWE-201)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (`OWE-201`). `DER-401` (`TwonessSupply`) and `DER-12100` (`FormerClosure`) show that
carriers built over an `AtMostOne` base sort by `Formed X` satisfy `AtMostOne`. This module
sharpens that boundary in three ways:

1. **Direct parameter-free `OneClosed` closure across Lean 4.33.0 core single-mode formers:**
   `Empty`, `PEmpty`, `Unit`, `PUnit`, `ULift`, `PLift P`, `Prod`, `PProd`, `Sigma`, `PSigma`,
   `Pi` (arbitrary domain), `Subtype`, `Quot`, `Quotient` (over any `Setoid`), single-constructor
   `W` trees, surjective images, and any `SingleFieldWrapper` retract over `OneClosed` types
   preserve `AtMostOne` (`oneClosed_atMostOne`), hence support zero injective `Bool → A` maps,
   zero `Sum Unit Unit → A` injections, zero `Ends A` structures, and zero off-diagonal pairs
   (`oneClosed_no_bool_embeds`, `oneClosed_no_ends`, `oneClosed_no_offDiagonal`).

2. **Necessary and sufficient two-ness entry in `Type`:**
   For every `A : Type`, `OffDiagonalPair A` (`∃ x y : A, x ≠ y`, term
   `S1_off_diagonal_pair_witness`), `BoolEmbeds A` (`Bool → A` injective), `SumUnitEmbeds A`
   (`Sum Unit Unit → A` injective), and `OptionUnitEmbeds A` (`Option Unit → A` injective) are
   mutually equivalent with zero choice (`twoness_entry_equivalences`), and under `[DecidableEq A]`
   also match `SubcarrierEnds A` (`subcarrierEnds_iff_offDiagonal`).

3. **Constructive gap between `¬ AtMostOne A` and `OffDiagonalPair A`:**
   Promoting `¬ AtMostOne A` to an explicit off-diagonal pair `∃ x y : A, x ≠ y` across all
   `A : Type` is equivalent to double-negation elimination `DNE`
   (`not_atMostOne_to_offDiagonal_iff_dne`).

Scope (`OWE-201`). Inside `S0_lean_core_host`, `OneClosed` covers the closed inductive family of
zero-constructor and single-constructor/single-mode formers listed above; an external metatheorem
quantifying over every open Lean 4 environment declaration remains outside internal `Type`
reflection.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.FormerTwonessBoundary

open Aleph.Unpointed (Ends)
open WitnessedDifference.ApartnessSchemaPrices (DNE)
open WitnessedDifference.FormerClosure
  (W Formed atMostOne_plift atMostOne_w formed_atMostOne
   sigma_index_needed pi_fibres_needed wtype_shape_needed)
open WitnessedDifference.TwonessSupply
  (AtMostOne Two ne_iff_bool_embeds two_iff_bool_embeds atMostOne_of_onto atMostOne_quot
   bool_two sum_two option_two prop_two not_two_of_atMostOne floor_supply_iff_bool_embeds)

/-- Explicit off-diagonal pair supply (`S1_off_diagonal_pair_witness` shape on `A : Type`). -/
def OffDiagonalPair (A : Type) : Prop :=
  ∃ x y : A, x ≠ y

/-- Injective `Bool → A` embedding. -/
def BoolEmbeds (A : Type) : Prop :=
  ∃ e : Bool → A, ∀ b1 b2 : Bool, e b1 = e b2 → b1 = b2

/-- Injective `Sum Unit Unit → A` embedding. -/
def SumUnitEmbeds (A : Type) : Prop :=
  ∃ e : Sum Unit Unit → A, ∀ u1 u2 : Sum Unit Unit, e u1 = e u2 → u1 = u2

/-- Injective `Option Unit → A` embedding. -/
def OptionUnitEmbeds (A : Type) : Prop :=
  ∃ e : Option Unit → A, ∀ u1 u2 : Option Unit, e u1 = e u2 → u1 = u2

/-- Existence of a two-end `U0` subtype inside `A`. -/
def SubcarrierEnds (A : Type) : Prop :=
  ∃ S : A → Prop, Nonempty (Ends { a : A // S a })

/-- Any single-field wrapper or retract of `A` (`wrap (unwrap b) = b`). -/
structure SingleFieldWrapper (A B : Type) where
  wrap : A → B
  unwrap : B → A
  eta : ∀ b : B, wrap (unwrap b) = b

/-! ## Individual former preservation of `AtMostOne` -/

theorem atMostOne_empty : AtMostOne Empty :=
  fun x _ => Empty.elim x

theorem atMostOne_pempty : AtMostOne PEmpty :=
  fun x _ => PEmpty.elim x

theorem atMostOne_unit : AtMostOne Unit :=
  fun () () => rfl

theorem atMostOne_punit : AtMostOne PUnit :=
  fun ⟨⟩ ⟨⟩ => rfl

theorem atMostOne_ulift {A : Type} (hA : AtMostOne A) : AtMostOne (ULift A) :=
  fun ⟨x⟩ ⟨y⟩ => congrArg ULift.up (hA x y)

theorem atMostOne_prod {A B : Type} (hA : AtMostOne A) (hB : AtMostOne B) :
    AtMostOne (A × B) :=
  fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (hA a1 a2) (hB b1 b2)

theorem atMostOne_pprod {A B : Type} (hA : AtMostOne A) (hB : AtMostOne B) :
    AtMostOne (PProd A B) :=
  fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    rw [hA a1 a2, hB b1 b2]

theorem atMostOne_sigma {A : Type} {B : A → Type}
    (hA : AtMostOne A) (hB : ∀ a : A, AtMostOne (B a)) :
    AtMostOne (Sigma B) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  have ha : a1 = a2 := hA a1 a2
  subst ha
  exact congrArg (Sigma.mk a1) (hB a1 b1 b2)

theorem atMostOne_psigma {A : Type} {B : A → Type}
    (hA : AtMostOne A) (hB : ∀ a : A, AtMostOne (B a)) :
    AtMostOne (PSigma B) := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩
  have ha : a1 = a2 := hA a1 a2
  subst ha
  exact congrArg (PSigma.mk a1) (hB a1 b1 b2)

theorem atMostOne_pi (I : Type) {B : I → Type}
    (hB : ∀ i : I, AtMostOne (B i)) :
    AtMostOne (∀ i : I, B i) :=
  fun f g => funext fun i => hB i (f i) (g i)

theorem atMostOne_subtype {A : Type} (hA : AtMostOne A) (p : A → Prop) :
    AtMostOne { a : A // p a } :=
  fun x y => Subtype.ext (hA x.val y.val)

theorem atMostOne_quotient {A : Type} (hA : AtMostOne A) (s : Setoid A) :
    AtMostOne (Quotient s) :=
  atMostOne_quot hA s.r

theorem atMostOne_singleFieldWrapper {A B : Type}
    (hA : AtMostOne A) (w : SingleFieldWrapper A B) :
    AtMostOne B :=
  fun b1 b2 => (w.eta b1).symm.trans ((congrArg w.wrap (hA (w.unwrap b1) (w.unwrap b2))).trans (w.eta b2))

/-! ## Inductive closure `OneClosed` across all one-mode formers -/

inductive OneClosed : Type → Prop where
  | empty : OneClosed Empty
  | pempty : OneClosed PEmpty
  | unit : OneClosed Unit
  | punit : OneClosed PUnit
  | plift (P : Prop) : OneClosed (PLift P)
  | ulift {A : Type} : OneClosed A → OneClosed (ULift A)
  | prod {A B : Type} : OneClosed A → OneClosed B → OneClosed (A × B)
  | pprod {A B : Type} : OneClosed A → OneClosed B → OneClosed (PProd A B)
  | sigma {A : Type} (B : A → Type) :
      OneClosed A → (∀ a : A, OneClosed (B a)) → OneClosed (Sigma B)
  | psigma {A : Type} (B : A → Type) :
      OneClosed A → (∀ a : A, OneClosed (B a)) → OneClosed (PSigma B)
  | pi (I : Type) (B : I → Type) :
      (∀ i : I, OneClosed (B i)) → OneClosed (∀ i : I, B i)
  | subtype {A : Type} (p : A → Prop) :
      OneClosed A → OneClosed { a : A // p a }
  | quot {A : Type} (r : A → A → Prop) :
      OneClosed A → OneClosed (Quot r)
  | quotient {A : Type} (s : Setoid A) :
      OneClosed A → OneClosed (Quotient s)
  | wtype {A : Type} (B : A → Type) :
      OneClosed A → OneClosed (W A B)
  | wrapper {A B : Type} (w : SingleFieldWrapper A B) :
      OneClosed A → OneClosed B
  | onto {A B : Type} (f : A → B) :
      (∀ b : B, ∃ a : A, f a = b) → OneClosed A → OneClosed B

/-- Every carrier generated inside `OneClosed` satisfies `AtMostOne`. -/
theorem oneClosed_atMostOne {A : Type} (hc : OneClosed A) : AtMostOne A := by
  induction hc with
  | empty => exact atMostOne_empty
  | pempty => exact atMostOne_pempty
  | unit => exact atMostOne_unit
  | punit => exact atMostOne_punit
  | plift P => exact atMostOne_plift P
  | ulift _ ih => exact atMostOne_ulift ih
  | prod _ _ ihA ihB => exact atMostOne_prod ihA ihB
  | pprod _ _ ihA ihB => exact atMostOne_pprod ihA ihB
  | sigma _ _ _ ihA ihB => exact atMostOne_sigma ihA ihB
  | psigma _ _ _ ihA ihB => exact atMostOne_psigma ihA ihB
  | pi I _ _ ihB => exact atMostOne_pi I ihB
  | subtype p _ ihA => exact atMostOne_subtype ihA p
  | quot r _ ihA => exact atMostOne_quot ihA r
  | quotient s _ ihA => exact atMostOne_quotient ihA s
  | wtype B _ ihA => exact atMostOne_w B ihA
  | wrapper w _ ihA => exact atMostOne_singleFieldWrapper ihA w
  | onto f hon _ ihA => exact atMostOne_of_onto ihA f hon

/-- `DER-12100`'s `Formed X` embeds into `OneClosed` whenever `X` is `OneClosed`. -/
theorem formed_into_oneClosed {X A : Type} (hX : OneClosed X) (hf : Formed X A) :
    OneClosed A := by
  induction hf with
  | atom => exact hX
  | unit => exact .unit
  | empty => exact .empty
  | proof P => exact .plift P
  | prod _ _ ihA ihB => exact .prod ihA ihB
  | arrow I _ ihB => exact .pi I (fun _ => _) (fun _ => ihB)
  | subtype p _ ihA => exact .subtype p ihA
  | quot r _ ihA => exact .quot r ihA
  | sigma B _ _ ihA ihB => exact .sigma B ihA ihB
  | pi I B _ ihB => exact .pi I B ihB
  | wtype B _ ihA => exact .wtype B ihA
  | onto f hon _ ihA => exact .onto f hon ihA

theorem oneClosed_no_offDiagonal {A : Type} (hc : OneClosed A) :
    ¬ OffDiagonalPair A :=
  fun ⟨x, y, hne⟩ => hne (oneClosed_atMostOne hc x y)

theorem oneClosed_no_bool_embeds {A : Type} (hc : OneClosed A) :
    ¬ BoolEmbeds A := by
  rintro ⟨e, hinj⟩
  have hf : false = true := hinj false true (oneClosed_atMostOne hc (e false) (e true))
  exact Bool.noConfusion hf

theorem oneClosed_no_ends {A : Type} (hc : OneClosed A) :
    ¬ Nonempty (Ends A) := by
  rintro ⟨e⟩
  obtain ⟨a, _⟩ := e.oneOrbit
  exact e.free a (oneClosed_atMostOne hc (e.swap a) a)

/-! ## Two-ness entry equivalences in `Type` -/

def boolToSumUnit : Bool → Sum Unit Unit
  | false => .inl ()
  | true => .inr ()

def sumUnitToBool : Sum Unit Unit → Bool
  | .inl () => false
  | .inr () => true

def boolToOptionUnit : Bool → Option Unit
  | false => none
  | true => some ()

def optionUnitToBool : Option Unit → Bool
  | none => false
  | some () => true

/-- Necessary and sufficient two-ness entry across `Type`: `OffDiagonalPair`, `BoolEmbeds`,
`SumUnitEmbeds`, and `OptionUnitEmbeds` all coincide without choice. -/
theorem twoness_entry_equivalences (A : Type) :
    (OffDiagonalPair A ↔ BoolEmbeds A) ∧
      (BoolEmbeds A ↔ SumUnitEmbeds A) ∧
      (BoolEmbeds A ↔ OptionUnitEmbeds A) := by
  refine ⟨two_iff_bool_embeds A, ?_, ?_⟩
  · constructor
    · rintro ⟨e, hinj⟩
      refine ⟨e ∘ sumUnitToBool, fun u1 u2 heq => ?_⟩
      have hb := hinj (sumUnitToBool u1) (sumUnitToBool u2) heq
      cases u1 with
      | inl u => cases u; cases u2 with | inl v => cases v; rfl | inr v => cases hb
      | inr u => cases u; cases u2 with | inl v => cases hb | inr v => cases v; rfl
    · rintro ⟨e, hinj⟩
      refine ⟨e ∘ boolToSumUnit, fun b1 b2 heq => ?_⟩
      have hs := hinj (boolToSumUnit b1) (boolToSumUnit b2) heq
      cases b1 <;> cases b2 <;> first | rfl | cases hs
  · constructor
    · rintro ⟨e, hinj⟩
      refine ⟨e ∘ optionUnitToBool, fun u1 u2 heq => ?_⟩
      have hb := hinj (optionUnitToBool u1) (optionUnitToBool u2) heq
      cases u1 with
      | none => cases u2 with | none => rfl | some v => cases hb
      | some u => cases u; cases u2 with | none => cases hb | some v => cases v; rfl
    · rintro ⟨e, hinj⟩
      refine ⟨e ∘ boolToOptionUnit, fun b1 b2 heq => ?_⟩
      have ho := hinj (boolToOptionUnit b1) (boolToOptionUnit b2) heq
      cases b1 <;> cases b2 <;> first | rfl | cases ho

/-- With decidable equality on `A`, `OffDiagonalPair A` is equivalent to carrying an `Ends`
structure on a two-point subtype of `A`. -/
theorem subcarrierEnds_iff_offDiagonal {A : Type} [DecidableEq A] :
    SubcarrierEnds A ↔ OffDiagonalPair A := by
  constructor
  · rintro ⟨S, ⟨e⟩⟩
    obtain ⟨u, _⟩ := e.oneOrbit
    exact ⟨u.val, (e.swap u).val, fun h => e.free u (Subtype.ext h.symm)⟩
  · rintro ⟨x, y, hxy⟩
    let S (z : A) : Prop := z = x ∨ z = y
    have decSub : DecidableEq { z : A // S z } :=
      fun u v => if h : u.val = v.val then isTrue (Subtype.ext h)
        else isFalse (fun eq => h (congrArg Subtype.val eq))
    let p : Aleph.Unpointed.PairLabel { z : A // S z } :=
      { a := ⟨x, Or.inl rfl⟩
        b := ⟨y, Or.inr rfl⟩
        distinct := fun eq => hxy (congrArg Subtype.val eq)
        covers := fun z => z.property.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) }
    exact ⟨S, ⟨@Aleph.Unpointed.Ends.ofLabel { z : A // S z } decSub p⟩⟩

/-- None of the four standard two-ness entry carriers lies inside `OneClosed`. -/
theorem entry_carriers_outside_oneClosed :
    ¬ OneClosed Bool ∧
      ¬ OneClosed (Sum Unit Unit) ∧
      ¬ OneClosed (Option Unit) ∧
      ¬ OneClosed Prop :=
  ⟨fun h => oneClosed_no_offDiagonal h bool_two,
   fun h => oneClosed_no_offDiagonal h sum_two,
   fun h => oneClosed_no_offDiagonal h option_two,
   fun h => oneClosed_no_offDiagonal h prop_two⟩

/-! ## Constructive price of promoting `¬ AtMostOne A` to `OffDiagonalPair A` -/

/-- Two-mode propositional subtype of `Bool` used to price `¬ AtMostOne → OffDiagonalPair`. -/
def gatedBool (P : Prop) : Type :=
  { b : Bool // b = false ∨ (b = true ∧ P) }

/-- Promoting `¬ AtMostOne A` to an explicit `OffDiagonalPair A` across `Type` is equivalent to `DNE`. -/
theorem not_atMostOne_to_offDiagonal_iff_dne :
    (∀ A : Type, ¬ AtMostOne A → OffDiagonalPair A) ↔ DNE := by
  constructor
  · intro h P hnnP
    have hnot : ¬ AtMostOne (gatedBool P) := by
      intro hat
      apply hnnP
      intro hp
      have heq := hat ⟨false, Or.inl rfl⟩ ⟨true, Or.inr ⟨rfl, hp⟩⟩
      exact Bool.noConfusion (congrArg Subtype.val heq)
    obtain ⟨u, v, huv⟩ := h (gatedBool P) hnot
    rcases u with ⟨bu, hu⟩
    rcases v with ⟨bv, hv⟩
    cases bu <;> cases bv
    · exact False.elim (huv (Subtype.ext rfl))
    · rcases hv with hvf | ⟨_, hp⟩
      · exact False.elim (Bool.noConfusion hvf)
      · exact hp
    · rcases hu with huf | ⟨_, hp⟩
      · exact False.elim (Bool.noConfusion huf)
      · exact hp
    · exact False.elim (huv (Subtype.ext rfl))
  · intro dne A hna
    apply dne (OffDiagonalPair A)
    intro hno
    apply hna
    intro x y
    apply dne (x = y)
    intro hne
    exact hno ⟨x, y, hne⟩

/-! ## Five entry readings, and the side conditions that let two points in -/

/-- Inhabited irreflexive relation on `A`, the fourth entry reading of the frozen claim. -/
def IrreflWitness (A : Type) : Prop :=
  ∃ r : A → A → Prop, NineReadings.Irrefl r ∧ ∃ x y : A, r x y

/-- Image of some map whose subtype fails `AtMostOne`, the fifth entry reading. -/
def ImageNotAtMostOne (A : Type) : Prop :=
  ∃ (B : Type) (f : B → A), ¬ AtMostOne { a : A // ∃ b : B, f b = a }

/-- `Two`, an off-diagonal pair, an injective `Bool` map, an injective `Sum Unit Unit` map,
and an inhabited irreflexive relation agree for every `A : Type`, with no choice principle. -/
theorem constructive_twoness_entry (A : Type) :
    (Two A ↔ OffDiagonalPair A) ∧
      (Two A ↔ BoolEmbeds A) ∧
      (Two A ↔ SumUnitEmbeds A) ∧
      (Two A ↔ IrreflWitness A) := by
  have hentry := twoness_entry_equivalences A
  refine ⟨Iff.rfl, two_iff_bool_embeds A, (two_iff_bool_embeds A).trans hentry.2.1, ?_⟩
  exact (two_iff_bool_embeds A).trans (floor_supply_iff_bool_embeds A).symm

theorem oneClosed_no_irrefl_witness {A : Type} (hc : OneClosed A) : ¬ IrreflWitness A := by
  intro h
  exact not_two_of_atMostOne (oneClosed_atMostOne hc) ((constructive_twoness_entry A).2.2.2.mpr h)

theorem imageNotAtMostOne_of_two {A : Type} (h : Two A) : ImageNotAtMostOne A := by
  obtain ⟨x, y, hxy⟩ := h
  let f : Bool → A := fun b => cond b y x
  refine ⟨Bool, f, ?_⟩
  intro hat
  exact hxy (congrArg Subtype.val (hat ⟨x, ⟨false, rfl⟩⟩ ⟨y, ⟨true, rfl⟩⟩))

theorem imageNotAtMostOne_iff_not_atMostOne {A : Type} :
    ImageNotAtMostOne A ↔ ¬ AtMostOne A := by
  constructor
  · rintro ⟨_, _, hnot⟩ hat
    apply hnot
    intro u v
    exact Subtype.ext (hat u.val v.val)
  · intro hnot
    refine ⟨A, id, ?_⟩
    intro hat
    apply hnot
    intro x y
    exact congrArg Subtype.val (hat ⟨x, ⟨x, rfl⟩⟩ ⟨y, ⟨y, rfl⟩⟩)

/-- Sending `ImageNotAtMostOne A` to `Two A` for every `A` is equivalent to `DNE`.
The frozen five-way reading is therefore not a zero-choice equivalence. -/
theorem imageNotAtMostOne_to_two_schema_iff_dne :
    (∀ A : Type, ImageNotAtMostOne A → OffDiagonalPair A) ↔ DNE := by
  constructor
  · intro h
    refine (not_atMostOne_to_offDiagonal_iff_dne).mp ?_
    intro A hna
    exact h A ((imageNotAtMostOne_iff_not_atMostOne).mpr hna)
  · intro dne A himg
    obtain ⟨_, _, hnot⟩ := himg
    obtain ⟨u, v, huv⟩ := (not_atMostOne_to_offDiagonal_iff_dne).mpr dne _ hnot
    exact ⟨u.val, v.val, fun eq => huv (Subtype.ext eq)⟩

/-- `Two A ↔ ImageNotAtMostOne A` for every `A` holds exactly when `DNE` holds.
One direction, `Two` to `ImageNotAtMostOne`, is `imageNotAtMostOne_of_two` and uses no choice. -/
theorem two_iff_imageNotAtMostOne_schema_iff_dne :
    (∀ A : Type, Two A ↔ ImageNotAtMostOne A) ↔ DNE := by
  constructor
  · intro h
    refine imageNotAtMostOne_to_two_schema_iff_dne.mp ?_
    intro A himg
    exact (h A).mpr himg
  · intro dne A
    refine ⟨imageNotAtMostOne_of_two, ?_⟩
    intro himg
    exact (imageNotAtMostOne_to_two_schema_iff_dne.mpr dne) A himg

/-- Dropping `OneClosed` on a `Sigma` index, a `Pi` fibre, or a `W` shape admits two points,
so those carriers lie outside `OneClosed`. -/
theorem dropped_side_conditions_outside_oneClosed :
    ¬ OneClosed (Σ _ : Bool, Unit) ∧
      ¬ OneClosed (∀ _ : Unit, Bool) ∧
      ¬ OneClosed (W Bool (fun _ => Empty)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact not_two_of_atMostOne (oneClosed_atMostOne h) sigma_index_needed
  · intro h
    exact not_two_of_atMostOne (oneClosed_atMostOne h) pi_fibres_needed
  · intro h
    exact not_two_of_atMostOne (oneClosed_atMostOne h) wtype_shape_needed

end WitnessedDifference.FormerTwonessBoundary
