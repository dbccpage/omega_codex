/-!
# Aleph.PreMark — reading before a named token

AuthorityEffect: None.

A local input shape S may be empty. A uniform way to read a value of
every result type from an S-indexed input already selects a position.
This uses host Type, functions, identity and equality. It does not generate S.
The definition supplies the slot model used by the mark below.

Terms (host, priced): Lean `Type` (monomorphic, not `Type u`), `Prop`,
dependent functions, identity/`Eq`, and the inductives `Empty`, `Unit`,
and `Bool` (`noAnonymousChoice` uses `Bool`/`Bool.not` as a two-element
diagnostic carrier). This is a Lean-internal model of reading before a
named token, not a pre-Lean bottom: `Read S` already takes the shape `S`
and the universe as terms.
-/
set_option autoImplicit false

namespace Aleph.PreMark

abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

theorem representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

/-- Any uniform reader names a slot by reading the identity family. -/
theorem slot_exists {S : Type} (r : Read S) : Nonempty S := ⟨r S id⟩

/-- Evaluation at two slots agrees on every family only if the slots coincide. -/
theorem slot_unique {S : Type} {s t : S}
    (h : ∀ (X : Type) (a : S → X), atSlot s X a = atSlot t X a) : s = t :=
  h S id

/-- Natural readers exist exactly when there is a slot. The forward
direction uses the reader alone. -/
theorem possible (S : Type) : (∃ r : Read S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _⟩
    exact slot_exists r
  · rintro ⟨s⟩
    exact ⟨atSlot s, atSlot_natural s⟩

-- Even for Bool, a choice cannot be invariant under swapping the inputs.
theorem noAnonymousChoice (r : Read Bool) (h : Natural r) :
    r Bool Bool.not ≠ r Bool id := by
  rw [representation r h Bool Bool.not]
  cases r Bool id <;> decide

theorem no_empty_reader (r : Read Empty) : False := nomatch (r Empty id)

#print axioms atSlot_natural
#print axioms slot_exists
#print axioms slot_unique
#print axioms no_empty_reader
#print axioms representation
#print axioms possible
#print axioms noAnonymousChoice

/-! ## Yoneda: natural readers correspond to slots

`Read S = (X : Type) → (S → X) → X` is the polymorphic reader type over a
supplied shape `S`. A `Natural` reader is a natural transformation
`Hom(S, -) ⇒ Id` in `Type`. Because these declarations require only `S` and do
not use `Aleph.Mark.Presentation`, `Unit`, or `Aleph.Mark.token`, they live in
`Aleph.PreMark` and precede the singleton `Aleph.Mark` specialization.

Pointwise reconstruction (`reader_roundtrip_pointwise`) uses only
`representation` and depends on zero axioms. Full structural equality of
`NatReader S` (`reader_roundtrip`, packaged in `yonedaReaderEquivSlot`)
additionally uses function extensionality (`funext`, hence `Quot.sound`) on the
`reader` field together with Lean's built-in proof irrelevance on the `natural`
field.
-/

/-- A polymorphic reader bundled with its naturality proof. -/
structure NatReader (S : Type) where
  reader : Read S
  natural : Natural reader

/-- Φ: evaluate a natural reader on the identity family of `S`. -/
def natReaderToSlot {S : Type} (r : NatReader S) : S :=
  r.reader S id

/-- Ψ: evaluate every family at the supplied slot `s : S`. -/
def slotToNatReader {S : Type} (s : S) : NatReader S :=
  ⟨atSlot s, atSlot_natural s⟩

/-- First inverse law (`Φ ∘ Ψ = id`): reading `id` at slot `s` returns `s`.
Holds definitionally (`rfl`), with zero axioms. -/
theorem slot_roundtrip {S : Type} (s : S) :
    natReaderToSlot (slotToNatReader s) = s := rfl

/-- Pointwise reconstruction (`Ψ ∘ Φ` on reader behavior): evaluation at the
recovered slot reproduces the original reader on every `(X, a)`.
Preserved separately from `reader_roundtrip` to keep its smaller logical
commitment visible (zero axioms; no `funext`). -/
theorem reader_roundtrip_pointwise {S : Type} (r : NatReader S)
    (X : Type) (a : S → X) :
    (slotToNatReader (natReaderToSlot r)).reader X a = r.reader X a :=
  (representation r.reader r.natural X a).symm

/-- Full structural reader equality (`Ψ ∘ Φ = id` on `NatReader S`).
Requires function extensionality (`funext`) on the `reader` field and Lean's
proof irrelevance on the `Prop`-valued `natural` field. -/
theorem reader_roundtrip
    {S : Type} (r : NatReader S) :
    slotToNatReader (natReaderToSlot r) = r := by
  have hEq : ∀ {r₁ r₂ : NatReader S}, r₁.reader = r₂.reader → r₁ = r₂ := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases h
    rfl
  exact hEq (funext fun X => funext fun a => reader_roundtrip_pointwise r X a)

/-- Explicit Yoneda correspondence between `NatReader S` and `S`, carrying both
full structural inverse laws (`roundtrip_slot` and `roundtrip_reader`). -/
structure YonedaReaderEquivSlot (S : Type) where
  toSlot : NatReader S → S
  toReader : S → NatReader S
  roundtrip_slot : ∀ s : S, toSlot (toReader s) = s
  roundtrip_reader : ∀ r : NatReader S, toReader (toSlot r) = r

/-- The covariant Yoneda equivalence `NatReader S ≃ S` specialized to `Id`. -/
def yonedaReaderEquivSlot (S : Type) : YonedaReaderEquivSlot S :=
  ⟨natReaderToSlot, slotToNatReader, slot_roundtrip, reader_roundtrip⟩

#print axioms slot_roundtrip
#print axioms reader_roundtrip_pointwise
#print axioms reader_roundtrip
#print axioms yonedaReaderEquivSlot

/-! ## General covariant Yoneda lemma (small `Type 0` endofunctors) and full faithfulness

`yonedaReaderEquivSlot` above is the `F = Id` specialization of the covariant
Yoneda bijection `Nat(Hom(S, -), F) ≃ F(S)`. Setting `F = Hom(T, -)` yields
the contravariant full-and-faithful bijection `Nat(Hom(S, -), Hom(T, -)) ≃ (T → S)`.
-/

/-- An endofunctor on `Type` (level 0), stated with `Init` only. -/
structure EndoFunctor where
  obj : Type → Type
  map : {X Y : Type} → (X → Y) → obj X → obj Y
  map_id : ∀ {X : Type} (x : obj X), map id x = x
  map_comp : ∀ {X Y Z : Type} (g : Y → Z) (f : X → Y) (x : obj X),
    map (g ∘ f) x = map g (map f x)

/-- The identity endofunctor `Id : Type → Type`. -/
def idFunctor : EndoFunctor where
  obj X := X
  map f x := f x
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The covariant hom-functor `Hom(T, -) : Type → Type`. -/
def homFunctor (T : Type) : EndoFunctor where
  obj X := T → X
  map f g := f ∘ g
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A natural transformation `Hom(S, -) ⇒ F`. -/
structure YonedaNat (S : Type) (F : EndoFunctor) where
  app : (X : Type) → (S → X) → F.obj X
  naturality : ∀ {X Y : Type} (f : X → Y) (a : S → X),
    app Y (f ∘ a) = F.map f (app X a)

/-- Forward Yoneda map: evaluate at `id : S → S`. -/
def yonedaToElem {S : Type} {F : EndoFunctor} (η : YonedaNat S F) : F.obj S :=
  η.app S id

/-- Inverse Yoneda map: transport an element `x : F.obj S` along `a : S → X`. -/
def elemToYoneda {S : Type} {F : EndoFunctor} (x : F.obj S) : YonedaNat S F where
  app _ a := F.map a x
  naturality f a := F.map_comp f a x

/-- First Yoneda inverse law (`yonedaToElem ∘ elemToYoneda = id`). -/
theorem yoneda_elem_roundtrip {S : Type} {F : EndoFunctor} (x : F.obj S) :
    yonedaToElem (elemToYoneda x) = x :=
  F.map_id x

/-- Pointwise second Yoneda inverse law (no `funext`, zero axioms). -/
theorem yoneda_nat_roundtrip_pointwise {S : Type} {F : EndoFunctor}
    (η : YonedaNat S F) (X : Type) (a : S → X) :
    (elemToYoneda (yonedaToElem η)).app X a = η.app X a :=
  (η.naturality a id).symm

/-- Structural second Yoneda inverse law (`elemToYoneda ∘ yonedaToElem = id`).
Uses `funext` (`Quot.sound`) and Lean proof irrelevance on `naturality`. -/
theorem yoneda_nat_roundtrip {S : Type} {F : EndoFunctor} (η : YonedaNat S F) :
    elemToYoneda (yonedaToElem η) = η := by
  have hEq : ∀ {η₁ η₂ : YonedaNat S F}, η₁.app = η₂.app → η₁ = η₂ := by
    rintro ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ h
    cases h
    rfl
  exact hEq (funext fun X => funext fun a => yoneda_nat_roundtrip_pointwise η X a)

/-- Packaged covariant Yoneda equivalence `Nat(Hom(S, -), F) ≃ F(S)`. -/
structure YonedaEquiv (S : Type) (F : EndoFunctor) where
  toElem : YonedaNat S F → F.obj S
  toNat : F.obj S → YonedaNat S F
  roundtrip_elem : ∀ x : F.obj S, toElem (toNat x) = x
  roundtrip_nat : ∀ η : YonedaNat S F, toNat (toElem η) = η

def yonedaEquiv (S : Type) (F : EndoFunctor) : YonedaEquiv S F :=
  ⟨yonedaToElem, elemToYoneda, yoneda_elem_roundtrip, yoneda_nat_roundtrip⟩

/-- `NatReader S` is strictly equivalent to `YonedaNat S idFunctor`. -/
def natReaderToYonedaId {S : Type} (r : NatReader S) : YonedaNat S idFunctor where
  app := r.reader
  naturality := fun {X Y} f a => r.natural X Y f a

def yonedaIdToNatReader {S : Type} (η : YonedaNat S idFunctor) : NatReader S where
  reader := η.app
  natural := fun _ _ f a => η.naturality f a

theorem natReader_is_yoneda_id {S : Type} :
    (∀ r : NatReader S, yonedaIdToNatReader (natReaderToYonedaId r) = r) ∧
    (∀ η : YonedaNat S idFunctor, natReaderToYonedaId (yonedaIdToNatReader η) = η) :=
  ⟨fun r => by cases r; rfl, fun η => by cases η; rfl⟩

/-- Full faithfulness of the contravariant Yoneda embedding:
`Nat(Hom(S, -), Hom(T, -)) ≃ (T → S)`. -/
def yonedaEmbedding_full_faithful (S T : Type) : YonedaEquiv S (homFunctor T) :=
  yonedaEquiv S (homFunctor T)

#print axioms yoneda_elem_roundtrip
#print axioms yoneda_nat_roundtrip_pointwise
#print axioms yoneda_nat_roundtrip
#print axioms yonedaEquiv
#print axioms natReader_is_yoneda_id
#print axioms yonedaEmbedding_full_faithful

end Aleph.PreMark

/-!
# Aleph.Mark — inhabited one-token presentation

AuthorityEffect: None.

`Aleph.Mark.Presentation` is `Unit`, with one token.
`Aleph.EmptyCarrier.Presentation` is `Empty` and admits no token.

Terms: `Unit` and `Empty`.

This is a Lean-internal one-token model, not a pre-Lean bottom: the
token is exhibited inside the host, whose universes, inductives, and
identity are terms of every statement here. Anthology copies of this
material under other names are not owners and are not added.
-/

namespace Aleph.EmptyCarrier

/-- Empty carrier. Not `Aleph.Mark.Presentation`. -/
abbrev Presentation : Type := Empty

/-- A property of an empty-carrier element has no case to check. -/
theorem nothing_required (P : Presentation → Prop) (h : Presentation) : P h :=
  nomatch h

/-- No pair stands in a relation on the empty carrier. -/
theorem no_witness (r : Presentation → Presentation → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

/-- The singleton has no map into the empty carrier. -/
theorem no_report_in_empty_expr : ¬ Nonempty (Unit → Empty) :=
  fun ⟨report⟩ => nomatch (report ())

/-- There is no report value on the empty carrier. -/
theorem empty_list_holds_no_report : ¬ Nonempty Presentation :=
  fun ⟨report⟩ => nomatch report

/-- Pointwise uniqueness of maps out of `EmptyCarrier.Presentation` (zero axioms). -/
theorem initial_map_unique_pointwise {X : Type} (f g : Presentation → X) (e : Presentation) :
    f e = g e :=
  nomatch e

/-- `EmptyCarrier.Presentation` (`Empty`) is the initial object of `Type`. -/
theorem isInitial (X : Type) : ∃ f : Presentation → X, ∀ g : Presentation → X, g = f :=
  ⟨(fun e => nomatch e), fun g => funext fun e => nomatch e⟩

#print axioms no_report_in_empty_expr
#print axioms empty_list_holds_no_report
#print axioms initial_map_unique_pointwise
#print axioms isInitial

end Aleph.EmptyCarrier

namespace Aleph.Mark

/-- Inhabited one-token presentation. -/
abbrev Presentation : Type := Unit

/-- The one token. -/
def token : Presentation := ()

/-- The presentation has one element. -/
theorem token_unique (a b : Presentation) : a = b := by
  cases a
  cases b
  rfl

/-- The presentation does not supply two distinct cases. -/
theorem no_two_cases : ¬ ∃ a b : Presentation, a ≠ b :=
  fun ⟨a, b, h⟩ => h (token_unique a b)

/-- The mark presentation is not the empty carrier. -/
theorem presentation_not_empty_carrier :
    Presentation ≠ Aleph.EmptyCarrier.Presentation :=
  fun h => nomatch (cast h token)

#print axioms token_unique
#print axioms no_two_cases
#print axioms presentation_not_empty_carrier
#print axioms Aleph.EmptyCarrier.nothing_required
#print axioms Aleph.EmptyCarrier.no_witness

/-- A named slot is supplied here. Uniform reading can now specialize. -/
theorem only_read (r : PreMark.Read Presentation) (h : PreMark.Natural r)
    (X : Type) (a : Presentation → X) : r X a = a token :=
  (PreMark.representation r h X a).trans (congrArg a (token_unique _ _))

/-- Pointwise uniqueness of maps into `Mark.Presentation` (zero axioms). -/
theorem terminal_map_unique_pointwise {X : Type} (f g : X → Presentation) (x : X) :
    f x = g x :=
  token_unique (f x) (g x)

/-- `Mark.Presentation` (`Unit`) is the terminal object of `Type`. -/
theorem isTerminal (X : Type) : ∃ f : X → Presentation, ∀ g : X → Presentation, g = f :=
  ⟨fun _ => token, fun g => funext fun x => token_unique (g x) token⟩

#print axioms only_read
#print axioms terminal_map_unique_pointwise
#print axioms isTerminal

end Aleph.Mark
