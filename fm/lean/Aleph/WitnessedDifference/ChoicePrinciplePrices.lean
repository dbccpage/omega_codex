import Aleph.«0.0.2.5.5.Rebuild»

/-!
# ChoicePrinciplePrices: choice, decidability, and logic prices on Unpointed and Z/2-models (DER-14102)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (`OWE-200`, `OWE-45`, `OWE-36`). Building on `DER-800`..`DER-803`, `DER-90`, `DER-400`,
and `DER-402`, this module establishes in Lean 4.33.0 core:

1. **Exact choice-principle chain and collapse on two-element fibres (`OWE-200`):**
   - `BinarySelection` implies `UniqueChoice` and `UniqueChoiceBool`
     (`binarySelection_implies_uniqueChoiceBool`).
   - Every `U0FamilySection` already implies full `UniqueChoice` by padding the subsingleton
     witness subtype `{ y : Y // R i y }` with a `Bool` flip coordinate
     (`u0FamilySection_implies_uniqueChoice`), so `BinarySelection ↔ UniqueChoice ∧ U0FamilySection`
     collapses directly to `BinarySelection ↔ U0FamilySection`
     (`binarySelection_iff_uniqueChoice_and_u0FamilySection`, `binarySelection_iff_u0FamilySection`).
   - `UniqueChoiceBool` is equivalent to `PartialTests` (Boolean characteristic functions for
     pointwise decided predicates, `partialTests_iff_uniqueChoiceBool`) and yields a uniform
     `Bool` equality test `(i : I) → F i → F i → Bool` across any family of propositionally
     two-element fibres with zero use of `EM` or `WLEM`
     (`uniqueChoiceBool_uniform_twoFibre_eqb`).
   - Pointed family orientation `FamilyOrientation` across `p : I → Unpointed` is equivalent to
     `BinarySelection` (`familyOrientation_iff_binarySelection`), contrasting with per-object
     orientation `↔ UniqueChoiceBool` (`DER-803`).

2. **Decidable carrier equality (`OWE-45`) and excluded-middle / cotransitivity (`OWE-36`, `DER-90`)
   prices:**
   - At a single `p : Unpointed` and `a : p.H`, pointed initiality `Initial (orient p a)` is equivalent
     to `Nonempty (DecidableEq p.H)` (`pointed_initial_iff_decidableEq`).
   - Quantified over all `p : Unpointed`, `∀ p : Unpointed, Nonempty (DecidableEq p.H)` is equivalent to
     `UniqueChoiceBool` (`u0_decidableEq_schema_iff_uniqueChoiceBool`).
   - Quantified over all `X : Type`, `∀ X : Type, Nonempty (DecidableEq X)` is equivalent to
     `BoolComp`, hence `EM ∧ UniqueChoiceBool` (`carrier_decidableEq_schema_iff_boolComp`).
   - Observer cotransitivity `↔ WLEM`, observer zero-stability `↔ DNE`, `DNE ↔ EM`, and across
     arbitrary transition systems `(S, step, equiv)` totality of the clearable/uncleared split
     `RelUndone step equiv g h ∨ ¬ RelUndone step equiv g h` is equivalent to `EM`
     (`undone_totality_schema_iff_em`, pricing `OWE-36`), while finite enumerated transition
     systems with decidable `step` and `equiv` decide `RelUndone` at zero logical price
     (`relUndone_decidable_of_enumerated`).

3. **Global `Z/2`-equivariant countermodels (`Z2Act`) and Kripke-Joyal boundary (`OWE-200`):**
   - Any selector of an equivariant single-valued relation automatically commutes with the `Z/2`
     actions and is unique (`z2_graph_equivariant_unique`).
   - Over finite sources `Fin n`, global equivariant unique choice holds unconditionally in Lean
     core (`z2_finiteSource_uniqueChoice`), whereas over arbitrary sources into finite listed
     `[DecidableEq Y]` targets it is equivalent to `UniqueChoiceBool`
     (`z2_finiteTarget_choice_iff_uniqueChoiceBool`).
   - On `trivAct Unit → flipAct` (`Bool` with `Bool.not`), `fullRel _ _ := True` is equivariant,
     has two distinct solutions per input, and is unique modulo flip (`flipOrbitSetoid`), yet
     admits zero global equivariant maps `MapOK (trivAct Unit) flipAct` and zero global bundle
     sections (`z2_flip_no_global_selector`, `z2_bundle_global_section_refuted`,
     `z2_quotient_modulo_flip_obstruction`), while admitting an equivariant pullback lift along
     the surjective cover `projBoolUnit : Bool → Unit` (`z2_cover_lift_holds`).

Scope (`OWE-200`). All equivalences above and the global-map `Z2Act` separations hold inside Lean
4.33.0 core (`S0_lean_core_host`). Metatheoretic non-derivability of `EM ∧ UniqueChoice →
BinarySelection` for unmodified `Type` quantifiers requires an external soundness/transfer model
for Lean 4 and remains open in `OWE-200`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ChoicePrinciplePrices

open Aleph.Unpointed
  (Ends Unpointed boolModel orient BinarySelection
   binary_selection_implies_unique_choice)
open Aleph.Unpointed.Presentations (labelAt)
open Aleph.Unpointed.Rebuild
  (oriented_local_iff_decidable_eq per_object_orientation_iff_unique_choice_bool)
open Aleph.Yardstick (localBill local_iff_initial)
open Aleph.PointedRelations (Initial)
open WitnessedDifference.PointingExtraction (UniqueChoice uniqueChoice_bool)
open WitnessedDifference.LocatedCellPrices
  (EM BoolComp UniqueChoiceBool boolComp_iff)
open WitnessedDifference.ApartnessSchemaPrices
  (WLEM DNE DiffObs obsApart Cotrans Stable
   cotrans_schema_iff_wlem stability_schema_iff_dne)

/-! ## Two-element fibre section schemas and `UniqueChoiceBool` factorizations -/

/-- Propositionally two-element carrier predicate. -/
def TwoElement (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

/-- Existence in `Prop` of a section for every `Type`-indexed family of `Unpointed` objects. -/
def U0FamilySection : Prop :=
  ∀ (I : Type) (p : I → Unpointed), Nonempty (∀ i : I, (p i).H)

/-- Family-indexed pointed-initial orientation across arbitrary `p : I → Unpointed`. -/
def FamilyOrientation : Prop :=
  ∀ (I : Type) (p : I → Unpointed),
    ∃ pick : (i : I) → (p i).H, ∀ i : I, localBill (orient (p i) (pick i))

/-- Boolean comprehension restricted to pointwise decided predicates (`∀ x, P x ∨ ¬ P x`). -/
def PartialTests : Prop :=
  ∀ (X : Type) (P : X → Prop),
    (∀ x : X, P x ∨ ¬ P x) → ∃ f : X → Bool, ∀ x : X, P x ↔ f x = true

theorem ends_twoElement {X : Type} (e : Ends X) : TwoElement X := by
  obtain ⟨a, c⟩ := e.oneOrbit
  exact ⟨a, e.swap a, (e.free a).symm, c⟩

theorem binarySelection_implies_uniqueChoiceBool :
    BinarySelection → UniqueChoiceBool :=
  fun b => uniqueChoice_bool (binary_selection_implies_unique_choice b)

theorem sigma_snd_eq_of_mk_eq {I : Type} {F : I → Type} {i : I} {u v : F i}
    (h : (⟨i, u⟩ : Sigma F) = ⟨i, v⟩) : u = v := by
  cases h
  rfl

theorem binarySelection_twoElement_sections (b : BinarySelection) {I : Type} (F : I → Type)
    (h : ∀ i : I, TwoElement (F i)) : Nonempty (∀ i : I, F i) := by
  obtain ⟨f, hf⟩ := b I (Sigma F) (fun i z => z.1 = i) (by
    intro i
    obtain ⟨a, c, hne, cov⟩ := h i
    refine ⟨⟨i, a⟩, ⟨i, c⟩, fun eq => hne (sigma_snd_eq_of_mk_eq eq), ?_⟩
    rintro ⟨j, v⟩
    constructor
    · intro ej
      change j = i at ej
      subst j
      rcases cov v with lv | lv
      · exact Or.inl (congrArg (Sigma.mk _) lv)
      · exact Or.inr (congrArg (Sigma.mk _) lv)
    · rintro (l | l) <;> exact congrArg Sigma.fst l)
  exact ⟨fun i => hf i ▸ (f i).2⟩

theorem binarySelection_implies_u0FamilySection (b : BinarySelection) :
    U0FamilySection :=
  fun _ p => binarySelection_twoElement_sections b (fun i => (p i).H)
    (fun i => ends_twoElement (p i).ends)

/-- Padding `{ y : Y // R i y }` with a `Bool` flip bit turns any total single-valued relation
into a `Unpointed` family, so `U0FamilySection` implies full `UniqueChoice`. -/
theorem u0FamilySection_implies_uniqueChoice (s : U0FamilySection) :
    UniqueChoice := by
  intro I Y R htot huniq
  let W (i : I) := { y : Y // R i y }
  let e (i : I) : Ends (W i × Bool) :=
    { swap := fun z => (z.1, !z.2)
      invol := fun ⟨_, b⟩ => by cases b <;> rfl
      free := fun ⟨_, b⟩ h => by
        have hb := congrArg Prod.snd h
        cases b <;> exact Bool.noConfusion hb
      oneOrbit := by
        obtain ⟨a, ha⟩ := htot i
        refine ⟨(⟨a, ha⟩, false), ?_⟩
        rintro ⟨z, b⟩
        have hz : z = ⟨a, ha⟩ := Subtype.ext (huniq i z.val a z.property ha)
        cases b
        · exact Or.inl (congrArg (fun v : W i => (v, false)) hz)
        · exact Or.inr (congrArg (fun v : W i => (v, true)) hz) }
  obtain ⟨f⟩ := s I (fun i => ⟨W i × Bool, e i⟩)
  exact ⟨fun i => (f i).1.val, fun i => (f i).1.property⟩

theorem other_point_unique {X : Type} (h : TwoElement X) (x : X) :
    ∃ y : X, x ≠ y ∧ ∀ z : X, x ≠ z → z = y := by
  obtain ⟨a, b, hne, cov⟩ := h
  rcases cov x with rfl | rfl
  · refine ⟨b, hne, fun z hz => ?_⟩
    rcases cov z with rfl | rfl
    · exact False.elim (hz rfl)
    · rfl
  · refine ⟨a, hne.symm, fun z hz => ?_⟩
    rcases cov z with rfl | rfl
    · rfl
    · exact False.elim (hz rfl)

/-- `UniqueChoice` equips every family of propositionally two-element fibres with a uniform
`Ends` structure via the total single-valued off-diagonal relation `x ≠ y`. -/
theorem uniqueChoice_uniform_ends (uc : UniqueChoice) {I : Type} (F : I → Type)
    (h : ∀ i : I, TwoElement (F i)) : Nonempty (∀ i : I, Ends (F i)) := by
  let Dom := Sigma F
  let G (z : Dom) := { y : F z.1 // z.2 ≠ y }
  obtain ⟨pick, hpick⟩ := uc Dom (Sigma G) (fun z w => w.1 = z)
    (fun z => by
      obtain ⟨y, hy, _⟩ := other_point_unique (h z.1) z.2
      exact ⟨⟨z, ⟨y, hy⟩⟩, rfl⟩)
    (fun z ⟨z1, u1⟩ ⟨z2, u2⟩ e1 e2 => by
      change z1 = z at e1
      change z2 = z at e2
      subst z1
      subst z2
      obtain ⟨_, _, uniq⟩ := other_point_unique (h z.1) z.2
      have hu : u1 = u2 :=
        Subtype.ext ((uniq u1.val u1.property).trans (uniq u2.val u2.property).symm)
      exact congrArg (Sigma.mk z) hu)
  let step (z : Dom) : G z := hpick z ▸ (pick z).2
  let s (i : I) (x : F i) : F i := (step ⟨i, x⟩).val
  have hne (i : I) (x : F i) : x ≠ s i x := (step ⟨i, x⟩).property
  have huniq_step (i : I) (x y : F i) (n : x ≠ y) : y = s i x := by
    obtain ⟨_, _, uniq⟩ := other_point_unique (h i) x
    exact (uniq y n).trans (uniq (s i x) (hne i x)).symm
  refine ⟨fun i =>
    { swap := s i
      invol := fun x => (huniq_step i (s i x) x (hne i x).symm).symm
      free := fun x => (hne i x).symm
      oneOrbit := by
        obtain ⟨a, b, hab, cov⟩ := h i
        exact ⟨a, fun x => (cov x).imp id (fun hx => hx.trans (huniq_step i a b hab))⟩ }⟩

/-- Factorization of `BinarySelection` into `UniqueChoice` and `U0FamilySection`. -/
theorem binarySelection_iff_uniqueChoice_and_u0FamilySection :
    BinarySelection ↔ UniqueChoice ∧ U0FamilySection := by
  constructor
  · exact fun b => ⟨binary_selection_implies_unique_choice b, binarySelection_implies_u0FamilySection b⟩
  · rintro ⟨uc, sec⟩ I Y R htwo
    let F (i : I) := { y : Y // R i y }
    obtain ⟨endsFam⟩ := uniqueChoice_uniform_ends uc F (fun i => by
      obtain ⟨a, b, hab, hr⟩ := htwo i
      refine ⟨⟨a, (hr a).mpr (Or.inl rfl)⟩, ⟨b, (hr b).mpr (Or.inr rfl)⟩,
        fun eq => hab (congrArg Subtype.val eq), ?_⟩
      intro z
      rcases (hr z.val).mp z.property with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2))
    obtain ⟨f⟩ := sec I (fun i => ⟨F i, endsFam i⟩)
    exact ⟨fun i => (f i).val, fun i => (f i).property⟩

/-- Direct equivalence `BinarySelection ↔ U0FamilySection` (`UniqueChoice` is redundant). -/
theorem binarySelection_iff_u0FamilySection :
    BinarySelection ↔ U0FamilySection :=
  ⟨binarySelection_implies_u0FamilySection,
   fun s => binarySelection_iff_uniqueChoice_and_u0FamilySection.mpr
     ⟨u0FamilySection_implies_uniqueChoice s, s⟩⟩

/-- `UniqueChoiceBool` is Boolean comprehension for pointwise decided predicates. -/
theorem partialTests_iff_uniqueChoiceBool :
    PartialTests ↔ UniqueChoiceBool := by
  constructor
  · intro pt X R htot huniq
    obtain ⟨f, hf⟩ := pt X (fun x => R x true) (fun x => by
      obtain ⟨b, hb⟩ := htot x
      cases b with
      | true => exact Or.inl hb
      | false => exact Or.inr fun ht => Bool.noConfusion (huniq x false true hb ht))
    refine ⟨f, fun x => ?_⟩
    cases hb : f x with
    | true => exact (hf x).mpr hb
    | false =>
      obtain ⟨v, hv⟩ := htot x
      cases v with
      | false => exact hv
      | true => exact False.elim (Bool.noConfusion (hb.symm.trans ((hf x).mp hv)))
  · intro ucb X P hdec
    refine ucb X (fun x b => P x ↔ b = true)
      (fun x => (hdec x).elim
        (fun hp => ⟨true, fun _ => rfl, fun _ => hp⟩)
        (fun hnp => ⟨false, fun hp => False.elim (hnp hp), fun e => Bool.noConfusion e⟩))
      (fun x b1 b2 h1 h2 => by
        cases b1 <;> cases b2
        · rfl
        · exact h1.mp (h2.mpr rfl)
        · exact (h2.mp (h1.mpr rfl)).symm
        · rfl)

theorem twoElement_eq_or_ne {X : Type} (h : TwoElement X) (x y : X) :
    x = y ∨ x ≠ y := by
  obtain ⟨a, b, hne, cov⟩ := h
  rcases cov x with hx | hx <;> rcases cov y with hy | hy
  · exact Or.inl (hx.trans hy.symm)
  · exact Or.inr fun eq => hne (hx.symm.trans (eq.trans hy))
  · exact Or.inr fun eq => hne (hy.symm.trans (eq.symm.trans hx))
  · exact Or.inl (hx.trans hy.symm)

/-- `UniqueChoiceBool` alone gives a uniform `Bool` equality test across any family of
propositionally two-element fibres, with zero appeal to `EM` or `WLEM`. -/
theorem uniqueChoiceBool_uniform_twoFibre_eqb (ucb : UniqueChoiceBool)
    {I : Type} (F : I → Type) (h : ∀ i : I, TwoElement (F i)) :
    ∃ eqb : (i : I) → F i → F i → Bool, ∀ (i : I) (x y : F i), eqb i x y = true ↔ x = y := by
  obtain ⟨f, hf⟩ := partialTests_iff_uniqueChoiceBool.mpr ucb
    (Sigma fun i : I => F i × F i)
    (fun z => z.2.1 = z.2.2)
    (fun z => twoElement_eq_or_ne (h z.1) z.2.1 z.2.2)
  exact ⟨fun i x y => f ⟨i, (x, y)⟩, fun i x y => (hf ⟨i, (x, y)⟩).symm⟩

/-- Pointed family orientation across `p : I → Unpointed` is equivalent to `BinarySelection`. -/
theorem familyOrientation_iff_binarySelection :
    FamilyOrientation ↔ BinarySelection := by
  constructor
  · intro fo
    apply binarySelection_iff_u0FamilySection.mpr
    intro I p
    obtain ⟨pick, _⟩ := fo I p
    exact ⟨pick⟩
  · intro b I p
    obtain ⟨pick⟩ := binarySelection_implies_u0FamilySection b I p
    have ucb := binarySelection_implies_uniqueChoiceBool b
    refine ⟨pick, fun i => ?_⟩
    obtain ⟨a, ha⟩ := per_object_orientation_iff_unique_choice_bool.mpr ucb (p i)
    exact (oriented_local_iff_decidable_eq (p i) (pick i)).mpr
      ((oriented_local_iff_decidable_eq (p i) a).mp ha)

/-! ## Decidable equality (`OWE-45`) and logical schema prices (`OWE-36`, `DER-90`) -/

/-- Single-object price (`OWE-45` on `Unpointed`): pointed initiality of `orient p a` is equivalent to
`Nonempty (DecidableEq p.H)`. -/
theorem pointed_initial_iff_decidableEq (p : Unpointed) (a : p.H) :
    Initial (orient p a) ↔ Nonempty (DecidableEq p.H) :=
  (local_iff_initial (orient p a)).symm.trans (oriented_local_iff_decidable_eq p a)

/-- `Unpointed`-schema price (`OWE-45` across `Unpointed`): decidable equality on every `p : Unpointed` is equivalent
to `UniqueChoiceBool`. -/
theorem u0_decidableEq_schema_iff_uniqueChoiceBool :
    (∀ p : Unpointed, Nonempty (DecidableEq p.H)) ↔ UniqueChoiceBool := by
  constructor
  · intro hdec
    apply per_object_orientation_iff_unique_choice_bool.mp
    intro p
    obtain ⟨a, _⟩ := p.ends.oneOrbit
    exact ⟨a, (oriented_local_iff_decidable_eq p a).mpr (hdec p)⟩
  · intro ucb p
    obtain ⟨a, ha⟩ := per_object_orientation_iff_unique_choice_bool.mpr ucb p
    exact (oriented_local_iff_decidable_eq p a).mp ha

/-- Host-wide carrier price (`OWE-45` across all `X : Type`): `Nonempty (DecidableEq X)` for
every `X : Type` is equivalent to `BoolComp` (`EM ∧ UniqueChoiceBool`). -/
theorem carrier_decidableEq_schema_iff_boolComp :
    (∀ X : Type, Nonempty (DecidableEq X)) ↔ BoolComp := by
  constructor
  · intro hdec X p
    obtain ⟨dProp⟩ := hdec Prop
    refine ⟨fun x => @decide (p x = True) (dProp (p x) True), fun x => ?_⟩
    constructor
    · intro hp
      have heq : p x = True := propext ⟨fun _ => True.intro, fun _ => hp⟩
      exact @decide_eq_true (p x = True) (dProp (p x) True) heq
    · intro ht
      have heq : p x = True := @of_decide_eq_true (p x = True) (dProp (p x) True) ht
      exact Eq.mpr heq True.intro
  · intro bc X
    obtain ⟨f, hf⟩ := bc (X × X) (fun q => q.1 = q.2)
    exact ⟨fun x y =>
      if h : f (x, y) = true then isTrue ((hf (x, y)).mpr h)
      else isFalse (fun eq => h ((hf (x, y)).mp eq))⟩

theorem dne_iff_em : DNE ↔ EM :=
  ⟨fun d P => d (P ∨ ¬ P) (fun k => k (Or.inr fun hp => k (Or.inl hp))),
   fun em P hnn => (em P).elim id (fun hn => False.elim (hnn hn))⟩

theorem em_implies_wlem : EM → WLEM :=
  fun em P => em (¬ P)

/-- Observer cotransitivity schema price (`DER-90`): `WLEM`. -/
theorem observer_cotransitivity_iff_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM :=
  cotrans_schema_iff_wlem

/-- Observer zero-stability schema price (`DER-90`): `DNE`. -/
theorem observer_stability_iff_dne :
    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE :=
  stability_schema_iff_dne

/-- Abstract one-step undo relation (`OWE-36` shape: some step `h → k` restores `g` up to `equiv`). -/
def RelUndone {S : Type} (step equiv : S → S → Prop) (g h : S) : Prop :=
  ∃ k : S, step h k ∧ equiv k g

/-- Totality of the clearable/uncleared split across arbitrary transition systems (`OWE-36`
`undone_excluded_middle_terms`) is equivalent to excluded middle `EM`. -/
theorem undone_totality_schema_iff_em :
    (∀ (S : Type) (step equiv : S → S → Prop) (g h : S),
      RelUndone step equiv g h ∨ ¬ RelUndone step equiv g h) ↔ EM := by
  constructor
  · intro htot P
    rcases htot Unit (fun _ _ => P) (fun _ _ => True) () () with ⟨_, hp, _⟩ | hnot
    · exact Or.inl hp
    · exact Or.inr fun hp => hnot ⟨(), hp, True.intro⟩
  · intro em _ step equiv g h
    exact em (RelUndone step equiv g h)

/-- On any finite candidate successor list covering reachable one-step successors with decidable
`step` and `equiv`, `RelUndone` is decided with zero classical principles (`OWE-36` finite discharge
boundary). -/
theorem relUndone_decidable_of_enumerated {S : Type}
    (step equiv : S → S → Prop) (g h : S)
    (candidates : List S)
    (hcover : ∀ k : S, step h k → k ∈ candidates)
    (dStep : ∀ k : S, Decidable (step h k))
    (dEquiv : ∀ k : S, Decidable (equiv k g)) :
    RelUndone step equiv g h ∨ ¬ RelUndone step equiv g h := by
  have searchList : ∀ l : List S,
      (∃ k ∈ l, step h k ∧ equiv k g) ∨ ∀ k ∈ l, ¬ (step h k ∧ equiv k g) := by
    intro l
    induction l with
    | nil => exact Or.inr fun _ hk => False.elim (List.not_mem_nil hk)
    | cons c cs ih =>
      cases dStep c with
      | isTrue hs =>
        cases dEquiv c with
        | isTrue he => exact Or.inl ⟨c, List.mem_cons_self, hs, he⟩
        | isFalse hne =>
          rcases ih with ⟨k, hk, hke⟩ | hall
          · exact Or.inl ⟨k, List.mem_cons_of_mem c hk, hke⟩
          · refine Or.inr fun k hk ⟨hks, hke⟩ => ?_
            rcases List.mem_cons.mp hk with rfl | hmem
            · exact hne hke
            · exact hall k hmem ⟨hks, hke⟩
      | isFalse hns =>
        rcases ih with ⟨k, hk, hke⟩ | hall
        · exact Or.inl ⟨k, List.mem_cons_of_mem c hk, hke⟩
        · refine Or.inr fun k hk ⟨hks, hke⟩ => ?_
          rcases List.mem_cons.mp hk with rfl | hmem
          · exact hns hks
          · exact hall k hmem ⟨hks, hke⟩
  rcases searchList candidates with ⟨k, _, hs, he⟩ | hall
  · exact Or.inl ⟨k, hs, he⟩
  · exact Or.inr fun ⟨k, hs, he⟩ => hall k (hcover k hs) ⟨hs, he⟩

/-! ## Global `Z/2`-equivariant separation and Kripke-Joyal cover comparison (`OWE-200`) -/

/-- Involution (`Z/2`-action) on a carrier `X : Type`. -/
structure Z2Act (X : Type) where
  act : X → X
  invol : ∀ x : X, act (act x) = x

def trivAct (X : Type) : Z2Act X := ⟨id, fun _ => rfl⟩

def flipAct : Z2Act Bool := ⟨Bool.not, Bool.not_not⟩

def MapOK {X Y : Type} (a : Z2Act X) (b : Z2Act Y) (f : X → Y) : Prop :=
  ∀ x : X, f (a.act x) = b.act (f x)

def RelInv {X Y : Type} (a : Z2Act X) (b : Z2Act Y) (R : X → Y → Prop) : Prop :=
  ∀ (x : X) (y : Y), R (a.act x) (b.act y) ↔ R x y

def SelectsEquivariant {X Y : Type} (a : Z2Act X) (b : Z2Act Y)
    (R : X → Y → Prop) (f : X → Y) : Prop :=
  MapOK a b f ∧ ∀ x : X, R x (f x)

def GlobalEquivariantUC {X Y : Type} (a : Z2Act X) (b : Z2Act Y) : Prop :=
  ∀ R : X → Y → Prop,
    RelInv a b R →
    (∀ x : X, ∃ y : Y, R x y) →
    (∀ x y z, R x y → R x z → y = z) →
    ∃ f : X → Y, SelectsEquivariant a b R f ∧ ∀ g : X → Y, SelectsEquivariant a b R g → g = f

/-- Any function selecting a total single-valued equivariant relation automatically commutes with
both `Z/2` actions and is the unique equivariant selector. -/
theorem z2_graph_equivariant_unique {X Y : Type} (a : Z2Act X) (b : Z2Act Y)
    {R : X → Y → Prop} (hinv : RelInv a b R)
    (huniq : ∀ x y z, R x y → R x z → y = z)
    (f : X → Y) (hf : ∀ x : X, R x (f x)) :
    SelectsEquivariant a b R f ∧ ∀ g : X → Y, SelectsEquivariant a b R g → g = f :=
  ⟨⟨fun x => huniq (a.act x) (f (a.act x)) (b.act (f x)) (hf (a.act x)) ((hinv x (f x)).mpr (hf x)),
    hf⟩,
   fun g hg => funext fun x => huniq x (g x) (f x) (hg.2 x) (hf x)⟩

theorem fin_total_rel_has_selector {Y : Type} :
    ∀ (n : Nat) (R : Fin n → Y → Prop),
      (∀ i : Fin n, ∃ y : Y, R i y) → ∃ f : Fin n → Y, ∀ i : Fin n, R i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, R, htot => by
    obtain ⟨y0, hy0⟩ := htot 0
    obtain ⟨f, hf⟩ := fin_total_rel_has_selector n (fun i => R i.succ) (fun i => htot i.succ)
    refine ⟨Fin.cases y0 f, fun i => ?_⟩
    exact Fin.cases (motive := fun j => R j (Fin.cases y0 f j))
      (by simpa using hy0) (fun j => by simpa using hf j) i

/-- Over finite sources `Fin n`, global equivariant unique choice holds unconditionally in Lean
core for arbitrary target `Y` and arbitrary `Prop`-valued equivariant relations. -/
theorem z2_finiteSource_uniqueChoice {n : Nat} {Y : Type}
    (a : Z2Act (Fin n)) (b : Z2Act Y) : GlobalEquivariantUC a b := by
  intro R hinv htot huniq
  obtain ⟨f, hf⟩ := fin_total_rel_has_selector n R htot
  exact ⟨f, z2_graph_equivariant_unique a b hinv huniq f hf⟩

def findInList {Y : Type} (P : Y → Prop) (d : ∀ y : Y, Decidable (P y)) :
    (l : List Y) → (∃ y : Y, y ∈ l ∧ P y) → { y : Y // P y }
  | [], h => False.elim (by obtain ⟨_, hm, _⟩ := h; exact List.not_mem_nil hm)
  | z :: zs, h =>
    match d z with
    | .isTrue hz => ⟨z, hz⟩
    | .isFalse hnz => findInList P d zs (by
        obtain ⟨y, hy, hp⟩ := h
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact False.elim (hnz hp)
        · exact ⟨y, hmem, hp⟩)

def FiniteTargetEquivariantChoice : Prop :=
  ∀ (X Y : Type) (a : Z2Act X) (b : Z2Act Y),
    DecidableEq Y → ∀ l : List Y, (∀ y : Y, y ∈ l) → GlobalEquivariantUC a b

/-- Over arbitrary sources `X`, global equivariant unique choice into finite listed decidable
targets is equivalent to `UniqueChoiceBool`. -/
theorem z2_finiteTarget_choice_iff_uniqueChoiceBool :
    FiniteTargetEquivariantChoice ↔ UniqueChoiceBool := by
  constructor
  · intro ftc X R htot huniq
    have hcov : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
    obtain ⟨f, hf, _⟩ := ftc X Bool (trivAct X) (trivAct Bool)
      (inferInstanceAs (DecidableEq Bool)) [false, true] hcov
      R (fun _ _ => Iff.rfl) htot huniq
    exact ⟨f, hf.2⟩
  · intro ucb X Y a b decY l hcov R hinv htot huniq
    have hcut : ∀ z : X × Y, R z.1 z.2 ∨ ¬ R z.1 z.2 := by
      rintro ⟨x, y⟩
      obtain ⟨v, hv⟩ := htot x
      cases decY v y with
      | isTrue eq => exact Or.inl (eq ▸ hv)
      | isFalse ne => exact Or.inr fun hy => ne (huniq x v y hv hy)
    obtain ⟨test, hspec⟩ := partialTests_iff_uniqueChoiceBool.mpr ucb (X × Y)
      (fun z => R z.1 z.2) hcut
    let decR (x : X) (y : Y) : Decidable (R x y) :=
      if ht : test (x, y) = true then isTrue ((hspec (x, y)).mpr ht)
      else isFalse (fun hr => ht ((hspec (x, y)).mp hr))
    let pick (x : X) : { y : Y // R x y } :=
      findInList (R x) (decR x) l (by obtain ⟨y, hy⟩ := htot x; exact ⟨y, hcov y, hy⟩)
    exact ⟨fun x => (pick x).val,
      z2_graph_equivariant_unique a b hinv huniq
        (fun x => (pick x).val) (fun x => (pick x).property)⟩

def fullRel (_ : Unit) (_ : Bool) : Prop := True

/-- Global equivariant unordered two-element selection fails on `trivAct Unit → flipAct`. -/
theorem z2_flip_no_global_selector :
    RelInv (trivAct Unit) flipAct fullRel ∧
      (∀ i : Unit, ∃ a b : Bool, a ≠ b ∧ ∀ y : Bool, fullRel i y ↔ y = a ∨ y = b) ∧
      ¬ ∃ f : Unit → Bool, SelectsEquivariant (trivAct Unit) flipAct fullRel f := by
  refine ⟨fun _ _ => Iff.rfl, fun () => ⟨false, true, by decide, fun y => ?_⟩, ?_⟩
  · cases y <;> simp [fullRel]
  · rintro ⟨f, hmap, _⟩
    have hfix : f () = !(f ()) := hmap ()
    cases hb : f () <;> rw [hb] at hfix <;> exact Bool.noConfusion hfix

/-- Equivariant `Unpointed` bundle over a base `(I, a)`. -/
structure Z2U0Bundle {I : Type} (a : Z2Act I) where
  fibre : I → Unpointed
  totalAct : Z2Act (Sigma fun i : I => (fibre i).H)
  projComm : ∀ z, (totalAct.act z).1 = a.act z.1
  swapComm : ∀ z, totalAct.act ⟨z.1, (fibre z.1).ends.swap z.2⟩ =
    ⟨(totalAct.act z).1, (fibre (totalAct.act z).1).ends.swap (totalAct.act z).2⟩

def flipU0Bundle : Z2U0Bundle (trivAct Unit) where
  fibre _ := boolModel
  totalAct := ⟨fun z => ⟨z.1, !z.2⟩, fun ⟨_, b⟩ => by cases b <;> rfl⟩
  projComm _ := rfl
  swapComm _ := rfl

/-- Global equivariant `Unpointed` bundle section extraction fails on `flipU0Bundle`. -/
theorem z2_bundle_global_section_refuted :
    ¬ (∀ (I : Type) (a : Z2Act I) (B : Z2U0Bundle a),
        ∃ s : (i : I) → (B.fibre i).H,
          ∀ i : I, B.totalAct.act ⟨i, s i⟩ = ⟨a.act i, s (a.act i)⟩) := by
  intro hall
  obtain ⟨s, hs⟩ := hall Unit (trivAct Unit) flipU0Bundle
  have h2 : Bool.not (s ()) = s () :=
    congrArg (fun z : Sigma (fun _ : Unit => Bool) => z.2) (hs ())
  cases hb : s () <;> rw [hb] at h2 <;> exact Bool.noConfusion h2

def sameFlip (x y : Bool) : Prop := x = y ∨ x = !y

theorem sameFlip_all (x y : Bool) : sameFlip x y := by
  cases x <;> cases y <;> simp [sameFlip]

def flipOrbitSetoid : Setoid Bool where
  r := sameFlip
  iseqv := ⟨fun x => sameFlip_all x x,
            fun {_ _} _ => sameFlip_all _ _,
            fun {_ _ _} _ _ => sameFlip_all _ _⟩

/-- Quotienting `Bool` by `sameFlip` yields a singleton (`AtMostOne`) and `fullRel` is unique up
to flip, yet zero global `MapOK (trivAct Unit) flipAct` selectors exist. -/
theorem z2_quotient_modulo_flip_obstruction :
    (∀ q1 q2 : Quotient flipOrbitSetoid, q1 = q2) ∧
      (∀ i : Unit, ∃ y : Bool, fullRel i y ∧ ∀ z : Bool, fullRel i z → sameFlip z y) ∧
      ¬ ∃ f : Unit → Bool, SelectsEquivariant (trivAct Unit) flipAct fullRel f := by
  refine ⟨?_, fun () => ⟨false, True.intro, fun z _ => sameFlip_all z false⟩,
    z2_flip_no_global_selector.2.2⟩
  intro q1 q2
  refine Quotient.inductionOn q1 fun a => ?_
  exact Quotient.inductionOn q2 fun b => Quotient.sound (sameFlip_all a b)

def projBoolUnit (_ : Bool) : Unit := ()

/-- Kripke-Joyal contrast: pulling back along the surjective equivariant cover
`projBoolUnit : Bool → Unit` (`MapOK flipAct (trivAct Unit)`) admits the equivariant lift `id`,
separating local cover existence from global equivariant section failure. -/
theorem z2_cover_lift_holds :
    MapOK flipAct (trivAct Unit) projBoolUnit ∧
      (∀ i : Unit, ∃ b : Bool, projBoolUnit b = i) ∧
      ∃ s : Bool → Bool, MapOK flipAct flipAct s ∧ ∀ b : Bool, fullRel (projBoolUnit b) (s b) :=
  ⟨fun _ => rfl, fun () => ⟨false, rfl⟩, ⟨id, fun _ => rfl, fun _ => True.intro⟩⟩

end WitnessedDifference.ChoicePrinciplePrices
