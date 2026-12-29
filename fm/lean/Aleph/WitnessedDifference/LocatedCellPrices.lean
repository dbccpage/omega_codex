import WitnessedDifference.PointingFloor

/-!
# LocatedCellPrices: what the four cells into the located reading cost

Source: section A of `research/involution_primitive/WirPrimitiveChecks.lean` and its
statements `edge_located_iff` and `edge_located_schema_em`, the check file of the referee
answer `research/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md` (2026-11-11), taken
over with their proofs. Added here and not in the check file: the joint statement
`open_cells_priced`, the reading of unique choice into `Bool` as a readout of the decided
propositions (`uniqueChoiceBool_iff_decided_readout`), the passage from a decision
procedure (`boolComp_of_decision`), and the price of the locatedness schema over every
observer of ApartnessSchemaPrices (`located_schema_iff_negBoolComp`,
`negBoolComp_iff`, `located_schema_iff`). No legacy Lean is reconstructed here.

Layer: formal distinction throughout. Nothing here is an obstruction, an operational
specification or a performed witnessing.

Prior work this module leans on and does not restate: `Setting`, the readings `A`, `Bs`,
`Bc`, `Bl`, `F`, `Irrefl` and `cotrans_auto_on_two` of NineReadings (DER-103); `Located`,
`Cotrans`, `WLEM`, `DiffObs`, `obsApart`, `ZeroRel`, `viewObs` of ApartnessSchemaPrices
(DER-90); `edge` of PointingFloor (DER-331).

Content.
* Three principles, each a definition and never a hypothesis used silently: excluded
  middle `EM`, Boolean comprehension `BoolComp` (every predicate on every type has a
  Boolean characteristic function), and unique choice into `Bool` `UniqueChoiceBool` (a
  total single-valued relation into `Bool` is the graph of a function).
  `boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool`.
* Each of the four cells that DER-103 leaves OPEN is equivalent to Boolean comprehension
  (`cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff`, jointly
  `open_cells_priced`). The cells are priced. They are not derived, not refuted, and no
  independence statement is made: that `BoolComp` has no core proof is not a theorem of
  this module.
* Where the price sits. Unique choice into `Bool` is exactly a Boolean readout of the
  decided propositions (`uniqueChoiceBool_iff_decided_readout`): excluded middle says every
  proposition is decided, unique choice says the decided propositions can be read into the
  host `Bool`. A decision procedure given as data pays both (`boolComp_of_decision`).
* The least relation on a pair is located exactly when identity with each endpoint has a
  Boolean characteristic function (`edge_located_iff`); asked of every carrier with two
  distinct points this gives excluded middle (`edge_located_schema_em`).
* The schema of DER-90. Locatedness of every observer apartness is equivalent to Boolean
  comprehension for negated predicates (`located_schema_iff_negBoolComp`), which is the
  weak law together with unique choice into `Bool` (`negBoolComp_iff`). So the converse
  that DER-90 records as open holds exactly up to unique choice into `Bool`
  (`located_schema_iff`).

Supplied, not derived: the host (Lean core, with `Bool`). The three principles occur only
as one side of an equivalence, as the conclusion of an implication, or as an explicit
hypothesis named in the statement.

Not claimed. No cell is derived free. Nothing here says the principles fail or are
unprovable in the host. No minimum or lower bound is claimed.
-/

namespace WitnessedDifference.LocatedCellPrices

open WitnessedDifference.ApartnessSchemaPrices
  (Cotrans Located WLEM DiffObs obsApart ZeroRel viewObs)
open WitnessedDifference.NineReadings
open WitnessedDifference.PointingFloor (edge)

/-! ## The three principles -/

/-- Excluded middle, as a schema over `Prop`. -/
def EM : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Boolean comprehension: every predicate on every type has a Boolean characteristic
function. -/
def BoolComp : Prop :=
  ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, p x ↔ f x = true

/-- Unique choice into `Bool`: a total, single-valued relation into `Bool` is the graph
of a function. -/
def UniqueChoiceBool : Prop :=
  ∀ (X : Type) (R : X → Bool → Prop), (∀ x, ∃ b, R x b) →
    (∀ x b b', R x b → R x b' → b = b') → ∃ f : X → Bool, ∀ x, R x (f x)

/-- Boolean comprehension for negated predicates. -/
def NegBoolComp : Prop :=
  ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, ¬ p x ↔ f x = true

theorem boolComp_em : BoolComp → EM := by
  intro h P
  obtain ⟨f, hf⟩ := h Unit (fun _ => P)
  cases hb : f () with
  | true => exact Or.inl ((hf ()).mpr hb)
  | false =>
    refine Or.inr fun hP => ?_
    have h1 := (hf ()).mp hP
    rw [hb] at h1
    exact Bool.noConfusion h1

theorem boolComp_uniqueChoice : BoolComp → UniqueChoiceBool := by
  intro h X R htot _
  obtain ⟨f, hf⟩ := h X (fun x => R x true)
  refine ⟨f, fun x => ?_⟩
  cases hb : f x with
  | true => exact (hf x).mpr hb
  | false =>
    obtain ⟨b, hR⟩ := htot x
    cases b with
    | false => exact hR
    | true =>
      have h1 := (hf x).mp hR
      rw [hb] at h1
      exact Bool.noConfusion h1

theorem boolComp_of_em_uniqueChoice : EM → UniqueChoiceBool → BoolComp := by
  intro em uc X p
  refine uc X (fun x b => p x ↔ b = true) (fun x => ?_) (fun x b b' h1 h2 => ?_)
  · rcases em (p x) with hp | hn
    · exact ⟨true, fun _ => rfl, fun _ => hp⟩
    · exact ⟨false, fun hp => absurd hp hn, fun e => Bool.noConfusion e⟩
  · cases b <;> cases b'
    · rfl
    · exact absurd (h1.mp (h2.mpr rfl)) (fun e => Bool.noConfusion e)
    · exact absurd (h2.mp (h1.mpr rfl)) (fun e => Bool.noConfusion e)
    · rfl

/-- **Boolean comprehension is excluded middle plus unique choice into `Bool`.** -/
theorem boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool :=
  ⟨fun h => ⟨boolComp_em h, boolComp_uniqueChoice h⟩,
    fun h => boolComp_of_em_uniqueChoice h.1 h.2⟩

/-- A decision procedure for every proposition, given as data, pays the whole price. -/
theorem boolComp_of_decision (d : ∀ P : Prop, Decidable P) : BoolComp :=
  fun _ p => ⟨fun x => @decide (p x) (d (p x)), fun x =>
    ⟨fun h => @decide_eq_true (p x) (d (p x)) h, fun h => @of_decide_eq_true (p x) (d (p x)) h⟩⟩

/-- The decided propositions: those equal to `True` or to `False`. -/
def DecidedProp : Type := { P : Prop // P = True ∨ P = False }

/-- **Unique choice into `Bool` is a Boolean readout of the decided propositions.** -/
theorem uniqueChoiceBool_iff_decided_readout :
    UniqueChoiceBool ↔ ∃ g : DecidedProp → Bool, ∀ x : DecidedProp, x.1 ↔ g x = true := by
  constructor
  · intro uc
    refine uc DecidedProp (fun x b => x.1 ↔ b = true) (fun x => ?_) (fun x b b' h1 h2 => ?_)
    · rcases x.2 with h | h
      · exact ⟨true, fun _ => rfl, fun _ => Eq.mpr h True.intro⟩
      · exact ⟨false, fun hx => (Eq.mp h hx).elim, fun e => Bool.noConfusion e⟩
    · cases b <;> cases b'
      · rfl
      · exact absurd (h1.mp (h2.mpr rfl)) (fun e => Bool.noConfusion e)
      · exact absurd (h2.mp (h1.mpr rfl)) (fun e => Bool.noConfusion e)
      · rfl
  · intro hg X R htot huniq
    obtain ⟨g, hg⟩ := hg
    have hdec : ∀ x, R x true = True ∨ R x true = False := by
      intro x
      obtain ⟨b, hb⟩ := htot x
      cases b with
      | true => exact Or.inl (propext ⟨fun _ => True.intro, fun _ => hb⟩)
      | false =>
        exact Or.inr (propext ⟨fun ht => Bool.noConfusion (huniq x _ _ hb ht), False.elim⟩)
    refine ⟨fun x => g ⟨R x true, hdec x⟩, fun x => ?_⟩
    show R x (g ⟨R x true, hdec x⟩)
    cases hb : g ⟨R x true, hdec x⟩ with
    | true => exact (hg ⟨R x true, hdec x⟩).mpr hb
    | false =>
      obtain ⟨b, hR⟩ := htot x
      cases b with
      | false => exact hR
      | true =>
        have h1 := (hg ⟨R x true, hdec x⟩).mp hR
        rw [hb] at h1
        exact Bool.noConfusion h1

/-! ## The four cells of DER-103 -/

theorem located_of_boolComp (h : BoolComp) {X : Type} (r : X → X → Prop) : Located r := by
  obtain ⟨g, hg⟩ := h (X × X) (fun q => r q.1 q.2)
  exact ⟨fun x y => g (x, y), fun x y => hg (x, y)⟩

/-- Level of a point of `X ⊕ Bool`: the predicate on the left, the bit on the right. -/
def lvl {X : Type} (p : X → Prop) : X ⊕ Bool → Prop
  | .inl x => p x
  | .inr b => b = true

/-- Oriented level relation: from a point not at level one to a point at level one. -/
def lvlR {X : Type} (p : X → Prop) (u v : X ⊕ Bool) : Prop := ¬ lvl p u ∧ lvl p v

/-- Symmetric level relation. -/
def lvlS {X : Type} (p : X → Prop) (u v : X ⊕ Bool) : Prop := lvlR p u v ∨ lvlR p v u

theorem lvlR_edge {X : Type} (p : X → Prop) : lvlR p (.inr false) (.inr true) :=
  ⟨fun e => Bool.noConfusion (show false = true from e), show true = true from rfl⟩

theorem lvlR_irrefl {X : Type} (p : X → Prop) : Irrefl (lvlR p) := fun _ h => h.1 h.2

theorem lvlR_read {X : Type} (p : X → Prop) (x : X) :
    lvlR p (.inr false) (.inl x) ↔ p x :=
  ⟨fun h => h.2, fun h => ⟨fun e => Bool.noConfusion (show false = true from e), h⟩⟩

theorem lvlS_read {X : Type} (p : X → Prop) (x : X) :
    lvlS p (.inr false) (.inl x) ↔ p x :=
  ⟨fun h => h.elim (fun k => k.2) (fun k => Bool.noConfusion (show false = true from k.2)),
    fun h => Or.inl ((lvlR_read p x).mpr h)⟩

/-- Given excluded middle, the oriented level relation is cotransitive. -/
theorem lvlR_cotrans {X : Type} (p : X → Prop) (em : EM) : Cotrans (lvlR p) :=
  fun _ _ huv w => (em (lvl p w)).elim (fun hw => Or.inl ⟨huv.1, hw⟩)
    (fun hn => Or.inr ⟨hn, huv.2⟩)

/-- The encoding setting: carrier `X ⊕ Bool`, oriented level relation, designated edge
between the two bits, retention and protection holding of every pair. -/
def encO {X : Type} (p : X → Prop) : Setting where
  X := X ⊕ Bool
  r := lvlR p
  a := .inr false
  b := .inr true
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

/-- The symmetric encoding setting. -/
def encS {X : Type} (p : X → Prop) : Setting where
  X := X ⊕ Bool
  r := lvlS p
  a := .inr false
  b := .inr true
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

theorem encO_a {X : Type} (p : X → Prop) : A (encO p) := ⟨lvlR_edge p, lvlR_irrefl p⟩

theorem encO_f {X : Type} (p : X → Prop) : F (encO p) := ⟨encO_a p, True.intro, True.intro⟩

theorem encS_bs {X : Type} (p : X → Prop) : Bs (encS p) :=
  ⟨⟨Or.inl (lvlR_edge p), fun _ h => h.elim (fun k => k.1 k.2) (fun k => k.1 k.2)⟩,
    fun _ _ h => h.symm⟩

/-- The two-point pricing relation: `0 -> 1` asserted, `1 -> 0` holds exactly when `P`. -/
def twoR (P : Prop) : Fin 2 → Fin 2 → Prop :=
  fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0 ∧ P)

theorem twoR_irrefl (P : Prop) : Irrefl (twoR P) := fun _ h =>
  h.elim (fun k => absurd (k.1.symm.trans k.2) (by decide))
    (fun k => absurd (k.1.symm.trans k.2.1) (by decide))

/-- The two-point pricing setting. -/
def encTwo (P : Prop) : Setting where
  X := Fin 2
  r := twoR P
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

theorem encTwo_bc (P : Prop) : Bc (encTwo P) :=
  ⟨⟨Or.inl ⟨rfl, rfl⟩, twoR_irrefl P⟩, cotrans_auto_on_two (twoR P) (twoR_irrefl P)⟩

/-- The cotransitive cell already gives excluded middle, on the two-point carrier. -/
theorem cell_bc_bl_em (h : ∀ S : Setting, Bc S → Bl S) : EM := by
  intro P
  have hl : Located (twoR P) := (h (encTwo P) (encTwo_bc P)).2
  obtain ⟨g, hg⟩ := hl
  have hP : twoR P 1 0 ↔ P :=
    ⟨fun k => k.elim (fun k1 => absurd k1.1 (by decide)) (fun k2 => k2.2.2),
      fun hp => Or.inr ⟨rfl, rfl, hp⟩⟩
  cases hb : g 1 0 with
  | true => exact Or.inl (hP.mp ((hg 1 0).mpr hb))
  | false =>
    refine Or.inr fun hp => ?_
    have h1 := (hg 1 0).mp (hP.mpr hp)
    rw [hb] at h1
    exact Bool.noConfusion h1

theorem char_of_located_lvlR {X : Type} (p : X → Prop) (h : Located (lvlR p)) :
    ∃ f : X → Bool, ∀ x, p x ↔ f x = true := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun x => g (.inr false) (.inl x), fun x => (lvlR_read p x).symm.trans (hg _ _)⟩

theorem char_of_located_lvlS {X : Type} (p : X → Prop) (h : Located (lvlS p)) :
    ∃ f : X → Bool, ∀ x, p x ↔ f x = true := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun x => g (.inr false) (.inl x), fun x => (lvlS_read p x).symm.trans (hg _ _)⟩

/-- **Cell A to Bl is Boolean comprehension.** -/
theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlR p (h (encO p) (encO_a p)).2,
    fun h S hA => ⟨hA, located_of_boolComp h S.r⟩⟩

/-- **Cell Bs to Bl is Boolean comprehension.** -/
theorem cell_bs_bl_iff : (∀ S : Setting, Bs S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlS p (h (encS p) (encS_bs p)).2,
    fun h S hB => ⟨hB.1, located_of_boolComp h S.r⟩⟩

/-- **Cell Bc to Bl is Boolean comprehension.** Excluded middle is first extracted from
the cell itself, then used for cotransitivity of the encoding relation. -/
theorem cell_bc_bl_iff : (∀ S : Setting, Bc S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlR p
      (h (encO p) ⟨encO_a p, lvlR_cotrans p (cell_bc_bl_em h)⟩).2,
    fun h S hB => ⟨hB.1, located_of_boolComp h S.r⟩⟩

/-- **Cell F to Bl is Boolean comprehension.** -/
theorem cell_f_bl_iff : (∀ S : Setting, F S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlR p (h (encO p) (encO_f p)).2,
    fun h S hF => ⟨hF.1, located_of_boolComp h S.r⟩⟩

/-- **The four cells, jointly.** Each is equivalent to Boolean comprehension, hence to
excluded middle together with unique choice into `Bool`, and so the four are equivalent to
one another. -/
theorem open_cells_priced :
    ((∀ S : Setting, A S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, Bs S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, Bc S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, F S → Bl S) ↔ EM ∧ UniqueChoiceBool) :=
  ⟨cell_a_bl_iff.trans boolComp_iff, cell_bs_bl_iff.trans boolComp_iff,
    cell_bc_bl_iff.trans boolComp_iff, cell_f_bl_iff.trans boolComp_iff⟩

/-- Each of the four cells gives excluded middle. -/
theorem open_cells_give_em :
    ((∀ S : Setting, A S → Bl S) → EM) ∧ ((∀ S : Setting, Bs S → Bl S) → EM) ∧
    ((∀ S : Setting, Bc S → Bl S) → EM) ∧ ((∀ S : Setting, F S → Bl S) → EM) :=
  ⟨fun h => boolComp_em (cell_a_bl_iff.mp h), fun h => boolComp_em (cell_bs_bl_iff.mp h),
    fun h => boolComp_em (cell_bc_bl_iff.mp h), fun h => boolComp_em (cell_f_bl_iff.mp h)⟩

/-- At one setting nothing is paid beyond the locating function itself: with reading A,
reading Bl is locatedness of the relation of that setting. -/
theorem bl_iff_located_of_a (S : Setting) (hA : A S) : Bl S ↔ Located S.r :=
  ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

/-! ## The least relation on a pair -/

/-- The least relation is located exactly when identity with `a` and identity with `b`
have Boolean characteristic functions. -/
theorem edge_located_iff {X : Type} (a b : X) :
    Located (edge a b) ↔
      (∃ f : X → Bool, ∀ x, x = a ↔ f x = true) ∧ (∃ g : X → Bool, ∀ y, y = b ↔ g y = true) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨⟨fun x => k x b, fun x => ⟨fun e => (hk x b).mp ⟨e, rfl⟩, fun e => ((hk x b).mpr e).1⟩⟩,
      ⟨fun y => k a y, fun y => ⟨fun e => (hk a y).mp ⟨rfl, e⟩, fun e => ((hk a y).mpr e).2⟩⟩⟩
  · intro h
    obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := h
    refine ⟨fun x y => f x && g y, fun x y => ⟨fun e => ?_, fun e => ?_⟩⟩
    · show (f x && g y) = true
      rw [(hf x).mp e.1, (hg y).mp e.2]
      rfl
    · have e' : (f x && g y) = true := e
      have h1 : f x = true := by
        cases hfx : f x with
        | true => rfl
        | false => rw [hfx] at e'; exact Bool.noConfusion e'
      have h2 : g y = true := by
        rw [h1] at e'
        exact e'
      exact ⟨(hf x).mpr h1, (hg y).mpr h2⟩

/-- Locatedness of the least relation on every carrier with two distinct points already
gives excluded middle (carrier `Prop`, points `True` and `False`). -/
theorem edge_located_schema_em
    (h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a b)) : EM := by
  intro P
  have hne : True ≠ False := fun e => e.mp True.intro
  obtain ⟨g, hg⟩ := h Prop True False hne
  have hP : edge True False P False ↔ P :=
    ⟨fun k => k.1.mpr True.intro, fun hp => ⟨propext ⟨fun _ => True.intro, fun _ => hp⟩, rfl⟩⟩
  cases hb : g P False with
  | true => exact Or.inl (hP.mp ((hg P False).mpr hb))
  | false =>
    refine Or.inr fun hp => ?_
    have h1 := (hg P False).mp (hP.mpr hp)
    rw [hb] at h1
    exact Bool.noConfusion h1

/-! ## The locatedness schema of DER-90 -/

/-- View on `X ⊕ Unit`: the predicate on the left, `True` at the added point. -/
def sumView {X : Type} (p : X → Prop) : X ⊕ Unit → Prop
  | .inl x => p x
  | .inr _ => True

theorem sumView_apart {X : Type} (p : X → Prop) (x : X) :
    obsApart (viewObs (sumView p)) (.inl x) (.inr ()) ↔ ¬ p x :=
  ⟨fun h hp => h (show p x ↔ True from ⟨fun _ => True.intro, fun _ => hp⟩),
    fun h hz => h ((show p x ↔ True from hz).mpr True.intro)⟩

/-- **The locatedness schema over every observer is Boolean comprehension for negated
predicates.** -/
theorem located_schema_iff_negBoolComp :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) ↔ NegBoolComp := by
  constructor
  · intro hs X p
    obtain ⟨g, hg⟩ := hs (X ⊕ Unit) (Prop × Prop) (viewObs (sumView p))
    exact ⟨fun x => g (.inl x) (.inr ()), fun x => (sumView_apart p x).symm.trans (hg _ _)⟩
  · intro hn X R O
    obtain ⟨g, hg⟩ := hn (X × X) (fun q => ZeroRel O q.1 q.2)
    exact ⟨fun x y => g (x, y), fun x y => hg (x, y)⟩

theorem negBoolComp_wlem : NegBoolComp → WLEM := by
  intro h P
  obtain ⟨f, hf⟩ := h Unit (fun _ => P)
  cases hb : f () with
  | true => exact Or.inl ((hf ()).mpr hb)
  | false =>
    refine Or.inr fun hn => ?_
    have h1 := (hf ()).mp hn
    rw [hb] at h1
    exact Bool.noConfusion h1

theorem negBoolComp_uniqueChoice : NegBoolComp → UniqueChoiceBool := by
  intro h X R htot huniq
  obtain ⟨f, hf⟩ := h X (fun x => R x false)
  refine ⟨f, fun x => ?_⟩
  obtain ⟨b, hR⟩ := htot x
  cases hb : f x with
  | true =>
    cases b with
    | true => exact hR
    | false => exact absurd hR ((hf x).mpr hb)
  | false =>
    cases b with
    | false => exact hR
    | true =>
      have hn : ¬ R x false := fun h0 => Bool.noConfusion (huniq x _ _ h0 hR)
      have h1 := (hf x).mp hn
      rw [hb] at h1
      exact Bool.noConfusion h1

theorem negBoolComp_of_wlem_uniqueChoice : WLEM → UniqueChoiceBool → NegBoolComp := by
  intro wl uc X p
  refine uc X (fun x b => ¬ p x ↔ b = true) (fun x => ?_) (fun x b b' h1 h2 => ?_)
  · rcases wl (p x) with hn | hnn
    · exact ⟨true, fun _ => rfl, fun _ => hn⟩
    · exact ⟨false, fun hn => absurd hn hnn, fun e => Bool.noConfusion e⟩
  · cases b <;> cases b'
    · rfl
    · exact absurd (h1.mp (h2.mpr rfl)) (fun e => Bool.noConfusion e)
    · exact absurd (h2.mp (h1.mpr rfl)) (fun e => Bool.noConfusion e)
    · rfl

/-- Boolean comprehension for negated predicates is the weak law plus unique choice into
`Bool`. -/
theorem negBoolComp_iff : NegBoolComp ↔ WLEM ∧ UniqueChoiceBool :=
  ⟨fun h => ⟨negBoolComp_wlem h, negBoolComp_uniqueChoice h⟩,
    fun h => negBoolComp_of_wlem_uniqueChoice h.1 h.2⟩

/-- **The price of the locatedness schema of DER-90**: the weak law together with unique
choice into `Bool`. The converse of `located_schema_implies_wlem` therefore holds exactly
when unique choice into `Bool` is added. -/
theorem located_schema_iff :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) ↔ WLEM ∧ UniqueChoiceBool :=
  located_schema_iff_negBoolComp.trans negBoolComp_iff

/-- Boolean comprehension gives its negated form, hence the schema of DER-90. -/
theorem negBoolComp_of_boolComp : BoolComp → NegBoolComp :=
  fun h X p => h X (fun x => ¬ p x)

end WitnessedDifference.LocatedCellPrices
