import WitnessedDifference.NineReadings

/-!
# Aleph.«0.4.4.0.144.WirPrimitiveChecks»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/WirPrimitiveChecks.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`import WitnessedDifference.PointedInitiality` does not resolve in this package. The declarations that needed it are not a proof of that missing target.
-/

/-!
# WirPrimitiveChecks: what is primitive in the pointed witnessed irreflexive relation

Companion to `WIR_PRIMITIVE_ANSWER_fable.md` (2026-11-11).  Research check file, not a
registered DAG node.  Lean 4.33 core only; no Mathlib, no `Classical`.  It imports two
omega_codex modules and restates none of their results:

* `WitnessedDifference.NineReadings` (DER-103): `Setting`, the nine readings, the fixtures;
* `WitnessedDifference.PointedInitiality` (DER-102): `PtdRel`, `Hom`, `d2`, `s2`, `d2_initial`.

Layer: formal distinction throughout.  Nothing here is an occurrence, a record or a
performed witnessing.

Sections
* A. Price of the located reading `Bl`: each of the four cells that DER-103 leaves OPEN
  (A, Bs, Bc, F into Bl) is equivalent to Boolean comprehension, which is equivalent to
  excluded middle together with unique choice into `Bool`.  The cells are priced here,
  not refuted and not derived.
* B. A tenth reading `O` (the designated edge is one-way) and its eighteen cells against
  the nine readings (two implications, sixteen countermodels, none open).
* C. The least relation on a pointing: asserted edge by `rfl`; irreflexivity, one-way-ness
  and endpoint inequality coincide.
* D. Padoa pair for the pointing: one carrier, one relation, one law, two pointings with
  no morphism either way.
* E. Unordered pointings: no initial object in any class containing `s2`; over one-way
  targets the order is recovered from the edge and `d2` stays initial.
* F. Occurrence-first signatures: quiver, unshared ends, half-occurrences with an involution.
-/

namespace WirPrimitiveChecks

open WitnessedDifference.ApartnessSchemaPrices (Cotrans Located located_of_decidable)
open WitnessedDifference.NineReadings
open WitnessedDifference.PointedInitiality (PtdRel Hom Initial d2 s2 D2 S2 d2_initial
  swap_preserves_s2)

/-! ## A. The price of `Bl` -/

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

/-- The two-point pricing setting: `0 -> 1` asserted, `1 -> 0` holds exactly when `P`. -/
def twoR (P : Prop) : Fin 2 → Fin 2 → Prop :=
  fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0 ∧ P)

theorem twoR_irrefl (P : Prop) : Irrefl (twoR P) := fun _ h =>
  h.elim (fun k => absurd (k.1.symm.trans k.2) (by decide))
    (fun k => absurd (k.1.symm.trans k.2.1) (by decide))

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

/-- **Cell Bc to Bl is Boolean comprehension.**  Excluded middle is first extracted from
the cell itself, then used for cotransitivity of the encoding relation. -/
theorem cell_bc_bl_iff : (∀ S : Setting, Bc S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlR p
      (h (encO p) ⟨encO_a p, lvlR_cotrans p (cell_bc_bl_em h)⟩).2,
    fun h S hB => ⟨hB.1, located_of_boolComp h S.r⟩⟩

/-- **Cell F to Bl is Boolean comprehension.** -/
theorem cell_f_bl_iff : (∀ S : Setting, F S → Bl S) ↔ BoolComp :=
  ⟨fun h _ p => char_of_located_lvlR p (h (encO p) (encO_f p)).2,
    fun h S hF => ⟨hF.1, located_of_boolComp h S.r⟩⟩

/-- Each of the four cells gives excluded middle. -/
theorem open_cells_give_em :
    ((∀ S : Setting, A S → Bl S) → EM) ∧ ((∀ S : Setting, Bs S → Bl S) → EM) ∧
    ((∀ S : Setting, Bc S → Bl S) → EM) ∧ ((∀ S : Setting, F S → Bl S) → EM) :=
  ⟨fun h => boolComp_em (cell_a_bl_iff.mp h), fun h => boolComp_em (cell_bs_bl_iff.mp h),
    fun h => boolComp_em (cell_bc_bl_iff.mp h), fun h => boolComp_em (cell_f_bl_iff.mp h)⟩

/-! ## C (stated early, used in A and B). The least relation on a pointing -/

/-- The least relation containing the pair `(a, b)`. -/
def edge {X : Type} (a b : X) : X → X → Prop := fun x y => x = a ∧ y = b

theorem edge_holds {X : Type} (a b : X) : edge a b a b := ⟨rfl, rfl⟩

theorem edge_least {X : Type} (r : X → X → Prop) (a b : X) (h : r a b) :
    ∀ x y, edge a b x y → r x y := by
  intro x y hxy
  obtain ⟨hx, hy⟩ := hxy
  rw [hx, hy]
  exact h

theorem edge_irrefl_iff {X : Type} (a b : X) : Irrefl (edge a b) ↔ a ≠ b :=
  ⟨fun hi e => hi a ⟨rfl, e⟩, fun hne _ h => hne (h.1.symm.trans h.2)⟩

theorem edge_oneway_iff {X : Type} (a b : X) : ¬ edge a b b a ↔ a ≠ b :=
  ⟨fun h e => h ⟨e.symm, e⟩, fun hne h => hne h.1.symm⟩

/-- Irreflexivity as a statement about maps: no map from the one-point carrier sends
the full relation on it into `r`.  The same point is still used at both places. -/
theorem irrefl_iff_no_loop_map {X : Type} (r : X → X → Prop) :
    Irrefl r ↔ ¬ ∃ f : Unit → X, ∀ u v : Unit, r (f u) (f v) :=
  ⟨fun hi ⟨f, hf⟩ => hi (f ()) (hf () ()), fun h x hx => h ⟨fun _ => x, fun _ _ => hx⟩⟩

/-- A pointing of a single-edge relation is determined by the relation. -/
theorem pointing_of_single_edge {X : Type} (r : X → X → Prop) (a b : X)
    (hs : ∀ x y, r x y → x = a ∧ y = b) (a' b' : X) (h : r a' b') : a' = a ∧ b' = b :=
  hs a' b' h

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

/-- The rebuilt setting: carrier and pointing supplied, relation the least one. -/
def rebuild (X : Type) (a b : X) : Setting where
  X := X
  r := edge a b
  a := a
  b := b
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-! ## B. A tenth reading: the designated edge is one-way -/

/-- O, one-way designated edge: asserted from `a` to `b` and refuted from `b` to `a`.
No irreflexivity. -/
def O (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.b S.a

/-- **From supplied carrier, pointing and the one fact `a ≠ b`, readings A and O hold of
the least relation, and each of them is equivalent to that fact.** -/
theorem rebuild_a_iff (X : Type) (a b : X) : A (rebuild X a b) ↔ a ≠ b :=
  ⟨fun h => (edge_irrefl_iff a b).mp h.2, fun h => ⟨edge_holds a b, (edge_irrefl_iff a b).mpr h⟩⟩

theorem rebuild_o_iff (X : Type) (a b : X) : O (rebuild X a b) ↔ a ≠ b :=
  ⟨fun h => (edge_oneway_iff a b).mp h.2, fun h => ⟨edge_holds a b, (edge_oneway_iff a b).mpr h⟩⟩

theorem imp_o_w : ∀ S : Setting, O S → W S := fun _ h => h.1

/-- One-way-ness of the designated edge gives endpoint inequality with no irreflexivity. -/
theorem imp_o_d : ∀ S : Setting, O S → D S := fun S h =>
  (D_iff_ne S).mpr fun e => h.2 (by
    have h1 := h.1
    rw [e] at h1
    rw [e]
    exact h1)

/-- O and the symmetric reading exclude each other. -/
theorem o_excludes_bs : ∀ S : Setting, O S → ¬ Bs S := fun _ h hb => h.2 (hb.2 _ _ h.1)

/-- Every edge points at `1`: one-way from `0` to `1`, with a loop at `1`. -/
def loopR : Fin 2 → Fin 2 → Prop := fun _ y => y = 1

/-- One-way designated edge with a loop elsewhere. -/
def oLoop : Setting where
  X := Fin 2
  r := loopR
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Symmetric two-point difference with retention and protection holding of every pair. -/
def s2Protected : Setting where
  X := Fin 2
  r := s2r
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

theorem oLoop_o : O oLoop := ⟨rfl, fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide)⟩

theorem oLoop_not_a : ¬ A oLoop := fun h => h.2 (1 : Fin 2) rfl

theorem d2_no_back : ¬ d2r 1 0 := by decide

theorem d2Bare_o : O d2Bare := ⟨d2_edge, d2_no_back⟩

theorem d2Merged_o : O d2Merged := ⟨d2_edge, d2_no_back⟩

theorem s2_back : s2r 1 0 := by decide

theorem nimp_o_a : ∃ S : Setting, O S ∧ ¬ A S := ⟨oLoop, oLoop_o, oLoop_not_a⟩

theorem nimp_o_bs : ∃ S : Setting, O S ∧ ¬ Bs S := ⟨d2Bare, d2Bare_o, d2Bare_not_bs⟩

theorem nimp_o_bc : ∃ S : Setting, O S ∧ ¬ Bc S := ⟨oLoop, oLoop_o, fun h => oLoop_not_a h.1⟩

theorem nimp_o_bl : ∃ S : Setting, O S ∧ ¬ Bl S := ⟨oLoop, oLoop_o, fun h => oLoop_not_a h.1⟩

theorem nimp_o_c : ∃ S : Setting, O S ∧ ¬ C S := ⟨d2Bare, d2Bare_o, d2Bare_not_c⟩

theorem nimp_o_e : ∃ S : Setting, O S ∧ ¬ E S := ⟨d2Merged, d2Merged_o, d2Merged_not_e⟩

theorem nimp_o_f : ∃ S : Setting, O S ∧ ¬ F S := ⟨d2Bare, d2Bare_o, d2Bare_not_f⟩

theorem nimp_w_o : ∃ S : Setting, W S ∧ ¬ O S := ⟨unitBare, unitBare_w, fun h => h.2 True.intro⟩

theorem nimp_a_o : ∃ S : Setting, A S ∧ ¬ O S := ⟨s2Bare, s2Bare_bs.1, fun h => h.2 s2_back⟩

theorem nimp_bs_o : ∃ S : Setting, Bs S ∧ ¬ O S := ⟨s2Bare, s2Bare_bs, fun h => h.2 s2_back⟩

theorem nimp_bc_o : ∃ S : Setting, Bc S ∧ ¬ O S :=
  ⟨s2Bare, ⟨s2Bare_bs.1, cotrans_auto_on_two s2r s2_irrefl⟩, fun h => h.2 s2_back⟩

theorem nimp_bl_o : ∃ S : Setting, Bl S ∧ ¬ O S :=
  ⟨s2Bare, ⟨s2Bare_bs.1, located_of_decidable s2r⟩, fun h => h.2 s2_back⟩

theorem nimp_c_o : ∃ S : Setting, C S ∧ ¬ O S := ⟨unitFull, unitFull_c, fun h => h.2 True.intro⟩

theorem nimp_d_o : ∃ S : Setting, D S ∧ ¬ O S := ⟨boolEmpty, boolEmpty_d, fun h => h.1⟩

theorem nimp_e_o : ∃ S : Setting, E S ∧ ¬ O S := ⟨boolEmpty, boolEmpty_e, fun h => h.1⟩

theorem nimp_f_o : ∃ S : Setting, F S ∧ ¬ O S :=
  ⟨s2Protected, ⟨⟨Or.inl d2_edge, s2_irrefl⟩, True.intro, True.intro⟩, fun h => h.2 s2_back⟩

/-- **Irreflexivity is not recovered from the asserted edge, endpoint inequality and
one-way-ness together**: `oLoop` has all three and a loop; `d2Bare` has all three and no
loop, on the same carrier with the same pointing. -/
theorem k5_padoa :
    (W oLoop ∧ D oLoop ∧ O oLoop ∧ ¬ A oLoop) ∧ (W d2Bare ∧ D d2Bare ∧ O d2Bare ∧ A d2Bare) ∧
    oLoop.X = d2Bare.X ∧ oLoop.a = d2Bare.a ∧ oLoop.b = d2Bare.b :=
  ⟨⟨oLoop_o.1, imp_o_d oLoop oLoop_o, oLoop_o, oLoop_not_a⟩,
    ⟨d2Bare_o.1, imp_o_d d2Bare d2Bare_o, d2Bare_o, d2Bare_a⟩, rfl, rfl, rfl⟩

/-- The two relations of `k5_padoa` agree off the diagonal: they differ at `(1, 1)` only. -/
theorem k5_padoa_off_diagonal : ∀ x y : Fin 2, x ≠ y → (loopR x y ↔ d2r x y) := by
  unfold loopR
  decide

/-! ## D. Padoa pair for the pointing -/

/-- The path `0 -> 1 -> 2`. -/
def pathR : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

instance (x y : Fin 3) : Decidable (pathR x y) := by
  unfold pathR
  exact inferInstance

theorem path_irrefl : Irrefl pathR := by unfold Irrefl; decide

/-- The path pointed at its first edge. -/
def path01 : PtdRel := ⟨Fin 3, pathR, 0, 1, by decide⟩

/-- The path pointed at its second edge. -/
def path12 : PtdRel := ⟨Fin 3, pathR, 1, 2, by decide⟩

theorem path_no_edge_from_two : ∀ k : Fin 3, ¬ pathR 2 k := by decide

theorem path_no_edge_into_zero : ∀ k : Fin 3, ¬ pathR k 0 := by decide

/-- **The pointing is not determined by carrier, relation and irreflexivity, even up to
a relation-preserving map**: the two pointed paths share all three and admit no morphism
in either direction. -/
theorem k2_padoa :
    path01.X = path12.X ∧ path01.r = path12.r ∧ Irrefl path01.r ∧
    ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01) := by
  refine ⟨rfl, rfl, path_irrefl, ?_, ?_⟩
  · intro ⟨h⟩
    have h1 : pathR (h.f (1 : Fin 3)) (h.f (2 : Fin 3)) :=
      h.hr (1 : Fin 3) (2 : Fin 3) (show pathR 1 2 by decide)
    have hb : h.f (1 : Fin 3) = (2 : Fin 3) := h.hb
    rw [hb] at h1
    exact path_no_edge_from_two _ h1
  · intro ⟨h⟩
    have h1 : pathR (h.f (0 : Fin 3)) (h.f (1 : Fin 3)) :=
      h.hr (0 : Fin 3) (1 : Fin 3) (show pathR 0 1 by decide)
    have ha : h.f (1 : Fin 3) = (0 : Fin 3) := h.ha
    rw [ha] at h1
    exact path_no_edge_into_zero _ h1

/-! ## E. Unordered pointings -/

/-- Morphism that preserves the pointing only as an unordered pair. -/
structure UHom (P Q : PtdRel) where
  f : P.X → Q.X
  hp : (f P.a = Q.a ∧ f P.b = Q.b) ∨ (f P.a = Q.b ∧ f P.b = Q.a)
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

theorem uhom_ext {P Q : PtdRel} {h k : UHom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

theorem not_ne_self : ∀ u : Bool, (!u) ≠ u := by decide

/-- **With unordered pointings no class of objects containing `s2` has an initial
object**: the swap composes with the map into `s2` to give a second map. -/
theorem no_initial_unordered (K : PtdRel → Prop) (hs : K s2) :
    ¬ ∃ P : PtdRel, K P ∧ ∀ T : PtdRel, K T → ∃ h : UHom P T, ∀ h' : UHom P T, h' = h := by
  intro ⟨P, _, hinit⟩
  obtain ⟨h, hu⟩ := hinit s2 hs
  have hp' : ((!(h.f P.a)) = false ∧ (!(h.f P.b)) = true) ∨
      ((!(h.f P.a)) = true ∧ (!(h.f P.b)) = false) := by
    rcases h.hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : h.f P.a = false := ha
      have hb' : h.f P.b = true := hb
      rw [ha', hb']
      exact Or.inr ⟨rfl, rfl⟩
    · have ha' : h.f P.a = true := ha
      have hb' : h.f P.b = false := hb
      rw [ha', hb']
      exact Or.inl ⟨rfl, rfl⟩
  let h' : UHom P s2 :=
    ⟨fun x => !(h.f x), hp', fun x y hxy => swap_preserves_s2 _ _ (h.hr x y hxy)⟩
  have e : h' = h := hu h'
  have e1 : (!(h.f P.a)) = h.f P.a := congrArg (fun k : UHom P s2 => k.f P.a) e
  exact not_ne_self _ e1

/-- Over a target whose designated edge is one-way, an unordered morphism is ordered:
the order of the pointing is read off the edge. -/
theorem uhom_ordered_of_oneway {P T : PtdRel} (hT : ¬ T.r T.b T.a) (h : UHom P T) :
    h.f P.a = T.a ∧ h.f P.b = T.b := by
  rcases h.hp with hord | ⟨ha, hb⟩
  · exact hord
  · have h1 := h.hr _ _ P.w
    rw [ha, hb] at h1
    exact absurd h1 hT

/-- **Among objects with a one-way designated edge, `d2` is initial for unordered
morphisms as well.** -/
theorem d2_initial_unordered_oneway (T : PtdRel) (hT : ¬ T.r T.b T.a) :
    ∃ h : UHom d2 T, ∀ h' : UHom d2 T, h' = h := by
  obtain ⟨h0, hu0⟩ := d2_initial T
  refine ⟨⟨h0.f, Or.inl ⟨h0.ha, h0.hb⟩, h0.hr⟩, fun h' => ?_⟩
  obtain ⟨ha, hb⟩ := uhom_ordered_of_oneway hT h'
  have e : (⟨h'.f, ha, hb, h'.hr⟩ : Hom d2 T) = h0 := hu0 _
  exact uhom_ext (congrArg (fun k : Hom d2 T => k.f) e)

/-! ## F. Occurrence-first signatures -/

/-- The relation of a quiver: some occurrence runs from `x` to `y`. -/
def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

/-- An occurrence token supplies a pointing and its asserted edge. -/
theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=
  ⟨o, rfl, rfl⟩

/-- Irreflexivity of the quiver relation is the no-loop law, stated with the identity of
the vertex sort. -/
theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=
  ⟨fun h o e => h (s o) ⟨o, rfl, e.symm⟩,
    fun h _ k => k.elim fun o ho => h o (ho.1.trans ho.2.symm)⟩

/-- Unshared ends: every occurrence has its own source and target. -/
def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

/-- Unshared ends, target. -/
def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

theorem own_ends_noloop {Oc : Type} (o : Oc) : endS o ≠ endT o :=
  fun e => Bool.noConfusion (congrArg Prod.snd e)

/-- On unshared ends the relation is witnessed by the one-bit end label. -/
theorem own_ends_bit_readout {Oc : Type} :
    ∀ x y : Oc × Bool, qRel endS endT x y → x.2 ≠ y.2 := by
  intro x y h
  obtain ⟨o, hs, ht⟩ := h
  rw [← hs, ← ht]
  exact fun e => Bool.noConfusion (show false = true from e)

/-- The unshared-ends setting of one occurrence token. -/
def ownEndsSetting (Oc : Type) (o : Oc) : Setting where
  X := Oc × Bool
  r := qRel endS endT
  a := endS o
  b := endT o
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- **A sort of occurrences with one token gives readings A and O with nothing else
supplied**: carrier, pointing, relation, edge, irreflexivity and one-way-ness are all
defined; the inequality used is `false ≠ true` in the host's `Bool`. -/
theorem own_ends_a_o (Oc : Type) (o : Oc) : A (ownEndsSetting Oc o) ∧ O (ownEndsSetting Oc o) := by
  have hw : qRel endS endT (endS o) (endT o) := quiver_token endS endT o
  refine ⟨⟨hw, (quiver_irrefl_iff endS endT).mpr own_ends_noloop⟩, hw, ?_⟩
  intro h
  obtain ⟨o', hs, _⟩ := h
  exact Bool.noConfusion (show false = true from congrArg Prod.snd hs)

/-- Gluing of unshared ends onto the vertices of a quiver. -/
def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

/-- Every quiver relation is the image of the unshared-ends relation under the gluing. -/
theorem quiver_is_glued {Oc V : Type} (s t : Oc → V) (x y : V) :
    qRel s t x y ↔ ∃ u v, qRel endS endT u v ∧ glue s t u = x ∧ glue s t v = y := by
  constructor
  · intro h
    obtain ⟨o, hs, ht⟩ := h
    exact ⟨endS o, endT o, quiver_token endS endT o, hs, ht⟩
  · intro h
    obtain ⟨u, v, ⟨o, hu, hv⟩, hx, hy⟩ := h
    rw [← hu] at hx
    rw [← hv] at hy
    exact ⟨o, hx, hy⟩

/-- Irreflexivity of a quiver relation says that the gluing never joins the two ends of
one occurrence. -/
theorem irrefl_iff_glue_separates {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, glue s t (endS o) ≠ glue s t (endT o) :=
  quiver_irrefl_iff s t

/-- The deck swap of the unshared ends. -/
def deck {Oc : Type} (p : Oc × Bool) : Oc × Bool := (p.1, !p.2)

theorem deck_invol {Oc : Type} (p : Oc × Bool) : deck (deck p) = p := by
  obtain ⟨o, c⟩ := p
  cases c <;> rfl

theorem deck_fpf {Oc : Type} (p : Oc × Bool) : deck p ≠ p := by
  obtain ⟨o, c⟩ := p
  intro e
  exact not_ne_self c (congrArg Prod.snd e)

/-- The relation of a half-occurrence structure: some half sits at `x` and its partner
at `y`. -/
def hRel {H V : Type} (i : H → H) (v : H → V) : V → V → Prop :=
  fun x y => ∃ h, v h = x ∧ v (i h) = y

/-- The involution law makes the half-occurrence relation symmetric. -/
theorem half_symm {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
    ∀ x y, hRel i v x y → hRel i v y x := by
  intro x y hxy
  obtain ⟨h, hx, hy⟩ := hxy
  refine ⟨i h, hy, ?_⟩
  rw [hinv]
  exact hx

/-- Hence no half-occurrence structure has a one-way pair. -/
theorem half_never_oneway {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
    ¬ ∃ a b, hRel i v a b ∧ ¬ hRel i v b a :=
  fun ⟨a, b, hab, hba⟩ => hba (half_symm i v hinv a b hab)

theorem half_irrefl_iff {H V : Type} (i : H → H) (v : H → V) :
    Irrefl (hRel i v) ↔ ∀ h, v h ≠ v (i h) :=
  ⟨fun hi h e => hi (v h) ⟨h, rfl, e.symm⟩,
    fun hn _ k => k.elim fun h hh => hn h (hh.1.trans hh.2.symm)⟩

/-- With the halves themselves as vertices, irreflexivity is fixed-point-freeness. -/
theorem half_self_irrefl_iff {H : Type} (i : H → H) :
    Irrefl (hRel i (fun h => h)) ↔ ∀ h, i h ≠ h :=
  ⟨fun hi h e => hi h ⟨h, rfl, e⟩, fun hn _ k => k.elim fun h hh => hn h (hh.2.trans hh.1.symm)⟩

/-- The half-occurrence setting with the halves as vertices, pointed at a token and its
partner. -/
def halfSetting (H : Type) (i : H → H) (h : H) : Setting where
  X := H
  r := hRel i (fun k => k)
  a := h
  b := i h
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- A fixed-point-free map and one token give reading A; the involution law is not used. -/
theorem half_a (H : Type) (i : H → H) (h : H) (hf : ∀ k, i k ≠ k) : A (halfSetting H i h) :=
  ⟨⟨h, rfl, rfl⟩, (half_self_irrefl_iff i).mpr hf⟩

/-- The involution law alone admits the identity, whose relation is reflexive. -/
theorem half_law_admits_reflexive {H : Type} :
    (∀ h : H, (fun k : H => k) ((fun k : H => k) h) = h) ∧
    ∀ x : H, hRel (fun k : H => k) (fun k : H => k) x x :=
  ⟨fun _ => rfl, fun x => ⟨x, rfl, rfl⟩⟩

/-- **The half-occurrence relation built from a quiver by the deck swap is the symmetric
closure of the quiver relation**: the involution is defined from the quiver, and the
orientation is what the passage forgets. -/
theorem half_of_quiver {Oc V : Type} (s t : Oc → V) (x y : V) :
    hRel deck (glue s t) x y ↔ qRel s t x y ∨ qRel s t y x := by
  constructor
  · intro h
    obtain ⟨⟨o, c⟩, hx, hy⟩ := h
    cases c with
    | false => exact Or.inl ⟨o, hx, hy⟩
    | true => exact Or.inr ⟨o, hy, hx⟩
  · intro h
    rcases h with ⟨o, hs, ht⟩ | ⟨o, hs, ht⟩
    · exact ⟨(o, false), hs, ht⟩
    · exact ⟨(o, true), ht, hs⟩

end WirPrimitiveChecks

section AxiomReport
open WirPrimitiveChecks
#print axioms boolComp_em
#print axioms boolComp_uniqueChoice
#print axioms boolComp_of_em_uniqueChoice
#print axioms boolComp_iff
#print axioms located_of_boolComp
#print axioms lvlR_edge
#print axioms lvlR_irrefl
#print axioms lvlR_read
#print axioms lvlS_read
#print axioms lvlR_cotrans
#print axioms encO_a
#print axioms encO_f
#print axioms encS_bs
#print axioms twoR_irrefl
#print axioms encTwo_bc
#print axioms cell_bc_bl_em
#print axioms char_of_located_lvlR
#print axioms char_of_located_lvlS
#print axioms cell_a_bl_iff
#print axioms cell_bs_bl_iff
#print axioms cell_bc_bl_iff
#print axioms cell_f_bl_iff
#print axioms open_cells_give_em
#print axioms edge_holds
#print axioms edge_least
#print axioms edge_irrefl_iff
#print axioms edge_oneway_iff
#print axioms irrefl_iff_no_loop_map
#print axioms pointing_of_single_edge
#print axioms edge_located_iff
#print axioms edge_located_schema_em
#print axioms rebuild_a_iff
#print axioms rebuild_o_iff
#print axioms imp_o_w
#print axioms imp_o_d
#print axioms o_excludes_bs
#print axioms oLoop_o
#print axioms oLoop_not_a
#print axioms d2_no_back
#print axioms d2Bare_o
#print axioms d2Merged_o
#print axioms s2_back
#print axioms nimp_o_a
#print axioms nimp_o_bs
#print axioms nimp_o_bc
#print axioms nimp_o_bl
#print axioms nimp_o_c
#print axioms nimp_o_e
#print axioms nimp_o_f
#print axioms nimp_w_o
#print axioms nimp_a_o
#print axioms nimp_bs_o
#print axioms nimp_bc_o
#print axioms nimp_bl_o
#print axioms nimp_c_o
#print axioms nimp_d_o
#print axioms nimp_e_o
#print axioms nimp_f_o
#print axioms k5_padoa
#print axioms k5_padoa_off_diagonal
#print axioms path_irrefl
#print axioms path_no_edge_from_two
#print axioms path_no_edge_into_zero
#print axioms k2_padoa
#print axioms uhom_ext
#print axioms not_ne_self
#print axioms no_initial_unordered
#print axioms uhom_ordered_of_oneway
#print axioms d2_initial_unordered_oneway
#print axioms quiver_token
#print axioms quiver_irrefl_iff
#print axioms own_ends_noloop
#print axioms own_ends_bit_readout
#print axioms own_ends_a_o
#print axioms quiver_is_glued
#print axioms irrefl_iff_glue_separates
#print axioms deck_invol
#print axioms deck_fpf
#print axioms half_symm
#print axioms half_never_oneway
#print axioms half_irrefl_iff
#print axioms half_self_irrefl_iff
#print axioms half_a
#print axioms half_law_admits_reflexive
#print axioms half_of_quiver
end AxiomReport
