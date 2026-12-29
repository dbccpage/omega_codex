import Aleph.«0.0.2.1.2.ApartnessSchemaPrices»

/-!
AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/NineReadings.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# NineReadings: nine readings of one primitive difference, implication matrix

Source: 19L57G1 @217130a61a1c591d42f746f7508ffa27b6f7b03b, files
`lean4/Derivation/PrimitiveCore.lean` (`Setting`, `W`, `A`, `Bs`, `Bc`, `Bl`, `C`,
`D`, `E`, `F`, `D_iff_ne`, `cotrans_auto_on_two`, the 17 `imp_<P>_<Q>`, the 51
`nimp_<P>_<Q>`, `open_cell_a_bl`, `open_cell_bs_bl`, `open_cell_bc_bl`,
`open_cell_f_bl`, `located_of_decidable`, `matrixCells`, `e_empty_iff_d`,
`prot_not_from_witness`, `ret_not_from_witness`) and
`lean4/Derivation/PrimDiff.lean` (`Irrefl`, `irrefl_witness_ne`,
`no_witness_on_subsingleton`, `factors_through_point_iff`, `Clos`, `Irred`,
`clos_empty_id`, `irred_empty_iff_ne`, `merger_erases`).  Reconstructed on Lean 4.33
core; the legacy `PrimDiff` module is not imported, the few notions it supplies are
rebuilt here.

Layer: formal distinction.  The module states which of nine candidate readings of a
"primitive difference" follow from which, over one common signature `Setting`
(carrier, asserted relation `r`, endpoints `a b`, retention store, protected-demand
store, admitted operation family).  It is not a structural obstruction, not an
operational specification and not a performed witnessing: it does not say which
reading is the right one, and it prices no observer.

Matrix.  The 72 ordered cells `(P, Q)`, `P ≠ Q`, of the nine readings are all
carried (`Reading`, `kind`, `cell_sound`): 17 cells are general implications over
every `Setting` (`imp_<p>_<q>`), 51 cells are concrete countermodels
(`nimp_<p>_<q>`) on a carrier `Fin 1`, `Fin 2` or `Fin 3`, and 4 cells are OPEN.
`kind` is the table of cell statuses; `cell_sound` is the Lean statement that each
table entry is backed by the corresponding theorem (an implication, a countermodel,
or, for an OPEN cell, the located-of-decidable fact below), and `kind_tally` states
the counts 9 / 17 / 51 / 4.  So the table is checked cell by cell, not typed in.
The countermodel relations are decidable tables on `Fin n`; irreflexivity,
symmetry, cotransitivity failure and endpoint (in)equality are settled by `decide`,
and the admitted-family (`E`) cells by the explicit merger.

OPEN, not refuted, not independent, not closed: the four cells `A -> Bl`,
`Bs -> Bl`, `Bc -> Bl`, `F -> Bl`.  `Bl` is `A` plus locatedness (a Boolean function
realizes `r`).  Every pointwise-decidable relation is located
(`located_of_decidable` of `WitnessedDifference.ApartnessSchemaPrices`, reused
here together with `Located` and `Cotrans`), so on a decidable relation `Bl` and
`A` coincide (`bl_iff_a_of_decidable`) and no decidable setting, in particular no
finite `Fin n` model with a decided relation, is a countermodel for any of the four
cells (`no_dec_cm_a_bl`, `no_dec_cm_bs_bl`, `no_dec_cm_bc_bl`, `no_dec_cm_f_bl`).
The four implications into `Bl` are not derived here.  `bl_iff_a_of_decidable`
and `no_dec_cm_*` show that no decidable setting is a countermodel.  No
countermodel can be exhibited in Lean at all, since each of the four implications
holds under excluded middle (a countermodel would refute excluded middle).  Their
status in core logic without excluded middle is left OPEN and is not settled by
this module.  The four cells are neither claimed as implications nor as
non-implications.  The other cells that target `Bl` (`W`, `C`, `D`, `E` into `Bl`)
are countermodels that fail on the `A` conjunct.

Omega counterparts.  Related declarations already in the repository are
`WitnessedDifference.PointedRelation.pointed_relation_independence` and
`pointed_relation_independence_fin` (pointed relation countermodels on `Fin 1`,
`Fin 2`), `WitnessedDifference.PrimitiveAdmissionFloor.no_cut_on_subsingleton`
and `endpoints_apart` (no exhibited cut on a subsingleton carrier), and
`PrimitiveDifference.irrefl_witness_ne` with `Irrefl`.  They are not imported:
this module needs `Irrefl`, `Irred` and the nine readings over one `Setting`
signature, which those modules do not state, so the few notions are restated
locally.  That the local notions agree with the counterparts is by inspection,
not by a checked theorem.

Provenance.  Following the legacy text closely: the `Setting` structure, the nine
reading definitions, the thirteen countermodel settings and their fact lemmas, the
names and statements of the 17 `imp_*` and 51 `nimp_*` cells, and the support
lemmas (`D_iff_ne`, `irrefl_witness_ne`, `clos_empty_id`, `irred_empty_iff_ne`,
`merger_erases`).  New or restated here: the checked table `Reading`, `holds`,
`Imp`, `Nimp`, `kind`, `CellSpec`, `cell_sound`, `kind_tally`; the `Fin n`
carriers with decided relations; `bl_iff_a_of_decidable` and the `no_dec_cm_*`
theorems; `cotrans_auto_on_two` on `Fin 2`; and the proof scripts of the `imp_*`
theorems.

Reused from wave 1 (`WitnessedDifference.ApartnessSchemaPrices`): `Located`,
`Cotrans`, `located_of_decidable`.  The wave-1 pricing theorems (cotransitivity
schema equivalent to the weak law of excluded middle, and so on) are not needed
and are not restated.

Admissions: `S0_lean_core_host`; the `Setting` signature (as in the source); the
chosen finite carriers `Fin 1`, `Fin 2`, `Fin 3` for countermodels; `DecidableEq`
only through `Fin`; locatedness stays separate data (a conjunct of `Bl`).  No
hypothesis of any theorem is an admitted principle.

Restated against the source: (1) carriers are `Fin 1`, `Fin 2`, `Fin 3` instead of
`Unit`, `Bool`, `Fin 3`; (2) the nine-reading table and its tally are carried as
`Reading`, `kind`, `cell_sound`, `kind_tally` in place of the string list
`matrixCells` and the string constants `open_cell_*` (the OPEN status is carried by
the theorems `no_dec_cm_*`, not by a string); (3) `f_ops_irrelevant` (`Iff.rfl`) is
left out as a bare unfolding, and `bool_class` (it needs the legacy two-element
classification) is not carried.

Minimum-size remark.  The source says the cotransitivity countermodels have
minimum carrier size three.  Task: a countermodel to an implication into `Bc` from
a reading that contains `A`; comparison class: settings whose carrier is `Fin n`
and whose relation is irreflexive; cost measure: `n`, the number of carrier points.
Carried here is only the relation-level part: `cotrans_auto_on_two` (every
irreflexive relation on `Fin 2` is cotransitive) and `no_witness_on_subsingleton`
(no asserted pair on a subsingleton carrier).  A bound over all settings of a
given size is not stated as a separate theorem.

Negative fixtures: the 51 countermodels are the fixtures for the implications that
fail; `d2_not_symm`, `tri_not_cotrans`, `triSym_not_cotrans` show the laws `Bs`,
`Bc` are not vacuous; `bl_nonvacuous` carries a located witness.
-/

set_option autoImplicit false

namespace WitnessedDifference.NineReadings

open WitnessedDifference.ApartnessSchemaPrices (Cotrans Located located_of_decidable)

/-! ## Signature and readings -/

/-- The common signature.  Fields: carrier `X`; asserted difference relation `r`;
designated endpoints `a`, `b`; retention store `ret`; protected-demand store
`prot`; admitted operation family `Ops`.  There is no observation field. -/
structure Setting where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  ret : X → X → Prop
  prot : X → X → Prop
  Ops : (X → X) → Prop

/-- Irreflexivity of a relation. -/
def Irrefl {α : Type} (r : α → α → Prop) : Prop := ∀ x, ¬ r x x

/-- Closure of an operation family under identity and composition. -/
inductive Clos {α : Type} (F : (α → α) → Prop) : (α → α) → Prop where
  | base {f : α → α} : F f → Clos F f
  | id : Clos F id
  | comp {f g : α → α} : Clos F f → Clos F g → Clos F (f ∘ g)

/-- Irreducibility of a pair under an admitted family: no admitted composite
identifies the pair. -/
def Irred {α : Type} (F : (α → α) → Prop) (a b : α) : Prop :=
  ∀ f, Clos F f → f a ≠ f b

/-- W, bare witnessed pair: the designated pair is asserted different.  No law. -/
def W (S : Setting) : Prop := S.r S.a S.b

/-- A, pointed witnessed irreflexive relation. -/
def A (S : Setting) : Prop := S.r S.a S.b ∧ Irrefl S.r

/-- Bs, the symmetric axis: `A` plus symmetry. -/
def Bs (S : Setting) : Prop := A S ∧ (∀ x y, S.r x y → S.r y x)

/-- Bc, the cotransitive axis: `A` plus cotransitivity. -/
def Bc (S : Setting) : Prop := A S ∧ Cotrans S.r

/-- Bl, the located axis: `A` plus locatedness. -/
def Bl (S : Setting) : Prop := A S ∧ Located S.r

/-- C, witnessed non-identification: the asserted fact plus the protected demand on
the designated pair.  No irreflexivity. -/
def C (S : Setting) : Prop := S.r S.a S.b ∧ S.prot S.a S.b

/-- D, non-factorization through the point: the selection of the endpoints does not
factor through the one-point carrier. -/
def D (S : Setting) : Prop :=
  ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.b

/-- E, irreducibility under the admitted family, evaluated at `S.Ops` as given. -/
def E (S : Setting) : Prop := Irred S.Ops S.a S.b

/-- F, protected retained primitive difference: `A` plus retention plus the
protected demand on the designated pair. -/
def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.prot S.a S.b

/-! ## Endpoint inequality, factorization, irreflexivity -/

/-- A selection of `a`, `b` factors through the one-point carrier iff `a = b`.
Hence non-factorization is metatheoretic inequality. -/
theorem factors_through_point_iff {α : Type} (a b : α) :
    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b := by
  constructor
  · intro ⟨p, h1, h2⟩
    exact h1.symm.trans h2
  · intro he
    exact ⟨fun _ => a, rfl, he ▸ rfl⟩

/-- Reading D is exactly endpoint inequality. -/
theorem D_iff_ne : ∀ S : Setting, D S ↔ S.a ≠ S.b := fun S =>
  ⟨fun hd he => hd ((factors_through_point_iff S.a S.b).mpr he),
   fun hne hex => hne ((factors_through_point_iff S.a S.b).mp hex)⟩

/-- An asserted pair of an irreflexive relation has distinct endpoints. -/
theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) : a ≠ b :=
  fun he => hi b (he ▸ h)

/-- No witnessed pair of an irreflexive relation lives on a subsingleton carrier. -/
theorem no_witness_on_subsingleton {α : Type} [Subsingleton α]
    {r : α → α → Prop} (hi : Irrefl r) (a b : α) : ¬ r a b :=
  fun h => irrefl_witness_ne hi h (Subsingleton.elim a b)

/-- On the two-point carrier `Fin 2` every irreflexive relation is cotransitive:
the endpoints of an asserted pair are distinct, and any third point equals one of
them. -/
theorem cotrans_auto_on_two (r : Fin 2 → Fin 2 → Prop) (hi : Irrefl r) :
    Cotrans r := by
  intro x y hxy z
  have hne : x ≠ y := irrefl_witness_ne hi hxy
  have h2 : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
  rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;>
    rcases h2 z with rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact Or.inr hxy
  · exact Or.inl hxy
  · exact Or.inl hxy
  · exact Or.inr hxy
  · exact absurd rfl hne
  · exact absurd rfl hne

/-! ## Located-of-decidable: why the four `Bl` cells stay OPEN -/

/-- On a decidable relation, `Bl` is exactly `A`: locatedness comes free
(`located_of_decidable`). -/
theorem bl_iff_a_of_decidable (S : Setting) [∀ x y, Decidable (S.r x y)] :
    Bl S ↔ A S :=
  ⟨fun h => h.1, fun h => ⟨h, located_of_decidable S.r⟩⟩

/-- OPEN cell A -> Bl: no setting with a decidable relation is a countermodel. -/
theorem no_dec_cm_a_bl :
    ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bl S := by
  rintro ⟨S, inst, hA, hn⟩
  exact hn ((bl_iff_a_of_decidable S).mpr hA)

/-- OPEN cell Bs -> Bl: no setting with a decidable relation is a countermodel. -/
theorem no_dec_cm_bs_bl :
    ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), Bs S ∧ ¬ Bl S := by
  rintro ⟨S, inst, hB, hn⟩
  exact hn ((bl_iff_a_of_decidable S).mpr hB.1)

/-- OPEN cell Bc -> Bl: no setting with a decidable relation is a countermodel. -/
theorem no_dec_cm_bc_bl :
    ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), Bc S ∧ ¬ Bl S := by
  rintro ⟨S, inst, hB, hn⟩
  exact hn ((bl_iff_a_of_decidable S).mpr hB.1)

/-- OPEN cell F -> Bl: no setting with a decidable relation is a countermodel. -/
theorem no_dec_cm_f_bl :
    ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), F S ∧ ¬ Bl S := by
  rintro ⟨S, inst, hF, hn⟩
  exact hn ((bl_iff_a_of_decidable S).mpr hF.1)

/-! ## Transport helpers -/

theorem not_bs_of_not_a {S : Setting} (h : ¬ A S) : ¬ Bs S := fun hb => h hb.1

theorem not_bc_of_not_a {S : Setting} (h : ¬ A S) : ¬ Bc S := fun hb => h hb.1

theorem not_bl_of_not_a {S : Setting} (h : ¬ A S) : ¬ Bl S := fun hb => h hb.1

theorem not_f_of_not_a {S : Setting} (h : ¬ A S) : ¬ F S := fun hf => h hf.1

/-! ## Irreducibility under an admitted family -/

/-- The closure of the empty family is extensionally the identity. -/
theorem clos_empty_id {α : Type} :
    ∀ f, Clos (fun _ : α → α => False) f → ∀ x, f x = x := by
  intro f hf
  induction hf with
  | base h => exact h.elim
  | id => intro _; rfl
  | comp _ _ ihf ihg =>
      intro x
      show _ = x
      rw [Function.comp_apply, ihg, ihf]

/-- Over the empty family, irreducibility is endpoint inequality. -/
theorem irred_empty_iff_ne {α : Type} (a b : α) :
    Irred (fun _ : α → α => False) a b ↔ a ≠ b := by
  constructor
  · intro h
    exact h id Clos.id
  · intro hne f hf he
    have ha := clos_empty_id f hf a
    have hb := clos_empty_id f hf b
    exact hne ((ha.symm.trans he).trans hb)

/-- One admitted constant merger erases every pair. -/
theorem merger_erases {α : Type} {F : (α → α) → Prop} {v : α}
    (hF : F (fun _ => v)) (a b : α) : ¬ Irred F a b :=
  fun h => h _ (Clos.base hF) rfl

/-! ## Decided relations on `Fin 2` and `Fin 3` -/

/-- The oriented edge `0 -> 1` on two points. -/
def d2r : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1

instance (x y : Fin 2) : Decidable (d2r x y) := by
  unfold d2r; infer_instance

/-- The symmetrized edge on two points. -/
def s2r : Fin 2 → Fin 2 → Prop := fun x y => d2r x y ∨ d2r y x

instance (x y : Fin 2) : Decidable (s2r x y) := by
  unfold s2r; infer_instance

/-- The oriented edge `0 -> 1` on three points. -/
def triR : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1

instance (x y : Fin 3) : Decidable (triR x y) := by
  unfold triR; infer_instance

/-- The symmetrized edge on three points. -/
def triSymR : Fin 3 → Fin 3 → Prop := fun x y => triR x y ∨ triR y x

instance (x y : Fin 3) : Decidable (triSymR x y) := by
  unfold triSymR; infer_instance

theorem d2_edge : d2r 0 1 := by decide

theorem d2_irrefl : Irrefl d2r := by unfold Irrefl; decide

/-- The oriented two-point edge is not symmetric. -/
theorem d2_not_symm : ¬ (∀ x y, d2r x y → d2r y x) := by decide

theorem s2_irrefl : Irrefl s2r := by unfold Irrefl; decide

theorem s2_symm : ∀ x y, s2r x y → s2r y x := by decide

theorem triR_edge : triR 0 1 := by decide

theorem triR_irrefl : Irrefl triR := by unfold Irrefl; decide

/-- Cotransitivity fails on the oriented three-point edge at the third point. -/
theorem tri_not_cotrans : ¬ Cotrans triR := by unfold Cotrans; decide

theorem triSym_edge : triSymR 0 1 := by decide

theorem triSym_irrefl : Irrefl triSymR := by unfold Irrefl; decide

theorem triSym_symm : ∀ x y, triSymR x y → triSymR y x := by decide

/-- Cotransitivity fails on the symmetrized three-point edge at the third point. -/
theorem triSym_not_cotrans : ¬ Cotrans triSymR := by unfold Cotrans; decide

/-! ## Thirteen concrete settings -/

/-- The constant map to `0` on two points, the one admitted merger. -/
def constZero : Fin 2 → Fin 2 := fun _ => 0

/-- With the merger admitted, the pair `(0, 1)` is not irreducible. -/
theorem merger_two : ¬ Irred (fun f : Fin 2 → Fin 2 => f = constZero) 0 1 :=
  merger_erases (F := fun f : Fin 2 → Fin 2 => f = constZero) (v := 0) rfl 0 1

/-- One-point self-difference, nothing protected, retained or admitted. -/
def unitBare : Setting where
  X := Fin 1
  r := fun _ _ => True
  a := 0
  b := 0
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- One-point self-difference with universal retention and protection. -/
def unitFull : Setting where
  X := Fin 1
  r := fun _ _ => True
  a := 0
  b := 0
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

/-- Oriented two-point difference, nothing else admitted. -/
def d2Bare : Setting where
  X := Fin 2
  r := d2r
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Oriented two-point difference with one admitted merger (constant map to `0`). -/
def d2Merged : Setting where
  X := Fin 2
  r := d2r
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun f => f = constZero

/-- Oriented two-point difference, retained and protected. -/
def d2Protected : Setting where
  X := Fin 2
  r := d2r
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

/-- Oriented two-point difference, retained and protected, one admitted merger. -/
def d2ProtectedMerged : Setting where
  X := Fin 2
  r := d2r
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun f => f = constZero

/-- Symmetric two-point difference, nothing else admitted. -/
def s2Bare : Setting where
  X := Fin 2
  r := s2r
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Symmetric two-point difference with one admitted merger. -/
def s2Merged : Setting where
  X := Fin 2
  r := s2r
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun f => f = constZero

/-- Three points, oriented edge `0 -> 1`, nothing else admitted. -/
def tri : Setting where
  X := Fin 3
  r := triR
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Three points, oriented edge, retained and protected. -/
def triProtected : Setting where
  X := Fin 3
  r := triR
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

/-- Three points, symmetrized edge, nothing else admitted. -/
def triSym : Setting where
  X := Fin 3
  r := triSymR
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Two points, distinct endpoints, empty relation, empty admitted family. -/
def boolEmpty : Setting where
  X := Fin 2
  r := fun _ _ => False
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Two points, distinct endpoints, empty relation, one admitted merger. -/
def boolEmptyMerged : Setting where
  X := Fin 2
  r := fun _ _ => False
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun f => f = constZero

/-! ## Model facts -/

theorem unitBare_w : W unitBare := True.intro

theorem unitBare_not_a : ¬ A unitBare :=
  fun h => h.2 (show Fin 1 from 0) True.intro

theorem unitBare_not_c : ¬ C unitBare := fun h => h.2

theorem unitBare_not_d : ¬ D unitBare :=
  fun h => (D_iff_ne unitBare).mp h rfl

theorem unitBare_not_e : ¬ E unitBare :=
  fun h => h id Clos.id rfl

theorem unitFull_c : C unitFull := ⟨True.intro, True.intro⟩

theorem unitFull_not_a : ¬ A unitFull :=
  fun h => h.2 (show Fin 1 from 0) True.intro

theorem unitFull_not_d : ¬ D unitFull :=
  fun h => (D_iff_ne unitFull).mp h rfl

theorem unitFull_not_e : ¬ E unitFull :=
  fun h => h id Clos.id rfl

theorem d2Bare_a : A d2Bare := ⟨d2_edge, d2_irrefl⟩

theorem d2Merged_a : A d2Merged := ⟨d2_edge, d2_irrefl⟩

theorem d2Protected_f : F d2Protected := ⟨⟨d2_edge, d2_irrefl⟩, True.intro, True.intro⟩

theorem d2ProtectedMerged_f : F d2ProtectedMerged :=
  ⟨⟨d2_edge, d2_irrefl⟩, True.intro, True.intro⟩

theorem d2Bare_not_bs : ¬ Bs d2Bare := fun h => d2_not_symm h.2

theorem d2Protected_not_bs : ¬ Bs d2Protected := fun h => d2_not_symm h.2

theorem d2Bare_bc : Bc d2Bare := ⟨d2Bare_a, cotrans_auto_on_two d2r d2_irrefl⟩

theorem d2Merged_bc : Bc d2Merged := ⟨d2Merged_a, cotrans_auto_on_two d2r d2_irrefl⟩

theorem d2Bare_bl : Bl d2Bare := ⟨d2Bare_a, located_of_decidable d2r⟩

theorem d2Merged_bl : Bl d2Merged := ⟨d2Merged_a, located_of_decidable d2r⟩

theorem d2Bare_not_c : ¬ C d2Bare := fun h => h.2

theorem d2Bare_not_f : ¬ F d2Bare := fun h => h.2.1

theorem d2Merged_not_e : ¬ E d2Merged :=
  merger_two

theorem d2ProtectedMerged_not_e : ¬ E d2ProtectedMerged :=
  merger_two

theorem s2Bare_bs : Bs s2Bare := ⟨⟨Or.inl d2_edge, s2_irrefl⟩, s2_symm⟩

theorem s2Merged_bs : Bs s2Merged := ⟨⟨Or.inl d2_edge, s2_irrefl⟩, s2_symm⟩

theorem s2Bare_not_c : ¬ C s2Bare := fun h => h.2

theorem s2Bare_not_f : ¬ F s2Bare := fun h => h.2.1

theorem s2Merged_not_e : ¬ E s2Merged :=
  merger_two

theorem tri_a : A tri := ⟨triR_edge, triR_irrefl⟩

theorem tri_bl : Bl tri := ⟨tri_a, located_of_decidable triR⟩

theorem tri_not_bc : ¬ Bc tri := fun h => tri_not_cotrans h.2

theorem triProtected_f : F triProtected :=
  ⟨⟨triR_edge, triR_irrefl⟩, True.intro, True.intro⟩

theorem triProtected_not_bc : ¬ Bc triProtected := fun h => tri_not_cotrans h.2

theorem triSym_bs : Bs triSym := ⟨⟨triSym_edge, triSym_irrefl⟩, triSym_symm⟩

theorem triSym_not_bc : ¬ Bc triSym := fun h => triSym_not_cotrans h.2

theorem boolEmpty_not_w : ¬ W boolEmpty := fun h => h

theorem boolEmpty_not_a : ¬ A boolEmpty := fun h => h.1

theorem boolEmpty_not_c : ¬ C boolEmpty := fun h => h.1

theorem boolEmpty_d : D boolEmpty :=
  (D_iff_ne boolEmpty).mpr (by show (0 : Fin 2) ≠ 1; decide)

theorem boolEmpty_e : E boolEmpty :=
  (irred_empty_iff_ne (0 : Fin 2) 1).mpr (by decide)

theorem boolEmptyMerged_d : D boolEmptyMerged :=
  (D_iff_ne boolEmptyMerged).mpr (by show (0 : Fin 2) ≠ 1; decide)

theorem boolEmptyMerged_not_e : ¬ E boolEmptyMerged :=
  merger_two

/-- The located reading is inhabited: `d2Bare` satisfies `Bl` with the locating
Boolean given by `decide`. -/
theorem bl_nonvacuous : ∃ S : Setting, Bl S := ⟨d2Bare, d2Bare_bl⟩

/-! ## The 17 implications (general over all settings) -/

theorem imp_a_w : ∀ S : Setting, A S → W S := by
  intro _ h
  exact h.1

theorem imp_a_d : ∀ S : Setting, A S → D S := fun S h =>
  (D_iff_ne S).mpr (irrefl_witness_ne h.2 h.1)

theorem imp_bs_w : ∀ S : Setting, Bs S → W S := by
  intro _ h
  exact h.1.1

theorem imp_bs_a : ∀ S : Setting, Bs S → A S := by
  intro _ h
  exact h.1

theorem imp_bs_d : ∀ S : Setting, Bs S → D S := by
  intro S h
  exact imp_a_d S h.1

theorem imp_bc_w : ∀ S : Setting, Bc S → W S := by
  intro _ h
  exact h.1.1

theorem imp_bc_a : ∀ S : Setting, Bc S → A S := by
  intro _ h
  exact h.1

theorem imp_bc_d : ∀ S : Setting, Bc S → D S := by
  intro S h
  exact imp_a_d S h.1

theorem imp_bl_w : ∀ S : Setting, Bl S → W S := by
  intro _ h
  exact h.1.1

theorem imp_bl_a : ∀ S : Setting, Bl S → A S := by
  intro _ h
  exact h.1

theorem imp_bl_d : ∀ S : Setting, Bl S → D S := by
  intro S h
  exact imp_a_d S h.1

theorem imp_c_w : ∀ S : Setting, C S → W S := by
  intro _ h
  exact h.1

/-- Irreducibility at the identity (in every closure) gives endpoint inequality. -/
theorem imp_e_d : ∀ S : Setting, E S → D S := fun S h =>
  (D_iff_ne S).mpr (h id Clos.id)

theorem imp_f_w : ∀ S : Setting, F S → W S := by
  intro _ h
  exact h.1.1

theorem imp_f_a : ∀ S : Setting, F S → A S := by
  intro _ h
  exact h.1

theorem imp_f_c : ∀ S : Setting, F S → C S := fun _ h => ⟨h.1.1, h.2.2⟩

theorem imp_f_d : ∀ S : Setting, F S → D S := by
  intro S h
  exact imp_a_d S h.1

/-! ## The 51 countermodels (each a concrete setting on `Fin 1`, `Fin 2`, `Fin 3`) -/

theorem nimp_w_a : ∃ S : Setting, W S ∧ ¬ A S :=
  ⟨unitBare, unitBare_w, unitBare_not_a⟩

theorem nimp_w_bs : ∃ S : Setting, W S ∧ ¬ Bs S :=
  ⟨unitBare, unitBare_w, not_bs_of_not_a unitBare_not_a⟩

theorem nimp_w_bc : ∃ S : Setting, W S ∧ ¬ Bc S :=
  ⟨unitBare, unitBare_w, not_bc_of_not_a unitBare_not_a⟩

theorem nimp_w_bl : ∃ S : Setting, W S ∧ ¬ Bl S :=
  ⟨unitBare, unitBare_w, not_bl_of_not_a unitBare_not_a⟩

theorem nimp_w_c : ∃ S : Setting, W S ∧ ¬ C S :=
  ⟨unitBare, unitBare_w, unitBare_not_c⟩

theorem nimp_w_d : ∃ S : Setting, W S ∧ ¬ D S :=
  ⟨unitBare, unitBare_w, unitBare_not_d⟩

theorem nimp_w_e : ∃ S : Setting, W S ∧ ¬ E S :=
  ⟨unitBare, unitBare_w, unitBare_not_e⟩

theorem nimp_w_f : ∃ S : Setting, W S ∧ ¬ F S :=
  ⟨unitBare, unitBare_w, not_f_of_not_a unitBare_not_a⟩

theorem nimp_a_bs : ∃ S : Setting, A S ∧ ¬ Bs S :=
  ⟨d2Bare, d2Bare_a, d2Bare_not_bs⟩

theorem nimp_a_bc : ∃ S : Setting, A S ∧ ¬ Bc S :=
  ⟨tri, tri_a, tri_not_bc⟩

theorem nimp_a_c : ∃ S : Setting, A S ∧ ¬ C S :=
  ⟨d2Bare, d2Bare_a, d2Bare_not_c⟩

theorem nimp_a_e : ∃ S : Setting, A S ∧ ¬ E S :=
  ⟨d2Merged, d2Merged_a, d2Merged_not_e⟩

theorem nimp_a_f : ∃ S : Setting, A S ∧ ¬ F S :=
  ⟨d2Bare, d2Bare_a, d2Bare_not_f⟩

theorem nimp_bs_bc : ∃ S : Setting, Bs S ∧ ¬ Bc S :=
  ⟨triSym, triSym_bs, triSym_not_bc⟩

theorem nimp_bs_c : ∃ S : Setting, Bs S ∧ ¬ C S :=
  ⟨s2Bare, s2Bare_bs, s2Bare_not_c⟩

theorem nimp_bs_e : ∃ S : Setting, Bs S ∧ ¬ E S :=
  ⟨s2Merged, s2Merged_bs, s2Merged_not_e⟩

theorem nimp_bs_f : ∃ S : Setting, Bs S ∧ ¬ F S :=
  ⟨s2Bare, s2Bare_bs, s2Bare_not_f⟩

theorem nimp_bc_bs : ∃ S : Setting, Bc S ∧ ¬ Bs S :=
  ⟨d2Bare, d2Bare_bc, d2Bare_not_bs⟩

theorem nimp_bc_c : ∃ S : Setting, Bc S ∧ ¬ C S :=
  ⟨d2Bare, d2Bare_bc, d2Bare_not_c⟩

theorem nimp_bc_e : ∃ S : Setting, Bc S ∧ ¬ E S :=
  ⟨d2Merged, d2Merged_bc, d2Merged_not_e⟩

theorem nimp_bc_f : ∃ S : Setting, Bc S ∧ ¬ F S :=
  ⟨d2Bare, d2Bare_bc, d2Bare_not_f⟩

theorem nimp_bl_bs : ∃ S : Setting, Bl S ∧ ¬ Bs S :=
  ⟨d2Bare, d2Bare_bl, d2Bare_not_bs⟩

theorem nimp_bl_bc : ∃ S : Setting, Bl S ∧ ¬ Bc S :=
  ⟨tri, tri_bl, tri_not_bc⟩

theorem nimp_bl_c : ∃ S : Setting, Bl S ∧ ¬ C S :=
  ⟨d2Bare, d2Bare_bl, d2Bare_not_c⟩

theorem nimp_bl_e : ∃ S : Setting, Bl S ∧ ¬ E S :=
  ⟨d2Merged, d2Merged_bl, d2Merged_not_e⟩

theorem nimp_bl_f : ∃ S : Setting, Bl S ∧ ¬ F S :=
  ⟨d2Bare, d2Bare_bl, d2Bare_not_f⟩

theorem nimp_c_a : ∃ S : Setting, C S ∧ ¬ A S :=
  ⟨unitFull, unitFull_c, unitFull_not_a⟩

theorem nimp_c_bs : ∃ S : Setting, C S ∧ ¬ Bs S :=
  ⟨unitFull, unitFull_c, not_bs_of_not_a unitFull_not_a⟩

theorem nimp_c_bc : ∃ S : Setting, C S ∧ ¬ Bc S :=
  ⟨unitFull, unitFull_c, not_bc_of_not_a unitFull_not_a⟩

theorem nimp_c_bl : ∃ S : Setting, C S ∧ ¬ Bl S :=
  ⟨unitFull, unitFull_c, not_bl_of_not_a unitFull_not_a⟩

theorem nimp_c_d : ∃ S : Setting, C S ∧ ¬ D S :=
  ⟨unitFull, unitFull_c, unitFull_not_d⟩

theorem nimp_c_e : ∃ S : Setting, C S ∧ ¬ E S :=
  ⟨unitFull, unitFull_c, unitFull_not_e⟩

theorem nimp_c_f : ∃ S : Setting, C S ∧ ¬ F S :=
  ⟨unitFull, unitFull_c, not_f_of_not_a unitFull_not_a⟩

theorem nimp_d_w : ∃ S : Setting, D S ∧ ¬ W S :=
  ⟨boolEmpty, boolEmpty_d, boolEmpty_not_w⟩

theorem nimp_d_a : ∃ S : Setting, D S ∧ ¬ A S :=
  ⟨boolEmpty, boolEmpty_d, boolEmpty_not_a⟩

theorem nimp_d_bs : ∃ S : Setting, D S ∧ ¬ Bs S :=
  ⟨boolEmpty, boolEmpty_d, not_bs_of_not_a boolEmpty_not_a⟩

theorem nimp_d_bc : ∃ S : Setting, D S ∧ ¬ Bc S :=
  ⟨boolEmpty, boolEmpty_d, not_bc_of_not_a boolEmpty_not_a⟩

theorem nimp_d_bl : ∃ S : Setting, D S ∧ ¬ Bl S :=
  ⟨boolEmpty, boolEmpty_d, not_bl_of_not_a boolEmpty_not_a⟩

theorem nimp_d_c : ∃ S : Setting, D S ∧ ¬ C S :=
  ⟨boolEmpty, boolEmpty_d, boolEmpty_not_c⟩

theorem nimp_d_e : ∃ S : Setting, D S ∧ ¬ E S :=
  ⟨boolEmptyMerged, boolEmptyMerged_d, boolEmptyMerged_not_e⟩

theorem nimp_d_f : ∃ S : Setting, D S ∧ ¬ F S :=
  ⟨boolEmpty, boolEmpty_d, not_f_of_not_a boolEmpty_not_a⟩

theorem nimp_e_w : ∃ S : Setting, E S ∧ ¬ W S :=
  ⟨boolEmpty, boolEmpty_e, boolEmpty_not_w⟩

theorem nimp_e_a : ∃ S : Setting, E S ∧ ¬ A S :=
  ⟨boolEmpty, boolEmpty_e, boolEmpty_not_a⟩

theorem nimp_e_bs : ∃ S : Setting, E S ∧ ¬ Bs S :=
  ⟨boolEmpty, boolEmpty_e, not_bs_of_not_a boolEmpty_not_a⟩

theorem nimp_e_bc : ∃ S : Setting, E S ∧ ¬ Bc S :=
  ⟨boolEmpty, boolEmpty_e, not_bc_of_not_a boolEmpty_not_a⟩

theorem nimp_e_bl : ∃ S : Setting, E S ∧ ¬ Bl S :=
  ⟨boolEmpty, boolEmpty_e, not_bl_of_not_a boolEmpty_not_a⟩

theorem nimp_e_c : ∃ S : Setting, E S ∧ ¬ C S :=
  ⟨boolEmpty, boolEmpty_e, boolEmpty_not_c⟩

theorem nimp_e_f : ∃ S : Setting, E S ∧ ¬ F S :=
  ⟨boolEmpty, boolEmpty_e, not_f_of_not_a boolEmpty_not_a⟩

theorem nimp_f_bs : ∃ S : Setting, F S ∧ ¬ Bs S :=
  ⟨d2Protected, d2Protected_f, d2Protected_not_bs⟩

theorem nimp_f_bc : ∃ S : Setting, F S ∧ ¬ Bc S :=
  ⟨triProtected, triProtected_f, triProtected_not_bc⟩

theorem nimp_f_e : ∃ S : Setting, F S ∧ ¬ E S :=
  ⟨d2ProtectedMerged, d2ProtectedMerged_f, d2ProtectedMerged_not_e⟩

/-! ## Scoped facts outside the 72 cells -/

/-- Over an empty admitted family, E coincides with D. -/
theorem e_empty_iff_d : ∀ S : Setting,
    S.Ops = (fun _ => False) → (E S ↔ D S) := by
  intro S h
  unfold E
  rw [h]
  exact (irred_empty_iff_ne S.a S.b).trans (D_iff_ne S).symm

/-- Protection is a demand, not a fact: an `A`-model with empty protected store. -/
theorem prot_not_from_witness : ∃ S : Setting, A S ∧ ¬ S.prot S.a S.b :=
  ⟨d2Bare, d2Bare_a, fun h => h⟩

/-- Retention is a demand, not a fact: an `A`-model with empty retention store. -/
theorem ret_not_from_witness : ∃ S : Setting, A S ∧ ¬ S.ret S.a S.b :=
  ⟨d2Bare, d2Bare_a, fun h => h⟩

/-! ## The matrix as a table checked cell by cell -/

/-- The nine readings. -/
inductive Reading where
  | w | a | bs | bc | bl | c | d | e | f
deriving DecidableEq

/-- All nine readings in source order. -/
def Reading.all : List Reading := [.w, .a, .bs, .bc, .bl, .c, .d, .e, .f]

/-- The predicate each reading names. -/
def holds : Reading → Setting → Prop
  | .w => W
  | .a => A
  | .bs => Bs
  | .bc => Bc
  | .bl => Bl
  | .c => C
  | .d => D
  | .e => E
  | .f => F

/-- Cell status: diagonal, implication, countermodel, or OPEN (located axis). -/
inductive Cell where
  | same | imp | counter | open_
deriving DecidableEq

/-- Implication from reading `p` to reading `q` over every setting. -/
def Imp (p q : Reading) : Prop := ∀ S : Setting, holds p S → holds q S

/-- A countermodel to `p -> q`: a setting satisfying `p` and failing `q`. -/
def Nimp (p q : Reading) : Prop := ∃ S : Setting, holds p S ∧ ¬ holds q S

/-- The status table of the 72 off-diagonal cells (and the diagonal). -/
def kind : Reading → Reading → Cell
  | .w, .w => .same
  | .w, .a => .counter
  | .w, .bs => .counter
  | .w, .bc => .counter
  | .w, .bl => .counter
  | .w, .c => .counter
  | .w, .d => .counter
  | .w, .e => .counter
  | .w, .f => .counter
  | .a, .w => .imp
  | .a, .a => .same
  | .a, .bs => .counter
  | .a, .bc => .counter
  | .a, .bl => .open_
  | .a, .c => .counter
  | .a, .d => .imp
  | .a, .e => .counter
  | .a, .f => .counter
  | .bs, .w => .imp
  | .bs, .a => .imp
  | .bs, .bs => .same
  | .bs, .bc => .counter
  | .bs, .bl => .open_
  | .bs, .c => .counter
  | .bs, .d => .imp
  | .bs, .e => .counter
  | .bs, .f => .counter
  | .bc, .w => .imp
  | .bc, .a => .imp
  | .bc, .bs => .counter
  | .bc, .bc => .same
  | .bc, .bl => .open_
  | .bc, .c => .counter
  | .bc, .d => .imp
  | .bc, .e => .counter
  | .bc, .f => .counter
  | .bl, .w => .imp
  | .bl, .a => .imp
  | .bl, .bs => .counter
  | .bl, .bc => .counter
  | .bl, .bl => .same
  | .bl, .c => .counter
  | .bl, .d => .imp
  | .bl, .e => .counter
  | .bl, .f => .counter
  | .c, .w => .imp
  | .c, .a => .counter
  | .c, .bs => .counter
  | .c, .bc => .counter
  | .c, .bl => .counter
  | .c, .c => .same
  | .c, .d => .counter
  | .c, .e => .counter
  | .c, .f => .counter
  | .d, .w => .counter
  | .d, .a => .counter
  | .d, .bs => .counter
  | .d, .bc => .counter
  | .d, .bl => .counter
  | .d, .c => .counter
  | .d, .d => .same
  | .d, .e => .counter
  | .d, .f => .counter
  | .e, .w => .counter
  | .e, .a => .counter
  | .e, .bs => .counter
  | .e, .bc => .counter
  | .e, .bl => .counter
  | .e, .c => .counter
  | .e, .d => .imp
  | .e, .e => .same
  | .e, .f => .counter
  | .f, .w => .imp
  | .f, .a => .imp
  | .f, .bs => .counter
  | .f, .bc => .counter
  | .f, .bl => .open_
  | .f, .c => .imp
  | .f, .d => .imp
  | .f, .e => .counter
  | .f, .f => .same

/-- What a table entry asserts.  An OPEN entry asserts only that the target is `Bl`
and that no setting with a decidable relation is a countermodel; it does not assert
an implication or a countermodel. -/
def CellSpec (p q : Reading) : Cell → Prop
  | .same => p = q
  | .imp => Imp p q
  | .counter => Nimp p q
  | .open_ => q = .bl ∧
      ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)),
        holds p S ∧ ¬ holds .bl S

/-- Every cell of the table is backed by its theorem: implications by `imp_<p>_<q>`,
countermodels by `nimp_<p>_<q>`, OPEN cells by `no_dec_cm_<p>_bl`. -/
theorem cell_sound : ∀ p q : Reading, CellSpec p q (kind p q)
  | .w, .w => rfl
  | .w, .a => nimp_w_a
  | .w, .bs => nimp_w_bs
  | .w, .bc => nimp_w_bc
  | .w, .bl => nimp_w_bl
  | .w, .c => nimp_w_c
  | .w, .d => nimp_w_d
  | .w, .e => nimp_w_e
  | .w, .f => nimp_w_f
  | .a, .w => imp_a_w
  | .a, .a => rfl
  | .a, .bs => nimp_a_bs
  | .a, .bc => nimp_a_bc
  | .a, .bl => ⟨rfl, no_dec_cm_a_bl⟩
  | .a, .c => nimp_a_c
  | .a, .d => imp_a_d
  | .a, .e => nimp_a_e
  | .a, .f => nimp_a_f
  | .bs, .w => imp_bs_w
  | .bs, .a => imp_bs_a
  | .bs, .bs => rfl
  | .bs, .bc => nimp_bs_bc
  | .bs, .bl => ⟨rfl, no_dec_cm_bs_bl⟩
  | .bs, .c => nimp_bs_c
  | .bs, .d => imp_bs_d
  | .bs, .e => nimp_bs_e
  | .bs, .f => nimp_bs_f
  | .bc, .w => imp_bc_w
  | .bc, .a => imp_bc_a
  | .bc, .bs => nimp_bc_bs
  | .bc, .bc => rfl
  | .bc, .bl => ⟨rfl, no_dec_cm_bc_bl⟩
  | .bc, .c => nimp_bc_c
  | .bc, .d => imp_bc_d
  | .bc, .e => nimp_bc_e
  | .bc, .f => nimp_bc_f
  | .bl, .w => imp_bl_w
  | .bl, .a => imp_bl_a
  | .bl, .bs => nimp_bl_bs
  | .bl, .bc => nimp_bl_bc
  | .bl, .bl => rfl
  | .bl, .c => nimp_bl_c
  | .bl, .d => imp_bl_d
  | .bl, .e => nimp_bl_e
  | .bl, .f => nimp_bl_f
  | .c, .w => imp_c_w
  | .c, .a => nimp_c_a
  | .c, .bs => nimp_c_bs
  | .c, .bc => nimp_c_bc
  | .c, .bl => nimp_c_bl
  | .c, .c => rfl
  | .c, .d => nimp_c_d
  | .c, .e => nimp_c_e
  | .c, .f => nimp_c_f
  | .d, .w => nimp_d_w
  | .d, .a => nimp_d_a
  | .d, .bs => nimp_d_bs
  | .d, .bc => nimp_d_bc
  | .d, .bl => nimp_d_bl
  | .d, .c => nimp_d_c
  | .d, .d => rfl
  | .d, .e => nimp_d_e
  | .d, .f => nimp_d_f
  | .e, .w => nimp_e_w
  | .e, .a => nimp_e_a
  | .e, .bs => nimp_e_bs
  | .e, .bc => nimp_e_bc
  | .e, .bl => nimp_e_bl
  | .e, .c => nimp_e_c
  | .e, .d => imp_e_d
  | .e, .e => rfl
  | .e, .f => nimp_e_f
  | .f, .w => imp_f_w
  | .f, .a => imp_f_a
  | .f, .bs => nimp_f_bs
  | .f, .bc => nimp_f_bc
  | .f, .bl => ⟨rfl, no_dec_cm_f_bl⟩
  | .f, .c => imp_f_c
  | .f, .d => imp_f_d
  | .f, .e => nimp_f_e
  | .f, .f => rfl

/-- Number of table entries with a given status. -/
def tally (k : Cell) : Nat :=
  ((Reading.all.flatMap fun p => Reading.all.map fun q => kind p q).filter
    fun c => decide (c = k)).length

/-- The table has 9 diagonal, 17 implication, 51 countermodel and 4 OPEN cells. -/
theorem kind_tally :
    tally .same = 9 ∧ tally .imp = 17 ∧ tally .counter = 51 ∧ tally .open_ = 4 := by
  decide

end WitnessedDifference.NineReadings

/-! ## Public theorem axiom census -/

#print axioms WitnessedDifference.NineReadings.D_iff_ne
#print axioms WitnessedDifference.NineReadings.bl_iff_a_of_decidable
#print axioms WitnessedDifference.NineReadings.bl_nonvacuous
#print axioms WitnessedDifference.NineReadings.boolEmptyMerged_d
#print axioms WitnessedDifference.NineReadings.boolEmptyMerged_not_e
#print axioms WitnessedDifference.NineReadings.boolEmpty_d
#print axioms WitnessedDifference.NineReadings.boolEmpty_e
#print axioms WitnessedDifference.NineReadings.boolEmpty_not_a
#print axioms WitnessedDifference.NineReadings.boolEmpty_not_c
#print axioms WitnessedDifference.NineReadings.boolEmpty_not_w
#print axioms WitnessedDifference.NineReadings.cell_sound
#print axioms WitnessedDifference.NineReadings.clos_empty_id
#print axioms WitnessedDifference.NineReadings.cotrans_auto_on_two
#print axioms WitnessedDifference.NineReadings.d2Bare_a
#print axioms WitnessedDifference.NineReadings.d2Bare_bc
#print axioms WitnessedDifference.NineReadings.d2Bare_bl
#print axioms WitnessedDifference.NineReadings.d2Bare_not_bs
#print axioms WitnessedDifference.NineReadings.d2Bare_not_c
#print axioms WitnessedDifference.NineReadings.d2Bare_not_f
#print axioms WitnessedDifference.NineReadings.d2Merged_a
#print axioms WitnessedDifference.NineReadings.d2Merged_bc
#print axioms WitnessedDifference.NineReadings.d2Merged_bl
#print axioms WitnessedDifference.NineReadings.d2Merged_not_e
#print axioms WitnessedDifference.NineReadings.d2ProtectedMerged_f
#print axioms WitnessedDifference.NineReadings.d2ProtectedMerged_not_e
#print axioms WitnessedDifference.NineReadings.d2Protected_f
#print axioms WitnessedDifference.NineReadings.d2Protected_not_bs
#print axioms WitnessedDifference.NineReadings.d2_edge
#print axioms WitnessedDifference.NineReadings.d2_irrefl
#print axioms WitnessedDifference.NineReadings.d2_not_symm
#print axioms WitnessedDifference.NineReadings.e_empty_iff_d
#print axioms WitnessedDifference.NineReadings.factors_through_point_iff
#print axioms WitnessedDifference.NineReadings.imp_a_d
#print axioms WitnessedDifference.NineReadings.imp_a_w
#print axioms WitnessedDifference.NineReadings.imp_bc_a
#print axioms WitnessedDifference.NineReadings.imp_bc_d
#print axioms WitnessedDifference.NineReadings.imp_bc_w
#print axioms WitnessedDifference.NineReadings.imp_bl_a
#print axioms WitnessedDifference.NineReadings.imp_bl_d
#print axioms WitnessedDifference.NineReadings.imp_bl_w
#print axioms WitnessedDifference.NineReadings.imp_bs_a
#print axioms WitnessedDifference.NineReadings.imp_bs_d
#print axioms WitnessedDifference.NineReadings.imp_bs_w
#print axioms WitnessedDifference.NineReadings.imp_c_w
#print axioms WitnessedDifference.NineReadings.imp_e_d
#print axioms WitnessedDifference.NineReadings.imp_f_a
#print axioms WitnessedDifference.NineReadings.imp_f_c
#print axioms WitnessedDifference.NineReadings.imp_f_d
#print axioms WitnessedDifference.NineReadings.imp_f_w
#print axioms WitnessedDifference.NineReadings.irred_empty_iff_ne
#print axioms WitnessedDifference.NineReadings.irrefl_witness_ne
#print axioms WitnessedDifference.NineReadings.kind_tally
#print axioms WitnessedDifference.NineReadings.merger_erases
#print axioms WitnessedDifference.NineReadings.merger_two
#print axioms WitnessedDifference.NineReadings.nimp_a_bc
#print axioms WitnessedDifference.NineReadings.nimp_a_bs
#print axioms WitnessedDifference.NineReadings.nimp_a_c
#print axioms WitnessedDifference.NineReadings.nimp_a_e
#print axioms WitnessedDifference.NineReadings.nimp_a_f
#print axioms WitnessedDifference.NineReadings.nimp_bc_bs
#print axioms WitnessedDifference.NineReadings.nimp_bc_c
#print axioms WitnessedDifference.NineReadings.nimp_bc_e
#print axioms WitnessedDifference.NineReadings.nimp_bc_f
#print axioms WitnessedDifference.NineReadings.nimp_bl_bc
#print axioms WitnessedDifference.NineReadings.nimp_bl_bs
#print axioms WitnessedDifference.NineReadings.nimp_bl_c
#print axioms WitnessedDifference.NineReadings.nimp_bl_e
#print axioms WitnessedDifference.NineReadings.nimp_bl_f
#print axioms WitnessedDifference.NineReadings.nimp_bs_bc
#print axioms WitnessedDifference.NineReadings.nimp_bs_c
#print axioms WitnessedDifference.NineReadings.nimp_bs_e
#print axioms WitnessedDifference.NineReadings.nimp_bs_f
#print axioms WitnessedDifference.NineReadings.nimp_c_a
#print axioms WitnessedDifference.NineReadings.nimp_c_bc
#print axioms WitnessedDifference.NineReadings.nimp_c_bl
#print axioms WitnessedDifference.NineReadings.nimp_c_bs
#print axioms WitnessedDifference.NineReadings.nimp_c_d
#print axioms WitnessedDifference.NineReadings.nimp_c_e
#print axioms WitnessedDifference.NineReadings.nimp_c_f
#print axioms WitnessedDifference.NineReadings.nimp_d_a
#print axioms WitnessedDifference.NineReadings.nimp_d_bc
#print axioms WitnessedDifference.NineReadings.nimp_d_bl
#print axioms WitnessedDifference.NineReadings.nimp_d_bs
#print axioms WitnessedDifference.NineReadings.nimp_d_c
#print axioms WitnessedDifference.NineReadings.nimp_d_e
#print axioms WitnessedDifference.NineReadings.nimp_d_f
#print axioms WitnessedDifference.NineReadings.nimp_d_w
#print axioms WitnessedDifference.NineReadings.nimp_e_a
#print axioms WitnessedDifference.NineReadings.nimp_e_bc
#print axioms WitnessedDifference.NineReadings.nimp_e_bl
#print axioms WitnessedDifference.NineReadings.nimp_e_bs
#print axioms WitnessedDifference.NineReadings.nimp_e_c
#print axioms WitnessedDifference.NineReadings.nimp_e_f
#print axioms WitnessedDifference.NineReadings.nimp_e_w
#print axioms WitnessedDifference.NineReadings.nimp_f_bc
#print axioms WitnessedDifference.NineReadings.nimp_f_bs
#print axioms WitnessedDifference.NineReadings.nimp_f_e
#print axioms WitnessedDifference.NineReadings.nimp_w_a
#print axioms WitnessedDifference.NineReadings.nimp_w_bc
#print axioms WitnessedDifference.NineReadings.nimp_w_bl
#print axioms WitnessedDifference.NineReadings.nimp_w_bs
#print axioms WitnessedDifference.NineReadings.nimp_w_c
#print axioms WitnessedDifference.NineReadings.nimp_w_d
#print axioms WitnessedDifference.NineReadings.nimp_w_e
#print axioms WitnessedDifference.NineReadings.nimp_w_f
#print axioms WitnessedDifference.NineReadings.no_dec_cm_a_bl
#print axioms WitnessedDifference.NineReadings.no_dec_cm_bc_bl
#print axioms WitnessedDifference.NineReadings.no_dec_cm_bs_bl
#print axioms WitnessedDifference.NineReadings.no_dec_cm_f_bl
#print axioms WitnessedDifference.NineReadings.no_witness_on_subsingleton
#print axioms WitnessedDifference.NineReadings.not_bc_of_not_a
#print axioms WitnessedDifference.NineReadings.not_bl_of_not_a
#print axioms WitnessedDifference.NineReadings.not_bs_of_not_a
#print axioms WitnessedDifference.NineReadings.not_f_of_not_a
#print axioms WitnessedDifference.NineReadings.prot_not_from_witness
#print axioms WitnessedDifference.NineReadings.ret_not_from_witness
#print axioms WitnessedDifference.NineReadings.s2Bare_bs
#print axioms WitnessedDifference.NineReadings.s2Bare_not_c
#print axioms WitnessedDifference.NineReadings.s2Bare_not_f
#print axioms WitnessedDifference.NineReadings.s2Merged_bs
#print axioms WitnessedDifference.NineReadings.s2Merged_not_e
#print axioms WitnessedDifference.NineReadings.s2_irrefl
#print axioms WitnessedDifference.NineReadings.s2_symm
#print axioms WitnessedDifference.NineReadings.triProtected_f
#print axioms WitnessedDifference.NineReadings.triProtected_not_bc
#print axioms WitnessedDifference.NineReadings.triR_edge
#print axioms WitnessedDifference.NineReadings.triR_irrefl
#print axioms WitnessedDifference.NineReadings.triSym_bs
#print axioms WitnessedDifference.NineReadings.triSym_edge
#print axioms WitnessedDifference.NineReadings.triSym_irrefl
#print axioms WitnessedDifference.NineReadings.triSym_not_bc
#print axioms WitnessedDifference.NineReadings.triSym_not_cotrans
#print axioms WitnessedDifference.NineReadings.triSym_symm
#print axioms WitnessedDifference.NineReadings.tri_a
#print axioms WitnessedDifference.NineReadings.tri_bl
#print axioms WitnessedDifference.NineReadings.tri_not_bc
#print axioms WitnessedDifference.NineReadings.tri_not_cotrans
#print axioms WitnessedDifference.NineReadings.unitBare_not_a
#print axioms WitnessedDifference.NineReadings.unitBare_not_c
#print axioms WitnessedDifference.NineReadings.unitBare_not_d
#print axioms WitnessedDifference.NineReadings.unitBare_not_e
#print axioms WitnessedDifference.NineReadings.unitBare_w
#print axioms WitnessedDifference.NineReadings.unitFull_c
#print axioms WitnessedDifference.NineReadings.unitFull_not_a
#print axioms WitnessedDifference.NineReadings.unitFull_not_d
#print axioms WitnessedDifference.NineReadings.unitFull_not_e
