/-!
# A coherent non-trivial associator over Z/2: the table `xyz`

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, paths (read with `git show` from the pinned
revision; they are outside the sparse checkout):
`pfp/infrastructure/tower_evidence/level_engine/v1/payload/associator_tables/lean/AssociatorTables.lean`
(declarations `at3`, `coherent`, `tables`, `bAt`, `isCoboundary`, `classExact`, `table_pos`,
`table_own_neg`, `table_near_class`, `table_mut`, `pos_coherent`, `pos_class_exact`,
`own_neg_coherent`, `own_neg_class_exact`, `near_class_coherent`, `near_class_class_exact`,
`mut_coherent`, `mut_class_exact`), the same folder's `RESTATEMENT.md`, and
`pfp/infrastructure/tower_research/level_engine/payload/associator_tables/spec.py`,
`RESTATEMENT.md`, `instance.json`, `expect.json`, `mutation.json` (functions `coherent`,
`is_coboundary`, `class_exact`; fixtures `pos`, `own_neg`, `near_class`, `mut`). This module
is a Lean 4.33 core-only reconstruction, not a copy.

Layer: structural obstruction. A skeletal monoidal table with objects Z/2 and self-maps Z/2
(trivial action) carries a rebracketing value at every triple. The value `xyz` satisfies
the five-term coherence (the two composites around the pentagon agree) at all 16
quadruples, yet no two-argument table `b` rebrackets it away: it is not the coboundary of
any `b`. It is not a monoidal-category library, not a general group-cohomology computation
and not a performed witnessing.

Content. Z/2 is `Bool` with `xor` as addition. A 3-table is `T3 := Bool → Bool → Bool → Bool`,
a 2-table `T2 := Bool → Bool → Bool`. `Coherent a` states the five-term identity
`a(w+x,y,z) + a(w,x,y+z) = a(x,y,z) + a(w,x+y,z) + a(w,x,y)` at every quadruple.
`cob b` is the coboundary `b(y,z) - b(x+y,z) + b(x,y+z) - b(x,y)` (signs vanish mod 2), and
`IsCoboundary a` states `a = cob b` for some `b`. Main statements:
`xyz_coherent` (the table `xyz` is coherent at all 16 quadruples, by `decide`);
`xyz_not_coboundary_exhaustive` (for every one of the 16 tables `ofVals p q r s`, `xyz` differs
from its coboundary, by `decide`, the legacy exhaustive search);
`xyz_not_coboundary` (for every `b : T2`, not only the 16 encoded ones, via `t2_eta`);
`cob_coherent` (every coboundary is coherent: `d ∘ d = 0` on Z/2 cochains, for every `b`);
`cob_inv` (the readout `inv a = a(1,1,1) + a(1,0,1)` vanishes on every coboundary);
`not_coboundary_of_inv` (any table with `inv a = 1` is no coboundary, structurally, without
search); `coherent_inv_zero_coboundary` (a coherent table with `inv a = 0` is a coboundary,
by `decide` over all 256 three-tables); `coherent_class_dichotomy` (every coherent table is
a coboundary or differs from `xyz` by one, so `xyz` is the only non-trivial class);
`xyz_shift_not_coboundary` (`xyz + cob b` is coherent and no coboundary, for every `b`).
Helpers: `t2_eta`, `t3_eta` (every table is an encoded one), `eq_of_pointwise`, `xor_five`
and `coherent_add` (coherence is additive), `inv_add` (the readout is additive),
`cob_coherent_vals`, `cob_inv_vals`, `coherent_inv_zero_vals` (the decided finite cores).

Admissions: `S0_lean_core_host`; the chosen carrier (Z/2 as `Bool` with `xor`, tables as
Bool-valued functions, the skeletal table with objects and self-maps both Z/2);
trivial action of objects on self-maps; supplied data (the table `xyz` and the legacy
fixture tables); `DecidableEq Bool` and decidability of Bool quantifiers; exhaustive
search over the 16 two-tables and the 256 three-tables by `decide`.

No minimum or lower bound is claimed.

Negative fixtures: `own_neg_not_coherent` (value one only at `(1,1,0)`: the composites
differ), `mut_not_coherent` (the legacy mutation: ones at `(1,1,0)` and `(1,1,1)`),
`own_neg_not_coboundary` (an incoherent table with `inv = 0` is no coboundary, so the
coherence hypothesis of `coherent_inv_zero_coboundary` is needed),
`coherent_add_needs_hyps` and `xor_five_needs_hyps` (the hypotheses of `coherent_add`
and `xor_five` are needed), `own_neg_dichotomy_fails` (neither `ownNeg` nor `ownNeg + xyz` is a coboundary, so the
coherence hypothesis of `coherent_class_dichotomy` is needed), `zero_is_coboundary`
(the zero table has `inv = 0` and is a coboundary, so the hypothesis of
`not_coboundary_of_inv` is needed), and `xyz_inv` with
`xyz_coherent_nontrivial` (the `inv` hypothesis of `coherent_inv_zero_coboundary` is
needed: `xyz` is coherent with `inv = 1` and no coboundary). The legacy near miss
`near_class` (claiming `xyz` is a coboundary) is the negation of `xyz_not_coboundary`.

Differences from the legacy: (1) the legacy encodes tables as row lists over `Nat` with
`find?` lookup and values mod `m`, with `n = m = 2` fixed in the fixtures; here the
carrier is `Bool` directly and only `n = m = 2` is carried; general cyclic `n, m` is not.
(2) The legacy `classExact` compares a claimed mark with a recomputed Bool; here the class
is a Prop (`IsCoboundary`) over all functions `b`, reduced to the 16 encoded tables by
`t2_eta`. (3) Added beyond the legacy: `cob_coherent`, the invariant `inv` with
`cob_inv` and `not_coboundary_of_inv`, the converse `coherent_inv_zero_coboundary`, and
the dichotomy, which together state that coherent tables modulo coboundaries form two
classes with `xyz` the non-trivial one (the finite content of H^3(Z/2; Z/2) = Z/2 for
cochains, stated only at this size). (4) Not carried: the relational clauses
`table_total`, `one_value`, `value_typed` and `well_formed` of `spec.py` (a function
carrier is total and single-valued by construction) and the near misses `near_gap`,
`near_two`, `near_stray`, which only test those clauses; the `ExactRat` import (unused
here). No relation to a monoidal-category library or to the simplicial pentachoron
module is claimed beyond the shared five-term shape.
-/

namespace WitnessedDifference.Z2Associator

/-- A three-argument table over Z/2 (a rebracketing value at every triple). -/
abbrev T3 := Bool → Bool → Bool → Bool

/-- A two-argument table over Z/2. -/
abbrev T2 := Bool → Bool → Bool

/-- Five-term coherence at one quadruple: the two composites around the pentagon agree,
`a(w+x,y,z) + a(w,x,y+z) = a(x,y,z) + a(w,x+y,z) + a(w,x,y)` in Z/2. -/
def CoherentAt (a : T3) (w x y z : Bool) : Prop :=
  (a (w ^^ x) y z ^^ a w x (y ^^ z)) = (a x y z ^^ a w (x ^^ y) z ^^ a w x y)

instance (a : T3) (w x y z : Bool) : Decidable (CoherentAt a w x y z) := by
  unfold CoherentAt; infer_instance

/-- Five-term coherence at all 16 quadruples. -/
def Coherent (a : T3) : Prop := ∀ w x y z : Bool, CoherentAt a w x y z

/-- The coboundary of a two-table: `b(y,z) - b(x+y,z) + b(x,y+z) - b(x,y)` (mod 2). -/
def cob (b : T2) : T3 := fun x y z => b y z ^^ b (x ^^ y) z ^^ b x (y ^^ z) ^^ b x y

/-- `a` is the coboundary of some two-argument table. -/
def IsCoboundary (a : T3) : Prop := ∃ b : T2, ∀ x y z : Bool, a x y z = cob b x y z

/-- The associator table `a(x,y,z) = xyz`: one only at `(1,1,1)`. -/
def xyz : T3 := fun x y z => x && y && z

/-- The two-table with values `p, q, r, s` at `(0,0), (0,1), (1,0), (1,1)`. -/
def ofVals (p q r s : Bool) : T2 := fun x y =>
  match x, y with
  | false, false => p
  | false, true => q
  | true, false => r
  | true, true => s

/-- The three-table with the listed values at `(0,0,0), (0,0,1), ..., (1,1,1)`. -/
def ofVals3 (v0 v1 v2 v3 v4 v5 v6 v7 : Bool) : T3 := fun x y z =>
  match x, y, z with
  | false, false, false => v0
  | false, false, true => v1
  | false, true, false => v2
  | false, true, true => v3
  | true, false, false => v4
  | true, false, true => v5
  | true, true, false => v6
  | true, true, true => v7

/-- Readout separating the two classes: `a(1,1,1) + a(1,0,1)`. -/
def inv (a : T3) : Bool := a true true true ^^ a true false true

/-- Every two-table is one of the 16 encoded tables. -/
theorem t2_eta (b : T2) :
    b = ofVals (b false false) (b false true) (b true false) (b true true) := by
  funext x y; cases x <;> cases y <;> rfl

/-- Every three-table is one of the 256 encoded tables. -/
theorem t3_eta (a : T3) :
    a = ofVals3 (a false false false) (a false false true) (a false true false)
      (a false true true) (a true false false) (a true false true) (a true true false)
      (a true true true) := by
  funext x y z; cases x <;> cases y <;> cases z <;> rfl

/-! ### The positive table -/

/-- The table `xyz` satisfies the five-term coherence at all 16 quadruples. -/
theorem xyz_coherent : Coherent xyz := by
  unfold Coherent; decide

/-- Exhaustive: for each of the 16 two-tables, `xyz` differs from its coboundary at some
triple. -/
theorem xyz_not_coboundary_exhaustive (p q r s : Bool) :
    ¬ ∀ x y z : Bool, xyz x y z = cob (ofVals p q r s) x y z := by
  revert p q r s; decide

/-- For every two-table `b`, `xyz` is not the coboundary of `b`. -/
theorem xyz_not_coboundary : ¬ IsCoboundary xyz := by
  intro ⟨b, hb⟩
  rw [t2_eta b] at hb
  exact xyz_not_coboundary_exhaustive _ _ _ _ hb

/-- The headline: `xyz` is coherent and not a coboundary. -/
theorem xyz_coherent_nontrivial : Coherent xyz ∧ ¬ IsCoboundary xyz :=
  ⟨xyz_coherent, xyz_not_coboundary⟩

/-! ### Structure: coboundaries, the invariant, and the two classes -/

theorem cob_coherent_vals (p q r s : Bool) : Coherent (cob (ofVals p q r s)) := by
  unfold Coherent; revert p q r s; decide

/-- Every coboundary is coherent (`d ∘ d = 0` on Z/2 cochains), for every two-table. -/
theorem cob_coherent (b : T2) : Coherent (cob b) := by
  rw [t2_eta b]; exact cob_coherent_vals _ _ _ _

theorem cob_inv_vals (p q r s : Bool) : inv (cob (ofVals p q r s)) = false := by
  revert p q r s; decide

/-- The readout `inv` vanishes on every coboundary. -/
theorem cob_inv (b : T2) : inv (cob b) = false := by
  rw [t2_eta b]; exact cob_inv_vals _ _ _ _

theorem eq_of_pointwise {a c : T3} (h : ∀ x y z : Bool, a x y z = c x y z) : a = c :=
  funext fun x => funext fun y => funext fun z => h x y z

/-- Any table with `inv a = 1` is no coboundary (no search over two-tables). -/
theorem not_coboundary_of_inv (a : T3) (h : inv a = true) : ¬ IsCoboundary a := by
  intro ⟨b, hb⟩
  rw [eq_of_pointwise hb, cob_inv] at h
  exact Bool.false_ne_true h

/-- Five-term coherence is additive at one quadruple, on the ten values involved. -/
theorem xor_five (A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 : Bool)
    (h1 : (A1 ^^ B1) = (C1 ^^ D1 ^^ E1)) (h2 : (A2 ^^ B2) = (C2 ^^ D2 ^^ E2)) :
    ((A1 ^^ A2) ^^ (B1 ^^ B2)) = ((C1 ^^ C2) ^^ (D1 ^^ D2) ^^ (E1 ^^ E2)) := by
  revert h1 h2; revert A1 B1 C1 D1 E1 A2 B2 C2 D2 E2; decide

/-- The sum of two coherent tables is coherent. -/
theorem coherent_add (a c : T3) (ha : Coherent a) (hc : Coherent c) :
    Coherent (fun x y z => a x y z ^^ c x y z) :=
  fun w x y z => xor_five _ _ _ _ _ _ _ _ _ _ (ha w x y z) (hc w x y z)

/-- The readout `inv` is additive. -/
theorem inv_add (a c : T3) :
    inv (fun x y z => a x y z ^^ c x y z) = (inv a ^^ inv c) := by
  show (a true true true ^^ c true true true ^^ (a true false true ^^ c true false true))
    = ((a true true true ^^ a true false true) ^^ (c true true true ^^ c true false true))
  cases a true true true <;> cases c true true true <;> cases a true false true <;>
    cases c true false true <;> rfl

theorem xyz_inv : inv xyz = true := by decide

theorem coherent_inv_zero_vals (v0 v1 v2 v3 v4 v5 v6 v7 : Bool) :
    Coherent (ofVals3 v0 v1 v2 v3 v4 v5 v6 v7) →
    inv (ofVals3 v0 v1 v2 v3 v4 v5 v6 v7) = false →
    ∃ p q r s : Bool, ∀ x y z : Bool,
      ofVals3 v0 v1 v2 v3 v4 v5 v6 v7 x y z = cob (ofVals p q r s) x y z := by
  unfold Coherent; revert v0 v1 v2 v3 v4 v5 v6 v7; decide

/-- A coherent table with `inv a = 0` is a coboundary (exhaustive over the 256 tables). -/
theorem coherent_inv_zero_coboundary (a : T3) (hc : Coherent a) (hi : inv a = false) :
    IsCoboundary a := by
  rw [t3_eta a] at hc hi ⊢
  obtain ⟨p, q, r, s, h⟩ := coherent_inv_zero_vals _ _ _ _ _ _ _ _ hc hi
  exact ⟨ofVals p q r s, h⟩

/-- Every coherent table is a coboundary, or `a + xyz` is a coboundary: the coherent
tables modulo coboundaries form two classes, with `xyz` the non-trivial one. -/
theorem coherent_class_dichotomy (a : T3) (hc : Coherent a) :
    IsCoboundary a ∨ IsCoboundary (fun x y z => a x y z ^^ xyz x y z) := by
  cases hi : inv a with
  | false => exact Or.inl (coherent_inv_zero_coboundary a hc hi)
  | true =>
    refine Or.inr (coherent_inv_zero_coboundary _ (coherent_add a xyz hc xyz_coherent) ?_)
    rw [inv_add, hi, xyz_inv]; rfl

/-- Shifting `xyz` by any coboundary keeps it coherent and non-trivial. -/
theorem xyz_shift_not_coboundary (b : T2) :
    Coherent (fun x y z => xyz x y z ^^ cob b x y z) ∧
    ¬ IsCoboundary (fun x y z => xyz x y z ^^ cob b x y z) := by
  refine ⟨coherent_add xyz (cob b) xyz_coherent (cob_coherent b), not_coboundary_of_inv _ ?_⟩
  rw [inv_add, xyz_inv, cob_inv]; rfl

/-! ### Legacy fixtures and negative fixtures -/

/-- Legacy `own_neg`: value one only at `(1,1,0)`. -/
def ownNeg : T3 := ofVals3 false false false false false false true false

/-- The zero table. -/
def zeroTable : T3 := fun _ _ _ => false

/-- Legacy mutation `mut`: values one at `(1,1,0)` and `(1,1,1)`. -/
def mutTable : T3 := ofVals3 false false false false false false true true

theorem own_neg_not_coherent : ¬ Coherent ownNeg := by
  unfold Coherent; decide

theorem mut_not_coherent : ¬ Coherent mutTable := by
  unfold Coherent; decide

/-- `ownNeg` has `inv = 0` and is no coboundary: coherence is needed in
`coherent_inv_zero_coboundary`. -/
theorem own_neg_not_coboundary : inv ownNeg = false ∧ ¬ IsCoboundary ownNeg :=
  ⟨by decide, fun ⟨b, hb⟩ => own_neg_not_coherent (by rw [eq_of_pointwise hb]; exact cob_coherent b)⟩

/-- `ownNeg` is no coboundary and neither is `ownNeg + xyz` (the legacy mutation table):
the coherence hypothesis of `coherent_class_dichotomy` is needed. -/
theorem own_neg_dichotomy_fails :
    ¬ IsCoboundary ownNeg ∧ ¬ IsCoboundary (fun x y z => ownNeg x y z ^^ xyz x y z) := by
  refine ⟨own_neg_not_coboundary.2, fun ⟨b, hb⟩ => mut_not_coherent ?_⟩
  have e : mutTable = (fun x y z => ownNeg x y z ^^ xyz x y z) :=
    eq_of_pointwise (by decide)
  rw [e, eq_of_pointwise hb]; exact cob_coherent b

/-- Each hypothesis of `xor_five` is needed. With only `A1` set, `h2` holds and the
conclusion fails (so `h1` is needed); with only `A2` set, `h1` holds and the conclusion
fails (so `h2` is needed). -/
theorem xor_five_needs_hyps :
    (false ^^ false) = (false ^^ false ^^ false) ∧
    ¬ (((true ^^ false) ^^ (false ^^ false)) =
      ((false ^^ false) ^^ (false ^^ false) ^^ (false ^^ false))) ∧
    ¬ (((false ^^ true) ^^ (false ^^ false)) =
      ((false ^^ false) ^^ (false ^^ false) ^^ (false ^^ false))) := by decide

/-- The zero table is coherent while `ownNeg + 0` and `0 + ownNeg` are not: with
`c = 0` the hypothesis `ha` is needed, with `a = 0` the hypothesis `hc` is needed. -/
theorem coherent_add_needs_hyps :
    Coherent zeroTable ∧ ¬ Coherent (fun x y z => ownNeg x y z ^^ zeroTable x y z) ∧
    ¬ Coherent (fun x y z => zeroTable x y z ^^ ownNeg x y z) := by
  unfold Coherent; decide

/-- The zero table has `inv = 0` and is a coboundary: the hypothesis of
`not_coboundary_of_inv` is needed. -/
theorem zero_is_coboundary : inv zeroTable = false ∧ IsCoboundary zeroTable :=
  ⟨by decide, ⟨fun _ _ => false, by decide⟩⟩

end WitnessedDifference.Z2Associator
