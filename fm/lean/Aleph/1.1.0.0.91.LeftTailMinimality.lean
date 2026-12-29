import Aleph.«0.0.2.5.5.Rebuild»
import Aleph.«0.0.2.5.1.ApartFirst»
import Aleph.«1.1.0.0.29.FirstThings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LeftTailMinimality.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# LeftTailMinimality: Stage 1 minimality of U0 inside pre-frozen class C_left_tail (DER-14100)

Layer: formal distinction throughout. No operational claim or physical reading is asserted.

Setting. Rung R1 of the Codex spine carries `U0` (`Aleph.Unpointed.Ends X` on `X : Type`) under
`S0_lean_core_host` and `U0_free_single_orbit`. Extending the `DER-804` yardstick
(`Aleph.Yardstick`), this module freezes an explicit finite R1 comparison class
`C_left_tail` (`LeftTailCandidate`) with syntactic field counts, two-ness rank, extra price
counts, and semantic interpretation obligations into `U0`, evaluating Candidates 1 through 5:

1. **Candidate 1 (`Type`-witnessed apartness without carrier `Eq`):**
   - `W0Prop X` plus `TypeTight` is mutually interpretable on `X` with `Ends X`
     (`u0_gives_w0Prop_and_tight`, `w0Prop_tight_gives_ends`, `w0Prop_iff_ends_with_tight`).
   - Explicit finite countermodels on `Tri` (size 3) and `Bool × Bool` (size 4) carry both
     `W0Prop` and `W0Type` while refuting `TypeTight` and `Nonempty (Ends X)`
     (`cand1_tri_countermodel`, `cand1_four_point_countermodel`).
   - `W0Type X` (`Type`-sum cotransitivity) induces an unchosen `Bool` readout `X → Bool`
     (`w0Type_induces_bool_readout`), so equipping every `p : U0` with `W0Type p.H` implies
     `UniqueChoiceBool` (`w0Type_on_u0_implies_uniqueChoiceBool`).
   - Any witnessed `TypeApart` pair still forces `a ≠ b` and embeds `Bool` in `S0_lean_core_host`
     (`typeApart_witness_forces_two`).

2. **Candidate 2 (Symmetric partner relation without function form):**
   - `Ends X` yields `RelPartner X` together with `PartnerUnique` and `FunctionalPartner`
     (`u0_gives_relPartner`), and adding `PartnerUnique` plus `FunctionalPartner` (or
     `[DecidableEq X]` with `PartnerUnique`) recovers `Nonempty (Ends X)`
     (`relPartner_func_gives_ends`, `relPartner_unique_decidable_gives_ends`).
   - Explicit finite countermodels `K_{1,2}` on `Tri` (size 3) and `K_{2,2}` on `Bool × Bool`
     (size 4) satisfy `RelPartner` while refuting `PartnerUnique` and `Nonempty (Ends X)`
     (`cand2_tri_star_countermodel`, `cand2_k22_countermodel`).

3. **Candidate 3 (Local two-place presentations over an index graph with link bijections):**
   - Constant bundles over `Unit` recover `Ends` on `GlobalSection` (`constBundle_sections_ends`).
   - On the 3-vertex cycle `Tri` with `Bool` fibres and link flips `(f0, f1, f2)`, global sections
     carry `Ends` iff the cycle parity `xor (xor f0 f1) f2` is `false`
     (`cycle3_sections_ends_iff_even_holonomy`).
   - The odd-holonomy twisted bundle `twistedCycle3Bundle` has locally valid `U0` fibres at every
     vertex and zero global sections (`cand3_twisted_cycle3_no_sections`).

4. **Candidate 4 (Inscription and bounded one-mark word rewriting over `Word1 := List Unit`):**
   - One mark `Unit` satisfies `AtMostOne Unit`, whereas `Word1` borrows two-ness from `List`'s
     two constructors (`unit_mark_atMostOne`, `word1_borrows_two`).
   - Restricting `[()] ↔ [(), ()]` to the invariant two-word subtype recovers `Ends`
     (`twoWord_orbit_gives_ends`), whereas unrestricted `Word1` admits zero `Ends` structures and
     exhibits fixed-point collapse, unbounded length growth, and leftover fixed words
     (`word1_has_no_ends`, `cand4_absorbing_not_free`, `cand4_growing_no_two_cover`,
     `cand4_full_swap_fixes_empty`).

5. **Candidate 5 (Master `C_left_tail` bill yardstick minimality of `U0`):**
   - `LeftTailCandidate` enumerates all 14 bills of `C_left_tail` across Candidates 1 through 5
     with `(twonessRank, extraPrice)` costs and three-way constructive `LeftTailVerdict`
     (`.refutedCountermodel`, `.requiresChoicePrice`, `.constructivelyInterprets`).
   - Uniform `Type`-valued reconstruction of `Ends` from `RelPartner + PartnerUnique` without
     `FunctionalPartner` or `DecidableEq` extracts `UniqueChoiceBool`
     (`partnerUnique_uniform_ends_implies_uniqueChoiceBool`).
   - Across all 13 definite-verdict bills (`c ≠ .cand2PartnerUnique`), `interpretsU0 c` matches
     `c.verdict = .constructivelyInterprets` (`interpretsU0_iff`); every constructively
     `U0`-interpreting bill has `twonessRank = 1`, and `extraPrice = 0` singles out `u0Floor` and
     `u0FieldEliminated` (`u0_minimal_in_c_left_tail`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.LeftTailMinimality

open Aleph.Unpointed (Ends U0 boolModel orient)
open Aleph.Unpointed.Presentations (free_single_orbit_is_involutive labelAt)
open Aleph.Unpointed.Rebuild (oriented_local_iff_decidable_eq per_object_orientation_iff_unique_choice_bool)
open Aleph.Yardstick (localBill)
open Aleph.PointedRelations (PtdRel)
open WitnessedDifference.ApartnessSchemaPrices (Tri)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)
open WitnessedDifference.TwonessSupply (Two AtMostOne two_iff_bool_embeds)

/-! ## Carrier cardinality obstructions for `Ends` -/

/-- Any carrier with three pairwise distinct points admits zero `Ends` structures. -/
theorem no_ends_of_three_distinct {X : Type} (x0 x1 x2 : X)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    ¬ Nonempty (Ends X) := by
  rintro ⟨e⟩
  obtain ⟨a, cover⟩ := e.oneOrbit
  rcases cover x0 with c0 | c0 <;> rcases cover x1 with c1 | c1 <;> rcases cover x2 with c2 | c2
  · exact h01 (c0.trans c1.symm)
  · exact h01 (c0.trans c1.symm)
  · exact h02 (c0.trans c2.symm)
  · exact h12 (c1.trans c2.symm)
  · exact h12 (c1.trans c2.symm)
  · exact h02 (c0.trans c2.symm)
  · exact h01 (c0.trans c1.symm)
  · exact h01 (c0.trans c1.symm)

theorem unit_has_no_ends : ¬ Nonempty (Ends Unit) := by
  rintro ⟨e⟩
  exact e.free () rfl

theorem tri_has_no_ends : ¬ Nonempty (Ends Tri) :=
  no_ends_of_three_distinct .t0 .t1 .t2 (by decide) (by decide) (by decide)

theorem boolProd_has_no_ends : ¬ Nonempty (Ends (Bool × Bool)) :=
  no_ends_of_three_distinct (false, false) (false, true) (true, false)
    (by decide) (by decide) (by decide)

theorem ends_forces_two {X : Type} (e : Ends X) : Two X := by
  obtain ⟨a, _⟩ := e.oneOrbit
  exact ⟨a, e.swap a, (e.free a).symm⟩

/-! ## Candidate 1: `Type`-witnessed apartness without carrier `Eq` in structure fields -/

/-- `Type`-valued apartness signature with zero occurrences of carrier `Eq` in its fields. -/
structure TypeApart (X : Type) where
  Apart : X → X → Type
  irrefl : ∀ x : X, Apart x x → Empty
  symm : ∀ x y : X, Apart x y → Apart y x

def TypeSame {X : Type} (S : TypeApart X) (x y : X) : Prop :=
  S.Apart x y → False

def TypeTight {X : Type} (S : TypeApart X) : Prop :=
  ∀ x y : X, TypeSame S x y → x = y

/-- Propositional single-orbit extension of `TypeApart`, omitting carrier `Eq` in its fields. -/
structure W0Prop (X : Type) extends TypeApart X where
  swap : X → X
  apartSwap : ∀ x : X, Apart x (swap x)
  returnSame : ∀ x : X, TypeSame toTypeApart (swap (swap x)) x
  oneOrbit : ∃ a : X, ∀ x : X, TypeSame toTypeApart x a ∨ TypeSame toTypeApart x (swap a)

/-- `Type`-cotransitive two-fibre presentation over `TypeApart`, omitting carrier `Eq`. -/
structure W0Type (X : Type) extends TypeApart X where
  a : X
  b : X
  w : Apart a b
  cotrans : ∀ x y : X, Apart x y → ∀ z : X, Sum (Apart x z) (Apart z y)
  twoFibre : ∀ z : X, Apart a z → Apart z b → Empty

/-- Any witnessed `TypeApart` pair still yields `a ≠ b` and embeds `Bool` in `S0_lean_core_host`. -/
theorem typeApart_witness_forces_two {X : Type} (S : TypeApart X) (a b : X) (w : S.Apart a b) :
    a ≠ b ∧ Two X ∧ (∃ emb : Bool → X, ∀ u v, emb u = emb v → u = v) := by
  have hne : a ≠ b := fun h => Empty.elim (S.irrefl a (h ▸ w))
  have htwo : Two X := ⟨a, b, hne⟩
  exact ⟨hne, htwo, (two_iff_bool_embeds X).mp htwo⟩

/-- Every `Ends X` model yields `W0Prop X` together with `TypeTight`. -/
theorem u0_gives_w0Prop_and_tight {X : Type} (e : Ends X) :
    ∃ W : W0Prop X, TypeTight W.toTypeApart := by
  have coverAll : ∀ x y : X, y = x ∨ y = e.swap x := by
    intro x y
    obtain ⟨a, ha⟩ := e.oneOrbit
    rcases ha x with hx | hx
    · rw [hx]; exact ha y
    · rw [hx, e.invol]; exact (ha y).symm
  let S : TypeApart X :=
    { Apart := fun x y => PLift (y = e.swap x)
      irrefl := fun x h => Empty.elim (False.elim (e.free x h.down.symm))
      symm := fun x _ h => PLift.up (by rw [h.down, e.invol]) }
  obtain ⟨a, ha⟩ := e.oneOrbit
  refine ⟨{
    toTypeApart := S
    swap := e.swap
    apartSwap := fun _ => PLift.up rfl
    returnSame := fun x (h : PLift (x = e.swap (e.swap (e.swap x)))) => by
      have hd := h.down
      rw [e.invol] at hd
      exact e.free x hd.symm
    oneOrbit := ⟨a, fun x => (ha x).imp
      (fun hx (h : PLift (a = e.swap x)) => by
        have hd := h.down
        rw [hx] at hd
        exact e.free a hd.symm)
      (fun hx (h : PLift (e.swap a = e.swap x)) => by
        have hd := h.down
        rw [hx] at hd
        exact e.free (e.swap a) hd.symm)⟩
  }, ?_⟩
  intro x y hsame
  rcases coverAll x y with h | h
  · exact h.symm
  · exact False.elim (hsame (PLift.up h))

/-- Adding `TypeTight` to `W0Prop X` rebuilds `Ends X`. -/
theorem w0Prop_tight_gives_ends {X : Type} (W : W0Prop X) (tight : TypeTight W.toTypeApart) :
    Nonempty (Ends X) := by
  refine ⟨{
    swap := W.swap
    invol := fun x => tight _ _ (W.returnSame x)
    free := fun x h => by
      have hw : W.Apart x (W.swap x) := W.apartSwap x
      rw [h] at hw
      exact Empty.elim (W.irrefl x hw)
    oneOrbit := by
      obtain ⟨a, ha⟩ := W.oneOrbit
      exact ⟨a, fun x => (ha x).imp (tight x a) (tight x (W.swap a))⟩
  }⟩

/-- Exact same-carrier decomposition: `Ends X` is `W0Prop X` plus `TypeTight`. -/
theorem w0Prop_iff_ends_with_tight (X : Type) :
    Nonempty (Ends X) ↔ ∃ W : W0Prop X, TypeTight W.toTypeApart :=
  ⟨fun ⟨e⟩ => u0_gives_w0Prop_and_tight e, fun ⟨W, t⟩ => w0Prop_tight_gives_ends W t⟩

/-- Fibre tag on `Tri` grouping `t0` and `t2` into `false` and `t1` into `true`. -/
def triSide : Tri → Bool
  | .t0 => false
  | .t1 => true
  | .t2 => false

def triSwap : Tri → Tri
  | .t0 => .t1
  | .t1 => .t0
  | .t2 => .t1

def triTypeApart : TypeApart Tri where
  Apart x y := PLift (triSide x ≠ triSide y)
  irrefl _ h := False.elim (h.down rfl)
  symm _ _ h := PLift.up h.down.symm

def triW0Prop : W0Prop Tri where
  toTypeApart := triTypeApart
  swap := triSwap
  apartSwap x := PLift.up (by cases x <;> decide)
  returnSame x := fun (h : PLift (triSide (triSwap (triSwap x)) ≠ triSide x)) => by
    cases x <;> exact h.down rfl
  oneOrbit := ⟨.t0, fun x => by
    cases x
    · exact Or.inl fun (h : PLift (triSide .t0 ≠ triSide .t0)) => h.down rfl
    · exact Or.inr fun (h : PLift (triSide .t1 ≠ triSide (triSwap .t0))) => h.down rfl
    · exact Or.inl fun (h : PLift (triSide .t2 ≠ triSide .t0)) => h.down rfl⟩

def triW0Type : W0Type Tri where
  toTypeApart := triTypeApart
  a := .t0
  b := .t1
  w := PLift.up (by decide)
  cotrans x y h z := by
    have hxy := h.down
    cases hz : (triSide x == triSide z)
    · have hne : triSide x ≠ triSide z := fun eq => by
        rw [eq] at hz; simp at hz
      exact .inl (PLift.up hne)
    · have heq : triSide x = triSide z := of_decide_eq_true hz
      exact .inr (PLift.up (fun eq => hxy (heq.trans eq)))
  twoFibre z ha hb := by
    cases z
    · exact False.elim (ha.down rfl)
    · exact False.elim (hb.down rfl)
    · exact False.elim (ha.down rfl)

/-- Size-3 countermodel: `Tri` carries both `W0Prop` and `W0Type`, yet fails `TypeTight` and `Ends`. -/
theorem cand1_tri_countermodel :
    Nonempty (W0Prop Tri) ∧ Nonempty (W0Type Tri) ∧
      ¬ TypeTight triTypeApart ∧ ¬ Nonempty (Ends Tri) := by
  refine ⟨⟨triW0Prop⟩, ⟨triW0Type⟩, ?_, tri_has_no_ends⟩
  intro tight
  have heq : Tri.t0 = Tri.t2 :=
    tight .t0 .t2 (fun (h : PLift (triSide .t0 ≠ triSide .t2)) => h.down rfl)
  cases heq

def fourTypeApart : TypeApart (Bool × Bool) where
  Apart x y := PLift (x.1 ≠ y.1)
  irrefl _ h := False.elim (h.down rfl)
  symm _ _ h := PLift.up h.down.symm

def fourW0Prop : W0Prop (Bool × Bool) where
  toTypeApart := fourTypeApart
  swap x := (!x.1, x.2)
  apartSwap x := PLift.up (by
    change x.1 ≠ !x.1
    cases x.1 <;> decide)
  returnSame x := fun (h : PLift ((!(!x.1)) ≠ x.1)) =>
    h.down (Bool.not_not x.1)
  oneOrbit := ⟨(false, false), fun x => by
    cases hb : x.1
    · exact Or.inl fun (h : PLift (x.1 ≠ false)) => h.down hb
    · exact Or.inr fun (h : PLift (x.1 ≠ true)) => h.down hb⟩

def fourW0Type : W0Type (Bool × Bool) where
  toTypeApart := fourTypeApart
  a := (false, false)
  b := (true, false)
  w := PLift.up (by decide)
  cotrans x y h z := by
    have hxy := h.down
    cases hz : (x.1 == z.1)
    · exact .inl (PLift.up (fun eq => by rw [eq] at hz; simp at hz))
    · have heq : x.1 = z.1 := of_decide_eq_true hz
      exact .inr (PLift.up (fun eq => hxy (heq.trans eq)))
  twoFibre z ha hb := by
    cases hz : z.1
    · exact False.elim (ha.down hz.symm)
    · exact False.elim (hb.down hz)

/-- Size-4 countermodel: `Bool × Bool` carries both `W0Prop` and `W0Type`, yet fails `TypeTight` and `Ends`. -/
theorem cand1_four_point_countermodel :
    Nonempty (W0Prop (Bool × Bool)) ∧ Nonempty (W0Type (Bool × Bool)) ∧
      ¬ TypeTight fourTypeApart ∧ ¬ Nonempty (Ends (Bool × Bool)) := by
  refine ⟨⟨fourW0Prop⟩, ⟨fourW0Type⟩, ?_, boolProd_has_no_ends⟩
  intro tight
  have heq := tight (false, false) (false, true)
    (fun (h : PLift (false ≠ false)) => h.down rfl)
  exact Bool.noConfusion (congrArg Prod.snd heq)

/-- Choice-free `Bool` readout induced in `Type` by `W0Type`'s `Sum`-valued cotransitivity. -/
def w0TypeReadout {X : Type} (W : W0Type X) (x : X) : Bool :=
  match W.cotrans W.a W.b W.w x with
  | .inl _ => true
  | .inr _ => false

theorem w0Type_induces_bool_readout {X : Type} (W : W0Type X) :
    w0TypeReadout W W.a = false ∧ w0TypeReadout W W.b = true := by
  constructor
  · unfold w0TypeReadout
    cases h : W.cotrans W.a W.b W.w W.a with
    | inl ha => exact Empty.elim (W.irrefl W.a ha)
    | inr _ => rfl
  · unfold w0TypeReadout
    cases h : W.cotrans W.a W.b W.w W.b with
    | inl _ => rfl
    | inr hb => exact Empty.elim (W.irrefl W.b hb)

/-- Equipping every `p : U0` with a `W0Type p.H` structure extracts `UniqueChoiceBool`. -/
theorem w0Type_on_u0_implies_uniqueChoiceBool
    (h : ∀ p : U0, Nonempty (W0Type p.H)) : UniqueChoiceBool := by
  apply per_object_orientation_iff_unique_choice_bool.mp
  intro p
  obtain ⟨W⟩ := h p
  obtain ⟨c, _⟩ := p.ends.oneOrbit
  have hcover : ∀ x : p.H, x = c ∨ x = p.ends.swap c := (labelAt p.ends c).covers
  let r : p.H → Bool := w0TypeReadout W
  have ⟨hra, hrb⟩ := w0Type_induces_bool_readout W
  have hdiff : r c ≠ r (p.ends.swap c) := by
    intro heq
    have hconst : ∀ x : p.H, r x = r c := by
      intro x
      rcases hcover x with hx | hx
      · exact congrArg r hx
      · exact (congrArg r hx).trans heq.symm
    have hab : w0TypeReadout W W.a = w0TypeReadout W W.b :=
      (hconst W.a).trans (hconst W.b).symm
    rw [hra, hrb] at hab
    exact Bool.noConfusion hab
  have hinj : ∀ x y : p.H, r x = r y → x = y := by
    intro x y hxy
    rcases hcover x with hx | hx <;> rcases hcover y with hy | hy
    · exact hx.trans hy.symm
    · exfalso
      apply hdiff
      calc r c = r x := (congrArg r hx).symm
        _ = r y := hxy
        _ = r (p.ends.swap c) := congrArg r hy
    · exfalso
      apply hdiff
      have hsym : r (p.ends.swap c) = r c :=
        calc r (p.ends.swap c) = r x := (congrArg r hx).symm
          _ = r y := hxy
          _ = r c := congrArg r hy
      exact hsym.symm
    · exact hx.trans hy.symm
  have hdec : DecidableEq p.H := fun x y =>
    if hr : r x = r y then isTrue (hinj x y hr)
    else isFalse (fun eq => hr (congrArg r eq))
  exact ⟨c, (oriented_local_iff_decidable_eq p c).mpr ⟨hdec⟩⟩

/-! ## Candidate 2: Symmetric partner relation without function form -/

/-- Relation-first symmetric irreflexive total partner structure with diameter-2 orbit coverage. -/
structure RelPartner (X : Type) where
  partner : X → X → Prop
  irrefl : ∀ x : X, ¬ partner x x
  symm : ∀ x y : X, partner x y → partner y x
  total : ∀ x : X, ∃ y : X, partner x y
  orbitCover : ∃ a : X, ∀ x : X, x = a ∨ partner a x ∨ ∃ y : X, partner a y ∧ partner y x

def PartnerUnique {X : Type} (R : RelPartner X) : Prop :=
  ∀ x y z : X, R.partner x y → R.partner x z → y = z

def FunctionalPartner {X : Type} (R : RelPartner X) : Type :=
  { swap : X → X // ∀ x : X, R.partner x (swap x) }

/-- Every `RelPartner X` forces `Two X`. -/
theorem relPartner_forces_two {X : Type} (R : RelPartner X) : Two X := by
  obtain ⟨a, _⟩ := R.orbitCover
  obtain ⟨b, hab⟩ := R.total a
  exact ⟨a, b, fun eq => R.irrefl a (eq ▸ hab)⟩

/-- Every `Ends X` induces `RelPartner X` together with `PartnerUnique` and `FunctionalPartner`. -/
theorem u0_gives_relPartner {X : Type} (e : Ends X) :
    ∃ R : RelPartner X, PartnerUnique R ∧ Nonempty (FunctionalPartner R) := by
  obtain ⟨a, cover⟩ := e.oneOrbit
  let R : RelPartner X :=
    { partner := fun x y => y = e.swap x
      irrefl := fun x h => e.free x h.symm
      symm := fun x _ h => by rw [h, e.invol]
      total := fun x => ⟨e.swap x, rfl⟩
      orbitCover := ⟨a, fun x => (cover x).imp_right Or.inl⟩ }
  refine ⟨R, ?_, ⟨⟨e.swap, fun _ => rfl⟩⟩⟩
  intro x y z hy hz
  exact hy.trans hz.symm

/-- Adding `PartnerUnique` collapses two-hop partner paths to one-step coverage of two points. -/
theorem relPartner_unique_two_point {X : Type} (R : RelPartner X) (hu : PartnerUnique R) :
    WitnessedDifference.FirstThings.TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := R.orbitCover
  obtain ⟨b, hab⟩ := R.total a
  refine ⟨a, b, fun eq => R.irrefl a (eq ▸ hab), ?_⟩
  intro x
  rcases cover x with h0 | h1 | ⟨y, hay, hyx⟩
  · exact Or.inl h0
  · exact Or.inr (hu a x b h1 hab)
  · exact Or.inl (hu y x a hyx (R.symm a y hay))

/-- `RelPartner X` plus `PartnerUnique` plus a `FunctionalPartner` selector rebuilds `Ends X`. -/
theorem relPartner_func_gives_ends {X : Type} (R : RelPartner X)
    (hu : PartnerUnique R) (fp : FunctionalPartner R) : Nonempty (Ends X) := by
  obtain ⟨a, b, _, cover⟩ := relPartner_unique_two_point R hu
  obtain ⟨y0, hy0⟩ := R.total a
  have hfree : ∀ x : X, fp.val x ≠ x := fun x eq => by
    have hp : R.partner x (fp.val x) := fp.property x
    rw [eq] at hp
    exact R.irrefl x hp
  have hba : b = fp.val a := by
    have hab : R.partner a b := by
      rcases cover y0 with hy | hy
      · exact False.elim (R.irrefl a (hy ▸ hy0))
      · exact hy ▸ hy0
    exact hu a b (fp.val a) hab (fp.property a)
  have horbit : ∃ c : X, ∀ x : X, x = c ∨ x = fp.val c :=
    ⟨a, fun x => (cover x).imp_right (fun hx => hx.trans hba)⟩
  exact ⟨{
    swap := fp.val
    invol := free_single_orbit_is_involutive fp.val hfree horbit
    free := hfree
    oneOrbit := horbit
  }⟩

/-- With `[DecidableEq X]`, `RelPartner X` plus `PartnerUnique` rebuilds `Nonempty (Ends X)`. -/
theorem relPartner_unique_decidable_gives_ends {X : Type} [DecidableEq X]
    (R : RelPartner X) (hu : PartnerUnique R) : Nonempty (Ends X) :=
  WitnessedDifference.FirstThings.decidable_two_ends_supply_floor
    (relPartner_unique_two_point R hu)

/-- Size-3 star graph `K_{1,2}` on `Tri`: hub `t0` partnered with `t1` and `t2`. -/
def triStarPartner : RelPartner Tri where
  partner x y := (x = .t0 ∧ (y = .t1 ∨ y = .t2)) ∨ ((x = .t1 ∨ x = .t2) ∧ y = .t0)
  irrefl x h := by cases x <;> simp at h
  symm x y h := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩
  total x := by
    cases x
    · exact ⟨.t1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨.t0, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    · exact ⟨.t0, Or.inr ⟨Or.inr rfl, rfl⟩⟩
  orbitCover := ⟨.t0, fun x => by
    cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩))⟩

/-- `K_{1,2}` on `Tri` satisfies one-step star coverage yet refutes `PartnerUnique` and `Ends`. -/
theorem cand2_tri_star_countermodel :
    Nonempty (RelPartner Tri) ∧
      (∃ a : Tri, ∀ x : Tri, x = a ∨ triStarPartner.partner a x) ∧
      ¬ PartnerUnique triStarPartner ∧ ¬ Nonempty (Ends Tri) := by
  refine ⟨⟨triStarPartner⟩, ⟨.t0, fun x => ?_⟩, ?_, tri_has_no_ends⟩
  · cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  · intro hu
    have heq := hu .t0 .t1 .t2
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
    cases heq

/-- Size-4 complete bipartite graph `K_{2,2}` on `Bool × Bool`: `u.1 ≠ v.1`. -/
def k22Partner : RelPartner (Bool × Bool) where
  partner u v := u.1 ≠ v.1
  irrefl _ h := h rfl
  symm _ _ h := h.symm
  total u := ⟨(!u.1, u.2), by
    change u.1 ≠ !u.1
    cases u.1 <;> decide⟩
  orbitCover := ⟨(false, false), fun u => by
    rcases u with ⟨b, c⟩
    cases b <;> cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨(true, false), by decide, by decide⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))⟩

/-- `K_{2,2}` on `Bool × Bool` satisfies `RelPartner` and even admits a free involution, yet
refutes `PartnerUnique` and `Nonempty (Ends (Bool × Bool))`. -/
theorem cand2_k22_countermodel :
    Nonempty (RelPartner (Bool × Bool)) ∧
      Nonempty (FunctionalPartner k22Partner) ∧
      ¬ PartnerUnique k22Partner ∧ ¬ Nonempty (Ends (Bool × Bool)) := by
  refine ⟨⟨k22Partner⟩, ⟨⟨fun u => (!u.1, u.2), fun u => by
    change u.1 ≠ !u.1
    cases u.1 <;> decide⟩⟩, ?_, boolProd_has_no_ends⟩
  intro hu
  have heq := hu (false, false) (true, false) (true, true)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  exact Bool.noConfusion (congrArg Prod.snd heq)

/-! ## Candidate 3: Local two-place presentations over an index graph with link bijections -/

/-- Diagram of local `Ends` presentations over a directed link graph with equivariant bijections. -/
structure LocalTwoBundle where
  V : Type
  L : Type
  src : L → V
  dst : L → V
  F : V → Type
  ends : ∀ v : V, Ends (F v)
  trans : ∀ l : L, F (src l) → F (dst l)
  back : ∀ l : L, F (dst l) → F (src l)
  leftInv : ∀ (l : L) (x : F (src l)), back l (trans l x) = x
  rightInv : ∀ (l : L) (y : F (dst l)), trans l (back l y) = y
  equivariant : ∀ (l : L) (x : F (src l)),
    trans l ((ends (src l)).swap x) = (ends (dst l)).swap (trans l x)

/-- Compatible global section across all vertices and links of a `LocalTwoBundle`. -/
structure GlobalSection (B : LocalTwoBundle) where
  atVertex : ∀ v : B.V, B.F v
  compat : ∀ l : B.L, B.trans l (atVertex (B.src l)) = atVertex (B.dst l)

theorem GlobalSection.ext {B : LocalTwoBundle} {s t : GlobalSection B}
    (h : ∀ v : B.V, s.atVertex v = t.atVertex v) : s = t := by
  cases s with
  | mk sv sc =>
    cases t with
    | mk tv tc =>
      have hv : sv = tv := funext h
      subst hv
      rfl

def GlobalSection.swap {B : LocalTwoBundle} (s : GlobalSection B) : GlobalSection B where
  atVertex v := (B.ends v).swap (s.atVertex v)
  compat l := (B.equivariant l (s.atVertex (B.src l))).trans (congrArg (B.ends (B.dst l)).swap (s.compat l))

/-- Constant bundle over `Unit` associated with a global `U0`. -/
def constBundle (p : Unpointed) : LocalTwoBundle where
  V := Unit
  L := Empty
  src l := Empty.elim l
  dst l := Empty.elim l
  F _ := p.H
  ends _ := p.ends
  trans l := Empty.elim l
  back l := Empty.elim l
  leftInv l := Empty.elim l
  rightInv l := Empty.elim l
  equivariant l := Empty.elim l

/-- Global sections of `constBundle p` rebuild `Ends`. -/
theorem constBundle_sections_ends (p : Unpointed) :
    Nonempty (Ends (GlobalSection (constBundle p))) := by
  obtain ⟨a, cover⟩ := p.ends.oneOrbit
  let sa : GlobalSection (constBundle p) := ⟨fun _ => a, fun l => Empty.elim l⟩
  refine ⟨{
    swap := GlobalSection.swap
    invol := fun s => GlobalSection.ext fun () => p.ends.invol (s.atVertex ())
    free := fun s hs => p.ends.free (s.atVertex ()) (congrArg (fun t => t.atVertex ()) hs)
    oneOrbit := ⟨sa, fun s => by
      rcases cover (s.atVertex ()) with h | h
      · exact Or.inl (GlobalSection.ext fun () => h)
      · exact Or.inr (GlobalSection.ext fun () => h)⟩
  }⟩

/-- Three-link cycle `t0 → t1 → t2 → t0` on `Tri` with `Bool` fibres and link flips `f0, f1, f2`. -/
def triNext : Tri → Tri
  | .t0 => .t1
  | .t1 => .t2
  | .t2 => .t0

def triFlip (f0 f1 f2 : Bool) : Tri → Bool
  | .t0 => f0
  | .t1 => f1
  | .t2 => f2

def cycle3Bundle (f0 f1 f2 : Bool) : LocalTwoBundle where
  V := Tri
  L := Tri
  src l := l
  dst l := triNext l
  F _ := Bool
  ends _ := boolModel.ends
  trans l b := xor b (triFlip f0 f1 f2 l)
  back l b := xor b (triFlip f0 f1 f2 l)
  leftInv l b := by cases l <;> cases b <;> cases f0 <;> cases f1 <;> cases f2 <;> rfl
  rightInv l b := by cases l <;> cases b <;> cases f0 <;> cases f1 <;> cases f2 <;> rfl
  equivariant l b := by cases l <;> cases b <;> cases f0 <;> cases f1 <;> cases f2 <;> rfl

/-- Global sections on the 3-cycle bundle carry `Ends` iff the cycle parity is `false`. -/
theorem cycle3_sections_ends_iff_even_holonomy (f0 f1 f2 : Bool) :
    Nonempty (Ends (GlobalSection (cycle3Bundle f0 f1 f2))) ↔
      xor (xor f0 f1) f2 = false := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨s, _⟩ := e.oneOrbit
    have h0 := s.compat .t0
    have h1 := s.compat .t1
    have h2 := s.compat .t2
    change xor (s.atVertex .t0) f0 = s.atVertex .t1 at h0
    change xor (s.atVertex .t1) f1 = s.atVertex .t2 at h1
    change xor (s.atVertex .t2) f2 = s.atVertex .t0 at h2
    rw [← h0] at h1
    rw [← h1] at h2
    cases b0 : s.atVertex .t0 <;> rw [b0] at h2 <;>
      cases f0 <;> cases f1 <;> cases f2 <;> cases h2 <;> rfl
  · intro heven
    let mkSec (b0 : Bool) : GlobalSection (cycle3Bundle f0 f1 f2) :=
      { atVertex := fun v => match v with
          | .t0 => b0
          | .t1 => xor b0 f0
          | .t2 => xor (xor b0 f0) f1
        compat := fun l => by
          cases l
          · rfl
          · rfl
          · change xor (xor (xor b0 f0) f1) f2 = b0
            cases b0 <;> cases f0 <;> cases f1 <;> cases f2 <;>
              first | rfl | exact False.elim (Bool.noConfusion heven) }
    refine ⟨{
      swap := GlobalSection.swap
      invol := fun s => GlobalSection.ext fun v => by
        change Bool.not (Bool.not (s.atVertex v)) = s.atVertex v
        exact Bool.not_not (s.atVertex v)
      free := fun s hs => by
        have h0 : Bool.not (s.atVertex .t0) = s.atVertex .t0 :=
          congrArg (fun t => t.atVertex .t0) hs
        cases b : s.atVertex .t0 <;> rw [b] at h0 <;> exact Bool.noConfusion h0
      oneOrbit := ⟨mkSec false, fun s => by
        have h0 := s.compat .t0
        have h1 := s.compat .t1
        change xor (s.atVertex .t0) f0 = s.atVertex .t1 at h0
        change xor (s.atVertex .t1) f1 = s.atVertex .t2 at h1
        cases hb0 : s.atVertex .t0
        · refine Or.inl (GlobalSection.ext fun v => ?_)
          cases v
          · exact hb0
          · exact h0.symm.trans (by rw [hb0])
          · exact h1.symm.trans (by rw [← h0, hb0])
        · refine Or.inr (GlobalSection.ext fun v => ?_)
          cases v
          · exact hb0
          · exact h0.symm.trans (by rw [hb0]; cases f0 <;> rfl)
          · exact h1.symm.trans (by rw [← h0, hb0]; cases f0 <;> cases f1 <;> rfl)⟩
    }⟩

/-- Twisted 3-cycle bundle (`false, false, true` link flips) with locally valid `U0` fibres. -/
def twistedCycle3Bundle : LocalTwoBundle := cycle3Bundle false false true

theorem cand3_twisted_cycle3_no_sections :
    Nonempty twistedCycle3Bundle.V ∧
      (∀ v : twistedCycle3Bundle.V, Nonempty (Ends (twistedCycle3Bundle.F v))) ∧
      (GlobalSection twistedCycle3Bundle → False) ∧
      ¬ Nonempty (Ends (GlobalSection twistedCycle3Bundle)) := by
  refine ⟨⟨.t0⟩, fun _ => ⟨boolModel.ends⟩, ?_, ?_⟩
  · intro s
    have h0 : s.atVertex .t0 = s.atVertex .t1 := by
      simpa [twistedCycle3Bundle, cycle3Bundle, triFlip, triNext] using s.compat .t0
    have h1 : s.atVertex .t1 = s.atVertex .t2 := by
      simpa [twistedCycle3Bundle, cycle3Bundle, triFlip, triNext] using s.compat .t1
    have h2 : xor (s.atVertex .t2) true = s.atVertex .t0 := s.compat .t2
    rw [← h1, ← h0] at h2
    cases b : s.atVertex .t0 <;> rw [b] at h2 <;> exact Bool.noConfusion h2
  · intro h
    have heven := (cycle3_sections_ends_iff_even_holonomy false false true).mp h
    exact Bool.noConfusion heven

/-! ## Candidate 4: Inscription and bounded one-mark word rewriting -/

abbrev Word1 : Type := List Unit

theorem unit_mark_atMostOne : AtMostOne Unit := fun () () => rfl

theorem word1_borrows_two : Two Word1 :=
  ⟨[], [()], fun h => nomatch h⟩

theorem word1_has_no_ends : ¬ Nonempty (Ends Word1) :=
  no_ends_of_three_distinct [] [()] [(), ()]
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

def TwoWordCarrier : Type := { w : Word1 // w = [()] ∨ w = [(), ()] }

def twoWordSwap : TwoWordCarrier → TwoWordCarrier
  | ⟨w, _⟩ =>
    if w.length == 1 then ⟨[(), ()], Or.inr rfl⟩
    else ⟨[()], Or.inl rfl⟩

/-- Restricting `[()] ↔ [(), ()]` to the invariant two-word subtype builds `Ends`. -/
theorem twoWord_orbit_gives_ends : Nonempty (Ends TwoWordCarrier) := by
  have hfree : ∀ x : TwoWordCarrier, twoWordSwap x ≠ x := by
    rintro ⟨w, hw | hw⟩ <;> subst hw <;> intro heq
    · have hval : ([(), ()] : Word1) = [()] := congrArg Subtype.val heq
      nomatch hval
    · have hval : ([()] : Word1) = [(), ()] := congrArg Subtype.val heq
      nomatch hval
  have horbit : ∃ a : TwoWordCarrier, ∀ x : TwoWordCarrier, x = a ∨ x = twoWordSwap a := by
    refine ⟨⟨[()], Or.inl rfl⟩, ?_⟩
    rintro ⟨w, hw | hw⟩ <;> subst hw
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨{
    swap := twoWordSwap
    invol := free_single_orbit_is_involutive twoWordSwap hfree horbit
    free := hfree
    oneOrbit := horbit
  }⟩

/-- Absorbing self-rule `[()] ↦ [()]` violates freeness. -/
def absorbingStep : Word1 → Word1 := fun w => w

theorem cand4_absorbing_not_free : ¬ (∀ w : Word1, absorbingStep w ≠ w) :=
  fun h => h [()] rfl

/-- Length-growing one-mark step `w ↦ () :: w` (`[()] → [(), ()]` factor growth) is free yet
admits zero two-word orbit cover and is never involutive. -/
def growingStep : Word1 → Word1 := fun w => () :: w

theorem cand4_growing_no_two_cover :
    (∀ w : Word1, growingStep w ≠ w) ∧
      (∀ w : Word1, growingStep (growingStep w) ≠ w) ∧
      ¬ (∃ a : Word1, ∀ w : Word1, w = a ∨ w = growingStep a) := by
  have h1 : ∀ w : Word1, growingStep w ≠ w := by
    intro w
    induction w with
    | nil => intro h; nomatch h
    | cons _ ws ih => intro h; exact ih (List.cons.inj h).2
  have h2 : ∀ w : Word1, growingStep (growingStep w) ≠ w := by
    intro w
    induction w with
    | nil => intro h; nomatch h
    | cons _ ws ih => intro h; exact ih (List.cons.inj h).2
  refine ⟨h1, h2, ?_⟩
  rintro ⟨a, cover⟩
  rcases cover [] with h0 | h0
  · have ha : a = [] := h0.symm
    subst ha
    rcases cover [(), ()] with hc | hc
    · nomatch hc
    · nomatch hc
  · nomatch h0

/-- Full-word swap `[()] ↔ [(), ()]` on all of `Word1` fixes `[]` and `[(), (), ()]`. -/
def fullWordSwap (w : Word1) : Word1 :=
  if w == [()] then [(), ()]
  else if w == [(), ()] then [()]
  else w

theorem cand4_full_swap_fixes_empty :
    fullWordSwap [()] = [(), ()] ∧
      fullWordSwap [(), ()] = [()] ∧
      fullWordSwap [] = [] ∧
      fullWordSwap [(), (), ()] = [(), (), ()] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Candidate 5: Pre-frozen bill class `C_left_tail` and minimality of `U0` -/

/-- `DER-801` field-eliminated `Ends` signature (freeness + single-orbit coverage, no `invol` field). -/
structure EndsNoInvol (X : Type) where
  swap : X → X
  free : ∀ x : X, swap x ≠ x
  oneOrbit : ∃ a : X, ∀ x : X, x = a ∨ x = swap a

def EndsNoInvol.toEnds {X : Type} (e : EndsNoInvol X) : Ends X where
  swap := e.swap
  invol := free_single_orbit_is_involutive e.swap e.free e.oneOrbit
  free := e.free
  oneOrbit := e.oneOrbit

/-- Explicit finite enumeration of the 14 bills in the Stage 1 comparison class `C_left_tail`. -/
inductive LeftTailCandidate where
  | trivial
  | cand1ApartProp
  | cand1ApartType
  | cand1ApartTight
  | cand2PartnerRel
  | cand2PartnerUnique
  | cand2PartnerFunc
  | cand3LocalBundle
  | cand3LocalTrivialHolonomy
  | cand4OneMarkRewrite
  | cand4TwoWordOrbit
  | u0Floor
  | u0FieldEliminated
  | orientedInitial
deriving DecidableEq

/-- Constructive status of each `C_left_tail` bill over `S0_lean_core_host`. -/
inductive LeftTailVerdict where
  | refutedCountermodel
  | requiresChoicePrice
  | constructivelyInterprets
deriving DecidableEq

/-- Raw syntactic field count of each bill presentation (shorter count never substitutes for
fewer supplied terms). -/
def LeftTailCandidate.fieldSize : LeftTailCandidate → Nat
  | .trivial => 1
  | .cand1ApartProp => 7
  | .cand1ApartType => 8
  | .cand1ApartTight => 8
  | .cand2PartnerRel => 5
  | .cand2PartnerUnique => 6
  | .cand2PartnerFunc => 7
  | .cand3LocalBundle => 11
  | .cand3LocalTrivialHolonomy => 12
  | .cand4OneMarkRewrite => 2
  | .cand4TwoWordOrbit => 4
  | .u0Floor => 4
  | .u0FieldEliminated => 3
  | .orientedInitial => 5

/-- Two-ness rank (`0` if satisfiable on `Unit`, `1` if every model forces `Two`). -/
def LeftTailCandidate.twonessRank : LeftTailCandidate → Nat
  | .trivial => 0
  | .cand1ApartProp => 1
  | .cand1ApartType => 1
  | .cand1ApartTight => 1
  | .cand2PartnerRel => 1
  | .cand2PartnerUnique => 1
  | .cand2PartnerFunc => 1
  | .cand3LocalBundle => 1
  | .cand3LocalTrivialHolonomy => 1
  | .cand4OneMarkRewrite => 1
  | .cand4TwoWordOrbit => 1
  | .u0Floor => 1
  | .u0FieldEliminated => 1
  | .orientedInitial => 1

/-- Extra R1/R2 terms or orientation/decision prices beyond `S0_lean_core_host + U0_free_single_orbit`. -/
def LeftTailCandidate.extraPrice : LeftTailCandidate → Nat
  | .trivial => 0
  | .cand1ApartProp => 1
  | .cand1ApartType => 2
  | .cand1ApartTight => 1
  | .cand2PartnerRel => 2
  | .cand2PartnerUnique => 1
  | .cand2PartnerFunc => 2
  | .cand3LocalBundle => 2
  | .cand3LocalTrivialHolonomy => 2
  | .cand4OneMarkRewrite => 2
  | .cand4TwoWordOrbit => 2
  | .u0Floor => 0
  | .u0FieldEliminated => 0
  | .orientedInitial => 2

/-- Declared constructive verdict for each of the 14 `C_left_tail` bills. -/
def LeftTailCandidate.verdict : LeftTailCandidate → LeftTailVerdict
  | .trivial => .refutedCountermodel
  | .cand1ApartProp => .refutedCountermodel
  | .cand1ApartType => .refutedCountermodel
  | .cand1ApartTight => .constructivelyInterprets
  | .cand2PartnerRel => .refutedCountermodel
  | .cand2PartnerUnique => .requiresChoicePrice
  | .cand2PartnerFunc => .constructivelyInterprets
  | .cand3LocalBundle => .refutedCountermodel
  | .cand3LocalTrivialHolonomy => .constructivelyInterprets
  | .cand4OneMarkRewrite => .refutedCountermodel
  | .cand4TwoWordOrbit => .constructivelyInterprets
  | .u0Floor => .constructivelyInterprets
  | .u0FieldEliminated => .constructivelyInterprets
  | .orientedInitial => .constructivelyInterprets

/-- Uniform `Type`-valued reconstruction of `Ends` from `RelPartner` plus `PartnerUnique`
without `FunctionalPartner` or `DecidableEq` extracts `UniqueChoiceBool`. -/
theorem partnerUnique_uniform_ends_implies_uniqueChoiceBool
    (lift : ∀ (Z : Type) (R : RelPartner Z), PartnerUnique R → Ends Z) :
    UniqueChoiceBool := by
  intro X R htot huniq
  let F (x : X) : Type :=
    { p : Bool × Bool // (p.1 = false ∧ p.2 = false) ∨ (p.1 = true ∧ R x p.2) }
  let base (x : X) : F x := ⟨(false, false), Or.inl ⟨rfl, rfl⟩⟩
  let rel (x : X) : RelPartner (F x) :=
    { partner := fun u v => u.val.1 ≠ v.val.1
      irrefl := fun _ h => h rfl
      symm := fun _ _ h => h.symm
      total := fun u => by
        rcases u with ⟨⟨b1, _⟩, _⟩
        cases b1
        · obtain ⟨b, hb⟩ := htot x
          exact ⟨⟨(true, b), Or.inr ⟨rfl, hb⟩⟩, Bool.noConfusion⟩
        · exact ⟨base x, Bool.noConfusion⟩
      orbitCover := ⟨base x, fun u => by
        rcases u with ⟨⟨b1, b2⟩, hu⟩
        cases b1
        · rcases hu with ⟨_, hb2⟩ | ⟨hbad, _⟩
          · exact Or.inl (Subtype.ext (congrArg (Prod.mk false) hb2))
          · exact Bool.noConfusion hbad
        · exact Or.inr (Or.inl Bool.noConfusion)⟩ }
  have hu (x : X) : PartnerUnique (rel x) := by
    intro u v w huv huw
    rcases u with ⟨⟨bu, _⟩, _⟩
    rcases v with ⟨⟨bv1, bv2⟩, hv⟩
    rcases w with ⟨⟨bw1, bw2⟩, hw⟩
    apply Subtype.ext
    cases bu <;> cases bv1 <;> cases bw1
    · exact False.elim (huv rfl)
    · exact False.elim (huv rfl)
    · exact False.elim (huw rfl)
    · rcases hv with ⟨hbad, _⟩ | ⟨_, hrv⟩
      · exact Bool.noConfusion hbad
      · rcases hw with ⟨hbad, _⟩ | ⟨_, hrw⟩
        · exact Bool.noConfusion hbad
        · exact congrArg (Prod.mk true) (huniq x bv2 bw2 hrv hrw)
    · rcases hv with ⟨_, hbv⟩ | ⟨hbad, _⟩
      · rcases hw with ⟨_, hbw⟩ | ⟨hbad, _⟩
        · exact congrArg (Prod.mk false) (hbv.trans hbw.symm)
        · exact Bool.noConfusion hbad
      · exact Bool.noConfusion hbad
    · exact False.elim (huw rfl)
    · exact False.elim (huv rfl)
    · exact False.elim (huv rfl)
  refine ⟨fun x => ((lift (F x) (rel x) (hu x)).swap (base x)).val.2, fun x => ?_⟩
  let sx := (lift (F x) (rel x) (hu x)).swap (base x)
  have hne : sx ≠ base x := (lift (F x) (rel x) (hu x)).free (base x)
  rcases hsx : sx with ⟨⟨b1, b2⟩, hp⟩
  cases b1
  · rcases hp with ⟨_, hb2⟩ | ⟨hbad, _⟩
    · have hbase : sx = base x := hsx.trans (Subtype.ext (congrArg (Prod.mk false) hb2))
      exact False.elim (hne hbase)
    · exact Bool.noConfusion hbad
  · rcases hp with ⟨hbad, _⟩ | ⟨_, hrx⟩
    · exact Bool.noConfusion hbad
    · change R x sx.val.2
      rw [hsx]
      exact hrx

/-- Semantic interpretation obligation of each candidate in `C_left_tail` into `Ends` (`U0`). -/
def interpretsU0 : LeftTailCandidate → Prop
  | .trivial => ∀ X : Type, AtMostOne X → Nonempty (Ends X)
  | .cand1ApartProp => ∀ X : Type, Nonempty (W0Prop X) → Nonempty (Ends X)
  | .cand1ApartType => ∀ X : Type, Nonempty (W0Type X) → Nonempty (Ends X)
  | .cand1ApartTight => ∀ X : Type, (∃ W : W0Prop X, TypeTight W.toTypeApart) → Nonempty (Ends X)
  | .cand2PartnerRel => ∀ X : Type, Nonempty (RelPartner X) → Nonempty (Ends X)
  | .cand2PartnerUnique => ∀ X : Type, (∃ R : RelPartner X, PartnerUnique R) → Nonempty (Ends X)
  | .cand2PartnerFunc =>
      ∀ X : Type, (∃ R : RelPartner X, PartnerUnique R ∧ Nonempty (FunctionalPartner R)) → Nonempty (Ends X)
  | .cand3LocalBundle => ∀ B : LocalTwoBundle, Nonempty B.V → Nonempty (Ends (GlobalSection B))
  | .cand3LocalTrivialHolonomy =>
      ∀ f0 f1 f2 : Bool, xor (xor f0 f1) f2 = false → Nonempty (Ends (GlobalSection (cycle3Bundle f0 f1 f2)))
  | .cand4OneMarkRewrite =>
      ∃ f : Word1 → Word1, (∀ w : Word1, f w ≠ w) ∧ ∃ a : Word1, ∀ w : Word1, w = a ∨ w = f a
  | .cand4TwoWordOrbit => Nonempty (Ends TwoWordCarrier)
  | .u0Floor => ∀ X : Type, Nonempty (Ends X) → Nonempty (Ends X)
  | .u0FieldEliminated => ∀ X : Type, Nonempty (EndsNoInvol X) → Nonempty (Ends X)
  | .orientedInitial => ∀ P : PtdRel, localBill P → Nonempty (Ends P.X)

theorem localBill_gives_ends (P : PtdRel) (hl : localBill P) : Nonempty (Ends P.X) := by
  obtain ⟨read, ha, hb, recover, _⟩ := hl
  let put (b : Bool) : P.X := cond b P.b P.a
  let swap (x : P.X) : P.X := put (!(read x))
  have hread_put : ∀ b : Bool, read (put b) = b := by
    intro b
    cases b
    · exact ha
    · exact hb
  refine ⟨{
    swap := swap
    invol := fun x => by
      dsimp only [swap]
      rw [hread_put (!(read x)), Bool.not_not]
      exact recover x
    free := fun x h => by
      have hr : read (swap x) = read x := congrArg read h
      dsimp only [swap] at hr
      rw [hread_put (!(read x))] at hr
      cases b : read x <;> rw [b] at hr <;> exact Bool.noConfusion hr
    oneOrbit := ⟨P.a, fun x => by
      have hx := (recover x).symm
      cases b : read x
      · rw [b] at hx
        exact Or.inl hx
      · rw [b] at hx
        refine Or.inr (hx.trans ?_)
        dsimp only [swap]
        rw [ha]
        rfl⟩
  }⟩

/-- Exact classification of `interpretsU0` across all 13 definite-verdict bills (`c ≠ .cand2PartnerUnique`). -/
theorem interpretsU0_iff (c : LeftTailCandidate) (hc : c ≠ .cand2PartnerUnique) :
    interpretsU0 c ↔ c.verdict = .constructivelyInterprets := by
  cases c
  · constructor
    · intro h
      exact False.elim (unit_has_no_ends (h Unit unit_mark_atMostOne))
    · intro h; cases h
  · constructor
    · intro h
      exact False.elim (tri_has_no_ends (h Tri ⟨triW0Prop⟩))
    · intro h; cases h
  · constructor
    · intro h
      exact False.elim (tri_has_no_ends (h Tri ⟨triW0Type⟩))
    · intro h; cases h
  · exact ⟨fun _ => rfl, fun _ X h => (w0Prop_iff_ends_with_tight X).mpr h⟩
  · constructor
    · intro h
      exact False.elim (boolProd_has_no_ends (h (Bool × Bool) ⟨k22Partner⟩))
    · intro h; cases h
  · exact False.elim (hc rfl)
  · exact ⟨fun _ => rfl, fun _ X ⟨R, hu, ⟨fp⟩⟩ => relPartner_func_gives_ends R hu fp⟩
  · constructor
    · intro h
      exact False.elim (cand3_twisted_cycle3_no_sections.2.2.2 (h twistedCycle3Bundle ⟨.t0⟩))
    · intro h; cases h
  · exact ⟨fun _ => rfl, fun _ f0 f1 f2 heven => (cycle3_sections_ends_iff_even_holonomy f0 f1 f2).mpr heven⟩
  · constructor
    · rintro ⟨f, hfree, horbit⟩
      exact False.elim (word1_has_no_ends ⟨EndsNoInvol.toEnds ⟨f, hfree, horbit⟩⟩)
    · intro h; cases h
  · exact ⟨fun _ => rfl, fun _ => twoWord_orbit_gives_ends⟩
  · exact ⟨fun _ => rfl, fun _ _ h => h⟩
  · exact ⟨fun _ => rfl, fun _ _ ⟨e⟩ => ⟨e.toEnds⟩⟩
  · exact ⟨fun _ => rfl, fun _ => localBill_gives_ends⟩

/-- Stage 1 Verdict B: inside `C_left_tail`, every constructively `U0`-interpreting bill
pays `twonessRank = 1`, none of the 6 countermodel bills interprets `U0`, and `U0`
(`u0Floor` / `u0FieldEliminated`) achieves the unique minimum `extraPrice = 0`. -/
theorem u0_minimal_in_c_left_tail :
    (∀ c : LeftTailCandidate, c.verdict = .constructivelyInterprets → c.twonessRank = 1) ∧
      (∀ c : LeftTailCandidate,
        (c.verdict = .constructivelyInterprets ∧ c.extraPrice = 0) ↔
          (c = .u0Floor ∨ c = .u0FieldEliminated)) ∧
      (LeftTailCandidate.cand4OneMarkRewrite.fieldSize < LeftTailCandidate.u0FieldEliminated.fieldSize ∧
        ¬ interpretsU0 .cand4OneMarkRewrite) := by
  refine ⟨?_, ?_, ⟨by decide, fun h => by
    have hv := (interpretsU0_iff .cand4OneMarkRewrite (by decide)).mp h
    cases hv⟩⟩
  · intro c hc
    cases c <;> first | rfl | cases hc
  · intro c
    cases c <;> decide

end WitnessedDifference.LeftTailMinimality
