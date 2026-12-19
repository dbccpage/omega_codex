# What is primitive in the pointed witnessed irreflexive relation

Referee answer to `WIR_PRIMITIVE_PROMPT.md`, 2026-11-11, against omega_codex f74d69d.
Every PROVED or COUNTERMODEL line with a Lean name compiles in `WirPrimitiveChecks.lean`
(same folder) under Lean 4.33.0 core, no Mathlib, no `Classical`; the axiom report
(`evidence/WirPrimitiveChecks.axioms.txt`) shows `propext` and `Quot.sound` only. E1 to E12 are
cited, not re-derived.

## Verdict

In the class of all pointed relations the pointing K2 and the relation K3 are primitive
as data and K5 is primitive as a law (its countermodel changes `r` on the diagonal only);
K4 and K6 add no data, and K1 cannot be tested because the other five are typed over it. Three things are admitted with
a price: the carrier as a sort with identity (the host, OWE-01), the ordered pair (one
broken swap where the pair is symmetric, nothing where the edge is one-way) and the single
negative fact `a ≠ b` (the identity register of E3); from these the relation is derived
as the least one containing the pair, and the asserted edge, irreflexivity and one-way
orientation follow.

Conventions (G3, G5). Every carrier is a Lean `Type` in universe 0: `Bool`, `Unit`,
`Fin 2`, `Fin 3`, `Prop`, `X ⊕ Bool`, `X × X`, `Oc × Bool`. No clock, tape or observer
occurs. Every claim is a formal distinction; the initiality statements are structural;
nothing is an operational specification or a performed witnessing.

## 1. Constituents

Comparison classes. **C-all**: every pointed relation `(X, r, a, b)` in Lean core.
**C-one**: those where the designated pair is the only pair of `r`; by E5 every initial
object lies here. **C-occ**: occurrence-first signatures. K4, K5 and O are propositions
about K2 and K3, so for them PRIMITIVE means: not implied by the other propositions on
the same carrier and pointing.

| Constituent | Status | Class | Countermodel or definition | E-facts used |
|---|---|---|---|---|
| K1 carrier | ADMITTED | C-all | Not testable: K2 to K5 are typed over `X`, so no model keeps them and changes `X`. Supplied as a sort with identity. Price: the host sort (OWE-01). | E5, E10 |
| K1, its extent | DERIVED | initial objects | `X ≅ Bool`. Outside initial objects the extent beyond the two points is not fixed by K2 to K6. | E5 |
| K2 pointing | PRIMITIVE | C-all | `k2_padoa`: the path `0→1→2` on `Fin 3`, pointed at `(0,1)` and at `(1,2)`. Same `X`, `r`, K5; no morphism either way. | E5 (its category) |
| K2 pointing | ADMITTED | C-all | Price: a choice of one pair of `r`. On the symmetric pair this is exactly one broken swap; on a one-way single edge nothing is broken. | E6, E8 |
| K2 pointing | DERIVED as a proposition, OPEN as data | C-one | `(a, b)` is the only pair of `r` (`pointing_of_single_edge`). | none |
| K3 relation | PRIMITIVE | C-all | `d2Bare` against `s2Bare`: same `X`, `a`, `b`, K4, K5; `r` differs. | E1, E9 |
| K3 relation | DERIVED | C-one | `r x y := x = a ∧ y = b`, least under inclusion among relations containing the pair (`edge_least`). | E5 |
| K3 relation | DERIVED | C-occ | `r x y :=` some occurrence runs from `x` to `y`. | E4 |
| K3, Bool-valued form (Bl) | ADMITTED | C-all | Price: Boolean comprehension, which is excluded middle plus unique choice into `Bool` (`cell_a_bl_iff`, `boolComp_iff`). | E1, E11 |
| K4 asserted edge | ADMITTED | C-all | No data. `boolEmpty` keeps `X`, `a`, `b`, K5 and has no pair. Price: one instance. As a `Prop` it is not an occurrence. | E2, E4, E10 |
| K4 asserted edge | DERIVED | C-one | `⟨rfl, rfl⟩` (`edge_holds`). | none |
| K5 irreflexivity | PRIMITIVE | C-all | `k5_padoa`: `oLoop` (`r x y := y = 1` on `Fin 2`) against `d2Bare`. Same `X`, `a`, `b`; edge, `a ≠ b` and one-way-ness hold in both; the relations differ at `(1,1)` only (`k5_padoa_off_diagonal`). | E2 |
| K5 irreflexivity | ADMITTED | all three | Price: a register that separates related points. The carrier's identity always serves. | E3 |
| K5 irreflexivity | DERIVED from `a ≠ b` | C-one | `Irrefl (edge a b) ↔ a ≠ b` (`edge_irrefl_iff`). The fact `a ≠ b` itself is admitted. | E2 |
| K6 as worded | DERIVED | C-all | "Need not be symmetric" is the absence of a law and holds of every relation. | none |
| K6 as O, one-way designated edge | PRIMITIVE | C-all | `nimp_o_a` (`oLoop`) and `nimp_a_o` (`s2Bare`): O and reading A are independent. | E1, E9 |
| K6 as O | DERIVED | C-one | `¬ edge a b b a ↔ a ≠ b` (`edge_oneway_iff`). | none |
| K6, the direction | ADMITTED on a symmetric pair only | C-all | It is the order of K2: a basepoint. On a one-way pair it is read off `r`. | E6, E8 |

## 2. The four questions

**Q1, pointing versus edge.** Yes, `r a b` presupposes the pointing: the proposition is
formed from the terms `a` and `b`. What survives without it is `∃ x y, r x y`, and from
that the pointing is not recoverable even up to a morphism (`k2_padoa`). K2 is an
admission. Its price is a broken symmetry exactly on a symmetric pair: E6 gives the
automorphisms identity and swap, ordering the pair leaves only the identity (DER-102
`pointed_rigid`), and DER-15 adds that a selection exists and no natural one does. On a
one-way edge E6 leaves only the identity, so nothing is broken. On the path no morphism
exchanges the two pointings, so the price there is a choice of pair, not a symmetry. In
the initial object (E5) the two points are the host's two constructors and nothing is
chosen.

**Q2, irreflexivity versus register.** I found no formulation of K5 that is not a readout.
That is ARGUED and not PROVED, since "every formulation" is not a formal quantifier. I
checked: `∀ x, ¬ r x x`; no map from the one-point full relation (`irrefl_iff_no_loop_map`);
a falsum-headed Horn clause, which covers asymmetry (DER-112); the no-loop law of a quiver
(`quiver_irrefl_iff`); fixed-point-freeness of an involution on halves
(`half_self_irrefl_iff`). Each uses the identity of the sort at both places, which is E3's
identity readout. In the one signature where K5 is derived, unshared ends, it is witnessed
by the one-bit end label (`own_ends_bit_readout`), again a readout. So K5 is ADMITTED, at
the price of a register that separates related points. Two refinements are new. K5 is not
recovered from the asserted edge, `a ≠ b` and one-way-ness together (`k5_padoa`). And
`a ≠ b` follows from one-way-ness with no irreflexivity (`imp_o_d`), so K5 is not the only
source of the negative fact. On the least relation the law K5 and the nontriviality
`a ≠ b` are one proposition (`edge_irrefl_iff`), the one place where G6's two sides meet.

**Q3, occurrence first.** The quiver signature `(Oc, V, s, t)` with a token turns K2, K3
and K4 into definitions (`quiver_token`; E4). DER-86's `EvModel` is already this
formulation with the carrier as a parameter. It does not remove K1: K5 becomes the law
`∀ o, s o ≠ t o`, stated with the identity of `V` (`quiver_irrefl_iff`), so the carrier has
moved into `V`. With unshared ends, `V := Oc × Bool`, the carrier and K5 are derived too
(`own_ends_a_o`); what is supplied is the sort `Oc`, one token (E10) and the host's
`false ≠ true`. Every quiver is a gluing of unshared ends (`quiver_is_glued`), and K5 says
the gluing never joins the two ends of one occurrence (`irrefl_iff_glue_separates`). So the
content of K1 is which ends are identical.

The half-occurrence signature presupposes a sort `H` with identity, a map `i`, the law
`i ∘ i = id`, fixed-point-freeness and a token. The law alone admits `i = id`, whose
relation is reflexive (E12). Fixed-point-freeness is a supplied nontriviality, and with
halves as vertices it is K5 itself. Reading A needs it and not the law (`half_a`). With
the law the relation is symmetric and never one-way (`half_symm`, `half_never_oneway`),
so orientation must be added as one half chosen per pair, a basepoint in the sense of E8.
E7 does not block this formulation; it bounds it at a two-cycle per supplied element.
Conversely the involution is defined from the quiver as the deck swap, and its relation
is the symmetric closure (`half_of_quiver`). The involution comes back as derived, as E12
found, and the quiver is the stronger signature.

**Q4, orientation.** As worded K6 is no condition. Read as O it is an independent law in
C-all, and all eighteen cells of O against the nine readings are decided: two implications
(O gives W and D), sixteen countermodels, none open. The direction is the order of K2 and
nothing further. Where the edge is one-way the order is read off the relation
(`uhom_ordered_of_oneway`) and `d2` stays initial when pointings are unordered
(`d2_initial_unordered_oneway`). Where the pair is symmetric the order is a basepoint in
the sense of E8 with no invariant readout (E6), and without it no class of objects
containing `s2` has an initial object (`no_initial_unordered`). So orientation is a
basepoint choice on symmetric pairs and a derived property on one-way pairs, never a third
primitive beside K2 and K3. One caution from Genesis S9.2 (recompiled today, not yet in
omega_codex): which two-point object is initial depends on the declared morphism class.
Edge-preserving maps select D2, non-edge-preserving maps over irreflexive objects select
S2, point-preserving maps alone leave both. E5 is relative to edge preservation.

**E1's four OPEN cells.** Bl is the Bool-valued form of K3. Each of the four cells is
equivalent in core to Boolean comprehension. This prices the cells; it neither refutes
them (G7) nor derives them. For the least relation, Bl holds exactly when identity with
`a` and with `b` have Boolean characteristic functions (`edge_located_iff`).

## 3. Rebuilding sets

| # | Task | Comparison class | Cost measure | Set | Status |
|---|---|---|---|---|---|
| R1 | Exhibit one model of reading A | Closed terms of Lean core | Number of hypotheses | Empty: `d2` on the host's `Bool`. The host pays all six lines. | PROVED, existing (E5) |
| R2 | A model of A on a supplied `X` with supplied `a`, `b` as pointing | Settings over that `X`, `a`, `b` | Number of further hypotheses | `{a ≠ b}`. Sufficient by `rebuild_a_iff`; every sufficient hypothesis implies it (E2); none of cost zero exists (one-point carrier). | PROVED |
| R3 | Recover a given pointed relation satisfying A, as data | C-all | Number of data constituents | `{K1, K2, K3}`. Neither K2 nor K3 is recovered from the other two (`k2_padoa`; `d2Bare`, `s2Bare`). | COUNTERMODEL |
| R4 | Same task | C-one | Same | `{K1, K2}`, with `r := edge a b`. | PROVED |
| R5 | Same task | C-one | Same | Tie candidate `{K1, K3}`: fixes K2 as a proposition; as data not decided. | OPEN |
| R6 | A model of A and O with no carrier supplied | Quivers with unshared ends | Supplied items beyond the host | `{Oc, one token}` (`own_ends_a_o`). Different signature from R2, so the two are not compared and both are kept. | PROVED |
| R7 | A model of A from half-occurrences | `(H, i)` signatures | Same | `{H, i, ∀ k, i k ≠ k, one token}` (`half_a`). Gives no O once the law holds. | PROVED |

## 4. New claims, with Lean statements

| # | Proposition | Status | Lean name | Axioms |
|---|---|---|---|---|
| N1 | Boolean comprehension ⇔ excluded middle ∧ unique choice into `Bool` | PROVED | `boolComp_iff` | none |
| N2 | (every S with A has Bl) ⇔ Boolean comprehension | PROVED | `cell_a_bl_iff` | none |
| N3 | (every S with Bs has Bl) ⇔ Boolean comprehension | PROVED | `cell_bs_bl_iff` | none |
| N4 | (every S with Bc has Bl) ⇔ Boolean comprehension | PROVED | `cell_bc_bl_iff` | propext |
| N5 | (every S with F has Bl) ⇔ Boolean comprehension | PROVED | `cell_f_bl_iff` | none |
| N6 | `Located (edge a b)` ⇔ identity with `a` and identity with `b` have Boolean characteristic functions | PROVED | `edge_located_iff` | none |
| N7 | A holds of the least relation on `(a, b)` ⇔ `a ≠ b` | PROVED | `rebuild_a_iff` | none |
| N8 | O holds of the least relation on `(a, b)` ⇔ `a ≠ b` | PROVED | `rebuild_o_iff` | none |
| N9 | For every Setting, O implies D | PROVED | `imp_o_d` | none |
| N10 | O does not imply A | COUNTERMODEL | `nimp_o_a` (`oLoop`, `Fin 2`) | propext |
| N11 | A does not imply O | COUNTERMODEL | `nimp_a_o` (`s2Bare`) | propext |
| N12 | O and Bs exclude each other | PROVED | `o_excludes_bs` | none |
| N13 | K5 is not recovered from W, D and O on a fixed carrier and pointing | COUNTERMODEL | `k5_padoa` | propext |
| N14 | K2 is not recovered from K1, K3, K5, even up to a morphism | COUNTERMODEL | `k2_padoa` (`Fin 3`) | propext |
| N15 | With unordered pointings no class of objects containing `s2` has an initial object | PROVED | `no_initial_unordered` | propext |
| N16 | Into a one-way target every unordered morphism is ordered | PROVED | `uhom_ordered_of_oneway` | none |
| N17 | Among one-way targets `d2` is initial for unordered morphisms | PROVED | `d2_initial_unordered_oneway` | Quot.sound |
| N18 | `Irrefl r` ⇔ no map from the one-point full relation into `r` | PROVED | `irrefl_iff_no_loop_map` | none |
| N19 | Quiver relation irreflexive ⇔ `∀ o, s o ≠ t o` | PROVED | `quiver_irrefl_iff` | none |
| N20 | One token on unshared ends gives A and O | PROVED | `own_ends_a_o` | none |
| N21 | Every quiver relation is the glued image of the unshared-ends relation | PROVED | `quiver_is_glued` | none |
| N22 | Under the involution law the half relation is symmetric | PROVED | `half_symm` | none |
| N23 | With halves as vertices, irreflexive ⇔ fixed-point-free | PROVED | `half_self_irrefl_iff` | none |
| N24 | Half relation of the deck swap = symmetric closure of the quiver relation | PROVED | `half_of_quiver` | none |
| N25 | O does not imply Bs | COUNTERMODEL | `nimp_o_bs` (`d2Bare`) | propext |
| N26 | O does not imply Bc | COUNTERMODEL | `nimp_o_bc` (`oLoop`) | propext |
| N27 | O does not imply Bl | COUNTERMODEL | `nimp_o_bl` (`oLoop`) | propext |
| N28 | O does not imply C | COUNTERMODEL | `nimp_o_c` (`d2Bare`) | propext |
| N29 | O does not imply E | COUNTERMODEL | `nimp_o_e` (`d2Merged`) | propext |
| N30 | O does not imply F | COUNTERMODEL | `nimp_o_f` (`d2Bare`) | propext |
| N31 | W does not imply O | COUNTERMODEL | `nimp_w_o` (`unitBare`) | propext |
| N32 | Bs does not imply O | COUNTERMODEL | `nimp_bs_o` (`s2Bare`) | propext |
| N33 | Bc does not imply O | COUNTERMODEL | `nimp_bc_o` (`s2Bare`) | propext |
| N34 | Bl does not imply O | COUNTERMODEL | `nimp_bl_o` (`s2Bare`) | propext |
| N35 | C does not imply O | COUNTERMODEL | `nimp_c_o` (`unitFull`) | propext |
| N36 | D does not imply O | COUNTERMODEL | `nimp_d_o` (`boolEmpty`) | propext |
| N37 | E does not imply O | COUNTERMODEL | `nimp_e_o` (`boolEmpty`) | propext |
| N38 | F does not imply O | COUNTERMODEL | `nimp_f_o` (`s2Protected`) | propext |
| N39 | No formulation of K5 avoids a readout | ARGUED | none | not applicable |
| N40 | Lean core with `propext` and `Quot.sound` does not prove excluded middle, hence none of the four cells | ARGUED (metatheory, not proved here) | none | not applicable |


```lean
def EM : Prop := ∀ P : Prop, P ∨ ¬ P
def BoolComp : Prop := ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, p x ↔ f x = true
def UniqueChoiceBool : Prop :=
  ∀ (X : Type) (R : X → Bool → Prop), (∀ x, ∃ b, R x b) →
    (∀ x b b', R x b → R x b' → b = b') → ∃ f : X → Bool, ∀ x, R x (f x)
theorem boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool
-- Sketch for the cells. Carrier X ⊕ Bool, level := p on the left, the bit on the right,
-- r u v := ¬ level u ∧ level v, designated pair (inr false, inr true). Irreflexive by
-- construction; a locating Boolean read at (inr false, inl x) is a characteristic
-- function of p. Bs uses the symmetrised relation. Bc first extracts EM from the cell on
-- Fin 2 (r 0 1 := True, r 1 0 := P; cotransitive by cotrans_auto_on_two), then uses EM
-- for cotransitivity of the level relation.
theorem cell_a_bl_iff  : (∀ S : Setting, A S  → Bl S) ↔ BoolComp
theorem cell_bs_bl_iff : (∀ S : Setting, Bs S → Bl S) ↔ BoolComp
theorem cell_bc_bl_iff : (∀ S : Setting, Bc S → Bl S) ↔ BoolComp
theorem cell_f_bl_iff  : (∀ S : Setting, F S  → Bl S) ↔ BoolComp

def edge {X : Type} (a b : X) : X → X → Prop := fun x y => x = a ∧ y = b
theorem edge_least (r : X → X → Prop) (a b : X) (h : r a b) : ∀ x y, edge a b x y → r x y
theorem edge_irrefl_iff (a b : X) : Irrefl (edge a b) ↔ a ≠ b
theorem edge_oneway_iff (a b : X) : ¬ edge a b b a ↔ a ≠ b
theorem edge_located_iff (a b : X) : Located (edge a b) ↔
  (∃ f : X → Bool, ∀ x, x = a ↔ f x = true) ∧ (∃ g : X → Bool, ∀ y, y = b ↔ g y = true)

def O (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.b S.a
theorem imp_o_d  : ∀ S : Setting, O S → D S            -- a = b would turn r a b into r b a
theorem nimp_o_a : ∃ S : Setting, O S ∧ ¬ A S          -- Fin 2, r x y := y = 1, pair (0, 1)
theorem nimp_a_o : ∃ S : Setting, A S ∧ ¬ O S          -- s2Bare
theorem k5_padoa : (W oLoop ∧ D oLoop ∧ O oLoop ∧ ¬ A oLoop) ∧
  (W d2Bare ∧ D d2Bare ∧ O d2Bare ∧ A d2Bare) ∧
  oLoop.X = d2Bare.X ∧ oLoop.a = d2Bare.a ∧ oLoop.b = d2Bare.b

def pathR : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
def path01 : PtdRel := ⟨Fin 3, pathR, 0, 1, by decide⟩
def path12 : PtdRel := ⟨Fin 3, pathR, 1, 2, by decide⟩
theorem k2_padoa : path01.X = path12.X ∧ path01.r = path12.r ∧ Irrefl path01.r ∧
  ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01)
-- decide: no pair of pathR leaves 2 and none enters 0.

structure UHom (P Q : PtdRel) where
  f : P.X → Q.X
  hp : (f P.a = Q.a ∧ f P.b = Q.b) ∨ (f P.a = Q.b ∧ f P.b = Q.a)
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)
theorem no_initial_unordered (K : PtdRel → Prop) (hs : K s2) :
  ¬ ∃ P : PtdRel, K P ∧ ∀ T : PtdRel, K T → ∃ h : UHom P T, ∀ h' : UHom P T, h' = h
-- the map into s2 followed by Bool.not is a second map, and Bool.not has no fixed point
theorem d2_initial_unordered_oneway (T : PtdRel) (hT : ¬ T.r T.b T.a) :
  ∃ h : UHom d2 T, ∀ h' : UHom d2 T, h' = h

def qRel (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y
theorem quiver_irrefl_iff (s t : Oc → V) : Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o
theorem own_ends_a_o (Oc : Type) (o : Oc) : A (ownEndsSetting Oc o) ∧ O (ownEndsSetting Oc o)
def hRel (i : H → H) (v : H → V) : V → V → Prop := fun x y => ∃ h, v h = x ∧ v (i h) = y
theorem half_symm (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
  ∀ x y, hRel i v x y → hRel i v y x
theorem half_self_irrefl_iff (i : H → H) : Irrefl (hRel i (fun h => h)) ↔ ∀ h, i h ≠ h
theorem half_of_quiver (s t : Oc → V) (x y : V) :
  hRel deck (glue s t) x y ↔ qRel s t x y ∨ qRel s t y x
```

| Cited, not new | Source |
|---|---|
| Asymmetry implies irreflexivity | DER-112 |
| Cost tie between an irreflexive and an asymmetric candidate | Genesis `research/thinghood`, TH-Q1-TIES |
| Orientation as a one-atom admission carried by the ordered pair | Genesis `research/priced_admissions`, PA-ORIENT |
| The six-line bill itself | Genesis S9 |
| Which two-point object is initial, by morphism class | Genesis `research/s9_obligations`, S9.2 |

## 5. Where I could not decide

1. Whether the pointing of a single-edge relation can be produced as data in core (R5).
   Core has no passage from a proved unique existence to a term; I have neither a proof
   nor a reduction to a named principle.
2. Whether some formulation of K5 avoids a readout (N39). I have a list, not a theorem.
3. Whether the four Bl cells hold in core. They are priced; that core cannot pay the
   price rests on metatheory I did not prove (N40). Nor did I decide whether excluded
   middle as a bare `Prop` schema gives unique choice into `Bool`; E1's "holds under
   excluded middle" is safe when it comes with `Classical.choice`.
4. What the host presupposes. For R1 the answer is "nothing beyond the host", and the host
   cannot be priced from inside it (OWE-01).
5. Morphism conditions outside the Genesis S9.2 menu, which that file leaves unclassified.

## 6. Owed

1. OWE-44: a slice registering N1 to N5 would discharge it by reduction to a named
   principle, with the status of that principle carried as N40. Needs agreement; the cells
   are not relabelled here.
2. DER-103: O as a tenth reading. The eighteen cells are checked here; the checked table
   (`kind`, `cell_sound`, `kind_tally`) is not extended.
3. Genesis S9.2 (19L57G1 @217130a, `research/s9_obligations/lean/S9Obligations/MorphismClasses.lean`)
   is not in omega_codex. It compiles on 4.33 core against the atlas copy of `PrimDiff.lean`
   (axioms `propext`, `Quot.sound`). Once it is in, E5 should name its morphism class.
4. R5: data extraction of the pointing in C-one, or its reduction to unique choice.
5. N40 and the bare-schema question: metatheory, or a carried citation.
6. CONJECTURE, not mechanised: a formulation without points (relation algebra,
   `r ⊓ 1' = ⊥`) still keeps the identity as the constant `1'`, so what cannot be removed
   is the identity and not the points.
7. Unordered pointings for classes that contain neither `s2` nor only one-way objects.
8. Only `Type` carriers (universe 0) were checked.
9. Nothing here reaches operational specification or performed witnessing; K4 as an
   occurrence stays outside (E4, E10).
10. E8 is used by citation only; DER-330 is on an open branch.
