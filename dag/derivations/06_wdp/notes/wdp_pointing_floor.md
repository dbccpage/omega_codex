# The pointing floor: what one supplied pair, or one supplied token, already gives

Module: `fm/lean/Math/WitnessedDifference/PointingFloor.lean`, DAG node DER-331.
Receipt: `dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_pointing_floor_verification.json` (41 theorems; 29 use no axiom, 12 use
`propext` only, all of those through `decide` on `Fin 2` or `Fin 3` or through `D_iff_ne`).
The checker's allowed set for this module is `propext` alone, so a later use of `Quot.sound`
fails the receipt.
Mutations: `code/rust/checks/checks_g08/tests/test_pointing_floor_mutations.rs` (37 statement mutants that must fail to
compile; each mutated statement is also refuted inside the mutant by a named counterexample,
and a witness that uses a placeholder is rejected).
Finite check: `code/rust/checks/checks_g07/src/bin/check_pointing_floor.rs`, label FINITE_COMPUTATION, with
`code/rust/checks/checks_g07/tests/test_check_pointing_floor.rs`. It enumerates relations, maps, quivers and partner maps
on carriers of size at most 3 in Rust, independently of Lean.

Source: sections C, D and F of `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean` and
its statement `k5_padoa`, the check file of
`dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md` (2026-11-11, on main since
PR #56, reviewed in PR #58). No legacy Lean is reconstructed in this node.

## What the node says

Layer: formal distinction throughout. A token below is a term of a supplied sort. That
something occurred, was recorded or was witnessed is not stated.

1. **The relation need not be supplied.** For a carrier and an ordered pair `(a, b)`, the
   relation that relates `a` to `b` and nothing else is contained in every relation that
   relates `a` to `b`. For it, "no loop", "no edge back" and `a ≠ b` are one proposition. So
   reading A (asserted edge plus irreflexivity) holds of that relation exactly when `a ≠ b`.
2. **The pointing is not recovered.** The path `0 -> 1 -> 2`, pointed at its first edge and
   at its second edge: same carrier, same relation, irreflexive, and no relation-preserving
   map carries one pointing to the other in either direction.
3. **No-loops is not recovered.** On two points with the same pointing, two relations both
   have the asserted edge, distinct endpoints and no edge back; one has a loop and one has
   none. They differ at one diagonal place only.
4. **Occurrence first.** Give every occurrence its own two ends, vertex sort `Oc × Bool`.
   Given the host with `Bool`, an occurrence sort and one token, no additional relation or
   pointing need be supplied for this constructed setting: it has reading A and the one-way
   property. This is a conditional sufficiency statement. The sort, the token and the
   representation `Oc × Bool` are parameters and a chosen definition, not a construction of
   two-ness, of an occurrence or of the representation, and not a performed witnessing. The
   inequality used is `false ≠ true` of the host. Every quiver relation is the image of this
   one under the gluing of ends, and irreflexivity says the gluing never joins the two ends
   of one occurrence.
5. **The involution comes after.** The swap of the two ends is a fixed-point-free
   involution, defined from the quiver. Its half-occurrence relation is the symmetric
   closure of the quiver relation. The half relation does not determine the direction: a
   quiver and its reverse have the same half relation, and the one-occurrence quiver from
   `false` to `true` and its reverse have quiver relations that are not equivalent. A
   half-occurrence structure with the involution law never has a one-way pair; with the
   halves as vertices, no-loops is fixed-point-freeness, which the involution law alone does
   not give (the identity is an involution).

In one sentence: given the host's two Booleans and the unshared-ends representation, one
token is sufficient for reading A of the constructed setting; its relation, direction and
involution are all defined from it, and the pointing and
the no-loop law are each independent of what remains.

## Supplied, not derived

- The host: Lean 4.33 core, with `Bool` and its two distinct constructors (OWE-01).
- In items 1 to 3: a carrier and an ordered pair. `a ≠ b` enters as a hypothesis, or holds
  in a concrete `Fin 2` or `Fin 3` fixture. This is the supply that OWE-02 names; the node
  has no edge from OWE-02 because no theorem takes that supply as a term, and item 1 shows
  that the relation part of it can be the least one.
- In items 4 and 5: a sort `Oc` and one term of it.

## Not claimed

- No minimum. "One token" is a sufficient supply for reading A in the unshared-ends
  signature. No task, comparison class and cost measure are fixed under which it is least,
  so it is not called minimal.
- Two-ness is not derived. `false ≠ true` is the host's.
- Whether the pointing of a single-edge relation can be produced as data is open
  (`pointing_of_single_edge` is the propositional half only).
- Whether some formulation of irreflexivity avoids a readout is open
  (`irrefl_iff_no_loop_map` restates it with maps and still uses one point twice).
- The Bool-valued form of the relation (reading Bl and its price, OWE-44) and the one-way
  property as a tenth reading against the matrix of DER-103 are not carried.
  `OneWay` is a predicate of this module only.

## Statements

| Theorem | Statement | Axioms |
|---|---|---|
| `edge_holds` | `edge a b a b` | none |
| `edge_least` | `r a b → ∀ x y, edge a b x y → r x y` | none |
| `edge_irrefl_iff` | `Irrefl (edge a b) ↔ a ≠ b` | none |
| `edge_oneway_iff` | `¬ edge a b b a ↔ a ≠ b` | none |
| `irrefl_iff_no_loop_map` | `Irrefl r ↔ ¬ ∃ f : Unit → X, ∀ u v, r (f u) (f v)` | none |
| `pointing_of_single_edge` | `(∀ x y, r x y → x = a ∧ y = b) → r a' b' → a' = a ∧ b' = b` | none |
| `rebuild_a_iff` | `A (rebuild X a b) ↔ a ≠ b` | none |
| `rebuild_oneway_iff` | `OneWay (rebuild X a b) ↔ a ≠ b` | none |
| `oLoop_oneway`, `oLoop_not_a`, `oLoop_d` | `OneWay oLoop`, `¬ A oLoop`, `D oLoop` | propext |
| `d2_no_back`, `d2Bare_oneway`, `d2Bare_d` | `¬ d2r 1 0`, `OneWay d2Bare`, `D d2Bare` | propext |
| `k5_padoa` | `(W ∧ D ∧ OneWay ∧ ¬ A) oLoop ∧ (W ∧ D ∧ OneWay ∧ A) d2Bare ∧` same carrier and pointing | propext |
| `k5_padoa_off_diagonal` | `∀ x y : Fin 2, x ≠ y → (loopR x y ↔ d2r x y)` | propext |
| `path_irrefl`, `path_no_edge_from_two`, `path_no_edge_into_zero` | `Irrefl pathR`, `∀ k, ¬ pathR 2 k`, `∀ k, ¬ pathR k 0` | propext |
| `k2_padoa` | `path01.X = path12.X ∧ path01.r = path12.r ∧ Irrefl path01.r ∧ ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01)` | propext |
| `quiver_token` | `qRel s t (s o) (t o)` | none |
| `quiver_irrefl_iff` | `Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o` | none |
| `own_ends_noloop` | `endS o ≠ endT o` | none |
| `own_ends_bit_readout` | `qRel endS endT x y → x.2 ≠ y.2` | none |
| `own_ends_a_o` | `A (ownEndsSetting Oc o) ∧ OneWay (ownEndsSetting Oc o)` | none |
| `quiver_is_glued` | `qRel s t x y ↔ ∃ u v, qRel endS endT u v ∧ glue s t u = x ∧ glue s t v = y` | none |
| `irrefl_iff_glue_separates` | `Irrefl (qRel s t) ↔ ∀ o, glue s t (endS o) ≠ glue s t (endT o)` | none |
| `not_ne_self` | `∀ u : Bool, (!u) ≠ u` | none |
| `deck_invol`, `deck_fixed_point_free` | `deck (deck p) = p`, `deck p ≠ p` | none |
| `half_symm` | `(∀ h, i (i h) = h) → hRel i v x y → hRel i v y x` | none |
| `half_never_oneway` | `(∀ h, i (i h) = h) → ¬ ∃ a b, hRel i v a b ∧ ¬ hRel i v b a` | none |
| `half_irrefl_iff` | `Irrefl (hRel i v) ↔ ∀ h, v h ≠ v (i h)` | none |
| `half_self_irrefl_iff` | `Irrefl (hRel i id) ↔ ∀ h, i h ≠ h` | none |
| `half_a` | `(∀ k, i k ≠ k) → A (halfSetting H i h)` | none |
| `half_law_allows_reflexive` | the identity satisfies the involution law and `hRel id id x x` for every `x` | none |
| `half_of_quiver` | `hRel deck (glue s t) x y ↔ qRel s t x y ∨ qRel s t y x` | none |
| `quiver_reverse_iff` | `qRel t s x y ↔ qRel s t y x` | none |
| `half_reverse_iff` | `hRel deck (glue s t) x y ↔ hRel deck (glue t s) x y` | none |
| `fwd_rev_quiver_differ` | `qRel fwdS fwdT false true ∧ ¬ qRel fwdT fwdS false true` | none |
| `direction_not_recovered` | `(∀ x y, hRel deck (glue fwdS fwdT) x y ↔ hRel deck (glue fwdT fwdS) x y) ∧ ¬ (∀ x y, qRel fwdS fwdT x y ↔ qRel fwdT fwdS x y)` | none |

The axiom column is the checker's output in the receipt, not a reading of the proofs.

## Against the source file

Taken over with proofs: sections C (least relation, rebuilt setting), D (the two
independence pairs) and F (quivers, unshared ends, half-occurrences) of the check file, plus
`k5_padoa` and its fixtures. Added after the review of PR #60 and not in the check file:
`quiver_reverse_iff`, `half_reverse_iff`, `fwd_rev_quiver_differ`, `direction_not_recovered`. Left in the check file and not registered: section A and B
restatements of DER-103, section E (Boolean comprehension and the four OPEN cells of reading
Bl), and `edge_located_iff`. Renamed: `O` to `OneWay`, `deck_fpf` to `deck_fixed_point_free`,
`rebuild_o_iff`, `oLoop_o`, `d2Bare_o` to the `oneway` forms, and one statement name changed
so that the module contains no word the receipt checker refuses.

## Prior work this stands on

- DER-103 (NineReadings): `Setting`, readings `W`, `A`, `D`, `D_iff_ne`, fixture `d2Bare`.
- DER-102 (PointedInitiality): `PtdRel`, `Hom`. DER-102 shows the two-point witness maps
  uniquely into every pointed witnessed relation; `k2_padoa` here shows that two pointings
  of one relation need not be related by any map.
- DER-01, DER-86, DER-90 and Genesis `Breaking.lean` on the involution: not restated. The
  three-point refusal of a free involution is `no_free_three_involution` of DER-330.
