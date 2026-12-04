---
id: "DER-98"
code: "H3V-TRIANGLE-BLINDNESS-AND-CONE-DECIDING-SETS"
title: "Triangle Blindness of Integer Tables and Cone Deciding Sets"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.TriangleBlindness"
lean_file: "fm/lean/Math/WitnessedDifference/TriangleBlindness.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_triangle_blindness_verification.json"
parents:
  - "OWE-01"
  - "DER-47"
  - "DER-71"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_triangle_blindness_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-98: Triangle Blindness of Integer Tables and Cone Deciding Sets

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction over a stated finite class. The class is all integer tables `e : Nat → Nat → Int` read on the terms `0, …, n − 1`. The statements say which tables a triangle test cannot tell from the zero table, and which families of triangle tests decide. This is a finite, formal statement about integer tables; it is not an operational procedure and carries no physical reading.

**Definitions.** For a table `e`:

    twoWay e x y = e x y + e y x            (a two-way sum)
    around e x y z = e x y + e y z + e z x  (the sum around the oriented triangle x, y, z)

`Blind n e`: `around e x y z = 0` for every ordered triple of three different terms below `n`, both orientations included. `Nothing n e`: every loop `e x x`, every two-way sum and every sum around any triple of terms below `n` is zero.

**What is derived.**

1. `Nothing n e` holds exactly when `e` is an exact gradient on the `n` terms: `e x y = g x − g y` for some `g : Nat → Int`.
2. Three terms: `e` is blind exactly when the sum around `(0, 1, 2)` is zero and the three two-way sums total zero.
3. Four terms (forward only): a blind table has equal two-way sums on the two pairs of each split of `{0,1,2,3}`, and the three values total zero.
4. Five or more terms: a blind table with zero loops is nothing.
5. Cone: with zero loops and zero two-way sums, if the sums around all oriented triples through one term `c` vanish, the table is nothing.
6. Nine decided negative fixtures show which hypotheses are used (§2, step 6).

There is no minimum or lower bound in this module. The threshold "five terms" in item 4 is a hypothesis `5 ≤ n` with a four-term countermodel; it is not stated in Lean as a least value.

## §2. Derivation

Step 1 (nothing is gradient). `nothing_iff_gradient`: `Nothing n e ↔ ∃ g : Nat → Int, ∀ x y, x < n → y < n → e x y = g x - g y`.

Step 2 (the triangle identity). `blind_triangle`: for a blind table and three different terms `a, b, c` below `n`, `e a b + e b a + (e b c + e c b) + (e a c + e c a) = 0`. Adding the two orientations of a triple gives the sum of its three two-way sums.

Step 3 (three terms). `blind_three_iff`: `Blind 3 e ↔ (around e 0 1 2 = 0 ∧ twoWay e 0 1 + twoWay e 1 2 + twoWay e 0 2 = 0)`. The left side quantifies over all ordered triples of the three terms.

Step 4 (four terms). `blind_four`: `Blind 4 e` gives `twoWay e 0 1 = twoWay e 2 3`, `twoWay e 0 2 = twoWay e 1 3`, `twoWay e 0 3 = twoWay e 1 2` and `twoWay e 0 1 + twoWay e 0 2 + twoWay e 0 3 = 0`. It is an implication; no converse is carried.

Step 5 (five terms and the cone). `three_others`: for any `x, y` there are three pairwise different terms below 5 that differ from both. `blind_five` (`5 ≤ n`, `Blind n e`, zero loops): `Nothing n e`; it goes through `blind_triangle` on ten triples of five terms. `cone_decides`: from zero loops (`hl`), zero two-way sums on different terms (`h2`) and `around e c x y = 0` for all different `x, y` below `n` that differ from `c` (`h3`), `Nothing n e`. The term `c` is not required to be below `n`. `gradient_is_nothing`: the table `e x y = y − x` is nothing and has a nonzero entry, so the class of `cone_decides` has nonzero inhabitants.

Step 6 (negative fixtures, all decided or closed by explicit entries).

- `blind_three_not_nothing`: three terms, blind, zero loops, `twoWay blindThree 0 1 = 1`, not nothing.
- `arc_not_blind`: the two-way sums total zero, `around arcTbl 0 1 2 = 1`, not blind. `one_way_not_blind`: `around oneWay 0 1 2 = 0`, the two-way total is 1, not blind. Each conjunct of `blind_three_iff` is used.
- `blind_four_not_nothing`: four terms, zero loops, blind, not nothing. So `5 ≤ n` in `blind_five` is used.
- `blind_four_conclusion_not_blind`: `arcTbl` satisfies the conclusion of `blind_four` and is not `Blind 4`. The conclusion alone does not give blindness.
- `blind_loops_not_nothing` (any `n > 0`): a table with a nonzero loop is blind and not nothing. The zero-loop hypothesis is used.
- `cone_needs_two_way`, `cone_needs_loops`: dropping `h2` or `hl` from `cone_decides` fails at three terms.
- `two_triples_do_not_decide`: at four terms with zero loops and zero two-way sums, the cone sums through 0 on the pairs `{1,2}` and `{1,3}` vanish, `around twoTriples 0 2 3 = 1`, and the table is not nothing.

## §3. Lean Correspondence

Module `WitnessedDifference.TriangleBlindness` in `fm/lean/Math/WitnessedDifference/TriangleBlindness.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_triangle_blindness_verification.json`: the receipt records 19 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 10; none: 8; propext: 1. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 19 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `nothing_iff_gradient`
- `blind_triangle`
- `blind_three_iff`
- `blind_four`
- `blind_five`
- `three_others`
- `cone_decides`
- `gradient_is_nothing`
- `blind_three_not_nothing`
- `arc_not_blind`
- `one_way_not_blind`
- `blind_four_not_nothing`
- `blind_four_conclusion_not_blind`
- `blind_loops_not_nothing`
- `cone_needs_two_way`
- `cone_needs_loops`
- `two_triples_do_not_decide`

Supporting statements bound to the node: `three_others_small`, `around_repeat`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): TriangleBlindness requires the Lean core host S0_lean_core_host.
- from `DER-47` (derives): Same table-level reading of normalization at a root as the cone sums; DER-47 is not imported and its theorems are not used in the proofs.
- from `DER-71` (derives): Same sums around triples as the balance-preserving edits of DER-71; DER-71 is not imported and its theorems are not used in the proofs.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction, with no import, of H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, `lean4_core/Twentyfifth/Blind.lean` (`blind_twoWay_five`, `blind_five`, `blind_three_iff`, `blind_four`, `blind_four_not_nothing`, `cone_decides`, `two_triples_do_not_decide`) and `lean4_core/Twentyfifth/Balance.lean` (`around`, `Balanced`, `blind_three_not_nothing`, `arb_one_way`), with the criterion `same3_nothing_iff` of `lean4_core/Twentythird/Nothing.lean`.

Differences from the source, as recorded: states are integer tables, not assertion lists; "nothing" is defined by the criterion (all loops, two-way sums and sums around triples zero) and carried as equivalent to being an exact gradient, where the source notion is sameness with the empty assertion list; `blind_three_iff` is stated for all ordered triples where the source compares the two orientations of `0, 1, 2`; `cone_decides` drops the source hypothesis `c < n`, which is a strengthening of the source statement made in the Lean itself; `blind_five` goes through ten triples, not the twenty oriented sums of the source.

The edges from DER-47 and DER-71 record a shared reading only: neither module is imported and none of their theorems is used.

## §6. Limits and What Is Not Claimed

- The only readouts are loops, two-way sums and sums around triples of an `Int`-valued table. Nothing is said about tables with other entries.
- `blind_four` is forward only. The four-term converse exists on paper in the source and is not carried; no iff is claimed. `blind_four_conclusion_not_blind` shows any converse needs the sums around as well.
- OPEN/OWED, as recorded: the source sameness `Same3` as a relation and its generation by state changes; filled triples and `Told`; the four-term converse; the root-normalization reading of `cone_decides` (that reading lives in `WitnessedDifference.RootGaugeNormalization`, which is not imported).
- No minimum is stated. In particular the Lean does not state "5 is the least number of terms" as a single theorem; it states the implication at `5 ≤ n` and a countermodel at 4.
- Not claimed: any procedure for running triangle tests, any cost of such tests, any physical reading.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
