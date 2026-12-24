---
id: "DER-192"
code: "COMP-TAGS-COLOURINGS-MAX-CUT"
title: "Tags Are 2^b-Colourings, the Apex Step, One-Bit Tags by Gauge Check, and Frustration Equals |E| Minus Max Cut"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C09"
lean_module: "Computation.TagColouring"
lean_file: "../../../fm/lean/Math/Computation/TagColouring.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_tag_colouring_verification.json"
parents:
  - "OWE-01"
  - "DER-155"
children:
  - "OWE-53"
  - "OWE-58"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_tag_colouring_mutations.py"
  - "scripts/check_complexity_small_instances.py"
  - "tests/test_complexity_small_instances.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-192: Tags Are 2^b-Colourings, the Apex Step, One-Bit Tags by Gauge Check, and Frustration Equals |E| Minus Max Cut

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/TagColouring.lean (core-only reconstruction of OmegaCodex@416cd75994001b7f4e0c30de1b728c6dbdd88215:atlas/computation_complexity_pvnp/p_vs_np_and_eth_from_genesis.md Sec 3 Prop 3.1 and Sec 4.2 Prop 4.3 (Prop 4.2, switching normal form and class count, cited and not carried), and atlas/archive/090_computation_complexity_pvnp/checks/complexity_checks.py check_tags, check_frustration_maxcut; TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d has no copy and no Lean; layer formal distinction and structural obstruction, no complexity or running-time claim): on n vertices (Nat below n) with an edge list (loops and repeated edges allowed; vertices at or above n carry no palette bound in either notion), a b-bit tag t (bit lists of length b on every v < n, unequal on every edge) exists iff a proper 2^b-colouring exists, with explicit maps tagAsColour (little-endian value below n, 2^b plus a bijective base-2 code above) and colourAsTag (the b low bits below n, a false-run of length b+1+c v above), no hypothesis (tag_iff_colourable, tagAsColour_proper, colourAsTag_tag); adding one apex vertex n adjacent to every v < n (n new edges, apex_length) turns k-colourability on n vertices into (k+1)-colourability on n+1 vertices, both directions, no hypothesis (apex_forward, apex_reverse, apex_iff). One-bit tags: the exhaustive procedure twoColB over the explicit list allAssign n of all 2^n bit lists is correct both ways when every endpoint is below n (twoColB_iff, oneBit_decide); through DER-155, with negSign the all-negative signing, 2-colourability is a Z/2 gauge (colourable_two_iff_gauge), and under DER-155's RootPaths the one-pass check gaugeCheckB of the candidate parity (path v) decides one-bit tags both ways (oneBit_check_iff); root paths are constructed for every edge list by an edge-by-edge class merge (forestRP, mergeRP_inv, forestRP_rootPaths, rootPaths_exist), so with all endpoints below n alone the check on the constructed paths decides one-bit tags (oneBit_forest_check) and a one-bit tag exists iff every closed walk of the all-negative signing is even (oneBit_iff_even_closed). Frustration: s is a gauge iff no edge is negative after switching at s (gauge_iff_negCount_zero); for every switching s, the number of negative edges of the all-negative signing after switching equals |E| minus the cut size of s (neg_add_cut, negCount_allNeg); over allAssign n, with frustration a foldr min and maxCut a foldr max, frustration n (negSign es) = |E| - maxCut n es (frustration_allNeg), the minimum is a lower bound and attained (frustration_le, frustration_attained), covers every switching when all endpoints are below n (frustration_le_all), and the maximum is an upper bound and attained (maxCut_ge, maxCut_attained) and bounds every switching when all endpoints are below n (maxCut_ge_all), so the identity holds with min and max over every s : Nat -> Bool; task fewest negative edges after switching, comparison class the 2^n switchings in allAssign n, cost the number of negative edges, unit weights, F2 coefficients. Decided fixtures: the triangle has no one-bit tag (tri_no_one_bit) and a two-bit tag (tri_two_bit), its all-negative signing is DER-155's triOdd with no gauge (tri_negSign, tri_no_gauge); the 4-cycle has a one-bit tag (c4_one_bit, c4_twoColB, c4_forest_check); triangle frustration 1 and max cut 2, K4 frustration 2 and max cut 4, 4-cycle frustration 0. Negative fixtures: on n = 0 the triangle is 2-colourable while twoColB is false and the all-negative triangle has no gauge (twoColB_needs_wf, gauge_link_needs_wf); with RootPaths-satisfying paths the n = 0 triangle has a one-bit tag but fails the check and has an odd closed walk (check_needs_wf); empty paths on one edge fail the check although a one-bit tag exists (check_needs_rootPaths); on n = 0 the enumeration misses the switching that clears the edge (0,1) (frustration_le_all_needs_wf) and the cut of (0,1) (maxCut_ge_all_needs_wf); on n = 0 the constructed forest check fails on the triangle although a one-bit tag exists (forest_check_needs_wf). Imported, not carried: NP-completeness of q-colouring for q >= 3 (hence 2-bit tags) and of MAX-CUT (karp_np_completeness, O03).

## §2. Lean Correspondence

Module `Computation.TagColouring` in `../../../fm/lean/Math/Computation/TagColouring.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_tag_colouring_verification.json`: 78 theorems, axiom tally Quot.sound, propext: 53; none: 10; propext: 15. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `tag_iff_colourable`
- `tagAsColour_proper`
- `colourAsTag_tag`
- `apex_forward`
- `apex_reverse`
- `apex_iff`
- `apex_length`
- `twoColB_iff`
- `oneBit_decide`
- `colourable_two_iff_gauge`
- `gaugeCheckB_iff`
- `oneBit_check_iff`
- `forestRP_rootPaths`
- `rootPaths_exist`
- `oneBit_forest_check`
- `oneBit_iff_even_closed`
- `gauge_iff_negCount_zero`
- `neg_add_cut`
- `negCount_allNeg`
- `frustration_allNeg`
- `frustration_le`
- `frustration_attained`
- `frustration_le_all`
- `maxCut_ge`
- `maxCut_attained`
- `maxCut_ge_all`
- `tri_no_one_bit`
- `tri_two_bit`
- `tri_negSign`
- `tri_no_gauge`
- `c4_one_bit`
- `c4_twoColB`
- `tri_frustration`
- `tri_maxCut`
- `k4_frustration`
- `k4_maxCut`
- `c4_frustration`
- `twoColB_needs_wf`
- `gauge_link_needs_wf`
- `check_needs_wf`
- `check_needs_rootPaths`
- `frustration_le_all_needs_wf`
- `c4_forest_check`
- `forest_check_needs_wf`
- `maxCut_ge_all_needs_wf`

All 78 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- chosen carrier (Nat vertices, Nat x Nat edges, Nat colours, List Bool tags, Bool switchings read by getD _ false; DER-155 Edge records with c = true for negative)
- RootPaths (DER-155) is a hypothesis only of oneBit_check_iff (arbitrary supplied paths, needed: check_needs_rootPaths); it is discharged for every edge list by forestRP_rootPaths
- karp_np_completeness (owed item O03, imported, not carried: q-colouring for q >= 3 and MAX-CUT are NP-complete, Karp 1972; Garey, Johnson and Stockmeyer 1976)

Edges:

- from `OWE-01` (requires_admission): DER-192 names S0_lean_core_host, provided by OWE-01.
- from `DER-155` (derives): imports SignedGraphBalance and uses its Edge records, switchings and RootPaths for the one-bit tag check.
- to `OWE-53` (motivates_bridge, IMPORTED): q-colouring (q at least 3) and MAX-CUT are NP-complete (imported). the reductions are carried; NP-completeness of colouring and MAX-CUT is imported.
- to `OWE-58` (motivates_bridge, OWED or OPEN): Phi1 coefficient dichotomy: linear programme over Q, conjectured NP-hard over Z/p on 2-complexes. frustration of the all-negative signing equals edges minus maximum cut over F2.

## §4. Legacy Differences and Falsification Boundary

The atlas states the tag criterion and Prop 4.3 as Prose; here both are theorems for every edge list with explicit maps. The atlas one-bit procedure is breadth-first two-colouring with an O(n+m) time claim; here an exhaustive procedure (twoColB) and a one-pass gauge check on paths built by an edge-by-edge class merge (forestRP, in place of breadth-first search) are stated correct both ways; no time bound is a theorem. The atlas apex remark adds q-3 mutually adjacent apex vertices; here one apex step is stated (iteration not carried). The checks sample random graphs on at most 6 or 7 vertices; here the identities hold for all edge lists and only the small fixtures are decided. Vertices at or above n carry no palette bound, a carrier choice recorded in the docstring with countermodels where WF is needed. Prop 4.2 (switching normal form and class count) is not carried here; balance is used only through DER-155.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_tag_colouring_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
