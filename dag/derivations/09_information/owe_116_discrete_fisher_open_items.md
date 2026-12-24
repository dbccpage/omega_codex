---
id: "OWE-116"
code: "TAW-DISCRETE-FISHER-OPEN-ITEMS"
title: "Finite Fisher form: source text, the closed ring in Lean, the quotient by the square root, the particle form of the variety, the choice among the three ways of writing a term, and every limit"
stage: "09_information"
spine_rung: 4
status: "OWED"
status_detail: "OPEN_PROOF_OBLIGATION"
parents:
  - "DER-336"
children:
rust_checks:
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-116: Finite Fisher form: source text, the closed ring in Lean, the quotient by the square root, the particle form of the variety, the choice among the three ways of writing a term, and every limit

## §1. What Is Owed

**Claim label: OWED (OPEN_PROOF_OBLIGATION).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

DER-336 states, for integer tables, the exact change of the sum of squared differences of neighbouring entries when one interior entry of a chain is moved, and three identities comparing ways to write one term from the squares of the entries. This node collects what DER-336 does not establish. Six items, as listed in the node:

1. **Source text.** Eqs. (31) and (52) of arXiv:1506.02938 v1 against the published text, word for word. They were read from a text extraction.
2. **Closed ring.** The step identity for a closed ring as a core Lean statement.
3. **The quotient.** A core Lean statement of the first-order change per unit of `rho_j` as `−4` times the second difference of `a` over `a_j`. This needs rational numbers, or a cross-multiplied form with a declared positivity hypothesis.
4. **Particle form.** The particle form of the source's variety (its eqs. 6 to 9) and its relation to the integrand of eq. (31), including the term of order `N^(−2/d)`.
5. **Choice of form.** Which of the three ways of writing a term, if any, the source intends; and a price for the remainders of the forward and mean forms beyond the finite counts.
6. **Limits and dynamics.** Any statement about a limit of many points, a continuum density, an equation of motion, or whether the remainders factor through the relative holonomy of DER-195.

A condition stated in the node: supplying a limit, a continuum identity, or the choice of the mid form as an input does not discharge this node.

## §2. Why It Is Owed and What Is Already Carried

**Why each item is owed.**

1. DER-336 takes the two source equations as Supplied. Its Lean statements do not depend on them, but the reading "`4 · energy` is a finite form of the integrand of eq. (31)" does. Until the quotation is checked, that reading rests on an extraction.
2. `energy_bump` in DER-336 is for a chain: the moved entry is `i + 1` with `i + 1 < n`, so both neighbours lie inside the sum. On a ring the first and last entries are neighbours, and the sum has a wrap-around term that `energy` does not contain.
3. The Lean of DER-336 is over `Int` with divisions cleared. A per-unit-of-`rho` slope divides by `2·a_j` (from `rho_step`), which leaves the integers.
4. DER-336 starts from the integrand. The source arrives at it from a sum over particles; that derivation and its error term are not touched.
5. `mid_exact`, `forward_split` and `mean_split` show the three forms differ by remainders of different order and sign. Nothing in them says which one the source's continuum expression discretises to.
6. DER-336 states no limit and no dynamics, by design.

**What is carried (DER-336, `fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`).**

- `amp_step`, `energy_bump`: the exact step on three entries and on a chain.
- `first_order_zero_iff`, `amp_step_min`, `amp_step_min_strict`, `amp_step_not_flat`: the local minimum (task: choose the middle entry given its neighbours; comparison class: all integer moves; cost measure: the two squared differences that contain it).
- `rho_step`: the change of the square.
- `mid_exact`, `forward_split`, `mean_split`, `mean_le`, `forward_defect_positive`, `forward_defect_negative`: the three forms and the signs of their remainders.

**What exists only as finite evidence.** `scripts/check_discrete_fisher.py`, with exact fractions over the 1080 rings of 3 to 6 points with entries 1, 2, 3: the ring form of the step holds in 29970 of 29970 cases (item 2); the exact first-order change per unit of `rho_j` equals `−4 · (second difference) / a_j` at 5994 of 5994 sites for the mid form and at 666 of 5994 for each of the other two (items 3 and 5); the forward remainder is positive on 925 rings, negative on 143 and zero on 12, and the mean remainder is never positive (item 5). The script was run once for the DER-336 paper and ended with verdict `PASS`; the figures 29970, 925, 143, 12 and 666 were read from that output, and the figure 5994 of 5994 for the mid form is quoted from the node.

## §3. What Would Discharge It

The node gives an explicit discharge for item 1 only: the exact quotations of eqs. (31) and (52) recorded in `../06_wdp/notes/wdp_discrete_fisher.md`.

For the other items the node states what is missing; a discharge would be the missing object itself:

2. A core Lean theorem for the ring: a definition of the ring sum (the chain sum plus the wrap-around term, or a sum over `Fin n` with cyclic successor) and the step identity at every site, including the sites whose neighbours wrap.
3. A core Lean statement of the slope. Either over a choice-free rational type already on main, or cross-multiplied: an identity of the shape "(change of the form) · (denominator) = −4 · (second difference) · (change of `rho_j`) + (terms of higher order in `e`)", with positivity of `a_j` declared as a hypothesis. The finite computation suggests this holds exactly for the mid form and fails for the other two off the constant rings.
4. A stated finite particle model with the source's eqs. 6 to 9, and a theorem relating it to `energy` with an explicit error term. This is new mathematics, not a restatement.
5. Either a quotation from the source fixing the discretisation, or a declared criterion with a theorem selecting a form under it; and bounds on the forward and mean remainders as theorems, not counts.
6. Each limit or dynamical statement as its own derived node with its own host admissions (a real-number host is itself owed, OWE-59).

What does not discharge it, per the node: supplying a limit, a continuum identity, or the choice of the mid form as an input.

## §4. Admissions and Neighbours

Admission defined by this node: `discrete_fisher_form_open_items`.

Admissions named in the DAG: `discrete_fisher_form_open_items` (OWE-116).

Edges:

- from `DER-336` (motivates_bridge): the step is stated for a chain of integers and the three forms term by term; the source text, the closed ring, the quotient, the particle form, the choice of form and every limit stay open.

## §5. Source Provenance and Differences from the Source

Recorded in the node: the source is L. Smolin, arXiv:1506.02938 v1, eqs. (31) and (52), with eqs. 6 to 9 for the particle form. The record of what was read is `../06_wdp/notes/wdp_discrete_fisher.md`. This node has no legacy-repository source; it was created with DER-336 in the study "Three action principles, one witness?" of 2026-11-12.

## §6. Limits and What Is Not Claimed

- This paper derives nothing. It records open obligations.
- The shapes sketched in §3 for items 2 and 3 are readings of what a discharge needs. They have not been checked in Lean, and the cross-multiplied identity is not asserted.
- The node bundles six items of different kinds: a citation check, two Lean statements close to existing ones, a piece of new mathematics, a question of interpretation, and an open-ended class of limit statements. Discharging one does not discharge the node.
- Not claimed: that the finite form converges to the source's integrand; that the mid form is the intended one; any physical statement.

## §7. Discrepancies between the DAG Text and the Lean

None found. The theorem names the node relies on (`amp_step`, `energy_bump`, `mid_exact`, `forward_split`, `mean_split`) are declared in `fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`, and that file contains no ring statement and no statement with a division carried out, as the node says.
