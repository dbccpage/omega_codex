---
id: "DER-336"
code: "TAW-DISCRETE-FISHER-EXACT-STEP-AND-THREE-FORMS"
title: "A Finite Fisher Form on a Chain of Integers: the Exact Change When One Entry Moves Is Minus Twice the Second Difference Times the Move plus Twice Its Square; Three Ways to Write One Term from the Squares, One Exact and Two with Stated Remainders"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.DiscreteFisher"
lean_file: "fm/lean/Math/WitnessedDifference/DiscreteFisher.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_discrete_fisher_verification.json"
parents:
  - "OWE-01"
children:
  - "OWE-116"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g07/bin/check_discrete_fisher.rs"
  - "code/rust/checks/checks_g07/tests/test_check_discrete_fisher.rs"
  - "code/rust/checks/checks_g09/tests/test_discrete_fisher_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-336: A Finite Fisher Form on a Chain of Integers: the Exact Change When One Entry Moves Is Minus Twice the Second Difference Times the Move plus Twice Its Square; Three Ways to Write One Term from the Squares, One Exact and Two with Stated Remainders

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal identities on finite integer tables. None is an operational specification or a performed witnessing, and none is a statement about a physical system, an integral, a derivative, a limit or an equation of motion.

**Declared presentation.** A table `a : Nat → Int` of integers stands for the square roots of a positive table `rho`, so `rho_k = a_k · a_k`. Working with `a` keeps every statement a statement about integers; nothing needs a square root to exist. Definitions:

    pair x y   = (y − x)²
    energy a n = Σ_{k<n} pair (a k) (a (k+1))
    bump a j e = the table a with entry j moved by e.

In the continuum notation of the source, `(dρ)²/ρ = 4 (d√ρ)²`, so `4 · energy` is one finite form of the integrand of the source's eq. (31). That correspondence is a READING; no theorem states it.

**What is derived.**

1. Exact step. Moving the middle `c` of three entries `p, c, q` by `e` changes the two terms that contain it by exactly

       e · (2·(2c − p − q)) + 2·e².

   On a chain, moving an interior entry changes the whole sum by the same amount. The coefficient of `e` is minus twice the second difference of `a` at that entry, and nothing remains beyond `2e²`.
2. **One minimum.** Task: choose the middle entry given its two neighbours. Comparison class: all integer moves `e` of that entry. Cost measure: the sum of the two squared differences that contain it. Statement: the coefficient of `e` is zero exactly when `p + q = 2c`; then no move lowers the cost and every nonzero move raises it. When `p + q ≠ 2c` the moves by `+1` and by `−1` give different values.
3. Moving a square root `c` by `e` moves its square by `e·(2c) + e²`.
4. Three ways to write one term of the sum from the squares alone, each compared with `4 · pair a b`:
   - mid form: `(b² − a²)² = pair a b · (a + b)²`. Dividing by the square of the mean of the two square roots gives `4 · pair a b` with no remainder.
   - forward form: `(b² − a²)² = 4 · pair a b · a² + (b − a)³ · (b + 3a)`. Dividing by the left square leaves a remainder of third order in the difference, of either sign.
   - mean form: `2·(b² − a²)² = 4 · pair a b · (a² + b²) − 2·(pair a b)²`. Dividing by the mean of the two squares leaves a remainder of fourth order that is never positive.

The identities are stated with the divisions cleared. No statement with a division carried out is in the Lean.

## §2. Derivation

Step 1 (three entries). `amp_step (p c q e)`: `pair p (c + e) + pair (c + e) q = pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e)`.

Step 2 (a chain). `bump_at`: `bump a j e j = a j + e`. `bump_off`: `k ≠ j → bump a j e k = a k`. `energy_bump_before`: for `n < j` the sum up to `n` is unchanged. `energy_bump_at`: the sum up to `i + 2` changes by the step of `amp_step` at entry `i + 1`. `energy_bump_after`: the same for every longer prefix. `energy_bump` (hypothesis `i + 1 < n`):

    energy (bump a (i + 1) e) n = energy a n + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e).

The moved entry is `i + 1`, so it has a left neighbour, and `i + 1 < n` puts its right neighbour inside the sum.

Step 3 (the minimum). `first_order_zero_iff`: `2 * (2 * c - p - q) = 0 ↔ p + q = 2 * c`. `amp_step_min` (hypothesis `p + q = 2 * c`): `pair p c + pair c q ≤ pair p (c + e) + pair (c + e) q` for every `e`. `amp_step_min_strict`: strict for `e ≠ 0`, using `sq_nonneg` and `sq_pos`. `amp_step_not_flat` (hypothesis `p + q ≠ 2 * c`): the values at `e = 1` and `e = −1` differ.

Step 4 (the square). `rho_step`: `(c + e) * (c + e) = c * c + e * (2 * c) + e * e`.

Step 5 (three forms). `mid_exact`: `(b * b - a * a) * (b * b - a * a) = pair a b * ((a + b) * (a + b))`. `forward_split`: `… = 4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 3 * a)`. `forward_defect_positive` and `forward_defect_negative`: the remainder term is positive on the table `(1, 2)` and negative on `(2, 1)`. `mean_split`: `2 * ((b * b - a * a) * (b * b - a * a)) = 4 * (pair a b * (a * a + b * b)) - 2 * (pair a b * pair a b)`. `mean_le`: the left side is at most `4 * (pair a b * (a * a + b * b))`.

Six supporting lemmas write `2x`, `3x`, `4x` as sums for the term-by-term comparisons.

**Current Rust verification (integration review, 2026-11-13).** `cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_discrete_fisher` reports PASS on 1080 rings: 29970 ring-step cases and 5994 coefficient sites, zero failures; the mid-form slope matches at every site, while forward and mean each match at 666 sites. There are 1332 nonintegral slopes and six refused negative claims. The required workspace build, full pinned Lake build, 32-theorem receipt verification, ordinary Rust tests, and the gated Rust replay (15 mutants, 14 concrete refutations) pass. These are finite execution results, not continuum theorems. The earlier Python run is retained below as historical evidence.

## §3. Lean Correspondence

Module `WitnessedDifference.DiscreteFisher` in `fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_discrete_fisher_verification.json`: the current receipt records 32 theorems on `leanprover/lean4:v4.33.0`, with dependencies within `propext` and `Quot.sound`. The integration review builds and verifies this source-bound receipt. No `Classical.choice`, `sorry`, or Mathlib is used.

All 32 theorems of the current receipt are bound to this node. The six density-coefficient declarations added by PR #76 are included below.

Main statements (names checked against the Lean source):

- `amp_step`
- `energy_bump`
- `first_order_zero_iff`
- `amp_step_min`
- `amp_step_min_strict`
- `amp_step_not_flat`
- `rho_step`
- `mid_exact`
- `forward_split`
- `forward_defect_positive`
- `forward_defect_negative`
- `mean_split`
- `mean_le`
- `energy_bump_before`
- `energy_bump_at`
- `energy_bump_after`
- `bump_at`
- `bump_off`
- `sq_nonneg`
- `sq_pos`

Supporting statements bound to the node: `two_mul_sum`, `three_mul_sum`, `four_mul_sum`, `mul_two_sum`, `mul_three_sum`, `mul_four_sum`.


**Density coefficient (PR #76).** The added statements are `density_coeff_cross`, `density_coeff_all_moves`, `density_coeff_unique`, `density_coeff_zero_iff`, `density_coeff_unique_needs_nonzero`, and `density_coeff_not_integral`. Over integers, `d * (2*c) = 2*(2*c-p-q)` is equivalent to `d*c + (p+q-2*c) = 0`, and to equality of the first-order terms for every integer move. At nonzero `c`, such an integer `d`, if it exists, is unique and is zero exactly when `p+q=2*c`. At `c=0`, `p+q=0`, uniqueness fails. For `(p,c,q)=(0,2,1)` no integer `d` exists. These are cross-multiplied statements; they do not assert integer existence at every site. The coefficient is for `G = energy`; the Rust finite checker reports the slope of `4*G`, hence `4*d` (at this witness, `d=3/2`, reported slope 6). The quotient itself, any limit, and a physical potential remain outside the Lean claim.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic (S0_lean_core_host).
- to `OWE-116` (motivates_bridge; OWED): the step is stated for a chain of integers and the three forms term by term; the source text, the closed ring, the quotient, the particle form, the choice of form and every limit stay open.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: new statements for the fourth slice of the study "Three action principles, one witness?" of 2026-11-12. Nothing is copied from a legacy repository and no other module is imported.

Literature source: L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938, version 1, eq. (31) (the term `ρ((1/ρ) dρ)²` integrated over positions) and eq. (52) (the potential written as the second derivative of `√ρ` over `√ρ`). Both equations are Supplied as read from a text extraction and are recorded in `../06_wdp/notes/wdp_discrete_fisher.md`. They have not been checked against the published text word for word (OWE-116, item 1). In the labels of this paper the source equations are IMPORTED and not carried.

Named modelling inputs (not Lean axioms): the declared presentation (an integer table for the square roots; `pair`, `energy`, `bump` as defined).

## §6. Limits and What Is Not Claimed

- The step identity is in Lean for a chain with an interior entry. The closed ring is covered by the finite computation only (1080 rings); no Lean statement exists for it.
- The minimum of item 2 is local: one entry, its two neighbours, integer moves. It is not a statement about minimising the whole sum over all tables.
- No statement has a division carried out. In particular the quotient `−4 · (second difference) / a_j` is not a Lean statement.
- Which of the three ways of writing a term the source intends is not determined here. The finite counts compare them and do not choose.
- Not established, as recorded (all in OWE-116): the particle form of the source's variety (its eqs. 6 to 9) and its error term; any limit of many points or continuum density; any equation of motion; whether the remainders factor through the relative holonomy of DER-195.
- Not claimed: that `energy` is the Fisher information of any distribution; that any quantum potential is derived; any physical statement.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.

## Historical pre-integration verification record

The following paragraphs describe the earlier 26-theorem/Python-only paper state. They are preserved as history and are superseded for the current tree by the Rust and Lean checks above.

**Finite computation, run for this paper.** `scripts/check_discrete_fisher.py` (exact fractions) was run once from the clone with the repository's Python environment and ended with `"verdict": "PASS"`. Over the 1080 rings of 3 to 6 points with entries 1, 2, 3 it reported: ring form of the step, 29970 cases, 0 failures; mid form differs from four times the sum on 0 rings; forward remainder positive on 925 rings, negative on 143, zero on 12; mean remainder positive on 0; 12 flat rings, all constant; first-order change per unit of `rho_j` equal to the target at 666 of 5994 sites for the forward form and at 666 for the mean form; relative differences 7111/532400, 6105601/41212040000 and 6010506001/4012012004000000 on the three rings `(M, M+1, M, M−1)` with `M = 10, 100, 1000`; five negative cases refused. The DAG statement also gives 5994 of 5994 for the mid form; that line was outside the part of the output read for this paper. The Lean module was not rebuilt and the test files were not run.

Module `WitnessedDifference.DiscreteFisher` in `fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_discrete_fisher_verification.json`: the receipt records 26 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 20; none: 2; propext: 4. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.
