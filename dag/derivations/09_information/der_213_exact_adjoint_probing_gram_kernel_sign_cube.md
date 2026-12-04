---
id: "DER-213"
code: "LGGR-EXACT-ADJOINT-PROBING-GRAM-KERNEL-SIGN-CUBE"
title: "Exact Adjoint Probing on Integer Matrices: Gram Kernel Equals Observation Kernel, Centred Directional Probe, and Full Sign-Cube Recovery from at Most 2^c Distinct Energy Queries (2^(c+1) Listed)"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.AdjointProbing"
lean_file: "fm/lean/Math/WitnessedDifference/AdjointProbing.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_adjoint_probing_verification.json"
parents:
  - "OWE-01"
  - "DER-61"
  - "DER-69"
  - "TFQ-0694"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_adjoint_probing_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-213: Exact Adjoint Probing on Integer Matrices: Gram Kernel Equals Observation Kernel, Centred Directional Probe, and Full Sign-Cube Recovery from at Most 2^c Distinct Energy Queries (2^(c+1) Listed)

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction (the Gram response separates exactly what the observation separates) together with an operational specification (a supplied energy oracle, queried at listed points, returns the Gram response). No performed witnessing: no oracle is run. No physical reading.

**The model.** `Q` is an `r × c` integer matrix (`Mat r c`), `x` a vector in `Int^c` (`Vec c`). The observation is `Qx`. The Gram response is `applyGram Q x = Qᵀ(Qx)`. The squared observation norm is `N(x) = sqNorm Q x = |Qx|²`. The centred probe of an oracle `N` at `x` along `d` with integer step `t` is

    centeredProbe N x d t = (N(x + t·d) − N(x − t·d)) / (4t),

with `Int` division, read only where the quotient is exact.

**What is derived.**

1. Gram kernel: `Qᵀ(Qx) = 0` exactly when `Qx = 0`, for every `r`, `c`, `Q`, `x`. Equivalently the response is nonzero exactly when the observation is.
2. The response is the action of the symmetric Gram matrix.
3. Centred probe: `N(x + t·d) − N(x − t·d) = 4t·⟨d, QᵀQx⟩` for every step `t`; so for `t ≠ 0` the centred probe equals `⟨d, QᵀQx⟩` exactly.
4. Sign cube: over all sign vectors `s ∈ {1, −1}^c`, `Σ_s s_j s_i = 2^c·[j = i]` and `Σ_s ⟨s, v⟩ s_i = 2^c·v_i`. So for `t ≠ 0` the cube average of the centred probe times `s_i` is `(QᵀQx)_i` exactly.
5. Query construction: the listed probe points number `2^(c+1)`, of which at most `2^c` are distinct. The recovery function depends on the oracle only through its values at those points, and on the oracle `|Qx|²` it returns `(QᵀQx)_i`.
6. Two queries along the coordinate vector `e_i` already return `(QᵀQx)_i`.

**No minimum is claimed.** The counts `2^(c+1)` and `2^c` are properties of this construction. By item 6, `2c` queries recover every coordinate. No lower bound on energy queries is stated, so no task, comparison class or cost measure is fixed for one.

## §2. Derivation

Step 1 (adjoint and squares). `adjoint_pairing`: `dot y (mulVec Q x) = dot (adjVec Q y) x`. `dot_applyGram_self`: `dot x (applyGram Q x) = dot (mulVec Q x) (mulVec Q x)`, that is `⟨x, QᵀQx⟩ = |Qx|²`. `vsum_sq_eq_zero`: a sum of integer squares that vanishes has every term zero.

Step 2 (kernel). `gram_kernel_iff`: `applyGram Q x = (fun _ => 0) ↔ mulVec Q x = (fun _ => 0)`. `gram_detectable_iff`: the same with `≠`. `gram_apply`: `dot (gram Q i) x = applyGram Q x i`. `gram_symm`: `gram Q i j = gram Q j i`. `mod_two_gram_kernel_fails`: read mod 2, the column `(1, 1)` at `x = 1` has even Gram response and odd observation, so the kernel statement uses the order on `Int`.

Step 3 (centred probe). `centered_cleared`: `sqNorm Q (shiftPlus x t d) - sqNorm Q (shiftMinus x t d) = 4 * (t * dot d (applyGram Q x))`. `centered_directional_identity` (`t ≠ 0`): `centeredProbe (sqNorm Q) x d t = dot d (applyGram Q x)`. `basis_probe_recovers` (`t ≠ 0`): `centeredProbe (sqNorm Q) x (basis i) t = applyGram Q x i`. `zero_step_probe_fails`: at `t = 0` the probe, the coordinate probe and the cube recovery are 0 where the target is 1.

Step 4 (sign cube). `signSum_prod`: `signSum (fun s => s j * s i) = if j = i then 2 ^ n else 0`. `sign_average_coordinate`: `signSum (fun s => dot s v * s i) = 2 ^ n * v i`. `sign_cube_recovers` (`t ≠ 0`): `signSum (fun s => centeredProbe (sqNorm Q) x s t * s i) / 2 ^ c = applyGram Q x i`. `diagonal_subsample_fails`: averaging over the two diagonal signs only returns 2 where the coordinate is 1, so the full cube is used.

Step 5 (query lists). `signCube_length`: `(signCube n).length = 2 ^ n`. `signCube_entries`: entries are `1` or `−1`. `probeQueries_length`: `(probeQueries x t).length = 2 ^ (c + 1)`. `shiftPlus_eq_shiftMinus_neg`: `x + t·s = x − t·(−s)`. `signCube_neg_mem`: the cube is closed under the sign flip. `probeQueries_mem_minus`: every listed probe point is in `minusQueries x t`. `minusQueries_length`: `2 ^ c`. `fixture_queries_repeat`: on `Fin 1` the listed points are `[1, −1, −1, 1]`.

Step 6 (recovery from a supplied oracle). `recover_reads_only_queries`: if `N` and `N'` agree on `probeQueries x t` then `recover N x t i = recover N' x t i`. `recover_reads_only_minus_queries`: the same from agreement on `minusQueries x t`. `recover_exact` (`t ≠ 0`): `recover (sqNorm Q) x t i = applyGram Q x i`. `zero_oracle_recovers_zero`: the all-zero oracle recovers 0 where `|Qx|²` recovers `−3`; the output depends on the oracle supplied.

Step 7 (decided fixtures). On `Q = [[1, 2], [0, 1]]`, `x = (1, −1)`: `fixture_gram_value` (`QᵀQx = (−1, −3)`), `fixture_probe_value` (the probe along `(1, 1)` is `−4`), `fixture_recovers` (cube recovery of coordinate 1 is `−3`).

## §3. Lean Correspondence

Module `WitnessedDifference.AdjointProbing` in `fm/lean/Math/WitnessedDifference/AdjointProbing.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_adjoint_probing_verification.json`: the receipt records 50 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 37; none: 1; propext: 12. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 50 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `gram_kernel_iff`
- `gram_detectable_iff`
- `adjoint_pairing`
- `dot_applyGram_self`
- `vsum_sq_eq_zero`
- `gram_apply`
- `gram_symm`
- `centered_cleared`
- `centered_directional_identity`
- `signSum_prod`
- `sign_average_coordinate`
- `sign_cube_recovers`
- `signCube_length`
- `signCube_entries`
- `probeQueries_length`
- `shiftPlus_eq_shiftMinus_neg`
- `signCube_neg_mem`
- `probeQueries_mem_minus`
- `minusQueries_length`
- `recover_reads_only_queries`
- `recover_reads_only_minus_queries`
- `recover_exact`
- `basis_probe_recovers`
- `fixture_gram_value`
- `fixture_probe_value`
- `fixture_recovers`
- `fixture_queries_repeat`
- `zero_step_probe_fails`
- `zero_oracle_recovers_zero`
- `mod_two_gram_kernel_fails`
- `diagonal_subsample_fails`

Supporting statements bound to the node: `vsum_zero_fun`, `vsum_add`, `vsum_sub`, `vsum_mul_left`, `vsum_comm`, `vsum_nonneg`, `int_sq_nonneg`, `vsum_kronecker`, `dot_comm`, `mulVec_shiftPlus`, `mulVec_shiftMinus`, `sq_diff`, `signSum_add`, `signSum_mul_left`, `signSum_const`, `signSum_vsum`, `two_pow_ne_zero`, `signSum_congr_cube`, `negative_entry_sum`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-61` (extends_to): precursor: observerPairing_self_zero_iff_kernel states self-null iff kernel for an observer into two integer coordinates; here the matrix statement Q^T Q x = 0 iff Q x = 0 for every finite observation dimension, with probing by energy queries; cited, not imported.
- from `DER-69` (extends_to): sits beside decidable observer classification and blind spots: here the Gram response of a linear integer observation has exactly the observation's blind spots, and is read off a supplied energy oracle at listed points.
- from `TFQ-0694` (extends_to): sits beside the 2 x 2 Gaussian-rational identity |Kv|^2 = <v, K*K v> (InstrumentAdapter gram); here r x c integer matrices with probing by energy queries; cited, not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, `papers/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean` (namespace `LGGRVI`). The source's headline theorems are stated over `Rat`, and its own axiom report records `Classical.choice` for them; the statements here stay within `propext` and `Quot.sound` (see §3). The module has no import.

Differences from the source, as recorded:

- Integer data with denominators cleared, in place of core `Rat` (whose core lemmas pull `Classical.choice`). So the oracle returns `|Qx|²`, twice the source energy, and the division by `2t` becomes an exact integer division by `4t`.
- `applyGram` is defined as `Qᵀ` after `Q`, bridged to the Gram-matrix action by `gram_apply`.
- The source's `GramSystem` structure takes the kernel identity as a field, so its two theorems restate a hypothesis; it is not carried. `postprocessing_invariance` and `zero_preserving_accepts_hidden` are not carried.
- Added here: the query list, `recover`, the read-only-queries statements, the repetition of listed queries and the two-query coordinate probe. The source states no query count.

Cited, not imported: `DaggerObserverPairing.observerPairing_self_zero_iff_kernel` (DER-61) and the `InstrumentAdapter` Gram identity (TFQ-0694).

Named modelling inputs (not Lean axioms): chosen carriers (vectors `Fin n → Int`, matrices `Fin r → Fin c → Int`, signs as the integers 1 and −1); integer data standing for rational data after clearing denominators; `Int` division read only on exact quotients; the energy oracle as supplied data; the full sign cube, not a subsample; `DecidableEq` on `Fin n`.

## §6. Limits and What Is Not Claimed

- No lower bound on the number of energy queries is stated. Neither `2^(c+1)` nor `2^c` is a minimum; `basis_probe_recovers` gives `2c`.
- Rational data is covered only through integer scaling, and the rescalings (a rational step `p/q` needs `x`, `d` scaled by `q` and the oracle by `q²`) are remarks, not theorems. No real-valued version is claimed.
- The oracle is supplied. Nothing is said about how an energy oracle is obtained or what it costs.
- OPEN/OWED, as recorded: a `Rat` version over the choice-free field `FiniteHermitianization.Q`; the rescaling from rational to integer data as a theorem; any lower bound on energy queries; random or partial sign subsamples.
- Not claimed: any statistical statement about sign sampling; any physical reading of "energy".

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
