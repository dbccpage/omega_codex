---
title: "Finite checks toward quantum-computation limits"
author: "Jeremy H. Carroll"
version: "v0.0.0.2"
authority_effect: "None"
---

# Finite checks toward quantum-computation limits

**AuthorityEffect:** None.  
**Status:** Partial derivation (`v0.0.0.2`), 14 December 2026.

This note records checks that were run. It does not close an open node of [qc_limits_and_classical_solvers_dag.json](dag/qc_limits_and_classical_solvers_dag.json). A finite check is a finite check. `evaluate_nodes` assigns each status from the value it just computed. No status below is a `P` versus `NP` theorem, a device certification, or a value of \(\mathrm{MUB}(6)\).

The exposure predicate, the length-2 Pfaffian products, and the 8-edge enumeration are imported from [finite_readout.py](../005_majorana/code/python/omega_engine_majorana/engines/finite_readout.py). The H2 integers match `H2Account` in `QcLimitsSchedules.lean` and `qc_limits_schedule.rs`. This file recomputes them. It does not replace those owners. `QC-ROOT-02`, `QC-H3A-02`, and `QC-H3B-01` were not run.

## 1. What was computed

### Readout schedule

`algebraic_parity_or_refuse(2, 1, 1)` returns on-site product \(+1\) and intersite product \(-1\). That is the length-2 carrier. It is not `kitaev_ring_parity_product_separates_all_L`.

`torus_closed_split` enumerates the 8-edge carrier: 32 closed records, 8 coboundary records, 4 loop classes, minimum nontrivial closed weight 2. "8 coboundary records" is not "8 coboundary classes."

`m_r6_bridge_or_refuse(None, None, None)` names the three absent slots. Three placeholder objects name `bridge_lemma` instead. Those are different refusals. `QC-H1-03` stays open.

`exposure_dominated(quarter())` is true and `exposure_dominated(sixteenth())` is false. No laboratory argument is read, and the detail stores those two booleans rather than a witness. `QC-H1-GATE` is `OPEN` only for that split. If either boolean flipped, the status would be `CHECK_FAILED`. Domination on `quarter` is not the ratio at which protection ceases.

### Resource accounts

Unordered terminal pairs are \(M(M-1)/2\). The value is 6 at \(M=4\), 3 at \(M=3\), and 0 at \(M=1\). Positivity at 4 is not positivity at every \(M\). The octahedron puncture mass was not recomputed. The three returned values are Lean declarations in `lean4/UnorderedPairs.lean` (`unordered_pairs_values`), with the general positivity theorem `unordered_pairs_pos` for every \(M\ge 2\).

For an account \((N,d,B_{\mathrm{dec}},\lambda_{\mathrm{burst}},\mathrm{depth},P_{\mathrm{cool}})\),

\[
\begin{align*}
\mathrm{slots}&=\lfloor\max(d-1,0)/2\rfloor,\\
\mathrm{decoder}&=B_{\mathrm{dec}}\cdot\mathrm{slots}-(N d)(\lambda_{\mathrm{burst}}\cdot\mathrm{depth}),\\
\mathrm{cooling}&=P_{\mathrm{cool}}-N\cdot\mathrm{depth}.
\end{align*}
\]

The sufficient stop is either margin strictly negative. On `d2Burst` and `d2Idle` the cooling margins agree, the decoder margins are \(-8\) and \(0\), and the stops are true and false. `d31Idle` has 15 slots and does not stop. `d7Heavy` stops. `coolShort` has cooling margin \(-19\), decoder margin \(1500\), and stops. Distance 15 is not one of these accounts. The pair of stops is not a measured decay \(d=7\to 15\to 31\). `QC-H2-GATE` stays open. No phase resolution is defined in this module, so that half of `QC-H2-03` is `NOT_DERIVED`. The slot count at \(d=0\) is 0. That is Lean `Nat` subtraction, not the Rust function that errors at distance 0.

### Complexity plants and one query bound

`certificate_holds` recomputes the weight and the parity of three bits. The plant `(1, true, true, false, false)` holds. The one-bit flip does not. `weight_match_with_parity_mismatch` is the input whose weight is 1 and whose claimed parity does not match. `parity_match_with_weight_mismatch` is the input whose parity matches and whose weight is 2 rather than 1. `even_weight` is a different predicate on two bits: true on `(false, false)` and `(true, true)`, false on `(true, false)`. One accepted plant is `FINITE_PLANT_ONLY`. It is not a polynomial-time algorithm and not a separation.

Each of relativization, natural proofs, and algebrization, called with no proof object, returns its own `NOT_DERIVED` reason. A caller-supplied object is refused and not checked. The name `P_EQUALS_NP` is not one of the three barriers.

For a unique marked index in a domain of size \(n\ge 1\), the counting argument says that \(n-1\) adaptive classical queries suffice and \(n-2\) do not: after \(n-1\) misses one index remains, and after at most \(n-2\) misses at least two remain. The code of `counting_bound_suffices` returns whether the budget is at least \(n-1\). It does not execute the off-mark move. `some_strategy_works` recurses only on misses and agrees with that criterion for every budget from 0 through \(n\), for each \(n\) from 1 through 6. The query status is those six returned booleans, together with the returned values of budgets 2 and 3 at \(n=4\). At \(n=7\) both the enumeration and `some_strategy_works` raise `enumeration_ceiling_n_6`. The scan is not a quantum query lower bound. `quantum_query_lower_bound` raises. Domain 0 raises `ValueError` before that refusal.

The size-abstracted miss-only recursion is also a Lean declaration: `searchWins_matches_counting_criterion` in `lean4/UniqueMarkQuery.lean` proves that the recursion agrees with the counting criterion for every domain size \(n\ge 1\) and every budget, inside the package `QuantumComputingPaper` (Core Lean v4.35.0, zero Mathlib). The abstraction is on the candidate count: after a miss, every remaining set of the same size presents the same recursion, and no index choice is executed. The six recorded booleans and the budget split at \(n=4\) are the closed instances `six_domains_agree`, `n4_budget_two_misses`, and `n4_budget_three_wins`.

`factoring_in_p(None)` returns false, and that returned value is the stored detail. A dict of claimed factors is refused. Passing `device_failed` as true or false does not change either outcome. The factoring half of `QC-H3B-02` stays open. The classical-query half is `EXACT_FINITE_CHECK`, the one-gate half is `EXACT_FINITE_CHECK`, and the quantum-query half is `NOT_DERIVED`.

The one integer gate is \(K=\begin{pmatrix}1&1\\1&-1\end{pmatrix}\). Applying \(K\) to \((1,0)\) produces \((1,1)\). The Born weights of that image are \(1/2,1/2\). The same weight function on \((1,0)\) returns \(1,0\). The one \(2\times 2\) product gives \(K^\top K=2I\) and \(KXK=2Z\). That is one gate. It is not the Gottesman–Knill theorem.

The one gate is also a Lean declaration: `lean4/HadamardGate.lean` reconstructs it from the vendored blueprint `fm/lean/External/LeanQuantum-main` (inQWIRE/LeanQuantum, MIT; `Quantumlib/Data/Gate/Basic.lean` `hadamard`) under the Track A intake policy — the normalized complex matrix there, the unnormalized integer matrix here. `K_applied_to_zero_basis`, `K_gram_is_two_identity`, and `K_times_X_times_K_is_two_Z` are closed `decide` proofs, `K_gram_is_not_the_identity` records that the integer carrier is unnormalized, and `born_weights_of_the_image` / `born_weights_of_the_zero_state` store the Born weights as the reduced pairs `(1, 2)` and `(1, 1)`.

### Regime cells

`regime_row((None, None, None))` is `("OPEN", "OPEN", "OPEN")`. A string witness raises `NotDerived` with reason `str`. `one_verdict` refuses to collapse the three cells. `QC-SYNTH-01` stays `OPEN`. `mub6_status(None)` and `mub6_status(3)` both raise, for different reasons. That MUB sub-check is `NOT_DERIVED`. DAG node `QC-ROOT-01` stays `ESTABLISHED_ON_DECLARED_TERMS` and was not re-proved. The refusal does not state \(\mathrm{MUB}(6)=3\).

## 2. What this note does not support

It does not support a Majorana device claim, a fault-tolerance threshold, a value of \(\mathrm{MUB}(6)\), or a decision of `P` versus `NP`. `QC-ROOT-02`, the octahedron mass, `QC-H3A-02`, and `QC-H3B-01` were not recomputed. Sign-problem and Hubbard sentences are not restated here.

## 3. How to run the check

From the repository root:

```powershell
$env:PYTHONPATH = "atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python;atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/code"
python -m pytest atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/code/tests/test_qc_computation.py -q --tb=short
```

The Lean declarations are the package `QuantumComputingPaper` (Core Lean v4.35.0, zero Mathlib):

```powershell
lake -d atlas/papers/006_quantum_mechanics_and_gravity/007_quantum_computing/lean4 build QuantumComputingPaper
```

The Gaussian checks of §8 in the Majorana manuscript are a different file:

```powershell
python -m pytest atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/python/omega_engine_majorana/tests/test_gaussian_covariance.py -q --tb=short
```
