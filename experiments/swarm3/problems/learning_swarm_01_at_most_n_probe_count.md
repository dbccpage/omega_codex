FAMILY: learning_swarm
# Stage 9 Problem 1 (DER-14850): Probe acquisition count under an at-most-N-classes promise (OWE-19 on R4)

Freeze this text as `claim_v1` for Stage 9 Problem 1 (`DER-14850` on `R4`, resolving `OWE-19` `at_most_n_probe_count_terms`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

On the `ProbeAcquisition` (`DER-122`) and `TranscriptEvaluatorConverse` (`DER-14801`) carrier (`Tr := List (Nat x Nat x Bool)`, `Proto := Tr -> Option (Nat x Nat)`, `Eval := Nat -> Nat -> Bool`, `runP`, `Sharp`, `Consistent`, `Fixes`, `closureEval`, and `promisedCount (n N : Nat) := N * (N - 1) / 2 + (n - N) * (N - 1)`):

1. **Class-count promises on `0..n-1`:**
   - `AtMostClasses (N n : Nat) (p : Nat -> Nat) : Prop` holds when there exists `rep : List Nat` with `rep.length <= N` and `forall x < n, p x in rep` (equivalently `FamilyKnowledge.information (List.range n) [p] <= N`).
   - `ExactClasses (N n : Nat) (p : Nat -> Nat) : Prop` holds when there exists duplicate-free `rep : List Nat` with `rep.length = N`, `forall x < n, p x in rep`, and `forall r in rep, exists x < n, p x = r`.
2. **Adaptive capped-representative protocol `cappedProbeProto (N n : Nat) : Proto`:**
   - Sequentially scan `x = 0, 1, ..., n - 1` while maintaining a list `reps` of at most `N` distinct class representatives observed so far (starting with `0` at cost `0`).
   - For each new point `x`, probe `(x, r)` against the seen representatives `r` in order, stopping at the first `true` answer OR after `N - 1` `false` answers once `reps.length = N` (under `AtMostClasses N n p`, failing to match the first `N - 1` representatives forces `p x = p (reps[N - 1])` without spending the `N`-th probe!).
   - Evaluate the resulting transcript with `closureEval T` (or a canonical representative-lookup evaluator).

## Claim LS1 (`DER-14850` on `R4`, `OWE-19`)

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Upper bound and attainment (`at_most_n_upper_bound`):** For all `1 <= N <= n` and every `p : Nat -> Nat` satisfying `AtMostClasses N n p`, the transcript `T := runP (cappedProbeProto N n) p (promisedCount n N)` has `T.length <= promisedCount n N` and `Sharp n (closureEval T) p` (at each `t < n`, the protocol asks at most `min(t, N - 1)` probes, summing to `N * (N - 1) / 2 + (n - N) * (N - 1)`).
2. **Matching adaptive lower bound for at-most-`N` (`1 <= N <= n`) and exact-`N` (`N < n`):** For every `1 <= N <= n`, every adaptive protocol `pol : Proto`, every external rule `rl : Tr -> Eval`, and every step bound `k < promisedCount n N`, there exists an actor `p : Nat -> Nat` satisfying `AtMostClasses N n p` such that `not Sharp n (rl (runP pol p k)) p`; and whenever `N < n`, there exists `p` satisfying `ExactClasses N n p` with `not Sharp n (rl (runP pol p k)) p` (constructive coloring adversary: any `<= N`-colorable false-probe graph with fewer than `N * (N - 1) / 2 + (n - N) * (N - 1)` links leaves either an unused color with repeated class vertices or a disconnected pair of color classes `C_i U C_j` whose component color swap preserves all false answers while altering the induced partition, and for `N < n` an emptied color absorbs one vertex from a multi-vertex class to retain all `N` classes).
3. **Diagonal contrast:** Reconcile with `promised_count_refuted` (`N = n = 2` gives `promisedCount 2 2 = 1` while `ExactClasses 2 2 p` is acquired in `0` probes).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), replay `capped_probe_proto` across all partitions for `N = 1..=4, n = N..=6`, verifying every `AtMostClasses` actor terminates in at most `promisedCount n N` probes with exact `Sharp` agreement under `closureEval`, and verify explicit lower-bound adversary witnesses at `k = promisedCount n N - 1` for `1 <= N <= n <= 5` (at-most-`N` and strict `N < n` exact-`N`) plus diagonal `0`-probe exact-`N` separation at `n = N = 2..5`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
