FAMILY: reasoning_gates
# Stage 8 Problem 1 (DER-14800): Four decidable finite reasoning gates and five adversarial refusal soundness theorems

Freeze this text as `claim_v1` for Stage 8 Problem 1 (`DER-14800` on `R4`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 8 unifies the reasoning-spine checks (`DER-13000..13004`, `DER-160`) into a decidable finite gate pipeline returning typed certificates or structured refusal receipts `GateVerdict Cert Refusal`:

1. **Descent gate (`DER-13002`):**
   - For finite records `Fin n`, report `q : Fin n -> Fin m`, and readout `a : Fin n -> Int`, `evalDescentGate q a` emits either `Accepted cert` carrying `abar : Fin m -> Int` with `forall x, a x = abar (q x)` (`Descends q a`) or `Refused receipt` carrying explicit fibre-collision residue `(x, y)` with `q x = q y /\ a x != a y`.
2. **Closure gate (`DER-13004`):**
   - For finite report family `F : Fin k -> Fin n -> Fin r` and readout `a : Fin n -> Int`, `evalClosureGate F a` emits either `Accepted cert` carrying joint decoder `g : (Fin k -> Fin r) -> Int` (`Recoverable F a`) or `Refused receipt` carrying `(x, y)` with `(forall j, F j x = F j y) /\ a x != a y`.
3. **Holonomy gate (`DER-13003`):**
   - For finite directed graph `Graph n m` rooted at `root : Fin n` with spanning tree walks from `root` to every vertex and integer link tallies `w : Fin m -> Int`, `evalHolonomyGate` computes tree potential `phi : Fin n -> Int` and checks every link `w l = phi (tgt l) - phi (src l)`, emitting either `Accepted cert` with `Exact G /\ ClosedZero G` or `Refused receipt` carrying an explicit closed walk `p : Walk G root root` with `tally p != 0`.
4. **Record-relative determination and claim/custody gate (`DER-160`, `DER-13000`, `DER-13001`):**
   - Over `Fin n` with record `r : Fin n -> Fin m` and decidable predicate `P : Fin n -> Bool`, `evalDeterminationGate r P x` decides `Determined r (fun y => P y = true) x`, returning either fiber-wide confirmation (supporting factivity `P x = true` and positive introspection) or explicit fiber counter-witness `y` with `r y = r x /\ P y = false`, composed with `ClaimTerms.nodeOk` claim-digest/context binding and `ObservationIdentity` bound-report origin counting (`witnessCount s p rs >= minOrigins` and non-empty relay custody).
5. **Five adversarial attack classes:**
   - `SameObservationCountedTwice` (retagged/duplicated/relayed copies of one origin claiming two distinct witnesses), `ChangedClaimAfterReceipt` (mutated claim id or `holdsOn` against a recorded receipt), `MissingCheckerReceipt` (derived claim lacking a receipt digest), `TransplantedCheckerEvidence` (receipt bound to a mismatched claim or context digest), and `InterruptedRelayCustody` (unbound/empty-lineage report relayed to fabricate an origin).

## Claim RG1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Bidirectional soundness and completeness of the four finite gates:** Establish `evalDescentGate_iff_descends` (`isAccepted (evalDescentGate q a) = true <-> Descends q a`, with every `Refused` witness satisfying `q x = q y /\ a x != a y`), `evalClosureGate_iff_recoverable` (`isAccepted (evalClosureGate F a) = true <-> Recoverable F a`, verified on `copy_protocol` where single reports `r1`, `r2` refuse with explicit residues and `[r1, r2]` accepts), `evalHolonomyGate_iff_exact` (`isAccepted (evalHolonomyGate G tree) = true <-> Exact G`, verified on the reunion scream witness `40 + (-2) = 38 != 0` refused vs balanced `40` and `20 + 20` accepted), and `evalDeterminationGate_iff_determined` (`isAccepted (evalDeterminationGate r P x) = true <-> Determined r (fun y => P y = true) x`, verified on `truth_without_determination`).
2. **Refusal soundness across all five adversarial classes:** Establish `adversarial_same_obs_refused`, `adversarial_changed_claim_refused`, `adversarial_missing_receipt_refused`, `adversarial_transplanted_evidence_refused`, `adversarial_interrupted_custody_refused`, and `adversarial_suite_zero_false_passes`, showing in this model that every attack instance in the five classes produces a `Refused` verdict with a typed refusal code and witness payload.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), run exhaustive censuses over all report/readout pairs `Fin 3 -> Fin 2` (`8 x 8 = 64` pairs) and `Fin 4 -> Fin 2` (`16 x 16 = 256` pairs) verifying exact partition between `Accepted` factor tables and `Refused` fibre-collision pairs, check all single vs combined reports on `copy_protocol`, run the `125`-assignment holonomy census on 3-link triangle weights in `{-2..=2}` (`19` exact, `106` refused with nonzero cycle tally) plus reunion scream witness `38`, and verify `0` false passes across parametrized families of all 5 adversarial attack classes.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
