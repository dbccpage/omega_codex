# From One to finite physical tests

Read the [GR crosswalk](../000_general_relativity/docs/two_ships/consolidation_crosswalk.md) for the transport assumptions and [TFQM](paper.md#which-records-survive-composition) for their quantum consequences. This is a reading route through existing results. No claim status changes.

## What a record must preserve

Start with two histories that have the same report. If a permitted continuation distinguishes them, a decoder on reports cannot answer that demand. Conversely, constancy on each realized fiber gives a decoder there. [PhysicsAscent](../../../../fm/lean/Aleph/PhysicsAscent.lean) exposes that distinction in One. The [IR ledger](docs/ir/review.md) follows it through port gluing, contraction, extremal quotients, witnesses, transport, contextual congruence, normal forms, lifts and counterexamples. A receipt for a forgotten distinction may itself need extra memory. The [research transcript](docs/ir/prompts_and_responses.md) records proposals separately from proofs.

For exact deterministic reunion with every partner history possible, compare whole rows and columns of the response table. With the identity control available, the diagonal test distinguishes all eight quaternion histories on each side. A joint observer sees both histories before encoding and can instead merge equal control profiles. The [64-pair replay](docs/ir/check_two_ship_memory.py) gives 3, 5 or 8 joint messages as controls expand. Restricting partners changes the task and invalidates the unconditional use of the eight-message bound.

The [dynamics paper](docs/dynamics/paper.md) applies the same test to endpoints. Increments (1,1) and (0,2) both sum to 2 but cost 2 and 4 under the supplied quadratic rule. An endpoint alone loses cost. A layered minimum can propagate when the retained state supports the continuation tests and the required optima are attained. The [clock calculation](docs/dynamics/relational_clock_action.md) and [ledger](docs/dynamics/paper_claim_ledger.md) separate this finite statement from smooth Hamilton–Jacobi assumptions. The obstruction does not select the quadratic rule.

## Computing checks shared with GR

The complete [007 paper](../007_quantum_computing/paper.md), [ledger](../007_quantum_computing/paper_claim_ledger.md), [change log](../007_quantum_computing/paper_change_log.md), [Python replay](../007_quantum_computing/code/qc_computation.py), [tests](../007_quantum_computing/code/tests/test_qc_computation.py) and [Lean interface](../007_quantum_computing/lean4/README.md) remain together. Use the following distinctions when interpreting a ship's finite readout.

| Family | Check | Consequence for the joint experiment |
|---|---|---|
| H1 | The length-two products have opposite signs. Of 32 closed torus records, eight are coboundaries and four classes remain. The exposure test splits the two schedules. | Distinguish a loop class from a representative. The M-R6 bridge and a physical protection threshold remain open. |
| H2 | Four terminals give six unordered pairs. Decoder margins −8 and 0 trigger different stop decisions. Cooling can independently stop a schedule. | A comparison budget depends on the declared account. Neither a distance-15 account nor a phase-resolution ceiling follows. |
| H3A | The unflipped plant passes. Flipping or retaining only weight or parity loses the certificate. | A partial report cannot replace both checks. No general solver conclusion follows. |
| H3B | The integer gate has Gram matrix 2I and sends (1,0) to (1,1). The miss-only recursion succeeds exactly when the budget reaches n−1 for n ≥ 1. | Equal normalized weights do not recover phase. The query count concerns a classical oracle and differs from a message count. |
| ROOT, SYNTH | Missing witnesses keep regime cells separate. Unreplayed rows keep their original status. | No field selection, device certification, general complexity separation or unified dynamics follows. |

## Replay

From the repository root with Lean 4.35.0 and pytest installed, run the following checks. The nested TFQM target uses Core Lean independently of the monograph's Mathlib build. The GR target imports the relay and layer-cake modules. The full Bell instance runs in AlephPhysics, outside GR's local Reasoning and WitnessedDifference module names.

```sh
band=atlas/papers/006_quantum_mechanics_and_gravity
qm=$band/010_theory_of_finite_quantum_mechanics
qc=$band/007_quantum_computing
dyn=$qm/docs/dynamics
lake -d fm/lean build TwoShipMemorySource IndependentComparison
lake -d "$dyn/lean4" build AlephPhysics
lake -d "$band/000_general_relativity/lean4" build TwoShips
lake -d "$qc/lean4" build QuantumComputingPaper
lake -d atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4 build One
python "$qm/docs/ir/check_two_ship_memory.py"
PYTHONPATH="$dyn/code:$qc/code:$band/005_majorana/code/python" python -m pytest -q "$dyn/code/tests" "$qc/code/tests"
```

[AlephPhysics](../../../../fm/lean/Aleph/AlephPhysics.lean) imports the [IR audit](../../../../fm/lean/Aleph/AxiomAudit.lean) and prints the dependencies of selected bridge theorems. The audit checks the IR import closure only. The pre-existing One.IrLedger and Aleph.IR namespaces still require a declaration-by-declaration comparison. Moving a file does not establish equivalence with a different signature.

## Next prompt

> Continue One → Aleph → GR/SR/Bell/QM on Lean 4.35.0. Start with a local atlas packet for the report-fiber and continuation claims. Read the terms, warnings and counterexamples. Inventory tracked Lean files under the papers' lean4 directories, classify imports, declarations and audits, and map each implementation to its owner. Start with the dependency closure of One.PhysicsAscent and the two IR namespaces. Compare signatures and axiom dependencies before consolidating equivalent declarations in fm/lean/Aleph. Keep distinct hypotheses explicit, preserve public names in Aleph and leave migrated paper files as direct imports only. Reject reverse dependencies and cycles.
>
> For the first new result, state exactly when a report supports repeated updates by every finite word of permitted controls. Prove the factorization criterion on realized reports or exhibit the missing term. Test it on the two-gate sign collision and the Q8 restricted-partner control. Compare what survives for an SR bearing, a GR loop and a Bell positive-extension test. Keep the choice of dynamics, metric reconstruction, Born necessity and backreaction open unless independently established. Update both ledgers, rerun the scoped builds, axiom audits and Python controls, and report the remaining non-shim count and next smallest dependency closure. Treat a TOE as an open objective.


## Finite-control descent: first follow-on slice after PR #1582

**Canonical owner:** [`Aleph.FiniteControlDescent`](../../../../fm/lean/Aleph/FiniteControlDescent.lean) extends the existing [`Aleph.IR.Sound`](../../../../fm/lean/Aleph/SemanticQuotient.lean). For a supplied family of readouts (d_i), controls (α) and report (q), the exact adequacy criterion is

```text
forall x y, q x = q y ->
  forall demanded readout i and finite control word w,
    d_i (run w x) = d_i (run w y).
```

This is equivalent to the existence of a separate decoder for every `(i,w)` on the **realized** report image. An empty context is included; no output outside the realized image or physical action is inferred. One-step report-kernel congruence plus current readout constancy suffices, but is not necessary absent report-separating demands. The new Lean file supplies exact finite falsifiers for Q8 sign-erasure, H₂ energy-after-gate, and three-edge cycle-period erasure. Each fixture declares the readout and controls; none establishes dynamics or the existence of a privileged clock.

**IR proof-ownership slice:** The 10 source blocks in [`IrLedgerCore`](../../../../fm/lean/Aleph/IrLedgerCore.lean) were compared with the corresponding [PortGluing](../../../../fm/lean/Aleph/PortGluing.lean), Contraction, Spectrum, ExtremalQuotient, WitnessRelation, Transport, [ContextualCongruence](../../../../fm/lean/Aleph/ContextualCongruence.lean), [SemanticQuotient](../../../../fm/lean/Aleph/SemanticQuotient.lean), NormalForm and [LiftReceipt](../../../../fm/lean/Aleph/LiftReceipt.lean) modules. The proof bodies match after translating the declared namespaces and removing comments; **this is a static comparison, not a Lean equivalence theorem**. The eight A08–A14/`pigeonhole` declarations in the last block now re-export the canonical LiftReceipt proofs. Nine source blocks and the 23-declaration counterexample mirror still require interface-by-interface migration and compilation; do not blanket-delete them.

**Inventory:** A read-only script at [`fm/code/paper_local_lean_inventory.py`](../../../../fm/code/paper_local_lean_inventory.py) walks **every** `atlas/papers/**/*.lean` file in a local checkout, classifies strict import-only shims separately from re-export interfaces, audits and implementations, and emits a file-by-file ownership candidate ledger. Ambiguous owners remain OPEN; filename equality is not proof equivalence. The GitHub-only snapshot enumerated 41 numbered One modules, 62 GR paper-local Lean files, 1,805 TFQM files (1,803 under its top-level `lean4` and two dynamics files), and three QC shims; plus One's root and historical modules. These are **scope inventory counts, not a certified repository-wide non-shim count**. Run the script for the full, exact census.

```sh
python fm/code/paper_local_lean_inventory.py --csv paper_local_lean_inventory.csv
lake -d fm/lean build IndependentComparison
lake -d atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4 build One
lake -d atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/lean4 build TwoShips
lake -d atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics/lean4 build AlephPhysics
lake -d fm/lean env lean Aleph/FiniteControlDescent.lean
```

**Verification status on this follow-on branch:** Static source check only; Lean and Lake commands **NOT EXECUTED here** (no Lean binary). The Lean 4.35.0 receipts in PR #1582 predate this new module and the proof-alias change. Positive Bell extension remains a separate global feasibility demand from report-kernel adequacy; SR bearings, GR metric holonomy, physical quantum gate selection, and **TOE unification remain OPEN** until separately supplied and checked.
