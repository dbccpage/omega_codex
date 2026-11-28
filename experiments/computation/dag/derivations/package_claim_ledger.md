# Reading the forty claims in the computation paper

AuthorityEffect None

## Statement

The archived Omega Codex ledger assigns evidence and a status to forty rows, U0C-01 through U0C-40. The rows cover several versions of the package. For example, U0C-24 calls general-width recursive QFT circuit synthesis open, while U0C-39 names the actual general-width generator and its proof. Both rows belong to the same frozen file. [Original ledger](../../from_u0_to_computation/paper_claim_ledger.md) · [QFT proof and execution](qft_encoding.md)

## Holds On (Terms)

The inventory binds `SRC-b96926fefaf1f333`, lines 1–46, SHA-256 `fb3a5f2e315f7322a746f48f05a1a84461c06f8aed5477b7c485915ee38afc98`. Read each status with its model, revision, source and named witness. Historical records, finite runs, conditional mathematical statements and outstanding translations have different force. A public name may represent only part of a row. The original source remains frozen. All numbers below concern this snapshot. [Inventory](../../source_inventory.jsonl)

## Discharges / Extends

| Ledger rows | What each group contributes to the DAG |
| --- | --- |
| 01–04 | A supplied pair and relation, endpoint versus path history, the code universe and its supplied floor, Boolean gates and fixed-width encodings. The primitive on its own supplies no canonical endpoint name. |
| 05–09 | Word rewriting, bounded reach, machine simulation, a class-relative diagonal argument, external partial-recursion hosts, fresh-mark supply, policy versus checked replay, and the open custody obligation. A halt report can answer a machine question while leaving the policy question unresolved. |
| 10–12 | The stated machine classes and reductions, counting and erasure results and barriers. OWE-51 remains open. OWE-9000 records a discharge for peeling under specified coordinates and branching bounds. [Coordinate review](named_budget.md) |
| 13–18 | Theorems on histories under the diamond hypotheses and a sequential-enabling control, clock and Rule 90 results, constructive prefix-machine and coding results. The interleaved Python rows report finite cases. [History and charged queries](prediction_history.md) · [Program length](program_length.md) |
| 19–23 | SKI and reversible gates, minimum finite sink cardinality, enumerated SKI/gate checks, scaled Gaussian-integer quantum circuits, finite promise cases and rational error bounds. Continuous heat dissipation and the complex operator host require additional terms. |
| 24–26 | Open uniform algorithms, fault tolerance, complexity-class relations, missing language and probabilistic-machine material, physical interpretation and infinite histories. Row 39 updates the ideal Fourier gate-list portion of row 24. |
| 27–32 | Date-bound search, external formalization and ETH reports, a historical DAG census, source reconciliation and a cleanup record. Their counts describe their respective revisions. A negative search result supplies no mathematical decision for P versus NP. |
| 33–36 | An older package count, a recorded Python test run, a constructive query-evasion result with explicit negative controls, and an external bibliography. The external Lean inspiration for query evasion is credited in row 35. |
| 37–38 | Weak duality, a zero-gap certificate and a rational/integer torsion example are distinguished from imported LP results. Transporting a sublinear prediction shortcut across presentations still requires a bound on encoding, simulation and decoding relative to the target clock. |
| 39–40 | The cyclotomic QFT circuit, finite periodic-input cases, and boundary algebra. Row 39 credits Google DeepMind's formal quantum computation project. Row 40 distinguishes computing a value from a retained report, adding contributions with the same report, and observing a coherent sum. |

## Counterexamples / Excluded Scope

**Which quantum task is still open?** The generated circuit has one controlled power of the chosen root per designated pair. Its all-width equality with the specified Fourier matrix is checked on the concrete cyclotomic carrier for widths at least one. Translating the indexed rotations to a fixed gate set within a uniform cost and error budget, and obtaining a complete factoring algorithm, remain further steps. U0C-33 prints 387 public theorems and 92 with empty axiom lists. The very audit it references, checked against its objects, contains 484 and 98. Those are source/version corrections to the ledger. [Package census](quantum_package_evidence.json) · [Object census](compiled_objects.md)

**What does it mean to forget a witness?** For a one-variable formula consisting of the literal \(x\), verifying the assignments false and true gives different answers even though both project to the same formula. Asking whether *some* assignment verifies gives one answer for the formula. A decision bit carried away from a satisfiable formula cannot in general recover a witness either. The formulas \(x\) and \(\neg x\) both answer yes and require opposite one-bit witnesses. A solver retaining the formula and permitted to ask fresh questions after fixing variables has different terms. The collisions say exactly which records lose which answers. They give no running-time lower bound for deciding SAT from the formula. [Verifier terms](cmp-015.md) · [Projection across the DAG](projection_obstruction.md)

## Lean / Rust / Receipt Pointers

Row 40 has a direct counterpart to Jeremy H. Carroll's Ising example. In the package, the Bell vectors with plus and minus relative sign have identical unnormalized one-qubit marginals on both sides. After applying a Hadamard to each qubit, the joint even/odd squared-weight reports are respectively (8, 0) and (0, 8). Each total is eight on the package's scale. The theorem `bell_marginal_collision_nonfactorization` rules out a reader of the joint answer from those two marginals. Its named axiom report is `propext` and `Quot.sound`. The manuscript and the five-spin Lean/Rust reconstruction use different state families and measurements. [Source theorem](../../from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean) · [Axiom report](quantum_package_evidence.json) · [Carroll's five-spin example and finite Rust check](stack_projection.md#exact-check-on-the-ising-cycle)

This reading reconciles all forty rows as a source document. The executable and formal coverage of each cited result is limited to its linked receipt or the source's own reported status.
