# Which master-guide edges match the computation imports?

AuthorityEffect None

**Statement**

At Omega Codex revision `25f6b6b2db89bb77b968e6746528e0d95a805cb0`, two master-guide edges name a Lean import in their note and point to a claim for a different file. The local comparison traces each of the 68 original computation modules to its direct imports and looks up the master claims registered to the corresponding files. [Source and claim comparison](../../sources/native_guide_edges.json) · [Pinned import headers with line numbers](../../sources/native_lean_imports.jsonl)

| Consumer | Supplier named by its actual import | Supplier on the guide edge |
| --- | --- | --- |
| DER-44987, oracle tape | Line 3 imports `Computation.UnaryWitnessBudget`, registered to DER-16238. Unary credits pay for the padded query. | DER-16220 registers `FiniteToContinuum.CyclotomicCharts`. The edge note names `UnaryWitnessBudget.prepare`. |
| DER-44992, boundary projection | Line 1 imports `ZeroEquivalence`, registered to DER-05. | DER-04 registers `MirrorNonIdentification`. The edge note names the zero-equivalence kernel. |

[Oracle source](https://github.com/dbccpage/omega_codex/blob/25f6b6b2db89bb77b968e6746528e0d95a805cb0/lean4/Computation/OracleTapeBGS.lean#L3) · [Projection source](https://github.com/dbccpage/omega_codex/blob/25f6b6b2db89bb77b968e6746528e0d95a805cb0/lean4/Computation/BoundaryProjectionBridge.lean#L1)

**Holds On (Terms)**

A source card is a master node whose `artifacts.lean_file` or `artifacts.lean_files` registers that exact path. For each consumer card the comparison checks incoming `derives` links. A file can supply several cards. A direct import means that the file header names the module. Deciding which declaration a theorem uses requires a finer audit. The Lean toolchain, the source Git revision, the source digest for every import record and the master guide's digest are recorded separately. [Comparison implementation](../../code/native_imports.py)

**Discharges / Extends**

The 68 root files have 65 registered consumer cards across 63 files. For those cards there are 80 card/import comparisons. In 69 the guide links at least one registered card for the imported file, in ten the imported file has a registered card but the consumer has no such incoming edge, and in one the imported file has no registered source card. The remaining five root files have nine import sites between them, visible under `imports_without_target_card`. Among the 20 incoming edges outside the direct imports, 15 refer to files in the transitive imports, two connect cards in the same file, and three have suppliers outside the registered import paths. Each of those 20 rows retains the guide's note. [Complete comparison](../../sources/native_guide_edges.json)

The 21 original cards DER-16219 through DER-16239 occupy lines 140648–141517 of the guide. All 59 incident edges were read, including 21 supplies-terms links, 28 derivation links and ten extensions. The terminal-track and Kleene cards distinguish a decoded output and an encoded entry word from the remaining fixed-interpreter simulation. The cyclotomic, refined-mark and orbit-edit cards concern algebraic readouts, origin labels and edit counts. On the tape route, loose projection takes at most \(3|w|+1\) transitions. The 30-state clean projector also restores the head and clears the workspace. Its bound is \(320(|w|+1)^2\) on arbitrary words. The stack simulation, class correspondence, pairing and unary-budget cards specify how to transport and check a witness. Their master statuses and archived finite Rust censuses apply to the recorded terms of each card. The local graph records the result of this reading on its own terms. [Original guide](https://github.com/dbccpage/omega_codex/blob/25f6b6b2db89bb77b968e6746528e0d95a805cb0/dag/derivation_dag.json#L140648) · [Tape-class reading](tape_classes.md)

**Counterexamples / Excluded Scope**

DER-44983 illustrates why an unmatched direct import needs interpretation. Its header imports `LGGR.PrimitiveDifference`. DER-16038 names that module in prose and its edge note, but registers Rust checks and document references without a Lean file. Crediting the direct import to the similarly named top-level `PrimitiveDifference` would assign it to a different module. Likewise DER-702 and DER-703 share one file. A within-file derivation can be meaningful even though it produces no import line. [Oracle costs](oracle_costs.md) · [Source import ledger](../../sources/native_lean_imports.jsonl)

**Lean / Rust / Receipt Pointers**

The evidence for these two corrections is the pinned Lean text, the master card's artifact path and the original edge. The validator reconstructs the comparison from Git. In two in-memory controls, redirecting the supplier of DER-44987 to DER-16238 and that of DER-44992 to DER-05 made each named direct import match and removed its outstanding extra edge. Those controls address source attribution. The separate Lean proof and Rust checks price a lookup gate’s contents on its reachable inputs. [Validator](../../code/native_imports.py) · [Gate proof and controls](lookup_gate.md)
