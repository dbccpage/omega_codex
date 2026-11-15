# S1 implementation and verification

Follow-up: the [PR #95 review](review/REPORT.md) records the later gate fixes,
reproducible circuit check, main integration, and fresh results. The initial
validation counts and evidence below are retained as the original S1 record.

S1 implements the approved shared hidden-chord contract and tiny executable
AutoP profile. The original [product proposal](../README.md) remains a design
record. The new executable, its [grammar and trust boundary](../../../../../code/rust/autop_s1/README.md),
and the [serialized contract](../../../../../code/rust/autop_s1/contract.json)
are the implemented result. Later slices are not started.

The implementation reconstructs the finite carrier and observation semantics
from Codex `51089225b5af46283e956ddc5c77ea1f445ffadb`, specifically DER-342,
DER-338, and DER-339. Anomalon `a3303b18e23ca76ee95bdb864c8292b19657eda5`
supplied the read-only AutoP design reference described in
[PROVENANCE.md](../PROVENANCE.md). No legacy compiler or engine code is imported.
The proposal commit is `987e4453314c56525b85fd86b6cc88d41dff9189`.

**What was built**

- A finite line grammar compiles public outer bits, edit permissions, a version,
  and an offers relation to a typed program. Hidden chord data belongs to the
  fixture observation service. Unsupported and ambiguous source is rejected.
- A parity planner chooses the cheapest separating instrument, with explicit
  deterministic ties and zero-price support. It returns a minimum edit plan,
  a typed unresolved result, an observation refusal, or a budget stop.
- A separate verifier enumerates vertex labels to check feasibility,
  minimum permitted edits, observation binding, source/contract/request
  binding, and the declared accounting. It does not call the parity planner.
- A CLI demonstrates both hidden states, creates JSON records, and checks saved
  records against newly supplied fixture state. Replay is labeled as such;
  it does not authenticate historical execution.
- A Lean census adapter executes the existing definitions and compares them
  with the Rust oracle. No new theorem or DAG reconstruction node is introduced.

**Concrete result**

Public outer word `0001` in the displayed order `01,13,32,20`, editable edges
`{01,32}`, and offers `(chord=3,left_face=1,right_face=2,outer_parity=0)`:

| Hidden chord | Selected read | Read value | Minimum edit | Vertex labels `(u0,u1,u2,u3)` | Read spent | Edit reserved |
|---|---|---:|---|---|---:|---:|
| 0 | `left_face` | 0 | flip `e32` (mask 4) | `(0,0,1,0)` | 1 | 1 |
| 1 | `left_face` | 1 | flip `e01` (mask 1) | `(0,1,1,1)` | 1 | 1 |

Both are `Checked` at budget 2. The free outer-parity read is excluded because
it cannot distinguish the completions. Each record was checked against the
observation ledger; a wrong fixture value or stale request was rejected.
Actual edits are not committed. The saved demonstration records and validation
summary accompany this report.

**Formal statements reused**

All quantification here is over the supplied F₂ five-edge carrier and its
permission masks. Prices are supplied natural numbers; read instruments are
truthful, deterministic, and non-mutating. The Rust profile bounds integers to
`u64` and stops on overflow.

| Existing theorem | Statement and relevant comparison class | Freshly checked axioms |
|---|---|---|
| `EditableChordSquare.assembles_iff_vertex_labels` | Vanishing face defects iff endpoint differences of four vertex labels reproduce every edge | `propext`, `Quot.sound` |
| `EditableChordSquare.minimumCost_spec` | `none` excludes every permitted repair; `some n` is attained and bounds every permitted edit's Hamming cost below | `propext`, `Quot.sound` |
| `HiddenChordSquare.equal_finite_cost_iff` | Both hidden completions have the same finite minimum iff side parities differ, an outer edge on each face is permitted, and that minimum is 1 | `propext` |
| `HiddenChordSquare.no_common_edit` | No single edit repairs both completions, for any supplied permission mask | `propext` |
| `HiddenChordSquare.observation_resolves_iff` | Assuming both completions feasible, a policy selecting a minimum edit from a supplied report exists iff the two reports differ | `propext`, `Quot.sound` |
| `PricedHiddenChordSquare.cheapest_adaptive_policy` | With both completions feasible, one cheapest read attains the least worst-case observation price among all correct adaptive trees, including repeat reads | `propext`, `Quot.sound` |
| `PricedHiddenChordSquare.adaptiveOpt_eq_cheapest` | The generic priced-observation optimum on this instance equals the cheapest of the three read prices | `propext`, `Quot.sound` |
| `PricedHiddenChordSquare.equal_unit_total_optimum` | When each completion's minimum edit costs 1 in the same unit, the least worst-case acquisition-plus-edit price is `cheapest + 1` | `propext`, `Quot.sound` |

The fresh module checks cover 9 + 7 + 9 public theorems. No additional axiom
dependencies were admitted; no `sorryAx` or `Classical.choice` occurs in their
reported dependency sets. These statements are not proofs about the Rust
parser, provenance service, electronics, or arbitrary mathematical structures.
The adapter has no new theorem whose axioms could certify the implementation.

**Performed checks**

The [machine-readable summary](results.json) records commands, observed results,
finite coverage, and source hashes. The [fresh Lean check output](lean_checks.json)
records the exact source hashes and every checked theorem's dependencies;
historical verification receipts were read and left unchanged.

- The new S1 suite passes all 14 tests when the explicit Lean test is included:
  11 contract/runtime/census tests, 2 CLI tests, and 1 compile-fail API test.
- All 1,024 word/permission-mask pairs match direct vertex-label enumeration.
  Their minimum-cost counts are 256 at 0, 512 at 1, 120 at 2, and 136 infeasible.
- All 392 both-feasible public cases run at every price triple in `{0,1,2,3}³`:
  25,088 policy cases and 50,176 executions, including the existing 10,584
  positive-price cases. This is exhaustive over that finite grid, not all
  natural prices. The other 120 public cases return matching residuals without
  observing or exposing the actual chord.
- The new Lean comparison agrees on 1,024 complete sets of minimum edits,
  96 informative read values, and the generic adaptive optimum for all 64
  price triples on the specified two-state fixture.
- All 10 existing chord-square tests pass, including their 3 explicit Lean
  comparisons. The existing ordinary suite has 7 tests.
- Twenty semantic mutations remain rejected after recomputing the record
  digest. Additional tests cover bad hashes, stale source versions and requests,
  missing ledger origin, duplicate/unknown wire fields, invalid syntax, price
  ties, zero budgets, edit stops, overflow, replayed issue requests, wrong fixture
  values, and refusal to overwrite an existing receipt file.

The full offline Rust workspace build passes. Its test command reports
**3,432 passed, 0 failed, 6 ignored** across 366 harness results, including empty
binary harnesses. Four ignored Lean comparisons relevant to S1 were separately
executed and passed. The two remaining ignored tests are the existing audit-gate
receipt consistency test and the 42-mutant Lean suite; neither was run. The full
pinned `lake build` passes with **382 jobs**; the new census adapter was compiled
and executed explicitly by its integration test.

Full workspace and gate outcomes are recorded in `results.json`.
The full Rust command uses the repository's normal default test configuration;
environment-gated expensive mutation suites are not enabled by implication.
The required Cargo and Lake gate commands are run directly because the
`local-gate` wrapper is not installed on PATH. The advisory selector has its
own coverage limits; its worktree run reported `INCOMPLETE` because the new
census and three proposal data files have no declared watcher. It is advisory;
the explicit S1 comparisons cover the census. This report does not present that
selector result as a clean gate receipt.

**Scope that remains open**

The observation authority is an admission, implemented here as an in-process
fixture with a private hidden bit and an issued-reading ledger. Hashes provide
binding and integrity, not authenticity. The API prevents ordinary field access,
not hostile-process memory inspection. No claim of physical witnessing follows.

This profile requires both hidden completions feasible. It charges successful
admitted reads and reserves planned edits, while reporting measured wall time
separately. It does not establish external refusal history, transport costs,
hardware energy, a performance win, a verified compiler, or generic DER-340
independent-oracle coverage. It adds no objects/functions/general relational
queries, firmware, new hardware, or swarm experiment. Those require the next
agreed slice after review of this result.
