# Epic plan: one computation monograph

**AuthorityEffect:** None

**Status:** plan for a later edition. This file is not `paper.md` and it discharges no node.

**Census:** [comp_merge.jsonl](comp_merge.jsonl), 676 rows, written 2026-11-28 from `experiments/computation` and `experiments/z_jhc`, excluding gitignored build caches and local PFP runs.

**Manuscript to be written:** [paper.md](paper.md) under `experiments/computation/`. The current text is the v0.1 index of the 32 open nodes. The monograph edition replaces that index voice and keeps the node table.

## What this plan decides

Write one manuscript that a reader can follow from a supplied U0 occurrence to classical computation, then to qubits and quantum computation, and then to an explicitly open question about intelligence and artificial superintelligence (ASI).

The route already has cards, companions, Lean modules, Rust checks, and a review note. It does not have a measurement of an agent against a human reference. The monograph states that stop in its own chapter. It does not fill the stop with a ranking.

New prose in the monograph uses **terms**: what must hold between the parties for a result to count. Existing source files keep their present wording until their own rename.

## What the census is

Each row of [comp_merge.jsonl](comp_merge.jsonl) has `file_name`, `location`, `grep`, and `summary`. The summary is a short extract. A keyword miss in that extract is not a proof that the file is silent, and a keyword hit is not a reading.

Counted on this checkout:

| Kind | Count |
| --- | --- |
| Markdown | 175 |
| JSON | 139 |
| Python | 129 |
| Lean | 92 |
| Rust | 75 |
| YAML | 31 |
| PDF | 11 |
| JSONL | 8 |
| Other | 16 |
| **Rows** | **676** |

| Tree | Rows |
| --- | --- |
| `experiments/computation/dag` | 189 |
| `experiments/computation/code` | 131 |
| `experiments/z_jhc/pfp_classical_computation` | 79 |
| `experiments/computation/lean` | 78 |
| `experiments/computation/rust` | 78 |
| `experiments/computation/from_u0_to_computation` | 38 |
| `experiments/computation/sources` | 35 |
| `experiments/computation/witnessed_difference_erasure` | 18 |
| `experiments/z_jhc/_encyclopedia_intake` | 8 |
| Package notes and `z_jhc` essays | 22 |

A search of file name, location, and summary for `intelligence` returns no row. The intelligence and ASI wording lives in the body of [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md), whose census summary is only the title. The monograph chapter has to cite that section by reading it, not by treating the JSONL extract as the argument.

## Claim ceiling for every edition

These rules bind the writing. A later slice that breaks one of them is out of scope for this plan.

1. Every `CMP-000`-`CMP-031` row stays `OPEN`. A chapter may quote a card. Quoting it does not change the node bucket.
2. Companion ledgers stay companion ledgers. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) are cited. Their rows are not imported as discharges. `OWE-51` stays open there.
3. Graph edges stay `requires_review_of` and `provides_comparison`. Neither kind is written up as a proof transfer.
4. External PDFs under `sources/google_cogentic/` and the VP/VNP and ETH notes stay comparisons. A factorization paper, a counting identity, or a quantum algorithm on a promise does not decide P versus NP.
5. A lower bound or a minimum names its task, its comparison class, and its cost measure.
6. Checked mathematics is reported as the named statement and its host. The monograph does not promote a finite replay, a full reading mark, or a source hash into a general physical or publication claim.
7. Intelligence, ASI, and "beyond ASI" enter only as the operational proposals already written in [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md). No file in the 676 measures the proposed human comparison.
8. Card bytes under [dag/derivations](dag/derivations), `source_inventory.jsonl`, and pinned blob URLs stay frozen in these editions. Broken relative links inside cards are a separate repair, because editing them changes hashed evidence.

Ledger words: `RECORDED` for a census or pointer checked while writing the edition; `OPEN` for an obligation. Do not use a discharge word for an open node.

## The arc

The reader should be able to see six stretches. Each stretch names the question, the terms it needs, the files that carry it, and the inference it must not draw.

### 1. Supplied U0 and the witnessed step

**Question.** What is supplied when the manuscript says U0, and what internal step can be witnessed on those terms?

**Terms.** `HOST`, `REL`, `ORBIT`, `REFERENCE`, and the seven comparison terms on the graph, including `TERM_UNORDERED_PAIR_WITH_REPETITION`, `TERM_DECIDABLE_EQUALITY_ON_H`, `TERM_DIRECTED_NONINJECTIVE_STEP`, and `TERM_EQUAL_INITIAL_CONDITION`.

**Files to bind.**

- [dag/derivations/cmp-001.md](dag/derivations/cmp-001.md), [cmp-002.md](dag/derivations/cmp-002.md), [cmp-003.md](dag/derivations/cmp-003.md)
- [z_jhc/fugu.md](../z_jhc/fugu.md), [z_jhc/witnessed_internal_transition.md](../z_jhc/witnessed_internal_transition.md)
- [z_jhc/pfp_classical_computation/](../z_jhc/pfp_classical_computation/) for the host verifier and the fixed-terms transition packet
- [from_u0_to_computation/paper.md](from_u0_to_computation/paper.md) as the companion, not as a discharge

**May say.** On the stated comparison, an unordered self-coupling has a symmetry-respecting non-injective update whose successor does not determine the predecessor. The PFP package checks that construction against its packet.

**Must not say.** That a bare two-element carrier selects a pole by itself, or that the companion manuscript has closed U0.

### 2. Naming, rewriting, machines

**Question.** How does a supplied distinction become a name, a rewrite, a tape, and one interpreter?

**Terms.** `RULES`, `RESOURCE`, `MACHINE_ENCODING`, `VERIFIER_INPUT`.

**Files to bind.**

- Cards `CMP-004` through `CMP-012`
- [from_first_mark_to_quantum_computing.md](from_first_mark_to_quantum_computing.md) §§1-2
- [computation_proofs.md](computation_proofs.md) §1
- [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md), section "Computation, classical machines, and bits"
- Lean under [lean/](lean/) and [from_u0_to_computation/lean4/](from_u0_to_computation/lean4/), Rust under [rust/](rust/)

**May say.** A binary readout needs a carrier, coverage, and a naming convention. A fixed interpreter's halting claim and its output-decoding claim are different statements and keep their own hosts. Supply of fresh marks is a separate term from a finite configuration set.

**Must not say.** That a computable interpreter is a polynomial-time simulation, or that output decoding is settled wherever halting equivalence is cited.

### 3. Cost, search, and what erasure changes

**Question.** What is the task, the encoding, and the cost, and which distinctions does a record throw away?

**Terms.** `COST`, `FORMAL_POLYNOMIAL`, `COUNTING_DOMAIN`, `ALGEBRA`.

**Files to bind.**

- Cards `CMP-013` through `CMP-019`, plus comparison cards `CMP-028`, `CMP-029`, `CMP-030`, `CMP-031`
- [p_vs_np_and_eth_from_genesis.md](p_vs_np_and_eth_from_genesis.md)
- [from_first_mark_to_quantum_computing.md](from_first_mark_to_quantum_computing.md) §§2-4
- [witnessed_difference_erasure/paper.md](witnessed_difference_erasure/paper.md) and its ledger
- [computation_proofs.md](computation_proofs.md) §1.11 and §3
- Projection notes linked from [README.md](README.md): witness payload, leaf multiplicity, sorting thresholds, oracle cost
- Cogentic PDFs and READMEs under [sources/google_cogentic/](sources/google_cogentic/) as external comparisons

**May say.** In the stated tape model, polynomial-time decisions are closed under erasing a polynomially bounded witness exactly when P equals NP in that model. Ordinary P versus NP remains open (`OWE-51`). A signed-sum identity is a counting statement. An ETH consequence needs its own transfer and instance parameter.

**Must not say.** That a projection example, a Cogentic factorization runtime, or a quantum promise algorithm has closed P versus NP.

### 4. From a classical gate to a qubit

**Question.** Which extra structure turns a reversible classical update into a quantum state, a gate, and a readout?

**Terms.** `TWO_QUBIT_PRODUCT_RETRACTION`, `XX_QUARTER_TURN`, `COMPUTATIONAL_BASIS_READOUT`, `ENDPOINT_READOUT`, `RANDOMNESS`.

**Files to bind.**

- Cards `CMP-020` through `CMP-025`
- [from_first_mark_to_quantum_computing.md](from_first_mark_to_quantum_computing.md) §§5-6
- [computation_proofs.md](computation_proofs.md) §2, including the qubit case on Bloch vectors
- [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md), section "Qubits and quantum computation"
- Python workers now at [code/exact_qi_circuit_replay.py](code/exact_qi_circuit_replay.py), [code/toffoli_and_ski_check.py](code/toffoli_and_ski_check.py), and [code/multiway_causal_check.py](code/multiway_causal_check.py), together with their evidence receipts under `from_u0_to_computation/evidence/`

**May say.** A permutation of an orthonormal basis preserves the inner product. Phase, tensor product, and the Born rule are further terms. Exact finite circuits in the repository cover stated Deutsch-Jozsa and Grover cases. Uniform general-width compilation and a device noise model are separate obligations (`CMP-024`, `CMP-025`).

**Must not say.** That a finite gate table is a fault-tolerant quantum computer, or that BQP has swallowed NP.

### 5. Physical readout and the engine loop

**Question.** What would connect a formal state to a named device, and what does the engine do when a report is finished or blocked?

**Terms.** `PHYSICS`, `HOST`, `RULES`, `COST`, `RESOURCE`.

**Files to bind.**

- [dag/derivations/cmp-026.md](dag/derivations/cmp-026.md), [cmp-027.md](dag/derivations/cmp-027.md)
- [dag/derivations/catalog_limits.md](dag/derivations/catalog_limits.md) for the noise-schedule counterexample already on the card
- [dag/derivations/report_verdicts.md](dag/derivations/report_verdicts.md)

**May say.** For one depolarizing schedule, per-step noise does not force the retained-distance product under one half at every finite depth. A named device still needs its own preparation, gate order, readout, and error model. The continuation loop is specified as continuing, completing, or returning an obstruction with a charged cost. Its Lean and Rust receipts are pending. Individually compatible reports can lack a common execution.

**Must not say.** That the repository has performed the physical observation, or that the loop is an agent.

### 6. Intelligence and ASI, as an open operational question

**Question.** Under which task, observation, budget, and comparison class would an agent be ranked, and what is absent from this file list?

**Terms to require before any ranking sentence.** A task family, an observation channel, permitted actions, a feedback protocol, and budgets for time, memory, data, and tools. The cost measure is the declared budget. The comparison class is the set of agents scored on that same family. A scalar order needs published weights. Without those, two profiles can cross and the order is not total.

**Files to bind.**

- [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md), section "Intelligence, ASI, and beyond ASI", and priority 4 in "Research priorities and decisive tests"
- The atlas pointers already cited there, left as citations to their pinned revision
- This census, as the witness that no row is an intelligence measurement

**May say.** The review proposes a capability profile and a human-reference test for ASI. It also records an incomparable pair: two equally priced one-query policies on two hidden bits, with profiles `(1, 1/2)` and `(1/2, 1)`. It records that matched records which demand opposite answers cap success at one half for a policy that sees only the record. "Beyond ASI" by adding an observation or an oracle is a different test from exceeding a declared human quantile on shared terms. The review states that none of the files in its own 144-file index measures the human comparison. The later 676-row census still has no such measurement.

**Must not say.** That any system in this repository is intelligent, is an ASI, or is beyond an ASI. That a PFP campaign, a continuation loop, or a quantum circuit is that measurement. That a benchmark win on one task meets the every-domain proposal.

The chapter ends by restating priority 4 as future work: one explicit obstruction family, a held-out protocol, a measurable human reference, then three interventions kept separate (missing observation, extra compute, changed task).

## Shape of `paper.md` when the monograph is written

Keep the five-field header on the package claim.

| Field | Monograph content |
| --- | --- |
| Statement | The manuscript records the route and the stop before an agent ranking. Nodes remain open. |
| Holds On (Terms) | The 22 graph terms, split by the two status marks already in v0.1, plus the extra task and budget terms in stretch 6, marked as required for a ranking and not supplied by this census. |
| Discharges / Extends | Census of the graph and of [comp_merge.jsonl](comp_merge.jsonl). No proof edge. |
| Counterexamples / Excluded Scope | The obstructions already on the cards, the crossed capability profiles, and the absent human-reference measurement. |
| Lean / Rust / Receipt Pointers | The node table kept from v0.1, then a short table per stretch pointing at the files above. |

Proposed contents:

1. How to read this manuscript (census, graph, authority, companions).
2. Supplied U0 and the witnessed step.
3. Names, rewrites, tapes, one interpreter.
4. Cost and erasure.
5. Qubits and bounded-error quantum circuits.
6. Devices and the continuation loop.
7. Intelligence and ASI: the open comparison.
8. Node table `CMP-000`-`CMP-031`, unchanged in status.
9. File guide: which of the 676 rows the chapters use, and which trees stay appendices (Lean, Rust, `code/`, Cogentic PDFs, PFP yaml and evidence).

The two companion manuscripts stay linked. They are not pasted in.

Model essays under `experiments/z_jhc/` (`deepseek.md`, `gemini_carbon_high.md`, `chatgpt_vs_jeremy_what_is_a_computation.md`, and the model half of `classical_computation_definitions.md`) stay sources of wording to check. They are not authorities for a chapter.

## Edition slices

Each slice is one reviewable change to `paper.md`, [paper_claim_ledger.md](paper_claim_ledger.md), and [paper_change_log.md](paper_change_log.md). No slice edits card bytes or `source_inventory.jsonl`.

| Slice | Writes | Stops when |
| --- | --- | --- |
| 0, this plan | This file, plus a pointer from the index | The plan is reviewed. `paper.md` is still the index. |
| 1 | Chapter 1 and the five-field header for the monograph frame. Ledger rows for the 676-count and the intelligence-file absence, status `RECORDED` | A reader can see the route and the stop without a new theorem. |
| 2 | Chapters 2 and 3, bound sentence by sentence to `CMP-001`-`CMP-012` and the companion pointers | Every result sentence has a card, a companion row, or an `OPEN` label. |
| 3 | Chapter 4, including `OWE-51` and the external comparison cards | No sentence closes P versus NP. |
| 4 | Chapter 5, finite circuit receipts separated from uniformity and fault tolerance | `CMP-024` and `CMP-025` remain `OPEN`. |
| 5 | Chapters 6 and 7 | The device realization and the human-reference test are both named as missing. The incomparable-profile counterexample is in the chapter. |

A slice that needs a new Lean or Rust check says so and does not invent the check. Python commands in the monograph use the paths under [code/](code/) and [code/tests/](code/tests/). The stored `python_suite_receipt.json` still lists the pre-move scan paths, so the monograph does not claim that `test_computation_road.py --check` matches that receipt.

## Checks before a slice is offered for review

- Ledger claim IDs match the manuscript one to one.
- Every `CMP-*` status in the ledger is `OPEN`.
- Stretch 6 states the task, the comparison class, and the cost measure, and states that the measurement file is absent.
- No new prose uses a certainty word for an open node.
- Relative links in the new prose resolve on this checkout. Historical blob URLs stay pinned.
- `py -3.12 -B experiments/computation/code/tests/test_registry.py` still passes if the slice touched `code/`. A prose-only slice needs a diff and a link check.
- The JSONL row count is re-read if files were added. This plan's count is 676.

## Decisions this plan is asking the review to confirm

1. `paper.md` becomes the single narrative, and the two companion manuscripts remain cited ledgers.
2. Stretch 6 is included as an open operational question taken from [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md), not as a result.
3. Cogentic, ETH, and VP/VNP remain comparison chapters.
4. Card text and the source inventory stay frozen while the monograph is written.
5. Authority stays None until a human author promotes a claim.

Until those confirmations, the next edit of `paper.md` should be slice 1 only.
