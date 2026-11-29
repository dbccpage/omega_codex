# Omega Codex Eschaton — Companion Lessons, Runnable Packet & Campaign Epic

**AuthorityEffect:** None.

Canonical educational packet and campaign coordination home paired with [`../../../lean4/OmegaCodexEschaton/`](../../../lean4/OmegaCodexEschaton/README.md), the pinned `19L57G1` (`f7bc4af97ed616c9f03c791dc038ae65146bd9ff`) source review ([`../cosmology/source-review.md`](../cosmology/source-review.md)), and the reproducible seed archive ([`../../../_ow/oc_eschaton/`](../../../_ow/oc_eschaton/README.md)).

## 1. Campaign Charter, Team Roles & Saga/Story Roadmap

- **[EPIC_OMEGA_CODEX_ESCHATON.md](EPIC_OMEGA_CODEX_ESCHATON.md)** — Five-member operating agreement (**Jeremy**, **ChatGPT**, **Codex**, **Gemini**, **Grok**), anti-mess git/worktree/build fences, 6-part slice Definition of Done, and Sagas `S0`–`S7`.
- **[Codex_Eschaton_Reconstruction_Prompt.md](../../../_ow/oc_eschaton/Codex_Eschaton_Reconstruction_Prompt.md)** — Ready-to-send operational prompt for Codex aligned with the repaired PR #610 seed and Story `S1.1`.

The [coverage ledger](coverage_ledger.json) records the source populations and declaration-level decisions. [Lesson 001](Genesis_Reconstruction.md#read-the-bridge-in-lean) follows the first compiled correspondence.

To resolve the ledger's pinned subtrees into individual paths and Git blobs, run these commands at the repository root. The checker verifies the recursive Genesis tree against its Merkle root, reconciles the 560 frozen Lean files with the existing source index and checks each reviewed declaration against pinned source. Add `--list` for the baseline TSV. Content dispositions apply only to named declarations.

```sh
gh api 'repos/dbccpage/19L57G1/git/trees/17a3c22a8ceed7704f8a30095bb1246c491ec324?recursive=1' > genesis-tree.json
python education/4_genesis_primitives/omega_codex_eschaton/audit_coverage.py genesis-tree.json
```


## 2. Working Notebook & Runnable Companion Packet

- **[Genesis_Reconstruction.md](Genesis_Reconstruction.md)** — Working notebook (Edition 0.2: Lessons 000–002 + worked 3-point map-preservation extension + verification scope).
- **[Primitive witness lesson](Primitive_Witness.md)** — Test which terms force two different ends, then try to realize the three-card relation with piles.
- **[Pointed occurrence lesson](Pointed_Occurrence.md)** — Send the two ends of an arrow to a target, then test whether they account for every place.
- **[Report collision lesson](Report_Collision.md)** — Compare silent and counted refusals, then move the same reporting window along a six-position chain.
- **[Stage and refinement lesson](Stage_Refinement.md)** — Try two return trips from one red report, then test which pairs meet the three obstruction gates.
- **[Closure and continuation lesson](Closure_Continuation.md)** — Move three cards to see why separating a demanded pair can break a previously usable update.
- **[Network fidelity lesson](Network_Fidelity.md)** — Follow two labels around a square and compare what returns after four reversible moves.
- **[What makes the empty sheet change?](Supply_and_Demand.md)** — Compares two histories on one empty sheet, then follows the returned demand through a two-step budget.
- **[What does it cost to tell two data apart?](Response_Prices.md)** — Compares item-only and arity prices on the two supplied separation tasks.
- **[When do all local readers miss the same distinction?](Window_Capacity.md)** — Counts common windows and records the disposition of all twelve parked files.
- **[Can repairing a view add a vertex?](Passage_Attachment.md)** — Counts the separately supplied attachment blocks along a mixed passage trace.
- **[Why do the corners cancel?](Boundary_Weights.md)** — Traces both deletion orders and compares the balanced and least-cost residuals.
- **[What can a table of interpreters describe?](Interpreter_Limits.md)** — Builds a missing row and compares two total extensions that agree on every code.
- **[How many ways can two entries tell 1 from 2?](Reading_F_Classes.md)** — Tests the arity bound behind five Reading F repairs and maps 18 research directories.
- **[What can the last page of a history tell you?](Succession_and_Duration.md)** — Replays the same ending with different gaps and maps the 35 execution and succession projects.
- **[Can you read the inside from the boundary?](Transport_and_Obstruction.md)** — Compares the outer loop with its two faces and traces the 19 transport, parity and cost projects.
- **[What does a zero report let you conclude?](Observer_Visibility.md)** — Tests how large a difference a zero report can hide and completes the pinned research inventory.
- **[Which end did you erase?](Witness_Erasure_and_Budget.md)** — Color the six-row Fano patch, choose a section and prepare a unary budget.
- **[What would calibrate a clock?](Clock_and_Cone.md)** — Synchronize three clocks and compare two rules that agree on the null cone.
- **[Can one mark serve nine questions?](Finite_Quantum_Fixtures.md)** — Test a shared assignment on nine rows and compare quadratic and cubic three-path readings.
- **[Does agreement at every finite stage give you a world?](Crossover_Questions.md)** — Compare finite prefixes with global realization and state three typed questions for a cosmological crossover.
- **[What could two parties recover from the same report?](Campaign_Audit.md)** — Reconciles both source inventories and tests the cost of recovering one finite readout.
- **[Classroom checks](lesson_checks.py)** — Run the finite examples and packet hash audit. The [committed report](verification/local_python.json) lists each check and its result.
- **[machine_context.json](machine_context.json)** — Pinned source/receipt SHA-256 digests, 75-file `Derivation/` census (62 umbrella + `LocalStrategy` + 12 `ParkedAudit`), and lesson declaration map.
- **[verification/local_python.json](verification/local_python.json)** — Deterministic output of `python lesson_checks.py`.

## 3. Single-Source Visual Handout (`DiffInterface`, `ObsDescent`, and Positive-Rational Scale Quotient)

Generated and verified from one canonical source by **[generate_handout.py](generate_handout.py)** (`python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --check`):

- **[projection_quotient_descent.md](projection_quotient_descent.md)** — Valid GitHub-Flavored Markdown (sequential *"Plain English"* and *"Exact mathematics and example"* sections; zero code blocks inside pipe tables).
- **[projection_quotient_descent.html](projection_quotient_descent.html)** — Synchronized print-styled two-column HTML visual guide.
- **[projection_quotient_descent.pdf](projection_quotient_descent.pdf)** — Synchronized 3-page two-column PDF rendered via headless Edge and visually checked via PyMuPDF page previews.
