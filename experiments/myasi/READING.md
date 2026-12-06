# Reading ledger

This ledger records the reading pass that preceded `PROPOSAL.md`. It is an inventory of what was opened and what was left unread. Agent reports are reports. They are not new theorems, and they were not rebuilt in this session except for the two checks named at the end.

The cap was forty subagents at once. Forty were already running. No further reader was spawned. Two of those forty were still working when the folder was begun. Their reports arrived before this ledger was written: the PFP derivation tree, and the second half of `fm/lean` outside `Math/`.

## Library query, this session

The query used `omega_library` through `apps.codex_search.pg_library.library_v2`, lexical search only. No embedding was requested and no embed job was started.

Census printed by that connection:

| Count | Value |
| --- | ---: |
| works | 10979 |
| spans | 498675 |
| texts | 487023 |
| embeddings | 487023 |
| embed jobs | 0 |
| embed claims | 0 |

`omega_library.search_lexical` ranks with `plainto_tsquery`, so every word must occur in the same span. These queries returned no row:

- `S(n) obstruction glyph witness`
- `report fiber descent constant`
- `self-authorization witness`

Single-word queries returned the top three stored spans. They are external library titles. They are not Omega results, and they are not the witness tower.

| Query | Top stored titles | Call numbers | Lines |
| --- | --- | --- | --- |
| witness | Why Did Apple Fall: Evaluating Curiosity in Large Language Models; arXiv:1004.3281v1; Reviews: Topological Distances and Losses for Brain Networks | 00.00.00.021670; 00.00.00.019546; 06.01.05.013661 | 1849-1874; 330-357; 1268-1298 |
| obstruction | Graph Parameters, Universal Obstructions, and WQO; SAT Backdoors: Depth Beats Size; the same graph-parameters work, next span | 04.01.08.014647; 04.01.08.014568; 04.01.08.014647 | 1285-1316; 174-205; 1313-1348 |
| glyph | The Ancient Astronomy of Easter Island: Venus and Aldebaran; The Ancient Astronomy of Easter Island: Aldebaran and the Pleiades; A Note on the Rapanui Lunar Calendar | 01.03.02.013171; 01.03.02.013227; 04.01.08.013036 | 209-253; 1097-1120; 139-172 |
| Riemann | mathematicians_reference_book, three neighbouring spans | 01.03.02.015552 | 18744-18794; 18790-18839; 18836-18882 |

The S(n) rule used in the proposal is the git note `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md`, lines 13-33, read in this session. The demand account and the obstruction fixtures are `atlas/archive/000_genesis/002_sn_mssn/code/sn_mssn_checks.py`, the `demand_account` function at lines 67-92, `recovery_counterexamples` at lines 122-151, `graph_component_report` at lines 273-288, `two_point_obstruction` at lines 318-325, `triangle_obstruction` at lines 333-341, and `fiber_descent` at lines 349-365.

## What the readers returned

Each row is one reader's report. "Opened" means the reader said it opened those files. It does not mean this session re-read them line by line.

| Area | Reader | What that report covers |
| --- | --- | --- |
| U0 eschaton and `GENESIS.md` | `…8e4c60099907` | Existence does not recover which answer. Rung 7 is unmet. |
| S(n) core checks | `…8e69317fa5f7` | Demand account, identity repair, two-point, triangle, fiber descent. |
| Genesis papers, docs, Lean, code | `…8e998c994566` | Realizations do not extend Genesis. Closure does not mint the next demand. Budget exhaustion is not impossibility. |
| Computation archive | `…8f54c2c4acf5` | CMP-000-031 left open. A continuation loop is not an agent. |
| Cognitive warfare | `…8f1373052923` | Split fiber, finite report carrier, local green against a global obstruction, self-score against recovery. |
| Experiments ASI folder | `…8f766fb655d7` | Custody of external answers. `OpenTerms.lean` is a finite-policy check. `AuthorityEffect: None`. |
| Chalmers | `…8f8a3a05f91f` | Outcome S2. Consciousness bridges left open. |
| Finite to continuum | `…8fae30ae6ab1` | Inverse-of-three on the integers. OWE-10 left open. |
| Hamilton-Noether | `…8fb7da1c7ac8` | A supplied force covector. Balance under an added law is a separate record. |
| Finite QM and the sign problem | `…8f37f7cf8337` | Cancellation is not emptiness. The master dichotomy is refuted in that archive's own terms. |
| Riemann experiment tree | `…902e2242a9dc` | CLAIM-RH left open. One shared error budget. |
| RSA-break experiment and `experiments/README.md` | `…903ea54a074d` | No classical break. RSB-05 left open. Experiments are probes until they land. |
| Product paper ripper | `…900dd12ce6a4` | Refuses reading a render as experience. |
| MUB prose and DAG | `…8fcd9a43c95f`, `…906b066a3f84` | Do not mint N(6) = 3. |
| Projection experiment | `…901c3edee53d` | Points at `fm/lean/ReportDescent.lean`. |
| Simplex AutoP and cosmos | `…8fd6c0a320a0` | A proof clause is an opaque witness. |
| Projection archive, early folders | `…8ef2507a1765` | Separate the named maps. |
| U0 experiment derivations | `…9048dfb990c6` | Twenty files, each with `AuthorityEffect: None`. |
| U1 genesis | `…8e726b43dc02` | Carroll's stage index and `Perm n` are different. No self-updating agent is constructed there. |
| Genesis ongoing | `…8e8ec81f9e87` | Four change kinds. Adding `xrx` is obstructed. |
| Root `dag/derivations` index | `…908b30b34e80` | Tree layout and the claim-ledger opening. Derivation bodies were not the assignment. |
| Education mirror witnesses | `…90b9e6c2f0c4` | A local receipt moves only along a supplied law. |
| Projection obstruction, later folders | `…8f05174eb7f3` | Several master rows marked for correction. `AuthorityEffect: None`. |
| LGGR volumes and chord squares | `…8f2cfdebb7eb` | A fixed report cannot split histories it already identifies. Stagewise success is a separate record from a solution in the original carrier. |
| Pregenesis MSS-N | `…8e589c461866` | Chain retraction and language retraction. A grammar does not authorize a rewrite. |
| WDP ledgers and prose | `…8ea06bfda378` | Edition notes. GEN-WDP-O01-O05 left open. |
| WDP Lean headers | `…8ec2b7e759b1` | Header theorems on acceptance, self-authorization, and fiber constancy. Not rebuilt. |
| Obstruction calculus, earlier folders | `…8ede48367780` | Descent when the fiber is constant. An empty fiber does not authorize a missing preimage. |
| Obstruction calculus, later folders | `…8ee07f54a171` | A pass bit is not a license for the next edit. A lift request does not authorize a lift. |
| Majorana slice | `…8f4d857e487b` | A face-syndrome detector can be inadequate. Budget exhaustion returns inexact. |
| PFP archive and simplex | `…8f626b61b2c6` | Four records stay apart. `certified_implies_authorized` stays false. |
| PFP atlas and operads | `…8ff802cbed7a` | `composeAt` refuses ill-typed grafts. Atlas grades nothing. |
| PFP experiment core | `…8fe9ddf34b97` | The deposit does not promote into root dag, Lean, or Rust. A proposal is not an execution. |
| External papers | `…8f97c02115ca` | Intake notes. Stored titles are not Omega results. |
| `fm/lean` outside `Math/`, first half | `…909217d099e0` | Report descent, local/global obstruction schema, agent-composition monitors. No lake build. |
| WDP code tree | `…8eb0d5bb634d` | 1,135 files inventoried. Package entries and READMEs opened. Receipts recompute digests. An authority effect other than none is refused. |
| Every `dag/derivations` tree | `…907d29219527` | Five trees. The live root tree was counted at 11,401 files. Selected S(n) and obstruction notes were opened. Most markdown bodies were not. |
| `fm/lean` outside `Math/`, second half | `…90a91301dee1` | No self-improving agent declaration in that half. Held-out adoption gate and a demand stepper withhold unbounded competence. Not rebuilt. |
| PFP `experiments/pfp/dag` | `…905803d44424` | 3,715 files. All 683 markdown files opened. Every derivation note there begins `AuthorityEffect: None`. A recorded node is not a check that the step holds. |

The short ids are the suffixes recorded for the first batch. The last four rows use the same suffix form; their full ids begin `01a24d5f-2e64-7c52-9bac-`.

## Gaps

Literal "every file" was not achieved.

- `fm/lean/Math/` is on the order of 97,000 Lean files and was excluded.
- `fm/lean/Archive` was not read by the second-half reader.
- The first half of non-Math `fm/lean` was scanned for declarations, not proved again.
- Root `dag/derivations` has about five thousand markdown files. The tree finder opened the roots and a handful of S(n) and obstruction notes.
- The computation-archive derivation tree and the simplex derivation JSON were counted. Their bodies were sampled or skipped.
- Genesis-ongoing, Majorana Python, Riemann Lean, and WDP `derivation_controls` were inventoried past the files named in the reports.
- PFP workflow JSON, zips, and PDFs were named. They were not byte-read.
- The parent session read `dag/derivations/05_mssn_sn/README.md` and the first forty lines of `fm/lean/ReportDescent.lean`. It did not lake-build either tree.
- Object files, caches, and the retired schema `omega_library_old` were left alone.

## Checks in this session

`python experiments/myasi/test_myasi.py` printed `myasi checks passed`.

`lean` 4.33.0, the version in `fm/lean/lean-toolchain`, exited 0 on `experiments/myasi/Myasi.lean`. The axiom list was not printed. No `lake build` of `fm/lean` was started.

## Authority

`experiments/myasi` has `AuthorityEffect: None`. The library rows above are stored titles. The reader rows are coverage notes. Neither set lands a DAG claim.
