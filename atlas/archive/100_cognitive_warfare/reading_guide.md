# Cognitive warfare archive reading guide

Paper numbers follow the original series. The directory prefixes give their position in the Omega archive. The dated drafts, fixtures and receipts were imported from the cognitive warfare repository at `75e7487a7929ebeb6981f15624eef2b860ad0978`. Some links inside the historical drafts use that repository's directory layout. The links below open the Omega copies. [Migration inventory](../../../dag/derivations/cw_migration/source_receipts.md)

| Reading edition | Question | Verification |
| --- | --- | --- |
| [009 · Compressed Assertions, Warrant, and Deceptive Presentations](100_compressed_assertions_and_epistemic_integrity/paper.md) | What can a receiver check from a report, and what evidence distinguishes an encoding fault from a strategic flip? | [Finite replay and source bindings](100_compressed_assertions_and_epistemic_integrity/receipts/reading_edition.json) |
| [010 · Situated Inquiry, Coupling, Feedback, and Retained Distinctions](110_situated_inquiry_coupling_feedback_and_retained_distinctions/paper.md) | When does a stopping rule preserve a delayed payoff, and which transfer task distinguishes recall from use? | [Finite replay and stopping-time comparison](110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/reading_edition.json) |

## Where to go next

| Holding | Use in this series | Evidence to open |
| --- | --- | --- |
| 120 · Institutions, Shared Warrant, and the Suppression of Correction | Follow an assertion into institutional memory. Duplicating testimony can preserve the same error. The later edition asks whether a blocked challenge leaves a log that a future reviewer can reopen. | [Institutional paper](120_institutions_shared_warrant_and_suppression_of_correction/README.md) · [Suppression fixtures](120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/receipts/suppression_receipt.json) |
| 130 · Witnessed Constraint-Guided Repair | Use as the experimental design for selecting the next observation under a repair budget. Its common-action example explains why a decision can be warranted while several explanations are still live. The proposed engine comparison has its own success criteria. | [Repair design and comparison](130_witnessed_constraint_guided_repair/readme.md) · [Source proposals](130_witnessed_constraint_guided_repair/sources) |
| 140 · Same-Assertion Benchmark | Use as a control for a fixed claim string. One case changes salience while preserving the set of possible worlds. Another adds a permitted observation that narrows the set. | [Benchmark](140_same_assertion_benchmark/README.md) · [Reconstructed masks](140_same_assertion_benchmark/receipts/same_assertion_receipt.json) |
| 150 · Evaluation and Authorization | Trace an evaluation through the report, finding and action rules. The finding can survive withdrawal of the mandate while authorization fails. | [Paper](150_evaluation_authority_separation/README.md) · [Gate fixtures](150_evaluation_authority_separation/receipts/evaluation_separation_receipt.json) |
| 170 · Documents | Use the six-page retired-wiki curriculum to teach the distinctions. The custody note identifies the populated wiki revision. A reader looking for proof or an executed experiment can follow the corresponding paper above. | [Curriculum entry point](170_documents/cognition_evidence_curriculum/Textbook-00-Index-and-Curriculum.md) · [Wiki custody](170_documents/README.md) |
| 180 · Research | Use as an edition history. For example, compare the contextual-prediction review and its archived verification logs with the later container review's test matrix. Each record answers for its dated edition. | [October verification](180_research/2026_10_23_contextual_review/verification.md) · [November review matrix](180_research/2026_11_12_container_review/test_matrix.md) |
| lean4_owed_OWE-8032 | Use the five Lean files as source references for the outstanding rational-arithmetic port. The deficiency, gluing and cycle examples identify specific statements a future port must recover under the Omega axiom policy. | [Five source files](../../../dag/derivations/cw_migration/source/lean4_owed_OWE-8032) · [Port obligation](../../../dag/derivations/cw_migration/der_10568_bulk_registration.md) · [Coverage by source module](../../../dag/derivations/cw_migration/der_10573_gluing_cycle_repair_notes.md) |

For a lesson using the curriculum, give two readers the same claim string from Paper 013. Ask each to record which worlds the observation still permits. Then change only salience and ask them to mark any world they can now rule out. For a transfer prompt, use Paper 014's checked finding and withdraw its mandate. Score the finding and the permission to act separately. This sequence reuses the two benchmark controls and gives the curriculum a concrete transfer question. [Teaching materials](170_documents/README.md) · [Same-assertion inputs](140_same_assertion_benchmark/fixtures/positive.json) · [Authorization inputs](150_evaluation_authority_separation/fixtures/positive.json)

The suppression, same-assertion and authorization checkers each reproduced its saved JSON and returned `POSITIVE_HOLDS` and `NEGATIVE_HOLDS` for the corresponding fixtures during this review. The repair design, teaching materials, dated research and outstanding Lean sources serve the distinct roles above. [Omega's registered results and obligations for Papers 009–014](../../../dag/derivations/cw_migration/der_10525_papers009to014.md)

## Replay the reading editions

Use Python 3.12 from the Omega repository root. The verifier runs each archived Python suite, compares its JSON stdout with the stored bytes after converting stdout line endings to LF, and checks the hashes in the reading-edition receipt. Paper 010 also enumerates all 256 eight-step schedules. Both editions also replay the institutional encounter suite for the AND and teaching examples. They check their archived Lean source, printed declaration names and axiom transcripts. The historical kernel runs used Lean 4.35.0. Omega's selected formal reconstruction has its own Lean 4.33.0 receipt. [Reading-edition verifier](../../../ops/research_papers/check_reading_edition.py) · [Omega formal receipt](../../../dag/derivations/cw_migration/evidence/papers009to014_verification.json)

```sh
python -B ops/research_papers/check_reading_edition.py 010
```

Paper 009 also imports the original `witnessed_decisions` reference package. With a read-only checkout of the source revision above at `../cognitive_warfare`, run the command below. Only the eight Python files in that package are needed. The verifier checks their hashes against the migration inventory before executing the paper's suites. The corresponding Omega Rust replay lives in the cognitive warfare crate. [Pinned reference package](https://github.com/dbccpage/cognitive_warfare/tree/75e7487a7929ebeb6981f15624eef2b860ad0978/dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions) · [Rust replay](../../../code/rust/src/cognitive_warfare/src/bin/replay_papers_009_011.rs)

```sh
python -B ops/research_papers/check_reading_edition.py 009 --legacy-parent ../cognitive_warfare/dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101
```

For the AND and teaching examples cited in the papers, the institutional study supplies a separate replay at its published head. Its six export checks and its eight-volume source comparison have different inputs and results. [Study replay](../../../experiments/institutional_knowledge_transfer/README.md#replay)
