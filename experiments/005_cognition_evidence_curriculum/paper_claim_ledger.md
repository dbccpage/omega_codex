# Paper claim ledger

Status labels introduced 2026-12-17: `PROVED` — kernel-checked; for imported owners the canonical statement lives in the named Aleph module and is exercised by `lean/CecWitnesses.lean` (compiled against an assembled closure at the pinned toolchain); for bridges, the statement is new in this artifact. `CHECKED` — executed finite verification (`decide`/`#eval`). `REFUTED` — established counterexample. `CONJECTURE` — unresolved. `UNVERIFIED` — not independently checked. Rows CEC-01..CEC-08 are unchanged in substance; CEC-03/05 status notes updated to cite imports.

| ID | Claim in the teaching paper | Status and boundary |
| --- | --- | --- |
| CEC-01 | A reserve total of 100 is compatible with both `(80,20)` and `(120,-20)`. | Finite arithmetic example. The total alone does not determine reserve B or individual nonnegativity. |
| CEC-02 | Embodied, embedded, enactive, extended, and affective cognition can serve as research lenses. | Proposed framing. No five-part cognitive architecture is established. |
| CEC-03 | A report determines a requested query exactly when that query is constant on each report fiber. | PROVED by the imported owner `Aleph.«0.0.0.0.3.Obstruction»` (`realized_fiber_decode_iff`), imported and exercised in `lean/CecWitnesses.lean` (see also experiment 004's artifact, where it is the central factorization theorem). |
| CEC-04 | A hash can detect byte changes relative to a trusted reference. | Byte-integrity claim only. A hash does not establish truth or source authenticity by itself. |
| CEC-05 | Evidence transfer, evaluation, correspondence, obligations, and authorization are separate conditions. | PROVED at the finite core in `lean/CecWitnesses.lean` via imports: receipt scope does not extend (`scope_does_not_extend`), an empty receipt establishes nothing (`empty_receipt_establishes_nothing`), checked evidence does not construct authorization (composed in `refuse_when_evidence_cannot_resolve`), custody controls reject uncalibrated/unlinked records (`custody_controls` via `ExternalRecord.admissible`). Owners `Aleph.«0.8.6.0.0.ProposalFidelityCore»`, `Aleph.«0.0.0.0.5.AuthIncompleteness»`, `Aleph.«1.2.0.0.45.SituatedInquiry»`; the full custody/authority modules `Aleph.«0.8.6.0.2.DetectorCustody»` and `Aleph.«0.8.6.0.3.AuthorityFirewall»` remain owner-verified references (not imported in this slice). |
| CEC-06 | Costs should distinguish acquisition, handling, verification, computation, error, and who bears them. | Proposed measurement design. No performance or welfare result is reported. |
| CEC-07 | Earlier personal reports do not establish intent, a scam mechanism, or neurochemical causation. | Scope boundary and withdrawal of stronger earlier characterizations. |
| CEC-08 | A learned ranker may propose observations but should not exclude compatible possibilities without evidence. | Research hypothesis. No cognitive model is trained or validated here. |
| CEC-09 | A system can reproduce a correct answer while no checked trace warrants it; a warranted answer stores the criterion and is sound in every model. | PROVED: `hardcoded_answer_without_criterion`, `warranted_answer_preserves_criterion`. Owners `Aleph.«1.1.3.0.0.WitnessedReasoning»` (`Derivable`, `Models`, `CheckedTrace`, `inert_seed_derives_nothing`, `derivation_sound`) — imported. This is the formalization of "reproduces an answer" versus "preserves the criterion". |
| CEC-10 | Executable lessons support independent replay: a verified lesson derives its goal for any re-running checker. | PROVED + CHECKED: `demo_lesson_checked`, `demo_lesson_derives_goal` (owner `Aleph.«1.1.3.0.1.ExecutableReasoning»` : `checkStep`, `replay`, `replay_sound`, `checkProof_sound` — imported); the demo lesson replays (`replay demoTheory [] demoLesson = some [0, 1]`). |
| CEC-11 | Correct answer with incorrect criterion. | PROVED + CHECKED: `correct_answer_incorrect_criterion` (toy contract; owner `Aleph.«0.0.0.0.5.AuthIncompleteness»` — imported). |
| CEC-12 | Correct answer without sufficient evidence. | PROVED: `correct_answer_without_sufficient_evidence` (`complete_receipt_decides_toy_contract` with the split-fiber refusal — imported). |
| CEC-13 | Retained criterion under changed presentation; a collapsing encoding loses it. | PROVED: `criterion_retained_under_reencoding` (positive) and `collapsing_encoding_loses_criterion` (negative). Owner `Aleph.«0.0.0.0.7.CriterionRetention»` (`exactRecovery_implies_judgedRecovery`; `judgedRecovery_does_not_force_exact`) — imported. |
| CEC-14 | Failure of transfer despite successful repetition. | PROVED + CHECKED: `repetition_success_does_not_transfer`; owner `Aleph.«1.2.0.0.45.SituatedInquiry»` (`rehearsal_succeeds_locally_fails_transfer`) — imported. |
| CEC-15 | Successful correction following a witnessed obstruction. | PROVED: `correction_after_witnessed_obstruction`; owner `Aleph.«0.0.0.0.4.Refinement»` (`joint_adequate` via `paired_factors`, `paired_separates`) — imported. |
| CEC-16 | Refusal when the evidence cannot resolve a distinction, as a distinct verdict. | PROVED + CHECKED: `refuse_when_evidence_cannot_resolve` (`refusedBudget ≠ refuted ≠ supported`); owners `Aleph.«0.0.0.0.5.AuthIncompleteness»`, `Aleph.«1.2.0.0.45.SituatedInquiry»` — imported. |
| CEC-17 | A finite teaching experiment establishes general intelligence, consciousness, alignment, or autonomous authority. | REFUTED as a reading of this slice: every result is a finite statement on a declared synthetic carrier with an explicit axiom census; no such claim is made or derivable here. |

## Open evidence obligations

- Verify empirical catalogue claims against primary sources before presenting them as findings.
- Specify populations, definitions, measurements, uncertainty, and confound controls for proposed studies.
- Independently replay executable ledgers before claiming their behavior.
- Evaluate proposed policies against explicit baselines and held-out cases.
- Wire the experiment's Lean artifact into a Lake target that imports the Aleph aggregate, so the assembled-closure compile becomes an aggregate compile (see `paper_change_log.md`, 2026-12-17).
