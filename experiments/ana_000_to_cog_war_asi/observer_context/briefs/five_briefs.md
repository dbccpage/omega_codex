# Five proposal briefs

Pinned archive revision: `51ef9154c86276f4bd740e93f21fe0a6f672d5bf`.
Current editions: Paper 009, Paper 010, and Paper 011 are draft 0.1, dated 2026-11-15.
Sealed or byte-audited, and not to be overwritten: Paper 002, Paper 004, `005/case_contract.md`, and the historical ZIP snapshots.
Paper 006 has one later citation repair. Cite it. Do not rewrite it.
Lean pin for new paper-local projects: `leanprover/lean4:v4.35.0`.
Outside source pin: Abramsky and Brandenburger, arXiv:1102.0264v7, New Journal of Physics 13 (2011) 113036.

Shared model, required in every brief:

- An actor is an observer-relative presentation: an observation map, a question, a compressed report, and an update history.
- An institution is a family of those presentations with shared records, rules of evidence, and routes for dissent and correction.
- The underlying claim, admitted evidence, interpretation, salience, confidence, and authority to act are distinct quantities.
- A proposal that treats a change of feeling as a change of admitted evidence, or a change of evidence as a change of authority, is not acceptable.

ID rule: upgrades use `U-<BRIEF>-01` through `U-<BRIEF>-15`. New papers use `N-<BRIEF>-01` through `N-<BRIEF>-15`. Brief codes are `OBS`, `INS`, `DEC`, `SIT`, and `MAT`.

Each proposal must name: source anchors with locators, the distinct contribution, assumptions, the smallest falsifiable example, and a candidate proof or replay. An upgrade must name the current edition it extends and the versioned edition path that would keep the draft 0.1 citation resolving. A new paper must not reuse a sealed paper number.

## OBS — observer context and qualia reports

Own the same-assertion benchmark. At least four proposals in this brief must implement it, and at least two of those must be upgrades of Paper 009 or Paper 010 rather than new numbers.

Benchmark, synthetic and consensual:

1. The same claim is presented before and after a consensual kiss.
2. Case A: the encounter changes felt significance or attention. The set of worlds supported by the admitted evidence stays fixed.
3. Case B: the encounter supplies a relevant observation under a declared evidence rule, so the supported set changes.
4. Fixtures name the source mechanism, so a later experiment can test which distinction is recoverable from the reports alone.

Qualia bridge: a finite model asks whether local reports admit a common explanation, and whether two distinct latent experience models can yield identical observable reports. Do not identify a report with the experience it is about.

Candidate mechanisms, each with an observable consequence and a stated limit: reasoning, learning, inference, hope, dreaming. Prayer and religion may appear only as situated practices that change attention, record-keeping, or a declared evidence rule. Do not treat them as evidence by themselves.

Primary anchors already in the edition: Paper 009 `fiberConstant_of_decoder`, `non_warrant_of_split_fiber`, `strategic_and_encoding_identical_evidence`, `trace_only_cannot_separate_lie_from_bug`. Paper 010 `enacted_coupling_breaks_static_readout`, `matched_cadence_opposite_task_value`. Atlas section 1: report map `C`, question `q`, fibre agreement.

## INS — institutions and evidence flow

Own the institutional recovery case. At least four proposals must show how error, deception, Frankfurtian indifference to truth, or suppressed dissent changes what an observer can recover. At least two of those must upgrade Paper 011, draft 0.1.

An institution here is not a single observer with a louder report. It has shared records, a declared evidence rule, and a route by which dissent is retained or dropped.

Primary anchors: Paper 011 `shared_ancestry_same_kernel`, `zero_internal_disagreement_with_all_wrong`, `external_probe_breaks_false_consensus`, `local_stages_sound_yet_composed_fails_global`, `joint_refinement_recovers_global`, `asymmetric_burden_blocks_matched_challenge`, `suppression_prevents_reopen`, `retained_dissent_enables_reopen`. Sealed Paper 002 stays sealed. Extensions cite it and live in a Paper 011 edition or a new paper.

Frankfurtian indifference is the case where the report is true, or would have been issued whether or not it was true, and the institution still lacks a warrant route. Keep that distinct from a false report and from a suppressed true dissent.

## DEC — deception and correction

Build on Paper 009. Separate strategic deception, encoding fault, pointwise-true unwarranted assertion, and manipulation by true premises under a framing or cutoff shift.

Correction is a route that can change the admitted record, not a change of salience. A proposal must say what is stored, who may append, and what later observer can recover after the correction.

Primary anchors: `process_witness_separates_lie_from_bug`, `bullshit_pointwise_true_yet_unwarranted`, `manipulation_with_true_premises_steers_verdict`, `receiptless_check_rejected`, `audit_pass_grants_no_authority`. The assertion audit's `AuthorityEffect` stays `none` unless a later proposal states a separate mandate binding and proves it does not follow from warrant alone.

## SIT — 4E/5E cognition and situated practices

Build on Paper 010. Keep the four roles distinct: enacted, embodied, extended, embedded. A fifth role, ecological or affective, may be proposed only with a finite example that the four roles do not already decide, plus a limit.

Flow, in this archive, is task-coupling cadence. It is orthogonal to task value (`matched_cadence_opposite_task_value`). Do not redefine flow as pleasure, virtue, or clinical addiction. Proxy pursuit stays a bounded transition hypothesis (`proxy_positive_while_objective_declines`, `proxy_loop_internal_exit_blind`).

Also available: pedagogy transfer versus rehearsal (`rehearsal_succeeds_locally_fails_transfer`), genuine versus manufactured urgency, and the zero-friction forced-ODE qualification (`zero_friction_forced_not_geodesic`).

Candidate mechanisms with observable consequences and stated limits: flow, prayer, religion, hope, dreaming, learning. A practice counts only when it changes an observation, a record, a question, a cadence, or an evidence rule.

## MAT — mathematical foundations and Omega Codex

Own the finite common-explanation test and the sheaf test.

A Bell or sheaf-contextuality claim must specify the measurement cover, the overlap conditions, and a global-section test. Use exact finite linear algebra or an exact cochain check. Cite Abramsky and Brandenburger, arXiv:1102.0264v7, as the correspondence pin. Do not claim that a finite toy cover is a theorem of quantum mechanics.

Record any HoTT or higher-category lift as an outstanding derivation: name the assumption that is not yet discharged and the finite fact it is supposed to generalize. Do not present the lift as proved.

Primary anchors already checked in this repository, which new proposals should extend rather than restatement: `dag/derivations/cochain_exactness`, `dag/derivations/finite_support_gluing`, `dag/derivations/probabilistic_gluing`, `dag/derivations/pairwise_global_obstruction`, Paper 003 positive extension. Omega Codex chapters cited by Paper 009 are 04, 05, and 10 at `omega_codex@3cc9f850`. This repository does not contain that private tree. A proposal may name the interface. It may not invent engine source.

The qualia side of this brief is the finite test: distinct latent experience models, identical observable reports, and a stated condition under which the reports do or do not admit one common explanation.
