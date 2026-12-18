# ANA-050-PFP → ANA-051-PFP folderwise Lean review

AuthorityEffect: None. Source pin: `245dcbdafe8559f5350ab04f21bde8470bd3234c`. PR #1494 supersedes the original Muse monolith; one review module per folder 002–021. This is additive mathematical distillation, not permission to delete anything. **Lean 4.33.0 checked**, source-to-statement equivalence only partially established. No external provider calls. Existing source receipts remain at their own toolchains and commits.

## Review protocol

- CURRENT OWNER: actual existing declaration opened at the source pin; the linked review module uses `#check` after importing its owner, not a second declaration. All 205 checks passed.
- CHECKED: Lean accepted the stated theorem. Correspondence to the manuscript still needs separate review.
- RETAINED: any original source manuscript, ledger, code, exact checker, historical output or source-specific Lean module not subsumed by an exact correspondence stays in its original folder. No deletions authorized.
- OPEN: a missing or stronger statement requires additional work before any retirement. A conditional abstraction is not a proof of the actual implementation. Theorems here are not asserted to cover all source claim IDs.

## Index

| Folder | Review module | Source | New theorem declarations | Existing declaration references |
|---|---|---|---:|---:|
| 002 | [PFP002SignedPresentations.lean](PFP002SignedPresentations.lean) | [paper.md](../../ANA-050-PFP/002_pfp_signed_presentations_and_search_frontier/paper.md) | 8 | 9 |
| 003 | [PFP003DetectorAdmission.lean](PFP003DetectorAdmission.lean) | [paper.md](../../ANA-050-PFP/003_pfp_host_admitted_failure_detectors/paper.md) | 4 | 12 |
| 004 | [PFP004EvidenceCustody.lean](PFP004EvidenceCustody.lean) | [paper.md](../../ANA-050-PFP/004_pfp_native_verification_and_evidence_custody/paper.md) | 4 | 16 |
| 005 | [PFP005PractitionerManual.lean](PFP005PractitionerManual.lean) | [paper.md](../../ANA-050-PFP/005_pfp_practitioners_field_manual/paper.md) | 8 | 9 |
| 006 | [PFP006FailureMemory.lean](PFP006FailureMemory.lean) | [paper.md](../../ANA-050-PFP/006_pfp_epistemic_immune_system_and_cemetery_dag_mining/paper.md) | 6 | 9 |
| 007 | [PFP007ExecutableLessons.lean](PFP007ExecutableLessons.lean) | [paper.md](../../ANA-050-PFP/007_pfp_executable_lessons_and_evidence_boundaries/paper.md) | 5 | 4 |
| 008 | [PFP008TowerRetraction.lean](PFP008TowerRetraction.lean) | [paper.md](../../ANA-050-PFP/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/paper.md) | 6 | 4 |
| 009 | [PFP009AdversarialGates.lean](PFP009AdversarialGates.lean) | [paper.md](../../ANA-050-PFP/009_pfp_adversarial_dialectics_and_terminal_reality_gates/paper.md) | 5 | 8 |
| 010 | [PFP010NonabelianHolonomy.lean](PFP010NonabelianHolonomy.lean) | [paper.md](../../ANA-050-PFP/010_pfp_holonomy_checks_and_model_pilots/paper.md) | 5 | 4 |
| 011 | [PFP011ArchiveReplay.lean](PFP011ArchiveReplay.lean) | [paper.md](../../ANA-050-PFP/011_recreated_demos_and_proposal_fidelity_evidence/paper.md) | 4 | 7 |
| 012 | [PFP012MinimumTheorem.lean](PFP012MinimumTheorem.lean) | [paper.md](../../ANA-050-PFP/012_pfp_the_minimum_theorem/paper.md) | 5 | 7 |
| 013 | [PFP013TaskBoundClaims.lean](PFP013TaskBoundClaims.lean) | [paper.md](../../ANA-050-PFP/013_pfp_task_bound_claims_and_hallucination_control/paper.md) | 5 | 9 |
| 014 | [PFP014RecursiveReentry.lean](PFP014RecursiveReentry.lean) | [paper.md](../../ANA-050-PFP/014_pfp_recursive_reentry_and_evidence_scope/paper.md) | 1 | 17 |
| 015 | [PFP015AgentComposition.lean](PFP015AgentComposition.lean) | [paper.md](../../ANA-050-PFP/015_pfp_local_to_global_agent_composition/paper.md) | 2 | 12 |
| 016 | [PFP016FutureFaithfulness.lean](PFP016FutureFaithfulness.lean) | [paper.md](../../ANA-050-PFP/016_pfp_future_faithful_compression_and_cost/paper.md) | 3 | 18 |
| 017 | [PFP017ProposalChannels.lean](PFP017ProposalChannels.lean) | [paper.md](../../ANA-050-PFP/017_pfp_proposal_channels_and_internal_interventions/paper.md) | 36 | 13 |
| 018 | [PFP018OperadicRepair.lean](PFP018OperadicRepair.lean) | [paper.md](../../ANA-050-PFP/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md) | 4 | 18 |
| 019 | [PFP019HarnessEvolution.lean](PFP019HarnessEvolution.lean) | [paper.md](../../ANA-050-PFP/019_pfp_evidence_bound_harness_evolution/paper.md) | 5 | 8 |
| 020 | [PFP020BraidFrontier.lean](PFP020BraidFrontier.lean) | [paper.md](../../ANA-050-PFP/020_pfp_frontier_research/paper.md) | 6 | 8 |
| 021 | [PFP021WorkflowDag.lean](PFP021WorkflowDag.lean) | [paper.md](../../ANA-050-PFP/021_pfp_workflow_dag_process_and_mathematics/paper.md) | 4 | 13 |

Total: 20 review modules, 126 new theorem declarations, 205 reference occurrences, 1911 lines (not a proof count). All original source directories remain live. The previous monolith remains accessible at PR's original head `e1e01a9bdfd9b9e8850b80c30512cbcd626c064a`.

## Folder-by-folder audit

### 002 — pfp signed presentations and search frontier

- Source blob: `5a0105d578902a740cdb8724d5720c35157e7fbb` ([paper](../../ANA-050-PFP/002_pfp_signed_presentations_and_search_frontier/paper.md), [ledger](../../ANA-050-PFP/002_pfp_signed_presentations_and_search_frontier/paper_claim_ledger.md)).
- Lean coverage: Sections 2–5: parity, honest search boundary and witnessed signed-pair cancellation. Existing finite obstruction results remain canonical; the gauge equation is required only on declared links.
- Retained/open: PFP002-01 closed-walk equivalence for symmetric links proved using classical choice; finite spanning-forest certificate construction remains open; thermal exponential PFP002-03 and analytic convergence PFP002-12 are external. PFP002-09 exact 64-state Fock enumeration and rational exponential enclosures remain in exact_fock_gap.py and manuscript §6; a signed Int pairing theorem is NOT that analytic claim. PFP002-04–07,10–11 retain original search/replay tests, no runtime replay claimed.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`.

### 003 — pfp host admitted failure detectors

- Source blob: `a7383c31a93cb373bcb31f2f879a3be719e27719` ([paper](../../ANA-050-PFP/003_pfp_host_admitted_failure_detectors/paper.md), [ledger](../../ANA-050-PFP/003_pfp_host_admitted_failure_detectors/paper_claim_ledger.md)).
- Lean coverage: P3-01,05–06: typed transaction rollback and fuel accounting. Appendix A exact two-signal / Hill threshold / screen-execute results are referenced from their stronger canonical module (P3-20–22,28–29).
- Retained/open: The concrete baseline and corrected empty-batch behavior differ: preserve source tests P3-01–07. P3-08–19,23–27,30 and live-study NOT_RUN are retained source evidence; abstract process does not establish native integration, actual regex behavior, Bernoulli confidence bounds, or experimental effects.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`, `fm/lean/Aleph/1.1.0.0.10.DetectorAdmissionLemmas.lean`, `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`.

### 004 — pfp native verification and evidence custody

- Source blob: `eff5c887d4c64e724ac8fb6710ac0f6cc6226504` ([paper](../../ANA-050-PFP/004_pfp_native_verification_and_evidence_custody/paper.md), [ledger](../../ANA-050-PFP/004_pfp_native_verification_and_evidence_custody/paper_claim_ledger.md)).
- Lean coverage: P4-12 weighted repair and P4-13 custody limits use canonical exact results; P4-15 and P4-17 add a formal refusal/no-fallback boundary. Actual Rust/Python host remains external.
- Retained/open: P4-01–11,14–18 include interface inventory, exact four-vertex fixture (7,12 → 0,0) with admission refused, hashes, native tests, bounds, and legacy package census. Keep original lean4 sources IdentityTypes, SnTower, SparseLanding, SparseLandingGeneral, Topology50, TotalUnimodularity and axiom reports; reconcile their entire legacy declaration census separately, not infer from these imports.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`, `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`.

### 005 — pfp practitioners field manual

- Source blob: `e28c9eb473a58c999476c370ab193886886ddb92` ([paper](../../ANA-050-PFP/005_pfp_practitioners_field_manual/paper.md), [ledger](../../ANA-050-PFP/005_pfp_practitioners_field_manual/paper_claim_ledger.md)).
- Lean coverage: G005-01–03 weighted triangle and claim replacement. Minimality is already certified by Aleph tri_isPhi_three rather than redefined with a single-edge score. G005-06,12,17–18: abstract atomic score/rollback contract.
- Retained/open: G005-04,05,07–19 native routing, exact-type parser, concrete snapshots, capstone and educational evidence must be retained. The abstract cut is not the actual Python governor. No replay of original session performed.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`.

### 006 — pfp epistemic immune system and cemetery dag mining

- Source blob: `fb142b867a8f691c94466da29e221bbfc83efae0` ([paper](../../ANA-050-PFP/006_pfp_epistemic_immune_system_and_cemetery_dag_mining/paper.md), [ledger](../../ANA-050-PFP/006_pfp_epistemic_immune_system_and_cemetery_dag_mining/paper_claim_ledger.md)).
- Lean coverage: P6-01–05,16,20–22: distinguish count/head anchor, self-consistency and authenticity; use canonical custody proofs. P6-11 and P6-25: exact threshold and unit-size cumulative rewrite model. P6-13 scope transfer uses canonical rejection theorem.
- Retained/open: P6-06–10,12–15,17–24,26 record real persistence, normalization, decay, catalog and controls; the decay law needs its actual exponential model, not an invented discrete replacement. Keep source evidence and implementation. No live verification or active detector authority.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`, `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`, `fm/lean/Aleph/1.1.0.0.10.DetectorAdmissionLemmas.lean`.

### 007 — pfp executable lessons and evidence boundaries

- Source blob: `ac2859bc930a3c0a7097d1d6114653e3768c083f` ([paper](../../ANA-050-PFP/007_pfp_executable_lessons_and_evidence_boundaries/paper.md), [ledger](../../ANA-050-PFP/007_pfp_executable_lessons_and_evidence_boundaries/paper_claim_ledger.md)).
- Lean coverage: G007-02,03,12: exact normalized triangle and the sign mutant that survives the cycle check. Scaling is explicit and preserves all coordinates, not just the period.
- Retained/open: G007-01,04–11,13–14 retain source routes, source-bound historical receipts and instructional boundaries. Keep legacy Expressivity.lean, GrammarCeiling.lean, GrammarDepthCeiling.lean and axiom reports; their actual declarations are not replaced by the worksheet. No learner-effect claim.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`.

### 008 — pfp mssn tower challenges and retraction benchmarks

- Source blob: `5eb924f3e351a974a9e2b8830f38c2e048cb808d` ([paper](../../ANA-050-PFP/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/paper.md), [ledger](../../ANA-050-PFP/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/paper_claim_ledger.md)).
- Lean coverage: PFP008-01–04: old-context retraction, refusal retaining the actual new packet, semantic countermodel and disjoint opcode blocks. PFP008-06: source flow-counterexample and canonical dual-certificate separation.
- Retained/open: The inductive grammar here is a context-map abstraction, not the archived byte parser. Full source fixtures FlowCertificate (ExactRat), Level16IndObject, Level21DiscreteRegge, Level22FibredDependentContexts, Level23SheafDescent and their exact census remain authoritative. PFP008-05,07–end: source-bound grades, measured/NOT_RUN panels, exact paired p-values and trace corrections stay in their original files.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/1.1.0.0.141.ProposalAdmissionBridge.lean`.

### 009 — pfp adversarial dialectics and terminal reality gates

- Source blob: `66d42310c9ee9977a5c47f0b7d74fe89dc818b94` ([paper](../../ANA-050-PFP/009_pfp_adversarial_dialectics_and_terminal_reality_gates/paper.md), [ledger](../../ANA-050-PFP/009_pfp_adversarial_dialectics_and_terminal_reality_gates/paper_claim_ledger.md)).
- Lean coverage: Appendix F1/F2/F3/F4: cochain replacement vs potential movement, keyword blindness and bound receipt. Native decision authority is still a separate source contract. Preserve legitimate false controls, not just success cases.
- Retained/open: G009-01–18 audit provenance and original falsifier evidence, including exact 10-trial counts and corrected host behavior. Original Level15AuthorityCalculus, SLevel, RuntimeLimits and TriggerNotLicense proofs/axiom evidence stay in the archive. No claim of executing corrected gate.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean`, `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`.

### 010 — pfp holonomy checks and model pilots

- Source blob: `5876ea5b330212a458736e996e0d3661c5645fe3` ([paper](../../ANA-050-PFP/010_pfp_holonomy_checks_and_model_pilots/paper.md), [ledger](../../ANA-050-PFP/010_pfp_holonomy_checks_and_model_pilots/paper_claim_ledger.md)).
- Lean coverage: PFP10-05–06,12,15: preserve nonabelian product and gauge conjugation; do not replace by additive holonomy. PFP10-13 all-identity skip is only a sound optimization, not a complete flatness test.
- Retained/open: PFP10-01–04 group-table and lattice well-formedness, PFP10-07 open-lattice and torus classification (path-independence construction), PFP10-08–14,16–47 exact tables, seam exhaustive counts, pilot leakage and checker mutation receipts remain in original files. The general group laws above are assumed; original LatticeDecimation Lean and full axiom report stay retained.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `fm/lean/Aleph/0.8.6.1.1.ChannelsFrontier.lean`.

### 011 — recreated demos and proposal fidelity evidence

- Source blob: `1a52ab8b8261e54768fa1863e62352dc8ef17f39` ([paper](../../ANA-050-PFP/011_recreated_demos_and_proposal_fidelity_evidence/paper.md)).
- Lean coverage: Archive paper: preserve separate source/task/checker/execution identities and corrections without erasing old claims. Exact counts represent declared tasks only.
- Retained/open: No standalone claim ledger found at base. The manuscript's mechanism inventory, historical self-falsification findings, source archive, individual demo evidence, dispatch surface, meron empirical receipts and replay corrections are retained. This file neither reruns nor establishes equivalence of recreated demos.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`, `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean`.

### 012 — pfp the minimum theorem

- Source blob: `fb87b53cd3edee832f94744fab09c211c871a39d` ([paper](../../ANA-050-PFP/012_pfp_the_minimum_theorem/paper.md), [ledger](../../ANA-050-PFP/012_pfp_the_minimum_theorem/paper_claim_ledger.md)).
- Lean coverage: CLAIM-PFP-009–011: exact factorization on the attained report image: canonical theorem with supplied representative; source three-object example and new-query obstruction. Heterogeneous partial pipeline preserves the actual protected query values. Host acceptance remains conditional on bound sound checker and separate authority.
- Retained/open: CLAIM-PFP-001–008,012: F01–F06 host blockers, demo receipts, mutation targets and million-test campaign are not proved by arithmetic. Coarsest partition cardinal bound |Q(X)| and strict splitting iteration require finite enumeration/partition construction (only arithmetic bound here). Preserve source and tests.
- Canonical imported modules: `fm/lean/Aleph/1.1.0.0.141.ProposalAdmissionBridge.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`.

### 013 — pfp task bound claims and hallucination control

- Source blob: `1f2368f5a5a66ba0b526f99d574eb83f4baf39d2` ([paper](../../ANA-050-PFP/013_pfp_task_bound_claims_and_hallucination_control/paper.md), [ledger](../../ANA-050-PFP/013_pfp_task_bound_claims_and_hallucination_control/paper_claim_ledger.md)).
- Lean coverage: PFP023-01–04: retain all checked claim indices plus actual task/witness/checker binding through existing owners; use exact two-solution source countermodel. Additional proved implications are allowed, not assumed impossible.
- Retained/open: Source quote binding, outer exchange controls, parsing and concrete replays remain source implementation evidence. No arbitrary natural-language truth or global hallucination-elimination theorem.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`.

### 014 — pfp recursive reentry and evidence scope

- Source blob: `bc3a4e5ee255073c5a1f64b4a14a8f701ba09da5` ([paper](../../ANA-050-PFP/014_pfp_recursive_reentry_and_evidence_scope/paper.md), [ledger](../../ANA-050-PFP/014_pfp_recursive_reentry_and_evidence_scope/paper_claim_ledger.md)).
- Lean coverage: Paper 014 §§1–4: stronger existing dependent-level decoding, coverage and recovery plus explicit typed edge composition. Shared fuel and changed-assumption scope remain separate. Antibody transfer uses the source countermodel in canonical owner.
- Retained/open: The extra Edge structure is a supplied witness contract and does not construct a legal adapter. Original historical replay and research extension remain NOT_RUN wherever declared; no new evidence for grants, actual costs or successful provider search.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`.

### 015 — pfp local to global agent composition

- Source blob: `8a04c3163707ba2a1e4ce9bea5c64195eaaca5b4` ([paper](../../ANA-050-PFP/015_pfp_local_to_global_agent_composition/paper.md), [ledger](../../ANA-050-PFP/015_pfp_local_to_global_agent_composition/paper_claim_ledger.md)).
- Lean coverage: Paper 015 §§1–5: exact existence and covered uniqueness, full-cover uniqueness, permitted local rows and global correspondence via original owner. Preserve the distinction between jointly selected rows and pairwise satisfiable relations. §7 typed composition is separate from gluing.
- Retained/open: Dependent varying/empty value domains require a covered-carrier (not inhabited total A) variant; the actual source already treats uncovered empty-domain failure. Keep local relation code and falsifiers, typed integration checks and campaign extension evidence.
- Canonical imported modules: `fm/lean/Aleph/0.4.1.13.3.Gluing.lean`, `fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean`.

### 016 — pfp future faithful compression and cost

- Source blob: `deb2a95a13f2f4288ae52f2b81fa59ff83607a79` ([paper](../../ANA-050-PFP/016_pfp_future_faithful_compression_and_cost/paper.md), [ledger](../../ANA-050-PFP/016_pfp_future_faithful_compression_and_cost/paper_claim_ledger.md)).
- Lean coverage: Exact quotient type, rational enabled costs, descending and reflecting operations, protected words, coarsest stable profile and refinement are already stronger in canonical owner. New disabled-cost regression prevents the mistaken strengthening in PR 1494. Section 3 numeric split ceiling is explicitly conditioned.
- Retained/open: Finite termination of the concrete splitting algorithm and minimum among simple paths require finite-state enumeration and positive enabled costs; existing stabilized refinement and profile coarseness are referenced, not substituted by identity quotient. Preserve executable refinement evidence and bounded-context NOT_RUN claims.
- Canonical imported modules: `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`.

### 017 — pfp proposal channels and internal interventions

- Source blob: `426c497c546354834fb4d0d331f40a484fa06388` ([paper](../../ANA-050-PFP/017_pfp_proposal_channels_and_internal_interventions/paper.md), [ledger](../../ANA-050-PFP/017_pfp_proposal_channels_and_internal_interventions/paper_claim_ledger.md)).
- Lean coverage: Paper 017: T1 pointwise soundness and T2 scaled-integer primal/dual cycle bound+attainment via canonical owners; §§3–5 T3 two-sided NullTree guard absorption, P4 whole-token prefix soundness, T5 deterministic retry, T6 complete/partial kernel parameterization and residual, T7 independent chord coordinate correction, T8 arity, T9 conditional tree integration + exact syndrome, T10 scalar syndrome relation, T11 migration, T12 exact witness-label closure. These are source-derived finite statements with explicit hypothesis boundaries.
- Retained/open: OPEN high-value: T2 general rational cycle cochain/dual basis equivalence; T3 genuine coloured operad ideal with actual byte/decoy/parameter checker soundness; P4 integer-slot DFA, merged-token completeness and fixed-seed causal decoder; T5 full rational probability/conditional Stage-2 precision (exact scaled failure numerator included) (requires history-conditional independence and positive admission); T7 punctured restriction and rank identification (unrestricted multi-coordinate parameterization included) and tree-dominance primal/dual; T8 actual spanning-tree uniqueness; T9 explicit simple cycle witness and false-refusal branch; T10 construct S (signed tree-path/chord matrix) and column-support classification; T11 general depth lower bound under specified coordinate policy; T12 nonempty/infinite invalid schema-valid witness classes for each C011–C020 and concrete exact verifiers. Source T12 description and displayed guard disagree about label relevance: keep label requirement as in displayed theorem, distinguish content-only checker. Empirical trials 1–12, tables, exact held-out data remain original evidence; no provider calls.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.1.1.ChannelsFrontier.lean`, `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean`.

### 018 — pfp operadic composition and bounded ddc repair

- Source blob: `23da2cb9666f7033baa3d7f46fc0f1856fecfd91` ([paper](../../ANA-050-PFP/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md), [ledger](../../ANA-050-PFP/018_pfp_operadic_composition_and_bounded_ddc_repair/paper_claim_ledger.md)).
- Lean coverage: §§2–5 preserve ordered typed ports, exact subcolour, trace C/R/E/I/M/T, request identity, before/after disposition including controls and check identity. Canonical OperadicInterface owns the complete guarded interface, not just equality of arbitrary IDs.
- Retained/open: Actual patch application, isolated working copy, callbacks, source hashes, exact process exit codes and original-file byte identity require source implementation and tests. No general DDC calculus, code correctness, sandbox security, automated candidate discovery, deployment, or host permission inferred.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean`, `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`.

### 019 — pfp evidence bound harness evolution

- Source blob: `76858077aa7ed4ad0903a29f7f7347262cb0a5c9` ([paper](../../ANA-050-PFP/019_pfp_evidence_bound_harness_evolution/paper.md), [ledger](../../ANA-050-PFP/019_pfp_evidence_bound_harness_evolution/paper_claim_ledger.md)).
- Lean coverage: §§3–7: exact frozen campaign key, fresh confirmation separate from held-out, no family regression guard and shared budget allocation. Uses existing formal scope/budget operators. Source mechanisms remain attributed to their actual owners.
- Retained/open: All original ledger rows remain source evidence. The UCB/softmax policy, bounded public projection, archive replay, SQLite concurrency, rootless Linux containment, exact paired tests/Holm, ablations and ignition are not proved by the finite abstract guard. Live campaign NOT_RUN; no measured transfer or self-improvement.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`, `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean`, `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`.

### 020 — pfp frontier research

- Source blob: `c9afe923e1bdb5958d110dbad96f4f849519c8f3` ([paper](../../ANA-050-PFP/020_pfp_frontier_research/paper.md), [ledger](../../ANA-050-PFP/020_pfp_frontier_research/paper_claim_ledger.md)).
- Lean coverage: PFP20-01,04 and identity-prefix action/defect/verdict from canonical channel module; actual inverse assumption proves no action change. Table 1 exact fraction correction is integer arithmetic; no measured live result inferred.
- Retained/open: PFP20-02–03,05–12: SO(4N) orthogonality, det +1, exact rational matrix commutation defects, 16-mode routing/target equivalence, 120 noise couplings and train/held-out cross validation need original matrix checker and retained run bytes. Do not treat tolerance arithmetic as matrix verification; no physical implementation, model advantage or mitigation by identity prefix.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.1.1.ChannelsFrontier.lean`.

### 021 — pfp workflow dag process and mathematics

- Source blob: `65cdd9e8c4d4f39937a94b900ac71cfb103c3f59` ([paper](../../ANA-050-PFP/021_pfp_workflow_dag_process_and_mathematics/paper.md), [ledger](../../ANA-050-PFP/021_pfp_workflow_dag_process_and_mathematics/paper_claim_ledger.md)).
- Lean coverage: Source common structure: arbitrary nonempty dependency cycles ruled out by a rank (rank supplied); WF1/WF2 actual typed check and slot coverage; WF3–5 and later compositions rely on independent exact gate, budget and frozen evidence, not narration. Use existing trace and scope theorems.
- Retained/open: Original WF1–49 workflow DAG, every node/dependency, implementation status, pilot IDs and seat counts remain in source paper and workflow estate. The rank proof is conditional and does not check actual graph bytes. Keep exact individual source dispositions for all 49, never declare later families executed on the basis of this file. No live execution claimed.
- Canonical imported modules: `fm/lean/Aleph/0.8.6.1.1.ChannelsFrontier.lean`, `fm/lean/Aleph/0.8.6.0.0.ProposalFidelityCore.lean`, `fm/lean/Aleph/0.8.6.0.1.ReentryScopeFuel.lean`.

## Existing legacy Lean inventory — retained, not deleted

These package-local source files were opened. Their declarations and historical axiom receipts must be reconciled before deletion. A names-only match is not a proof of equivalent statements. Existing packages may have distinct toolchain pins and imports.

| Source path relative to ANA-050-PFP | Blob SHA | Named theorem lines |
|---|---|---:|
| `004_pfp_native_verification_and_evidence_custody/lean4/IdentityTypes.lean` | `84df626eb029d8e6e3b26b71449c243c9e2c98e4` | 3 |
| `004_pfp_native_verification_and_evidence_custody/lean4/SnTower.lean` | `2d0748b8ca6abe9fca268198126be941f26ab92d` | 5 |
| `004_pfp_native_verification_and_evidence_custody/lean4/SparseLanding.lean` | `f75340a7f5b21b948699fc4848557502ec213a45` | 10 |
| `004_pfp_native_verification_and_evidence_custody/lean4/SparseLandingGeneral.lean` | `b1fb055462a70369c4625f1aaf8b0a15bcbd852a` | 3 |
| `004_pfp_native_verification_and_evidence_custody/lean4/Topology50.lean` | `130e8d49322ea5397851d4c10606ee5505af3405` | 60 |
| `004_pfp_native_verification_and_evidence_custody/lean4/TotalUnimodularity.lean` | `6175d99341204b10ba120eccfde6864e565a55b3` | 5 |
| `007_pfp_executable_lessons_and_evidence_boundaries/lean4/Expressivity.lean` | `22afe5a809b38e9272870c8437dd2bfcc21f70aa` | 3 |
| `007_pfp_executable_lessons_and_evidence_boundaries/lean4/GrammarCeiling.lean` | `fe788d38772fb259ad6538d89bb8cfa469045903` | 9 |
| `007_pfp_executable_lessons_and_evidence_boundaries/lean4/GrammarDepthCeiling.lean` | `9bffbae2725d81066a276b6ac9f0a4c2c464ca26` | 3 |
| `008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/FlowCertificate.lean` | `716b1c5655ceeaa34c97dcb62d3277ff224c4acb` | 24 |
| `008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/Level16IndObject.lean` | `d45062bad0354078fcfb43fef5e7f4ccb12a7c2f` | 4 |
| `008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/Level21DiscreteRegge.lean` | `720263da7dfa05a450e8b5e4f30eaa072d926bd1` | 5 |
| `008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/Level22FibredDependentContexts.lean` | `db83796be1f284e69f8528819217f58b650c1eae` | 4 |
| `008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/Level23SheafDescent.lean` | `16060905ef6aaa716a58915d8cc7192729a50e58` | 2 |
| `009_pfp_adversarial_dialectics_and_terminal_reality_gates/lean4/Level15AuthorityCalculus.lean` | `fecef552f2804c066d728c5a12a9f61c45e2698f` | 9 |
| `009_pfp_adversarial_dialectics_and_terminal_reality_gates/lean4/RuntimeLimits.lean` | `ff3e468f3055fa767c308d5e6bf4462e4208fae4` | 13 |
| `009_pfp_adversarial_dialectics_and_terminal_reality_gates/lean4/SLevel.lean` | `e7f49c64c45dc4efc96c8c2cbd97d783e01547d0` | 6 |
| `009_pfp_adversarial_dialectics_and_terminal_reality_gates/lean4/TriggerNotLicense.lean` | `796457fb2b2ef3a29618838e5823b4e84da73618` | 4 |
| `010_pfp_holonomy_checks_and_model_pilots/lean4/LatticeDecimation.lean` | `07fe3c99aa67f98f6a9f9d62579be9f1045f9b7e` | 1 |

## Build audit

Lean 4.33.0 at the source pin above. From a clean staging directory with the original Aleph dependency paths and flat review files, export `LEAN_PATH="$PWD"`. In dependency order run `lean -j2 -o "${f%.lean}.olean" "$f"` for dependencies and each review file. Generate Audit.lean with one import per review module followed by `#print axioms PFPReview.FNNN.name` for every new theorem. Run `lean Audit.lean`. All 20 individual modules and the combined audit exited 0. The 205 checks use 11 direct imports.

Of 126 theorems, 52 used no axioms, 32 used propext alone, 1 used Quot.sound alone, 38 used both, and 3 used both plus Classical.choice. No sorryAx or additional axioms appeared.

Two references are documentary only. In 004 the ReceiptAdmission dependency chain lacks AdmissionReplay. In 020 Diagnostics failed at lines 609, 623 and 693 under this toolchain. Neither check is counted. The upstream modules and historical receipts remain unchanged.

## Verification gate before retirement

1. For each ledger row/section, resolve the exact original statement, hypotheses, corresponding declaration, and evidence artifact. If a stronger claim or executable fixture remains, retain it or extend the new file. Do not reclassify source-only results as PROVED by this distillation.
2. Adversarial controls: disabled-cost quotient; candidate/source/witness swap; nonzero cycle parity/holonomy; complete versus partial guard; no-forward-coverage; false universal claim; nonempty workflow cycle; malformed or missing certificate; no family regression. Then rerun the actual code/Lean fixtures independently.
3. Delete no source until Jeremy explicitly approves each folder after review. In particular 002 (analytic Fock obstruction), 004/007–010 (legacy Lean and exact checks), 017 (full channel math), 020 (matrix verification), 021 (WF1–49 evidence) have high-value retained obligations.

---

## Repair addendum (PR #1508 RED review, 2026-12-17)

The preceding folder-by-folder audit is restored verbatim above; this
addendum integrates the reconstruction findings without discarding it.

### Custody correction

The first form of PR #1508 overwrote `SymbolGame.lean`,
`GrammarRewriting.lean`, `OmegaEngine.lean`, `PFP.lean`, and this review
(+1,505/−37,728 lines) while claiming no source deletion. That claim was
wrong: overwriting is removal unless preservation is established. The five
originals are restored byte-identical to base `main` (git blob SHAs
verified: SymbolGame `aec52565…` 467,813 B, GrammarRewriting `510775b3…`
33,730 B, OmegaEngine `c4e1b695…` 469,763 B, PFP `bb9b6b4d…` 428,792 B,
this review `b6b75a7a…` 31,484 B before this addendum). The reconstructed
kernel now lives separately under `lean/reconstructed/` until declaration
coverage is established. No source deletion is proposed.

Custody identities: GrammarRewriting and OmegaEngine attachments are
byte-identical to base; Supplement attachment blob equals the base listing
SHA; SymbolGame attachment is base SymbolGame truncated before the final
`SymbolGame.Packets` section concatenated with byte-identical PFP.lean
(hence invalid as one module); NormalForms attachment differs from base
`normal_forms/NormalForms.lean`.

### Declaration-level accounting

`reconstructed/declaration_inventory.tsv` covers all 9,351 attachment
declarations with exactly one disposition each. Fail-closed rules: exact
duplicate only on directly compared normalized text (hash/name/theme match
is a candidate, not semantic equivalence); preserved only on exact text
match; mined-header adaptations are DISTINCT, equivalence not claimed.

| Disposition | Count |
|---|---:|
| UNPORTED | 6,907 |
| EXACT_DUPLICATE | 2,147 (1,718 groups / 3,865 decls) |
| OPEN | 180 |
| DISTINCT | 89 |
| PRESERVED | 25 |
| INVALID | 3 (axiom `PFP.S41.ModeEntered`, 2 duplicate-qualified names) |
| DEFINITIONALLY_EQUIVALENT / PROVED_EQUIVALENT / DERIVED_COROLLARY / STRENGTHENED / REFUTED | 0 earned |

`reconstructed/sorry_draft_ledger.tsv` retains identity of all 270 code
`sorry` (SymbolGame PFP half 183, Supplement 87; 252 enclosing decls) and
591 DRAFT declarations (SymbolGame 251, Supplement 290, OmegaEngine 29,
NormalForms 21). These are not accounted for by frontier propositions.

### Reconstructed + recovered kernel

`lean/reconstructed/`: 10 modules, 4,757 lines, 364 theorem/lemma
declarations, core-only, no sorry/admit/new axioms, integrated import
graph, compiled together under pinned Lean 4.33.0
(`LEAN_PATH=. lean -o $f.olean $f.lean` in dependency order, all exit 0).
This is an extracted spine plus recovered mathematics, **not** lossless
compression: exact line ratio vs the 5-attachment corpus is
4757 : 59651, theorems 364 : 3114, with 6,907 declarations UNPORTED
blocking any source retirement.

Repairs in this pass: malformed `NewmanUnweighted` refuted and replaced by
proved well-founded `newman_wf`; `GeneralConvergenceConjecture` refuted by
singleton constant-defect countermodel, conditional descent theorems
proved; braid/harness/operadic/future/Hodge frontier statements each
refuted as stated plus restricted proved forms; constructive factorization
from a supplied realized section, separated from classical/admitted/checked;
bound evidence (`checkBound`/`sieveBound`) binding task/statement/source/
checker/context/epoch with proved refusals for forged/mismatched/stale/
replay; canonical Total/PartialRetraction with adapters; integration
examples exercising actual definitions. `Recovered.lean` (116 theorems)
ports high-value unique mathematics incl. activated-DRAFT cycle strong
duality and ∂²=0, AutoP membrane, Heath/Fagin, packet grammar, partial
descent, MSS tower diagonal.

### Fences / unresolved

- `pfp/mergedlean.lean` remains UNVERIFIED (connector size/display
  limit). The AlephIR / PFP002–021 fetch fence recorded in an earlier
  draft of this addendum was discharged in the second-review addendum
  below and is not a remaining fence.
- Downstream: `lean/PFP016Replay.lean` imports SymbolGame+OmegaEngine and
  opens `SymbolGame.Packets`; restored originals keep it intact. Port-or-
  retire before any future replacement is Jeremy's call; no shim.
- CI `pr-fast` failure is pre-existing on main: workflow invokes
  `anomalon.omega_engine…pr_fast_gate` and `omega_engine/crates_rs`, neither
  exists at repo root; gate lives at `omega_engine_operations/…`. Separate
  repair, no CI weakening here. Combined-status API 403, run state fenced.
- Baseline compilation of restored originals not run (they are byte-identical
  to base); reconstructed integrated compilation verified as above.
- AuthorityEffect: None. GenesisEffect: None.

## Second-review finish addendum (2026-12-17)

Parallel reconstructed modules: canonical owner is `lean/reconstructed/`. Five orphan first-push modules directly under `lean/` (DiscreteStructures, Examples, Frontier, NormalForms, ProjectionFidelity; 458 lines) remain on the PR branch because the connector cannot delete; exact paths, expected blob SHAs, and git-rm runbook in `reconstructed/duplicate_deletion_runbook.md`. No historical original is in the deletion list; downstream code search found zero imports of the five names. Import-root fence: reconstructed bare imports require root at `lean/reconstructed/`.

UNPORTED grouping (keyword heuristic, not semantic census): normal forms/protected 561, admitted/refusal 322, operadic repair 303, custody/replay 293, workflow/obstruction 188, MSS/contextual 173, holonomy/gauge 71, reentry 27, residual schema/record/example 4969; total 6907. `reconstructed/mechanism_grouping.tsv` has one row per declaration. `reconstructed/RecoveredMechanisms.lean` (438 lines, 38 theorems, core-only, compiles 4.33.0) recovers mechanism-level results across all eight priority families; statement-level reclassification earned: 18. Remaining UNPORTED 6889, mostly concrete schemas/computations needing porting or Aleph transport (Aleph.TaskBoundReplay stronger for custody; MSS-0 genuinely ANA-051-distinct). Not lossless; retirement blocked.

Blocked sources: the earlier fetch fence is discharged for 22/23 files. PFP002-PFP021: 223 decls, 205 #check pins to Aleph.Discovery.Pfp owners, 0 sorry; PFP016/PFP017 retain as distinct theory, rest partial/retain, none deletable. normal_forms/AlephIR.lean: 66 decls specification/catalog owner, retain. pfp/mergedlean.lean (2.1MB) still UNVERIFIED (connector display limit), blocks pfp/ deletion claims.

Verification: 10 reconstructed modules integrated compile exit 0 Lean 4.33.0; exhaustive axiom audit 1260 theorems, axioms subset {propext, Quot.sound, Classical.choice}, no sorryAx. pr-fast failure pre-existing stale anomalon workflow paths, separate repair, no weakening. Downstream PFP016Replay binds restored originals; port-or-retire is Jeremy's call, no shim.


## Final-repair addendum (PR #1508 slice A, 2026-12-17)

AuthorityEffect: None. GenesisEffect: None. Staged locally, not pushed;
merge and the five-file deletion remain Jeremy's.

### Custody defect repaired

`RecoveredMechanisms.lean` §4 `verifyToken` checked task+epoch only and
ignored `t.digest` while claiming exact equality on all three — a
substituted digest verified. Repair: limited predicate renamed
`verifyTaskEpoch` (countermodel `verifyTaskEpoch_ignores_digest` pins the
defect); `verifyToken` now takes an independently supplied expected
digest and checks all three fields. Proved: `verifyToken_iff`,
`verifyToken_accepts_exact` (accepts iff token is exactly the expected
token), `verifyToken_refuses_of_ne`, wrong-task/epoch/digest refusals
(`replay_other_task_refuses`, `stale_epoch_refuses`,
`substituted_digest_refuses`), `verifyToken_self_digest_vacuous`
(self-supplied expectation verifies nothing), `verifyPayload_iff`,
`digest_collision_not_payload_identity` (colliding payloads both verify;
acceptance gives digest equality, never payload identity),
`verification_not_authority` / `verified_token_grants_nothing`
(authority effect `none` by construction; definitional, labelled as
such). Owner: `Aleph.TaskBoundReplay` is present in local merged Aleph
source and is stronger (recomputes `r = executeRecord t r.selected`
against the caller-supplied typed task); it imports Aleph owners and is
not importable into this core-only module, so §4 is a shadow — transport
from Aleph where importable, do not adopt §4 as canonical custody.

### Vacuous-inflation audit of the 38 theorems

Demoted to `example` (not counted): MSS-0 cycle/node facts, refusal
distinctness, outcome disjointness, `runFuel` zero, `runStages` nil.
Vacuous `graft_preserves_colour` (hypothesis = conclusion) deleted and
replaced by coloured-tree contexts: `plug_preserves_wellColoured`,
`plug_comp`, `plug_colour_mismatch_obstruction` + countermodel.
Unproved comment claim (fuel monotonicity) now proved: `runFuel_mono`.
Distinctions made explicit with countermodels: certificate presence ≠
validity (`cert_presence_not_validity`), signature strings ≠ independent
witnesses (`signature_strings_not_independent_witnesses`;
`dual_witness_distinct` renamed `dual_signature_strings_distinct`),
boolean gate ≠ authorization (`reentry_gate_not_authorization`), local ≠
compositional repair (`allOk_iff_leaves_and_comps`,
`leaves_ok_not_sufficient`, `composition_ok_not_sufficient`,
`repair_composes`).
Honest count after repair: 64 theorem declarations = 29 substantive
mechanism theorems + 12 countermodels/refutations + 23 elementary,
definitional, or corollary facts (projections, group basics, refusal
corollaries of the iff, etc.), plus 5 demoted `example`s. The headline
number is 29, not 64 and not the earlier undifferentiated 38.

### Nonabelian holonomy converse

§3 now proves both directions. Converse
(`Group'.gauge_of_trivial_closed_holonomy`): finite edge list, invertible
(group) transports, reverse-edge compatibility as data (`rev` in `E`,
endpoints swapped, transport inverted), componentwise rooted paths with
edges staying in-component, trivial holonomy on every closed walk ⇒
gauge `α v = holonomy (path v)` on all of `E`. Connected case
`gauge_of_connected` extracts rooted paths from reachability by choice
(Classical.choice; no spanning-forest acyclicity claimed or needed —
existence of a spanning forest is not proved). Also
`holonomy_append`, `holonomy_revWalk`, `isWalk_append`,
`isWalk_revWalk`, `holonomy_path_independent`, obstruction certificate
`HolonomyObstruction` with `obstruction_excludes_gauge`, and classical
dichotomy `gauge_or_obstruction` (gauge or explicit failing closed
walk). Forward direction (`walk_holonomy`,
`loop_holonomy_obstruction`) unchanged.

### Duplicate orphans / inventory honesty

Five orphan modules under `lean/` (DiscreteStructures, Examples,
Frontier, NormalForms, ProjectionFidelity) still require deletion;
connector cannot delete. Exact paths, expected blob SHAs at head
`fb9ea955`, and `git rm` commands: `reconstructed/duplicate_deletion_runbook.md`
(updated for the 11-module reconstructed list; deletion set unchanged).
Inventory: 6,907 UNPORTED − 18 statement-level reclassified = **6,889
still UNPORTED as stated**. This is mechanism recovery, **not lossless
compression**; source retirement remains blocked. `pfp/mergedlean.lean`
remains UNVERIFIED (connector size limit) per the addendum above.

### Verification

All 11 reconstructed modules compile integrated, Lean 4.33.0 core-only,
each exit 0 with empty log (`LEAN_PATH=<build> lean -o <M>.olean <M>.lean`
in dependency order, `RecoveredMechanisms` standalone root). No
`sorry`/`admit`/new `axiom` declarations (grep hits are comments and
`admitAll`/`admitted`). `#print axioms` on 16 principals: subset of
{propext, Quot.sound, Classical.choice}, no `sorryAx`;
`gauge_of_trivial_closed_holonomy` uses propext only,
`gauge_of_connected`/`gauge_or_obstruction` add Classical.choice
(path extraction / dichotomy), custody and graft principals as listed in
the slice report. Not merge-ready until: five orphans deleted in a real
checkout, PR head re-pinned (main moves), and Jeremy's merge decision.

## Closure addendum (PR #1508 slice A, mechanically generated census)

AuthorityEffect: None. GenesisEffect: None. This addendum supersedes
every earlier headline count in this file where they disagree. The
canonical report for the reconstruction is this file
(`PFPCompressionReview.md`); all former report references in the
reconstructed modules and the deletion runbook now redirect here, and
no such dangling reference remains.

### Census (R2)

`reconstructed/census.py` (stdlib only, deterministic) generates
`reconstructed/census.md`; `python3 census.py --check` fails on any
disagreement between the modules, the TSVs, this review, and the
generated census. Method: physical lines are newline-terminated lines;
declarations are keywords at line start in code with nested block
comments, line comments, and string literals blanked out, so comment
occurrences of `theorem` are not counted. Definitions =
def + structure + inductive + abbrev + class + instance, with the
per-keyword breakdown in `census.md`.

Headline, mechanically counted: 11 modules, 5,740 physical lines,
352 definitions (def 229 + structure 60 + inductive 47 + abbrev 14 +
class 1 + instance 1), 426 theorem/lemma declarations (theorem 426,
lemma 0), 58 examples, 0 axiom declarations, and 0 `sorry` / `admit`
tokens in reconstructed code.

Theorem classification: the only honest classification on record is
the final-repair audit of `RecoveredMechanisms.lean` above —
29 substantive + 12 countermodels/refutations + 23 elementary =
its 64 theorems, checked by the census script against the mechanical
count. The other 362 theorems are UNCLASSIFIED: no
substantive/countermodel/elementary classification is on record for
them and none is inferred from names or proof shape. The 58 examples
are not theorems and are not classified either. In particular
`RecoveredMechanisms.lean` has 6 examples (all labelled elementary /
demoted in the source), not the 5 stated in the final-repair addendum.

Reconciliation of earlier numbers in this file:

- "10 modules, 4,757 lines, 364 theorems" was the subset excluding
  `RecoveredMechanisms.lean`; that subset is 10 modules, 4,757 lines,
  362 theorems — the 364 included two comment occurrences of the word
  "theorem" (`Frontier.lean`, `ProjectionFidelity.lean`).
- "`RecoveredMechanisms.lean` (438 lines, 38 theorems)" is superseded:
  it is now 983 lines, 64 theorems, 6 examples, after the final repair.
- "exhaustive axiom audit 1260 theorems" is not a reconstructed-module
  theorem count and must not be quoted as one; the reconstructed total
  is 426 theorem/lemma declarations. The 16-principal `#print axioms`
  audit in the final-repair addendum stands as stated there.
- Exact ratio vs the 5-attachment corpus, with the earlier supplied
  denominators fenced as supplied: lines 5,740 : 59,651, theorems
  426 : 3,114. This is an extracted spine plus recovered mathematics,
  **not** lossless compression, and source retirement remains blocked.

### Inventory / grouping / report agreement

`declaration_inventory.tsv`: 9,351 attachment declarations =
6,907 UNPORTED + 2,147 EXACT_DUPLICATE + 180 OPEN + 89 DISTINCT +
25 PRESERVED + 3 INVALID. `mechanism_grouping.tsv` is exactly the
6,907 UNPORTED rows (same multiset of source/decl, checked by the
census script), grouped by keyword heuristic — residual 4,969, normal
forms/protected 561, admitted/refusal 322, operadic repair 303,
custody/replay 293, workflow/obstruction 188, MSS/contextual 173,
holonomy/gauge 71, reentry 27; total 6,907. It is a keyword heuristic,
not a semantic census. `sorry_draft_ledger.tsv`: 861 rows = 270 code
`sorry` + 591 DRAFT declarations in the source attachments.

The "18 statement-level reclassified / 6,889 still UNPORTED" claim in
the second-review and final-repair addenda does not change any
inventory disposition and no list of 18 rows was ever recorded, so it
is not subtracted here: **6,907 UNPORTED** is the inventory count, in
the TSV, in the grouping, and in this report. Mechanism-level recovery
in `RecoveredMechanisms.lean` earns no disposition change by itself.

Unverified sources: exactly one fence remains —
`lean/pfp/mergedlean.lean` is UNVERIFIED (connector size/display
limit) and blocks any `pfp/` deletion claim. The earlier fetch fences
for `normal_forms/AlephIR.lean` and PFP002–PFP021 were discharged in
the second-review addendum; the obsolete rate-limit claims have been
removed from this review and from `Recovered.lean` §9, which is a new
theme formalization claiming no statement equivalence with
`PFP010NonabelianHolonomy.lean`.

### Custody owner (R5)

`Aleph.TaskBoundReplay` is the stronger owner of task-bound replay
custody: its `check` recomputes `r = executeRecord t r.selected`
against the caller-supplied typed task. The core-only custody in
`RecoveredMechanisms.lean` §4 only compares task/epoch/digest against
independently supplied expectations, so it is labelled in the module
as a **restricted shadow** of that custody — not canonical, not a
second owner. Where Aleph is importable, transport from
`Aleph.TaskBoundReplay`; do not adopt §4 as canonical custody, and
verification there grants no authority (`AuthorityEffect: None`).

### Remaining blockers (unchanged)

Not merge-ready until: the five orphan modules under `lean/` are
deleted in a real checkout per
`reconstructed/duplicate_deletion_runbook.md`, the PR head is
re-pinned against current main, `pfp/mergedlean.lean` is verified or
its fence is explicitly accepted, and Jeremy makes the merge
decision. No source deletion is proposed by this addendum.

Verification of this closure pass: `python3 census.py --check` passes
against the assembled 11-module tree, and all 11 reconstructed modules
compile integrated under Lean 4.33.0 core-only, each exit 0 with an
empty log (the only module edits in this pass are comments: report
redirects, the removed rate-limit claim, and the restricted-shadow
label). Nothing was pushed; merge and deletion remain Jeremy's.
