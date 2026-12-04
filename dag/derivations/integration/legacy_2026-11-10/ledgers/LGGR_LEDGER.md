# LGGR ledger (wave D): legacy LGGR results recorded, not integrated

Wave D ledger for the LGGR legacy repository, assembled from the first-pass rows of spec D01_LGGR and their second reading. Omega counterparts are on Omega main (the wave D worktree at origin/main) unless marked wave C.

What this ledger is. Documentation only: it records legacy results that are not integrated as new Lean on Omega main. It adds no DAG node and claims no result. A row records where a legacy statement sits, what Omega main or wave C already states about it, and one plain reason.

Pins (read-only legacy clones, full commit ids):

- LGGR `0b026fac77076df047bcc77f2dfd6533d9e91f11`; the source column writes the 7-character form `LGGR@0b026fa`.

Verdict words (the only four used in the table):

- `REFERENCE`: cited, not carried. The legacy statement is recorded here and no Omega statement on main or in wave C matches it in full; a partial or related Omega item, or a wave D check script, may be named in the counterpart column.
- `DUPLICATE`: Omega main already states the same thing; the counterpart column names the file and declaration, with its DAG node id where it has one.
- `CARRIED_IN_WAVE_C`: a wave C module (not yet on main) carries the result; the counterpart names the module, the theorems and the wave C DAG id (C01 = DER-197 to C23 = DER-219).
- `refuted`: the legacy claim fails as written; the reason gives the countermodel or the failing step, checked for this ledger.

Tags (column `tag`), for rows whose legacy status is a Python check or a recorded output:

- `historical`: the check or recorded output was not rerun at the pin; the row repeats what the legacy file records.
- `performed`: the check was rerun at the pin (cheap Python only, no network, no Rust) and gave the recorded result; where the rerun showed more than the record says, the reason states it.
- `n/a`: the row is a Lean, prose or audit row with no Python record to rerun.

Row counts by verdict: REFERENCE 21, DUPLICATE 1, CARRIED_IN_WAVE_C 1, refuted 0; 23 rows in all. Tags: historical 0, performed 5, n/a 18.

Source cells: the first path of a cell starts at the legacy repo root; a later path in the same cell that does not start at the root resolves against the directory of the first path or one of its parents. Line numbers and declaration names are at the pin.

## Ledger

| id | source (repo@pin:path:line) | kind | verdict | Omega counterpart | tag | reason |
|---|---|---|---|---|---|---|
| LGGR-00/xi-alignment-bound | LGGR@0b026fa:papers/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.md:122 (Thm 4.1), :146 (Cor 4.2) | theorem | REFERENCE | atlas/finite_obstruction_calculus/conditional_density_lift_and_dual_witness_xi_functional/density_lift.md (archival copy, no node); partial: fm/lean/Math/WitnessedDifference/ForcedSignSlackness.lean:forced_sign, dual_mass_at_least_one (wave C, not on main: C20 = DER-216) | n/a | Real-valued bound is prose only (paper §6); C20 carries only the integer 1 ≤ N step; Xi.admissible checks rcl after phi and gamma, Lifts.admits checks finiteRatio and rcl first. |
| LGGR-00/xi-lex-selection | LGGR@0b026fa:papers/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.md:73 (§3), :100-109 | countermodel | REFERENCE | none | n/a | Checked: support (1,2,3,4) is lexicographically first, and h=(t,(1-t)/2,(1-t)/2,1,0,0) drives h1 to infimum 0 without attaining it. |
| LGGR-00/reg-ratio-ceiling-deletion | LGGR@0b026fa:papers/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean:174 (deletion_shaped_passes), :137 (collapsed_pair_passes); prose Counterexample 3.1 at constraint_regulation.md:103 | countermodel | REFERENCE | none (archival copy research/recovered_sources/papers_lean_recovery/018_…/Regulate.lean, no node) | n/a | Both declarations exist; passesGuards 3 0 0 rMax = true shows a deletion-shaped profile passing the ratio ceiling for every positive rMax. |
| LGGR-00/reg-greedy-no-convergence | LGGR@0b026fa:papers/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.md:17 (abstract), :179-181 (§6) | claim | REFERENCE | none | n/a | Source gives a stated limitation (equal-score steps do not imply termination), not an explicit countermodel; kind is effectively claim. |
| LGGR-00/rep-plenitude-inflation | LGGR@0b026fa:papers/090_representation_abundance_is_not_physical_authority/representation_abundance_is_not_physical_authority.md:105 (Thm 2.2); lean4/Representation.lean:34 | claim | REFERENCE | none | n/a | Lean plenitude_inflation states only n*d < n'*d; the family/quotient cardinality claim stays prose, so it is not logged as mechanized. |
| LGGR-00/rep-selector-taxonomy | LGGR@0b026fa:papers/090_representation_abundance_is_not_physical_authority/representation_abundance_is_not_physical_authority.md:265-279 (§4.1-4.2); lean4/Representation.lean:119 (unique_acceptance_breaks) | definition | REFERENCE | partial: fm/lean/WitnessedDifference/Observer.lean:acceptance_does_not_entail_authority (TFQ-0589, TFQ-0591) | performed | Omega lemma is one Unit witness, not the taxonomy; code/tests/test_representation_abundance.py reran at the pin, 33 of 33 pass. |
| LGGR-00/lift-density-fiber | LGGR@0b026fa:papers/120_operator_lifts_trace_metrics_and_representation_limits/operator_lifts_trace_metrics_and_representation_limits_monograph.md:93 (Thm 4.1), :143 (Thm 4.3); lean4/Lifts.lean:106 (mass_neg), :132 (scale_increases_mass), :91 | claim | REFERENCE | partial: fm/lean/Math/WitnessedDifference/ForcedSignSlackness.lean:scale_increases_mass, weight_sign_cross, weight_scale_cross, l1_neg (wave C, not on main: C20 = DER-216) | performed | C20 carries the integer mass lemmas only; the rho fiber and sign selection are not carried; code/tests/test_operator_lifts.py reran, 16 of 16 pass. |
| LGGR-00/prop-translation-splits | LGGR@0b026fa:papers/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/Proposal.lean:181 (same_phi_split_by_translation), :186 (translation_splits_kernel) | countermodel | REFERENCE | none | n/a | Checked: phiTri(1,0,0)=phiTri(-1,0,0)=1 but translated values are 2 and 0; no Omega fixture for this split. |
| LGGR-01/af-obstruction-refuses-truthful-guards | LGGR@0b026fa:papers/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/lean4/ResidualNonCreation.lean:237 (obstruction_cannot_pass_truthful_guards) | theorem | REFERENCE | none | n/a | Modus tollens on the fifth guard conjunct; spec counterpart TFQ-0684 (EvalAuthFactor.lean) states joint eval/auth factorization, a different statement. |
| LGGR-01/af-terminalizer-vacuity | LGGR@0b026fa:papers/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_claim_ledger.md:32 (AF-03); monograph §3.6 | audit | REFERENCE | none | n/a | Kernel AuthorityNonPromotion.lean is absent from the deposit; vacuity follows since a {String, String, Bool} record is inhabited by ⟨"","",false⟩ (same fields as AuthEvidence, ResidualNonCreation.lean:37). |
| LGGR-01/af-replay-not-adequacy | LGGR@0b026fa:papers/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/authority_firewall_claim_ledger.md:47 (AF-22); monograph §4 | audit | REFERENCE | none | n/a | Ledger row exists and states replay agreement is not adequacy; audit note only, no Omega statement. |
| LGGR-01/fa-gate-vector-mismatch | LGGR@0b026fa:papers/170_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation_claim_ledger.md:64 (FA-D3A) | audit | REFERENCE | none | n/a | Checked: four of eight gates (verifier, replay, leakage, terminal) correspond; the monograph states DescentGateVector is external and not bundled. |
| LGGR-01/vl-collapsing-detector | LGGR@0b026fa:papers/190_authority_firewall_and_verification_limits/code/tests/test_verification_limits.py:49 (test_minimum_calibration_record_execution) | check | REFERENCE | none | performed | Reran: the always-True detector passes positive and metamorphic cases and fails negative and collision cases; unbounded-class limit stated at claim ledger AVF-030-C03. |
| LGGR-01/fp-overlap-dual | LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:485 (overlap_dual_residual) | theorem | REFERENCE | none (Omega lean4/CompletionRelativeObstruction.lean, DER-163, states overlap_dual_residual is not carried) | n/a | overlapPrimal, Mu and alphasSum are closed formulas (core.lean:339-347); Omega explicitly leaves this theorem out. |
| LGGR-02/finite-dim-recovery-constant | LGGR@0b026fa:papers/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md:118 (Proposition; label LGR-T5B at claim_ledger.md:77) | claim | REFERENCE | none for the constant; related: fm/lean/Math/WitnessedDifference/ObserverVisibility.lean:no_recovery_modulus (DER-110) | n/a | Prose only per the claim ledger; Omega has the three-patch no-modulus countermodel, not the finite-dimensional constant; use a NEW-A placeholder. |
| LGGR-02/cycle-blind-spot-dependence | LGGR@0b026fa:papers/050_lggr_v_local_green_global_red/lean4/observer_visibility.lean:928 (cycle_blind_spot_dependence), :960 (cycle_unsound_of_finrank_lt), :980 | theorem | REFERENCE | none (archival unbuilt copy under atlas/…/local_green_global_red/…/observer_visibility.lean) | n/a | Mathlib linear-independence result marked supplementary at paper line 292; Omega has no LinearIndependent and C16 carries QuotientWitness only. |
| LGGR-03/codebase-benchmark-audits | LGGR@0b026fa:lean4/LggrVIII.lean:1594-6421 | audit | REFERENCE | none | n/a | Range holds 85 theorems, not about 95 (file total 142); constants mirror guard values; the cited benchmark receipt refers to Theorems 50-54 at lines 1412-1563. |
| LGGR-03/hodge-cup-mv-regge-instances | LGGR@0b026fa:lean4/LggrVIII.lean:1149 (Hodge), :1106, :1132, :1321, :956, :1188, :1563, :2482 | audit | REFERENCE | Hodge part: fm/lean/Math/WitnessedDifference/DiscreteHodgeSplit.lean:three_way_orthogonal, split_energy, hollow_cycle_harmonic (wave C, not on main: C03 = DER-199) | n/a | Fixed-fixture instances; C03 carries the Hodge split in general form; the k-induction theorem at 2482 also falls inside row codebase-benchmark-audits. |
| LGGR-03/ghz-rnd2-order-reversal | LGGR@0b026fa:lean4/LggrVII.lean:263 | claim | DUPLICATE | fm/lean/Math/WitnessedDifference/CfNegativeMassFixtures.lean:pstar_cf_gt_twice_nmin, ranking_reversal, pstar_packing_optimum, pstar_nmin_optimum (DER-164) | n/a | Omega derives the optima (540, 75) that LggrVII hard-codes and cites this theorem in its header; CF ≤ 7 N_min is in C05. |
| LGGR-03/contextual-fraction-identities | LGGR@0b026fa:lean4/LggrVII.lean:245; lean4/LggrVIII.lean:836 | theorem | CARRIED_IN_WAVE_C | WitnessedDifference.ContextualFractionCertificates:packing_from_signed, cf_certificate_le_signed_mass (wave C, not on main: C05 = DER-201); WitnessedDifference.ChshRepairFloor:local_score_bound, signed_negativity_floor (wave C, not on main: C04 = DER-200) | n/a | Wave C builds the packing/mass bound and CHSH local bound with negativity floor; LggrVIII's CF := 2N is a definition and is not carried. |
| LGGR-03/pd-int-renamings | LGGR@0b026fa:fm/lean/PrimitiveDifference.lean:800-984 | audit | REFERENCE | none | n/a | Ten Int nonzero lemmas that rename hypotheses (some need x>y; interference is the identity on delta); nothing to carry. |
| LGGR-04/optional-stopping-applicability-vs-conservation | LGGR@0b026fa:tests/test_martingale_receipts.py:54, :120 | countermodel | REFERENCE | none | performed | Reran both tests, pass: x0=0, leaves 1,1,-1,-1 conserve expectation 0 while branch drifts are ±1; LggrVIII Theorem 49 (line 1381) is an instance only. |
| LGGR-04/tail-drawdown-not-peak-to-trough | LGGR@0b026fa:README.md:343-346; tests/test_martingale_receipts.py:87 | countermodel | REFERENCE | none | performed | Status python_checked per correction; reran: fair fixture tail_drawdown 10 ≤ 15 while path 0→10→-10 falls 20 from its peak. |

## Integration candidates

Rows that look worth a later Lean slice, one line each. Entries marked "not in the table" had the spec verdict INTEGRATE_LEAN and are listed here only.

- LGGR-02/cycle-blind-spot-dependence: a core port of cycle dependence over Int or Rat for small fixed dimension, without Mathlib linear algebra.
- LGGR-00/rep-plenitude-inflation: finite family/quotient cardinality statement behind Thm 2.2, beyond the n*d < n'*d arithmetic.
- LGGR-01/fp-overlap-dual: overlap dual residual, which Omega lean4/CompletionRelativeObstruction.lean (DER-163) names as not carried.
- LGGR-00/lift-density-fiber: rho fiber and sign selection on top of the C20 (DER-216) integer mass lemmas.

## Second reading

Rows checked: 23. Rows found wrong: 4. Rows corrected: 5 (the 4 wrong rows, plus one optional wording fix the reading noted). No row was removed and no row left the table; the spec has no INTEGRATE_LEAN or INTEGRATE_CHECK row.

- LGGR-03/codebase-benchmark-audits: verdict SKIP (no stated meaning) to REFERENCE; the 85 fixed-literal audits are cited, not carried.
- LGGR-03/hodge-cup-mv-regge-instances: verdict SKIP to REFERENCE; fixed-fixture instances whose general Hodge form sits in C03 (DER-199).
- LGGR-03/pd-int-renamings: verdict SKIP to REFERENCE; ten Int nonzero lemmas, cited, not carried.
- LGGR-01/af-terminalizer-vacuity: reason line cite ResidualNonCreation.lean:46 corrected to :37, where `structure AuthEvidence` sits.
- LGGR-00/xi-alignment-bound: reason reworded (optional fix from the reading): Xi.admissible checks the rcl ceiling after the phi and gamma comparisons, not last, and has no finiteRatio check.

Mapping of the spec and first-pass verdict words: INTEGRATE_DOC (18 rows) and SKIP (3 rows) became REFERENCE; the second reading names no row as refuted or DUPLICATE among them. LGGR-03/ghz-rnd2-order-reversal (DUPLICATE, DER-164) and LGGR-03/contextual-fraction-identities (CARRIED_IN_WAVE_C, C04 and C05) were confirmed against the spec's REFERENCE.

Assembly changes not from the reading: wave C counterparts now carry their wave C DAG ids (C03 = DER-199, C04 = DER-200, C05 = DER-201, C20 = DER-216).

Checks not done (carried over from the reading): no Lean build at the pin; real-valued statements (Thm 4.1 trace bound, LGR-T5B constant, Thm 4.3 sign selection) read as prose only; no Rust run.
