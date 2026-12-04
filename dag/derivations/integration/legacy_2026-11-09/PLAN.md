# Integration plan: 19L57G1 @217130a and H3V7N5QF @e38945d into Omega Codex @c38a5ff

Inputs: 36 unit maps and verifier files (L57-research-01 has no map and is not covered). 247 verifier corrections were applied. 10 slices marked keep=false were dropped or folded in (H3V-01#4, H3V-06#3, L57-lean4-code#8, L57-research-07#2, L57-research-10#2 retargeted to scripts/, L57-research-16#1/#2/#4, L57-research-19#7, L57-textbook-00#2). After corrections the verdicts are 486 INTEGRATE_LEAN, 70 INTEGRATE_CHECK, 196 INTEGRATE_DOC, 252 DUPLICATE, 360 REFERENCE and 91 SKIP. Many DUPLICATE verdicts were downgraded because the Omega statement is weaker or sits on a different carrier.

Binding rules (AGENTS.md):
- Reconstruct, never copy. Every module docstring names its source path at the pinned revision.
- Lean 4.33.0, core only. Allowed axioms are only those in the receipt.
- Admissions are named.
- A minimum always states its task, comparison class and cost.
- The atlas copies of both repos are archival. They are not integration, and the manifested atlas genesis deposit is never edited.

## 1. What the repos add that Omega lacks

1. **Identification obstruction.** Merging u and v in a legal relation creates a loop exactly when R u v or R v u. A loop survives every change except removal. (H3V-00/identification-obstructed-iff, /image-loop-iff, /loop-persists-only-removal-restores)
2. **Exact change minima on counted two-relation states.**
   - Seed 22: n + Σ|excess|. (H3V-05/22-fewest-changes)
   - Seed 23: n plus the L1 distance to coboundaries. (H3V-05/23-cost-l1-distance)
   - Ninth seed: size. (H3V-02/fewest-changes-equals-size)
   - Sixteenth seed: feedback-record potential. (H3V-03/16-fewest-changes)
3. **Two obstruction readings.** The "would become xrx" and "outcome has xrx" readings agree exactly on loop-free states and disagree on loopy ones. Performing an obstructed change instead of refusing it breaks the cost bound. Two more countermodels: refusal memory, and a guard bypassed by identification. (H3V-04/m1-iff-m2-loopfree, /perform-breaks-cost-bound; H3V-06/p05-refusal-memory-two-attempts, /p02-identification-bypasses-guard)
4. **Triangle-test blindness and cone deciding sets.** (H3V-05/25-blind-classification, /25-cone-decides)
5. **Constructive Newman lemma** and normal-form quotients. (L57-research-05/newman-local-to-global, /eqv-iff-joinable)
6. **Logical prices of apartness schemas.** Cotransitivity is equivalent to WLEM, stability to DNE, and locatedness implies WLEM. Decidable relations are always located. (L57-lean4-code/cotrans-schema-wlem, /located-decidable)
7. **Signed boundary cancellation in every dimension**, with signless and pseudo-cell countermodels. (L57-lean4-code/general-boundary-cancellation, /boundary-sign-countermodels)
8. **Coloured capacity bound k^(2d+1)+2d+2** and class-relative exclusion of finite-alphabet local strategies. (L57-lean4-code/coloured-capacity-bound, /g1-class-exclusion)
9. **Exact adaptive probe cost n(n-1)/2** for acquiring a partition, plus family knowledge: exceeding families and correspondence. (L57-research-00/acquisition-cost-exact, /exceeds-iff; L57-textbook-02/inst-probe-lower-bound)
10. **Regime-level laws missing from Omega Lean:**
    - only require writes reqs (L57-research-05/reqs-only-by-impose)
    - admission acyclicity and instance retention on Regime4 (L57-research-08/native-step-identity-or-weight-up, L57-research-11/no-admission-reversal)
    - a Regime4 countermodel to the converse of rule separation (L57-research-11/admission-rival-exists)
11. **A genuine regime isomorphism on RungRegime.** It carries the component counts, separability and demand, and E3/E4 readings are invariant under it. (L57-research-18/components-iso-clean, L57-research-19/eng-orbit-carried)
12. **Many-object natural sections.** A section exists iff the forest generator works iff the holonomy is trivial. Chord-square repair price. (L57-research-13/holonomy-iff, /forest-generator-iff)
13. **Finite quantum and combinatorial obstructions:**
    - Cabello 18-ray parity (L57-research-15/cabello-ks-parity-obstruction)
    - trace obstruction to [Q,P]=cI for all n
    - invariant-readout multiplicity at most N/2+1 (L57-research-16/qb-multiplicity-bound)
14. **Integer discrete Noether ladder**, with one countermodel for each premise. (L57-research-03/noether-charge, /noether-premises-needed)
15. **Horn-clause soundness transfer** for primitive difference, and unique-map initiality of the two-point witness. (L57-research-18/transfers-iff-has-falsum-clause, L57-textbook-04/d2-initial)

## 2. Cross-unit dedupe (merged slices)

| Merged slice | Unit slices folded in |
|---|---|
| ApartnessSchemaPrices (S04) | L57-lean4-code#5, L57-paper-misc#2 |
| GeneralBoundaryCancellation (S05) | L57-lean4-code#0, L57-textbook-04#2 |
| AdmissionAcyclicity (S07) | L57-research-08#0, L57-research-12#2, L57-research-11#2 |
| LocalStrategyCapacity (S16) | L57-lean4-code#1, L57-paper-misc#1, L57-textbook-04#3, L57-research-11#1 (2^w signature bound as a corollary), L57-research-08#1 and L57-research-17#4 (OWE-07/13 notes) |
| FamilyKnowledge (S17) | L57-research-00#1, L57-textbook-02#1, L57-research-09#4 (ballot) |
| ProbeAcquisition (S18) | L57-research-00#0, L57-textbook-02#0; OWED cells from L57-research-00#3 |
| ScopedAuthorization (S19) | L57-research-00#2, L57-textbook-02#3 |
| PointedInitiality (S20) | L57-textbook-00#1, L57-textbook-04#4, the initiality half of L57-paper-misc#3 |
| NineReadings (S21) | L57-textbook-04#0, the matrix half of L57-paper-misc#3 |
| TwoRelationChangeCost (S15) | H3V-01#0, H3V-01#3, H3V-02#0 (all targeted TwoRelationChangeCost.lean or PairChangeCost.lean; aligned to Source25PairTransport) |
| ObstructionReadings (S11) | H3V-04#0, #2, #3 |
| RungRegime wf + Iso (S24) | L57-research-18#0, L57-research-19#0, L57-research-20#4; wf from L57-research-19#4, -20#0, -21#1 |
| History-depth ladder (S27) | L57-research-17#0, L57-research-12#4, L57-research-23#2 (scoped to d<=2) |
| Threads (S36) | L57-research-03#1, L57-research-23#1 |
| Phase/reversal multiplicity (S31) | L57-research-16#0, L57-textbook-02#5 |
| Regime4 uncollapse (S32) | L57-research-24#2, L57-textbook-02#4 |
| Simulation cycle core (S37) | L57-research-04#0, L57-research-12#0 |
| Path-dependent cost (S33) | L57-research-15#0, L57-textbook-02#2; L57-research-16#1 residue |
| Commutation squares (S38) | L57-research-03#2, L57-research-17#2 |
| Certificate refusal (S39) | L57-research-13#3 (Lean), L57-research-07#3 (check) |
| Shared presentation-family base (S40) | L57-research-02#0, L57-research-06#1, L57-research-13#0 |
| DAG text corrections (S09) | stale-node notes from H3V-01/02/03/05/06, L57-paper-misc#0/#5, L57-research-18#5, -19#5, -24, L57-textbook-02 |
| Two ledgers (S50, S51) | all doc_ledger slices |

The two ledgers in the last row:
- **S50:** one H3V7N5QF ledger that extends `education/6_genesis_foundations/genesis_ongoing.md`.
- **S51:** one 19L57G1 reconciliation under `research/reviews/2026-11-*-19L57G1-*.md`. `research/reconciliations/` does not exist, and atlas genesis `docs/source_coverage.md` is manifested.

## 3. Ranked slices in dependency order

**Shared registries.** These files are exempt from the file-disjointness rule:
- `lakefile.toml` roots
- `MODULES`/`RECEIPTS` in `scripts/check_primitive_difference.py`
- `lean_inventory` and nodes in `dag/derivation_dag.json`

Each slice adds append-only hunks. The integrator merges them serially in S-id order, with S09 first. New DAG ids are provisional: S01–S08 take DER-86..DER-93, and later waves draw from a single counter at merge time. New OWED ids start at OWE-18.

**File placement.** Modules that import a root lib (InternalMetatheory, MinimalSeparation) go in `lean4/*.lean` as new lean_libs. No WitnessedDifference module imports a root lib today.

### Wave 1: parallel, disjoint files, no new inter-slice dependencies

| id | title | kind | targets | imports | attach |
|---|---|---|---|---|---|
| S01 | Identification obstruction criterion | lean | WitnessedDifference/IdentificationObstruction.lean | – | TFQ-0537, DER-02 |
| S02 | Seed-22 exact minimum n+Σ\|excess\| | lean | WitnessedDifference/PairExcessCost.lean | WdpBatch4 | DER-70, DER-37 |
| S03 | Constructive Newman lemma | lean | WitnessedDifference/LocalToGlobalConfluence.lean | – | DER-31, DER-35 |
| S04 | Apartness schema prices | lean | WitnessedDifference/ApartnessSchemaPrices.lean | – | DER-05, DER-01 |
| S05 | Signed boundary cancellation, all dims | lean | WitnessedDifference/GeneralBoundaryCancellation.lean | – | DER-13, DER-30 |
| S06 | Requirement channel | lean | fm/lean/Studies/RequirementChannel.lean | InternalMetatheory | DER-16, OWE-04 |
| S07 | Regime4 admission acyclicity | lean | fm/lean/Studies/AdmissionAcyclicity.lean | MinimalSeparation, InternalMetatheory | DER-33, DER-18 |
| S08 | Cabello 18-ray parity | lean | WitnessedDifference/CabelloParity.lean | – | IMG-04, TFQ-0596 |
| S09 | Stale DAG statement corrections | dag_nodes | dag/derivation_dag.json (text only), research/reviews/2026-11-09-dag-node-text-corrections.md | – | DER-70/72/73/74/16/17/40/41/43 |
| S10 | Seed 22/23/25 orbit and deciding-set check | check | scripts/check_pair_excess_counts.py, tests/test_pair_excess_counts.py | – | DER-71, S02 |

Notes for wave 1:
- Every Lean target also writes `docs/<module>_verification.json` through `check_primitive_difference.py`.
- Sources, specs, declaration estimates (8–30 each) and acceptance checks are in `wave1.json`.
- Common acceptance for every Lean slice:
  - the module builds core-only;
  - the receipt passes `--verify-receipt` with no `Classical.choice` or `sorryAx`;
  - the negative fixtures are decided;
  - `validate_derivation_dag.py` passes.

### Wave 2: needs wave 1, or touches existing modules

| id | slice | depends | target |
|---|---|---|---|
| S11 | Obstruction readings M1/M2, refuse vs perform, renaming, two cost measures | S01, S02 | WitnessedDifference/ObstructionReadings.lean |
| S12 | Refusal-memory and guard-bypass countermodels | S11 | WitnessedDifference/ObstructionProtocolWitnesses.lean |
| S13 | Seed-23 cost = L1 obstruction distance (gen3_iff_same3, carrier translation to Φ₁ owed); seed-22 swap/rename | S02 | WitnessedDifference/GaugeCostDistance.lean |
| S14 | Triangle blindness and cone deciding sets | – | WitnessedDifference/TriangleBlindness.lean |
| S15 | Ninth/seventh pair change cost = size; two-relation additivity | – | WitnessedDifference/TwoRelationChangeCost.lean |
| S16 | Coloured capacity bound and G1 exclusion (with collision-existence lemma) | – | fm/lean/LocalStrategyCapacity.lean |
| S17 | Family knowledge (exceeds_iff, correspondence, ballot) | – | WitnessedDifference/FamilyKnowledge.lean |
| S20 | Pointed initiality, unique maps from d2 | – | WitnessedDifference/PointedInitiality.lean |
| S21 | Nine readings matrix (Bl cells OPEN) | S04 | WitnessedDifference/NineReadings.lean |
| S22 | Rule-coverage blindness and Regime4 rival | – | fm/lean/Studies/RuleCoverageBlindness.lean |
| S23 | Regime4 renaming, Iso4 symm/trans, collapse4/separable4 transport | – | fm/lean/Studies/Regime4Renaming.lean |
| S24 | RungRegime wf/wfCtx and sealed-style Iso (from atlas Minimality.Iso) | – | WitnessedDifference/RungIso.lean |
| S25 | Fix WdpBatch9.primaryObservable (E2/E7/E9) and WdpBatch12.ruleObsCount (E8/E9); re-receipt | S09 | WdpBatch9.lean, WdpBatch12.lean plus a correction note |
| S26 | Discrete Noether ladder (finite Int identity only) | – | WitnessedDifference/DiscreteNoetherLadder.lean |
| S28 | Generic diagFlip | – | WitnessedDifference/DiagonalFlip.lean |
| S29 | Seat-redundancy robustness | – | WitnessedDifference/ObserverRedundancy.lean |
| S30 | Observer visibility, core-only | – | WitnessedDifference/ObserverVisibility.lean |
| S31 | Invariant-readout multiplicity ≤ N/2+1 (standalone node, not IMG-03 progress) | – | WitnessedDifference/PhaseMultiplicity.lean |
| S34 | Horn soundness transfer | – | fm/lean/Math/Logic/HornSoundnessTransfer.lean |
| S35 | Finite commutator trace, all n | – | WitnessedDifference/FiniteCommutatorTrace.lean |

### Wave 3: needs wave 2

- **On S17:** S18 ProbeAcquisition (split into lower bound and sufficiency) and S19 ScopedAuthorization.
- **On S24:**
  - S41 RungRoundCounts
  - S42 GenesisIsoTransport and E3/E4 carried (Lean side only; E6 stays OPEN)
  - S43 StakeDemandInertia
  - S44 TwoNessFloor
  - S45 SeparationNeedsMention
  - S46 RungSuccessionCount
  - S47 BinaryVisibility
  - S48 RungAutomorphismMeet (needs S42)
- **Interpreter verdict chain:** S28 → S49a LawfulDiagonal → S49b InterpreterVerdict and World WF.
- **Other modules:**
  - S32 Regime4 uncollapse (needs S23)
  - S33 PathDependentCost
  - S36 Threads
  - S37 SimulationCycleCollapse
  - S38 FootprintCommutation (adapter to commuting_swap_preserves_run)
  - S39 CancellationCertificate and check
  - S40 the presentation-family base, then FamilyClosureNaturality, FamilyEmbedding and NaturalSectionHolonomy, then ChordSquareRepairPrice
- **H3V followers:**
  - FeedbackRecordCost/Reach (on S15)
  - IdentificationUndo (on S15)
  - CarryingMapObstruction (on S01)
  - FilledMarkCost (on S13)
  - AdditiveReachContainment

### Wave 4: ledgers, OWED nodes and remaining checks

- **S50, S51:** the two ledgers (§2).
- **S52:** OWED nodes from OWE-18 on:
  - closure-evaluator sufficiency (AI-18o)
  - the at-most-N count (AI-19o)
  - the exchange linear-forest criterion
  - X-1 demand decision, Y-2, Y-4, G-3, G-5, G-6
  - carrying-criterion sufficiency (H3V-16 O3)
  - the class-count decision procedure
- **S53:** TFQM proof review of the 75 atlas Derivation modules (from L57-textbook-00#0).
- **S54:** bounded check ports, labelled FINITE_COMPUTATION:
  - two-relation counts
  - obstruction-reading census
  - exchange sign index (1,098 graphs)
  - sharp-observer census
  - minimum hitting set
  - history-depth selection

## 4. Errors, overclaims and false OPEN cells

### Omega side, fixed by S09 and S25 unless noted

- DER-70 claims budget conservation (initial = remaining + spent). AdmissionCount.lean has no budget identity.
- DER-72, DER-73 and DER-74 describe transport/quotient coherence, windowed bounds and Bianchi/Gauss-Bonnet. Their modules hold stake/first-demand rungs, rungs 6–10 and the engine census.
- DER-16's title says "Behavioral Initiality", but the content is class-relative uniqueness, and legacy ControllerCategory refutes initiality.
- DER-17 tower_persists is support-invisible: only the inert notes field differs.
- DER-40, DER-41 and DER-43 name theorems that their modules do not declare.
- WdpBatch9.primaryObservable misassigns E2, E7 and E9. WdpBatch12.ruleObsCount gives E8 and E9 two observables each; the source gives one (count-six is 16, not 12).
- WdpBatch11.size_iso and rung8 "across iso" assume sameComponentCounts, so they are tautological.
- WdpBatch9 marks the E3/E4 transport replay OPEN. Its Lean side is now carried, so the cell narrows; E6 stays OPEN.
- WdpBatch7 says "class of size 1" but the class holds 2 raw minima. WdpBatch8 counts a supplied list instead of enumerating plans.
- Python ch05 checks hardcode their results. Audit suite [5] hardcodes reqs_after = reqs_before.
- WDP-CH19-P01 asserts I_k = 0 for every k, but Lean proves only k = 3 (Interference.lean).
- `no_swap_fixed_offdiag_pair` binds an unused hypothesis.
- `legacy_observer_inventory` W08 overreaches.
- The education copy of StableContent.lean claims "full fidelity" but holds 3 definitions and no theorems.
- source_crosswalk and source_coverage pin f1d56c0, not 217130a.

### Legacy, Lean evidence weaker than claimed

- H3V ledger rows marked "derived" are only prose plus computation: D9, D11, D12 if-direction, D14, D17, D18, D19, tenth D8, thirteenth D3 only-if, sixteenth D6 sufficiency, and the 25 D7 rank criterion.
- tagged_cost_fails gives only upper bounds.
- twelfth toNDSt is `s = s`.
- recorded_cost_is_size is rfl on a field, and 47 recorded runs fail it.
- Seed 17 D1 is rfl by definition.
- All H3V `lean4/` modules use Mathlib and Classical. Only `lean4_core/` (seeds 22–25) is core-only.
- The H3V-05 ledger formula two(t) omits two(0) = 1.

### Legacy, vacuous or mislabelled theorems

- DualCertificate.dissipative_length_bounded has a false premise.
- traversal mu1/mu2 bounds are identical.
- LadderGeneral.d2_zero_dims_2_3_4 is vacuous in dimensions 2 and 3.
- d2_zero_general has unused hypotheses.
- g012 `1459 = 1459`; g013 coherence theorems are x = x.
- g018 pigeonhole is assumed.
- sign_tower's Kolmogorov theorem proves c·1 = c, and w1 is 1+1 = 0.
- p200/p203 "non-signaling" is rfl field independence.
- p208b's H¹ is 9 % 2.
- m104, m105 and m108 claim structure they do not have.
- internal_syntax_logic claims "330 theorems" but has about 75.
- x300/x310 are rfl, and x302 axiom_immutability never mentions its subject.
- panel_agreement_not_truth uses I = [].
- star_odd/square_odd do not check hops.
- Cabello parity is not tied to the orthogonality-checked list (fixed in S08).

### False or misleading OPEN cells

- **TT-07o** is true for all k and d by de Bruijn sequences. Record it as an external theorem, not DERIVED.
- **FC-17/FC-19** are classical (primitive roots of unity sum to μ(n); Ramanujan sums). R-MOBIUS is NOT_CARRIED in Omega, so record these in the ledger, not as OWED.
- **TT-35o and TT-39o** keep their "o" suffix although another tree proved them.
- **OPEN_AT_CONTROLS_REFUTED** is refuted, not open.
- **The 2^w obligation** in limit_and_observer is open only locally (pigeonhole_resolution_limit covers it).
- **PrimitiveCats "one OPEN cell"** is closed by no_terminal_pres2.
- **S9-2** is labelled bounded but holds on every carrier.
- **H3V tenth "outcome 3"** is empty under the finite-sequence reading. This is unrecorded.
- **Two cells are not false:**
  - The four Bl cells must not be relabelled refuted or independent; no finite countermodel exists.
  - AI-19 refutes only the "exactly N" reading; "at most N" stays OPEN.

## 5. REFERENCE only

- **Both legacy Lean libraries as whole libraries.** 19L57G1 `lean4/Derivation` (75 files) is byte-identical to atlas genesis, and the H3V seed ladder is in `atlas/.../genesis_ongoing`. They use Mathlib or the sealed kernel. Only reconstructed pieces enter `lean4/`; the copies are archival.
- **The 75 textbook units and lab wrappers.** About 50 restate library theorems. Their audit probes go to the S53 review, not into code.
- **Toy operational records**: P200–P204, P209 tables, g001/g012/g013/g015/g018, x300/x310, internal_syntax_logic, m104/m105/m108, sign_tower, oriented_boundary. They are tautological or postulated. Cite their overclaims only.
- **Censuses that depend on the sealed responder, mu1/mu2 and the canonical key.** This covers the 577/3928/14293 rectangle, the engine probe and the 1,680 stream minima. Porting them would amount to copying the engine.
- **Physics readings** (Noether as angular momentum, Landauer, MI, TOE adequacy). They stay NONCLAIM per WDP-CH05-N03. Only finite Int identities are carried.
- **Classical number theory** (Möbius, Mertens, Redheffer). These are external theorems under the R-MOBIUS/R-REDHEFFER NOT_CARRIED rulings.
- **Provenance and audit trees**: estate_honesty, evidence_graph, full_accounting, e2e reviewer attestations, meta/climbing. They are attestations, not checks.
- **Bounded Python searches for minima** (boundary_seed C3–C5, side_free, priced orientation 7/8). They are recorded as SOURCE_RECORD with task, class and cost, never as DERIVED.
