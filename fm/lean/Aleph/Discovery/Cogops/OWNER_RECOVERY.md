# Owner recovery (statement level, before building)

Method: GitHub listings for `fm/lean/Aleph/Discovery/` (exactly 3
files) and `fm/lean/Aleph/` (732 entries: 719 top-level `.lean`,
subdirs `AlephExternal/ Discovery/ Education/ Woland/`, plus
`DeclarationOwners.tsv`/`LEDGER.tsv` ~342 KB each), then HTTP 429
hard stop. Statement-level reading used local workspace copies whose
**git blob SHA-1 exactly matches the main listing** (42/722 `.lean`
files; byte-identical to main `cf80c893`). Unmatched files are leads
(name/size only), never statement claims. Name match ≠ equivalence
throughout.

## Verdict: the report/demand core is already owned

- `Aleph.Report.Report/Demand` (`0.0.0.0.2.Reports`).
- `Aleph.Obstruction.O pi need a b := pi a = pi b ∧ need a ≠ need b`
  — literally 248's obstruction; `Factors pi need := ∃ d, ∀ a,
  d (pi a) = need a`; `O_blocks_factors` (one direction only).
- `Aleph.Refinement.Joint pi need a := (pi a, need a)`,
  `joint_adequate`, `joint_eq_iff`, `joint_least` = **least
  distinguishing** (coarsest adequate refinement in separation
  order), *not* least cost; no cost priced, demand itself used as a
  coordinate (admissibility unpriced).
- Post-processing cannot remove it:
  `Teaching.equality_postprocess_is_removal`,
  `Collision.removal_needs_structure` (`O (g∘pi) need a b` persists).
- Criterion/sameness: `Obstruction.CriterionO`, `RelWitness`,
  `Teaching.Sameness R := R → Prop` (no new primitive).
- Exact iff owned as realized-fibre form
  (`realized_fiber_decode_iff`); naive `Factors ↔ ¬∃ O` is **false**
  (empty answer type: `empty_source_no_pair` +
  `empty_source_no_factors`). Finite/decidable iffs in
  `ObservationalAdequacy` and `RetentionAndRefusal`
  (`oq06_history_report_criterion_fin`).
- Discovery incumbents: `TransformationDescent` (34 decls;
  `Descends := Factors p (p∘t)`, `behavioralEquiv_coarsest`,
  `stable_iterate_least` — least fixed point, direction checked),
  `ObservationalAdequacy` (50 decls; `piN`, finite stabilization
  bound + sharpness), `PartitionAppendObstruction` (11 decls, ns
  `Aleph.FiniteReport.IR`; concrete refine-until-differ instance).
- `JointReports` (Bool-feature crowd pooling) ≠ `Refinement.Joint`
  (pairing) — do not conflate. `Collision` duplicates `O`'s shape
  with decidability; iff between them not fetched.
- `RetentionAndRefusal` (63 decls) is the closest retention/budget
  owner (mask counts 16/4, finite decode iff, gate-cost worlds) but
  is a specific model, not a general handoff theorem.
- `LggrVIII` SHA-matched (199 decls) but names only in this pass;
  budget/stopping/handoff statements unverified.
- `CriterionLE`/`InfCriterion`/nonattainment: absent from all 42
  SHA-matched Aleph files; found only in local unverified copies
  (MUSE-003 / PO_MUSE004, which restate rather than import the
  core). Presence on current main unverified — fence.

## Gaps = Cogops residue

- **G1** Exact `Factors ↔ fibre-constant` under priced hypotheses
  (inhabited codomain / realized image / decidability+enumeration).
  Owners hold the pieces; no single priced statement recovered.
- **G2** Refine-or-create dichotomy as exhaustive priced theorem:
  refine is owned, "change the world / carry elsewhere" is not.
  **← piece 1 builds this** (`RefineOrCreate.lean`).
- **G3** Admissible/costed refinement: budget, mandate to refine,
  warrant for refined report, stopping rule. `Joint` consults the
  demand for free. (030 side-bit bound, 221–233 prices live here.)
- **G4** Warrant/mandate/handoff semantics: no `Mandate`/`Warrant`
  identifier in any SHA-matched file. Leads unfetched (429):
  `AuthIncompleteness`, `CriterionRetention`, `ContactHandoff`,
  `ReciprocalHandoff`, `LocalContactWarrant`, `WarrantHistories`,
  `PartnerNameWarrant`, `QuotientRetention`, `OmegaOneHandoff`.
  Fetch `DeclarationOwners.tsv` first next pass.
- **G5** Criterion order in Aleph proper (see above).
- **G6** Name collisions to fence: `Refinement.Joint` vs
  `JointReports`; `O` vs `Collision` vs `Teaching.obstruction`;
  Discovery compatibility abbrevs are not owners.

## Piece-2 update (fetch-repair + review remediation)

- `DeclarationOwners.tsv` fetched from main `cf80c893` (blob
  `a0fc49a90d16fdb1d9c58def2522b36a59f533fc`, 1,758 rows):
  `Aleph.Refinement.joint_least` owner destination
  `0.0.0.4.Refinement.lean` confirmed; no `CriterionLE` row.
- `CriterionLE`/`InfCriterion` located on main by code search, but
  **not in Aleph proper**: `atlas/papers/000_anomalon_cosmos/
  ANA-005-LGGR/LGGR_ALEPH/Muse003Criterion.lean` and PO_MUSE004
  CampaignA (duplicate-definition lead).  Gap G5 stands as a
  placement question, not an absence.
- G4 leads fetched statement-level from main (blob SHAs in
  VERIFICATION.md): `0.0.0.0.5.AuthIncompleteness`
  (`total_authorization_requires_adequacy`,
  `split_fiber_blocks_total_authorization` — authorization needs
  adequacy; restates AnomalonCosmos source, filing address not a
  parent), `0.0.0.0.7.CriterionRetention` (`RetainsAt`,
  `JudgedRecovery`, composition under explicit hypotheses),
  `0.2.5.0.2.ContactHandoff` (replay/covers/consistent iff),
  `0.2.5.0.9.LocalContactWarrant` (`local_warrant_iff`,
  `common_reading_iff`), `0.2.5.0.13.ReciprocalHandoff`
  (`reciprocal_iff`, silence blocks).  So warrant/handoff/retention
  have real Aleph owners at the interface level; COGOPS priced
  finite comparisons (221–233) are residue *extensions* to check
  against these statements before building, not unowned territory.
  `mandate` occurs in Aleph only as a Bool field
  (`0.3.5.6.0.SourceInstitution.Admission`), not a mandate calculus.
- Standalone restatements in Cogops remain fenced Discovery-local;
  no promotion language until statement-level diff against the
  owners above (review P2).  `LggrVIII` statements still names-only.

## Piece-3 update (handoff/retention diff)

Statement-level diff of 221/222/226/228/229/232 against the five
G4 owners (digests fetched piece 2; no refetch needed):

- **No owner duplicates any of the six claim families as stated.**
  Across ContactHandoff, ReciprocalHandoff, CriterionRetention,
  LocalContactWarrant, AuthIncompleteness there is no `Nat` count,
  width, distance, retry, chain, rank/span, majority, or inspection
  budget. Owners are static, unpriced, single-occasion (Contact/
  Local: `Bool × Bool` grips; Reciprocal: `E → Option A/B`
  coverage+consistency; Criterion: judged-sameness transport,
  two-step composition; Auth: Bool-demand adequacy/factorization,
  one direction only).
- Owned kernels to cite, not rebuild: adequacy/factorization and
  split-fibre block (Auth), fibre separation `with_reading_iff` /
  `local_warrant_iff` (Local), translator = coverage + consistency
  `replay_iff` (Reciprocal), judged-vs-exact recovery (Criterion),
  peer-message separation / own-only failure (Contact), copy-fault
  pooling at two grips (Local `copied_reading_iff`/`pooled_warrants`
  — boolean permission over 2 ports, not f faults / distance).
- Name collisions fenced: Auth `Adequate` is Bool-demand
  specialization of Cogops adequacy, no converse; Criterion
  `RetainsAt` (forward preservation of judged sameness) ≠ memory
  retention bound; Reciprocal `Panel` is one concrete
  quiet/signal example, not a fixed panel with distance.
- Bridge to piece 2: 221 reachable width, 226 C(n,k)/window
  states, and 232 K-state summary are instances of
  `PricedRefinement.side_bits_lower_bound` with the context
  (shift sequence / request key / question) supplied free to the
  decoder and the summary fixed before the context is known —
  different comparison class from per-reply encoding, same
  separation mechanism. `HandoffRetention.lean` §1 states it once
  in summary form; it does not rebuild priced refinement.
- Residue built piece 3: summary state/width counting, retry
  D+f (D>0 boundary), panel-distance criterion both directions,
  separating-family lemma, chain majority/indistinguishability,
  capacity exchange + masked receipts, teaching-desk separation.
- Fence: `TeachingInterface` (228) was not among recovered
  owners; 228 general span/rank stays supplied prose, only the
  finite desk core + GF2 controls are claimed. Imports
  `WarrantsAt`/`SameAt`/`SingleValued` shapes are as forced by
  use in the fetched digests, not read from source.


## Second-review update (COG-R2-01 / counting / integration)

- `TransformationDescent.BehavioralEquiv p Tfam a b := ∀ t, Tfam t →
  p (t a) = p (t b)` fetched statement-level from main
  (blob `3e5d6a10…`). Diff vs `FutureEquiv answer s t := ∀ c,
  answer s c = answer t c`: BehavioralEquiv contexts are carrier
  endofunctions in a family, observed through presentation `p`;
  FutureEquiv contexts are an arbitrary type (shift/request key/
  future question) with arbitrary answers. Specializes at
  `C = {t // Tfam t}`, `answer s t = p (t.1 s)`. The reusable-
  summary separation + profile state/width lower bound is residue
  not owned there; BehavioralEquiv itself not duplicated.
- Counting owners: `Aleph.ReportCapacity.fin_pigeonhole`
  (`Fin (n+1) → Fin n` collision, code-search statement at main)
  and core `List.Nodup.length_le_of_subset` own the pigeonhole
  step — not reproved. Shared local form
  `Priced.profile_counting_bound` (PricedRefinement, single
  owner) backs `side_bits_lower_bound` and, via import (alias
  retired promotion pass),
  every HandoffRetention §1 bound (assigned + reusable). Teaching (GF2
  span/rank) and capacity (product exchange) are different
  counting arguments, mapped in PLACEMENT_MAP.
- Integration (promotion pass): main 6205e723 merged;
  `Aleph.lean` imports 8 Cogops modules lines 145-152, no
  lakefile change; isolated lake + joint/co-import PASS both
  toolchains; aggregate lake build Aleph + full-tree
  import-boundary not run (no checkout; CI unreadable 403).
  Obstructed/Factors now owner abbrevs; Adequate/Refines
  aliasing fenced. See VERIFICATION promotion section.

## Piece-4 update (warrant/mandate diff)

Statement-level diff of 150/230/231/242/243/244 against
`AuthIncompleteness` (0.0.0.0.5: FactorsThrough/Adequate,
necessity + split-fibre block, no converse, no counts/prices/
admission predicate), `LocalContactWarrant` (pointwise fibre
warrant at two grips, copy histories; no counts/prices), and
`fm/lean/Math/CognitiveWarfare/BenchmarkWarrant.lean`:

- **242 transfer is owned**: `benchmark_adequate_for_all_reports_iff`,
  `rsi_anchored_chain_preserves_adequacy`,
  `rsi_kernel_refining_step_preserves_adequacy` duplicate the
  manuscript claims exactly (Prop scopes vs Bool-scope restatement
  here). Withdrawn, not rebuilt; residue is the restricted-family
  witness-omission counterexample, which the owner file does not
  state. COG-125 → owned-duplicate.
- **150 gates are manuscript-owned** (`EvaluationSeparation.lean`,
  12 thms supplied): field-presence Bool conjunctions, unlike
  AuthIncompleteness report-only authorizer existence. Restated
  in WarrantMandate §4 only as admission-predicate instance.
- **Residue built**: admission/optimization predicate layer
  (admitted minimum, inadmissible cheapest, empty intersection),
  230 overlap bounds + count identities (lookup price DP in
  controls, adversary prose supplied), 231 register/rectangle
  fixtures (DP/exhaustive), 243 grant≠execution, 244 rows.
- Fibre-constancy skeleton shared: Auth Adequate = 242
  ScopedWarrant (Bool target, full scope) = 243 criterion =
  LocalContactWarrant pointwise. Differences are scope,
  pair-subsumption, copy histories — recorded, not conflated.

## Piece-5 update (stopping/disclosure owner search)

Search at base `cf80c893` (serialized code search, no 429;
DeclarationOwners.tsv blob `a0fc49a9…`, 1,758 rows, zero rows for
ski|regret|minimax|stopping|disclosure|clairvoyant|competitive):
**no owner duplicates 223 or 233 as stated.** Phrase queries
"ski rental", "optimal stopping", "additive regret", clairvoyant,
disclosure (Aleph) all zero. Adjacent kernels cited, not rebuilt:

- `Math/CognitiveWarfare/Source/FiberMinimax.lean`,
  `Math/WitnessedDifference/DecoderMinimax.lean`,
  `FiberMinimaxAcceptor.lean` — static scalar/decoder minimax
  error floors; no stopping, regret-vs-clairvoyant, mixture, or
  disclosure parameter.
- `Math/InformationTheory/PricedObservation.lean` — deterministic
  priced adaptive observation (Bellman cost-to-identify); no
  payoff, expected regret, mixture, or disclosure. Closest
  priced-adaptive skeleton, different objective.
- `Math/CognitiveWarfare/Source/JointReportStopping.lean` —
  stopping-tick existence/bound only; no payoff or optimality.
- `LggrVIII` optional_stopping_* (local SHA-matched copy) —
  martingale expectation conservation vs drawdown caps, not
  regret minimization. Generic finite-minimax separation files
  (FiniteGame/FiniteSeparation/PrefixBit, fragments only) state
  no stopping game.
- Name-only: Aleph stopping/minimax hits (enum tags, comments,
  scheduler prose), Math EditApproximation regret (edit distance),
  Gaussian `Disclosure` (coordinate disclosure), ProbeStopping
  (mesh repair), matroid-secretary competitive-ratio hit (no
  ratio statement).

Fences: Math `stopping` total 900, first 30 inspected; absence
rests on targeted phrase queries + DeclarationOwners, not
enumeration. Underscore identifiers can evade token search.
Atlas/manuscript prior art not searched; 233 priority open.
Residue built in `StoppingDisclosure.lean`, extending piece-2
Price and piece-4 Admission/Optimization comparison classes.

## Piece 6 addendum (darkening 234–246, at main 49e1c47d)

Statement-level search (22 serialized queries + 10 fetches, no
429; absence bounded by query list/first-30 inspection):
234–244 are owned, mostly outside Aleph proper.
`institutional_darkening/lean4/InstitutionalCorrectionModel.lean`
owns 234 cuts, 235 ticketed/blind retry + append soundness, 237
transcript indistinguishability (stronger whole-outcome form),
238 archive separation/protected root/fault taxonomy (Aleph
LEDGER R6 PENDING — port vs cite is Jeremy's placement call).
`fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean` owns 239
`panel_decodes_iff_covers_unresolved` + joint-ban witness, 240
path cost 2 + support-all-three (no numeric union cost), 241
disjoint supports/equal full marginals. Aleph
`InstitutionRecovery.recoverable_iff_fiber_constant` is 234's
decodability kernel; canonical `FiberDescent`/`FiberWidth` own
coarsening monotonicity and exact side width
(`exists_side_fin_recoverable_iff`, width max-not-sum) — checked:
no panel legality/ban, no tree/path/union bill, collision counts
≠ publication/scorer counts, so FiberWidth does not duplicate
239/240. Residue built in `Darkening.lean`: comparison-class
layer, 234 minimality Lean form, 236 independence, 240 numeric
bills, 241 distributional extension. 235 grid counts Rust/
manuscript only; 245/246 manuscript-only not-ported. Staged
parity witness/carrier erasure already abstract 241/237;
`profile_counting_bound` vs FiberWidth counting — one citation,
no third counting lemma added.

## Piece 7 addendum (LP/Bell, at main 49e1c47d)

Statement-level search (serialized, no genuine 429; absence bounded
by query list + first-30 inspection — Bell 1298 / CHSH 568 hits not
enumerated). Headline: most finite LP/Bell values were already
owned in fm/lean in core-only scaled-integer form; the ledger's
"supplied / no Aleph owner recovered" labels were stale. Owners:

- `Math/WitnessedDifference/ContextualFractionCertificates.lean` —
  `l1_weak_duality`, `l1_optimum_of_certificate`, all five 020
  defect fixtures (classical 0, PR 2, near 4/5, boundary
  1/25000000, triangle 2), `packing_from_signed` (primal form of
  CF ≤ (m−1)N), p*/Q_{5/8} separation + ranking reversal, complete
  5×5 (698/925, 167/925), 3×3 chained line CF=3v−2=4N at rational
  v. Fences in file: no strong duality, no real optimality, no
  real-parameter lines.
- `Math/WitnessedDifference/ChshRepairFloor.lean` — local bound,
  repair floor |S|−2 ≤ 8·TV, signed negativity floor, finite
  stochastic-local iff (finite half of BELL-01, not integral),
  isotropic line at rational v.
- `CfNegativeMassFixtures.lean` — packing/N_min certificate optima.
- `Aleph/1.2.0.0.20.EmpiricalRepair.weak_duality` — Int weak
  duality. `Math/Optimization/.../Farkas.alternative` — general
  Farkas alternative, Mathlib, inequality form (020 Thm 1c is
  equality-form soundness; conversion stated in neither).
  `LpWeakDuality_legacy` does not elaborate — lead, not owner.
  No simplex solver owner: 020 Thm 1a/1b supplied.
- Minimax ×3: `FiberMinimax.attained_minimax`,
  `DecoderMinimax.decoder_minimax` + `legacy_same_fixture`
  (112/143), `FibreRadius.finite_fibre_minimax`.
  `RationalRepairMinima.annulus_rational_minimum` cost 9.
  `ObserverCompletion` marginals (241). `EmpiricalModel`
  deterministic CHSH ≤2, PR 4.
- Pfp PR #1276 Gluing/FiniteObstruction: 3-cycle support
  obstruction + cochain weak duality, LP distance Γ a priced
  Term — shape-level overlap only; cite, do not rebuild triangle.
  MUSE-004: priced-Term discipline only.

Residue built in `LpBell.lean`: Rat equality-form weak duality /
certificate optimality / Farkas / ray soundness, Bool checker,
d(e)↔R_π normalization bridges, isotropic R/N arithmetic,
negative-mass identity, full-support table, finite TV transfer.
Analytic-supplied: real strong duality/attainment, integral local
model, Tsirelson/POVM/density, state contraction, tangent cone,
Euclidean projection, quantum realizability/unboundedness,
real-parameter CF/N lines, censuses (656/55/60, +75/256, 78
certificates, 10 LFS archives absent).

## Piece 8 addendum (carrier/transport + 080, COG-069–081)

Manuscripts fetched piece 8 at default-branch head `131ebb8b`
(short-SHA base ref unresolvable via connector; identity with
`cf80c893` versions NOT established): 080 README blob
`23de391c…`, 090 README blob `a2f2cec4…`, `obs_factor.py` blob
`5c2bf7f9…` (rerun reproduces 6/6, 84/120, 6/16, 90/196; counting
class = ordered pairs of nonconstant set partitions). Ledger
corrections: COG-069 "17 thms" is whole ObserverBridge count;
COG-070/080 sufficiency needs `Inhabited` + DecidableEq on
sender side; COG-073 aligned always repairs / permuted CAN fail;
COG-074 misalignment = unknown surjection; COG-078 five
components is prose, mechanized = map+interp/op/accept;
COG-079 fixture-grade; COG-081 add full-lawfulness
sender-insufficiency open.

Owners statement-level (main unless noted): factorization iff
kernel inclusion `FiberWidth.factors_iff_refines` [Nonempty] +
ObserverBridge KerLE/image forms + empty-demand boundary;
joint least `Aleph.Refinement.joint_least` + FiberDescent
meet form; join/common-invariant halves ObserverBridge
(`commonInvariant_const_on_join`, `joinQuot_common`,
`nontrivial_common_of_join_not_total`, fin3 fixture) — universal
property iff unjoined = residue; obstruction transport
`RestrictionTransport.obstruction_iff_on_image` (both squares,
no injectivity/surjectivity, pair-level) + non-lifting boundary;
one-carrier descent TransformationDescent/ObservationalAdequacy/
FiberDescent; aligned/misaligned fixtures + Fin3 undecidability
ObserverBridge; acceptance separate field + accept/reject +
no-universal Unit/Bool fixtures CarrierDependentInterpretation
(WTFATA, fixture-grade). PR #1276 Pfp Gluing (local-to-global),
FutureFaithfulCompression (table-relative; Refines/Descends name
collisions), ProposalFidelityCore acceptance scope — patch
state, not cross-carrier transport. PR #1278 SixPredicates
(section-relative), CoveringDescent (curvature, header withdraws
factorization to FiberDescent) — patch state, not duplicated.
Absence claims bounded to files read + keyword searches, not an
estate census; `Aleph.Relation` criterion statements search-
fragment only, unverified.

## Piece 9 owner recovery

- LggrVIII (`fm/lean/Aleph/LggrVIII.lean`, blob 2cc19f21):
  199 decls; general kernel collision/verdict/telescoping;
  107/142 fixture tail (audit/codebase names not owners);
  IsCollision restates Obstruction.O locally (duplicate caution);
  optional stopping 2-step conservation only. No duplication of
  223/233/handoff. Atlas copy identity unestablished, LggrVII
  unchecked, not compiled piece9.
- TeachingInterface (blob a01084ca, Aleph.Teaching, 19 decls):
  Comparison/Sameness/obstruction iff; zero span/rank/price;
  228 general criterion supplied, owned by nobody recovered.
- Criterion order: `Aleph.Relation.CriterionRefines` +
  inf/supCriterion + Attainable + no_attainable_common_lower_bound
  (stronger than Muse003 family form); dyadic nonattainment
  owned DyadicThreadTopologyPrices. CriterionRetention is a
  different axis (RetainsAt transport). Remaining extension:
  RetainsAt x CriterionRefines composite, build vs Relation+
  CriterionRetention, do not import ANA-005.
- 227/232: necessity owned profile counting; semantics owed.
