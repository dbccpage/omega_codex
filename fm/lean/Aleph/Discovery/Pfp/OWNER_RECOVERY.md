# Owner recovery — Discovery/Pfp pieces 1, 1.1, 2, 3, 4, 5, 6, 7, 8

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`.
Name match ≠ equivalence: owners below are marked
**statement-read** (body fetched and declarations compared),
**ledger-read**, or **name-only** (732-entry Aleph root listing).
No overlap verdict is claimed for name-only owners.

## Discovery conventions (statement-read)

- `Discovery/TransformationDescent.lean` imports numbered modules
  (`Aleph.«0.0.0.0.3.Obstruction»`, InstitutionRecovery,
  FiniteDistinction) and owns `Descends`/`Adequate`/`BehavioralEquiv`,
  `behavioralEquiv_coarsest`, `adequate_iff_quotient`, `iter`,
  `bounded_rank_stabilizes`. `ObservationalAdequacy` owns
  preservation-under-transition, coarsest adequate refinement, and
  stabilization equivalences (classical dependence quarantined, with
  a decidable twin). `PartitionAppendObstruction` extends the
  canonical `Aleph.FiniteReport.IR` namespace — the anti-duplication
  precedent — and imports `0.8.1.0.7.LastLiteralAppend`.
- Header style: `/-!` block, pinned source, `AuthorityEffect: None`,
  prose Terms. `#print axioms` audits trail the headline theorems.
- Aleph root is flat numbered modules plus `Discovery/`, `Education/`,
  `Woland/`, `AlephExternal/` subfolders (listing-level), so a
  `Discovery/Pfp/` subfolder with namespace `Aleph.Discovery.Pfp`
  follows existing precedent and avoids collision with the concurrent
  003 expansion at the Discovery root. Education/Woland namespaces
  were not fetched (fence).
- Piece-1 Lean is standalone core-only (no Aleph imports): importing
  numbered owners would require a lake build to verify module
  resolution, which was not run (see RECEIPT). Compatibility is
  stated in prose against statement-read owners; wiring imports is a
  promotion step for Jeremy's review, not silently assumed.

## Topic → owner (evidence level)

| Topic | Owner | Evidence | Residue for 008 |
|---|---|---|---|
| Static fidelity / factorization (012 §3A, SW-01) | `1.1.0.0.141.ProposalAdmissionBridge`: `factorization_iff_fiber_constancy`, `equal_report_opposite_decision_no_decoder`, `evaluation_does_not_determine_authorization`, admitted-step replay | statement-read | **Withdrawn as duplicate.** Not restated in piece 1. |
| Preservation under report/transition; coarsest adequate refinement (016 structural part) | `Discovery/TransformationDescent`, `Discovery/ObservationalAdequacy` | statement-read | Cost/enablement/successor-fibre conditions (016) are a generalization; queue piece. |
| Authorization adequacy; self-receipt split | `0.0.0.0.5.AuthIncompleteness`: `total_authorization_requires_adequacy`, `split_fiber_blocks_total_authorization`, `self_receipt_blocks_authorization` | statement-read | Coproduct sort separation + packet field independence (piece 1) bind proposal/evidence/authorization sorts; seven-guard predicate (non010 AF-20) not modelled. |
| Scoped authorization / determination ≠ truth | `1.1.0.0.156.ScopedAuthorization` (`authorization_not_correctness`, `determination_not_truth`, scoped-sound rules) | statement-read (declarations) | Authority-gap prose (non013) largely owned here; ledger rows stay CONDITIONAL pending statement-level diff. |
| Failure detectors (pfp003, non011) | `1.1.0.0.10.DetectorAdmissionLemmas` (`admits`/`fires`/`soundOn`, calibration tables) | statement-read (declarations) | Host-admission protocol and 4-case calibration record are residue. |
| Receipts / custody (pfp004) | `1.1.0.0.143.ReceiptAdmission` (licensed iff scope+unique fibres), receipt family (7 files) | statement-read / name-only | Packet-envelope/host inventory claims are implementation residue, mostly NOT_PORTED. |
| Operads C₁₀ / OP-18 / OP-19 (operads, pfp018) | Operads kernel outside Aleph numbered modules: `experiments/pfp/operads/lean4/PfpOperads.lean` + Moscow consolidated targets named in the operads ledger; no `Operad*` file in Aleph root | ledger-read | **Not duplicated.** Ledger rows EXTERNAL. Licensing: pfp packages state code PolyForm Noncommercial 1.0.0 / text CC BY 4.0 (collection README, statement-read); the Moscow-vs-standalone-Woland licence split is supplied from prior work, not verified in fetched text — no source reused either way. |
| Woland contracts / recheck | `src/rust/omega_engine/woland_v013/` (listing: Cargo + src/tests), `1.1.0.0.191–196.Woland*`, `Woland/` dir | listing / name-only | v013 bodies not fetched; no contract claims restated. |
| ℓ¹/cochain obstruction (pfp001, non001–009) | `0.4.1.0.0.IntegerCochains`, `0.4.4.0.14.Cochain`, obstruction family (11 files) | name-only | Finite-exact cores portable CONDITIONAL; Lp/Schatten/spectral/operator-norm claims are analytic Terms, priced separately, never finite-checked by association. |
| Holonomy (pfp010) | `1.1.0.0.6.CechToHolonomyBridge` | name-only | Pilot/empirical rows NOT_PORTED (010 erratum: prompts named expected results for 36/60 cases). |
| Local-to-global (pfp015, non004) | JointReports / LGGR family (23 `Lggr*` files), `LocalGlobalObstructionSchema` | name-only | Gluing bijection is standard; PFP packet/integration contract is residue. |
| Task-bound claims (pfp013) | `0.8.2.2.3.TaskBoundReplay`, `SwarmClaimLedgerContract` | name-only | Scope theorem + countermodel in piece-1 core. |
| Recursive re-entry / evidence scope / shared fuel (pfp014) | no name-level owner found | listing search | Weakest coverage; first queue candidate after foundations. |
| Proposal channels (pfp017) | `BinaryChannel` only | name-only | Glyph/logit/attention channels are registered-unexecuted in source; NOT_PORTED until executed evidence exists. |
| Compression (pfp016) | Discovery adequacy (above) + `0.4.4.0.17.Compression`, `SummarySufficiency` | statement-read / name-only | Exact-cost quotient is the residue. |
| MUSE-001–004 outputs | `Lggr*` family present; no `ProjectionObstruction*` at Aleph root | listing | Crosswalk discipline reused; no claims imported. |

## Duplication risks honoured

1. Fidelity was not redefined: piece 1 states pipeline preservation
   for partial steps, which `Adequate`/`Descends` (total transitions
   on one carrier, report-side) do not state.
2. The authority firewall was not rebuilt: only sort separation and
   field independence, with guard predicates and adequacy left to
   their owners.
3. C₁₀/OP-18/Woland-recheck were not restated outside their owners.
4. No parallel runtime: controls implement the Lean constructions
   directly, exact arithmetic only.

## Piece 1.1 / piece 2 statement-level diffs (fetch-repair)

Owners read at statement level in piece 2: `0.8.2.3.0.TaskBoundReplay`
(priced feature-trace replay; **no overlap** with 013 scope theorem —
piece-1 owner path `0.8.2.2.3` corrected), `0.4.4.0.17.Compression`
+ `1.2.0.0.46.SummarySufficiency` (static fibre-constant/coarsest
owned; 016 cost/enablement residue stands), `0.3.2.3.0.JointReports`
(joint readout equality, **not** the 015 gluing bijection),
`0.4.1.0.0.IntegerCochains` (triangle cochain only),
`1.1.0.0.6.CechToHolonomyBridge` (C5/QSqrt2-specific),
`1.2.0.0.6.BinaryChannel` (stochastic channel, no overlap with
017 proposal channels), `DeclarationOwners.tsv` (1,757 declarations;
searches for reentr/fuel/budget/antibody/rejection/charge/parent:
0 hits — 014 re-entry has no Aleph owner at declaration level).

Authorization independence: `no_authorization_decoder` is the local
form of canonical owner
`WitnessedDifference.ProposalAdmissionBridge.equal_report_opposite_decision_no_decoder`
with report := projPE, decision := authorization projection.
Import derivation is fenced as a promotion step (standalone
core-only checking; aggregate wiring unverified), statement
correspondence exact and named in the Lean doc comment.

Atomic split (piece 1.1): compound PFP-SHAPE-01A retired into
01A1–01A6. EXACT retained only where the owner statement was
verified: factorization⇒fibre-constancy and
fibre-constancy⇒factorization-with-supplied-representatives
(`factorization_iff_fiber_constancy`), separating-pair obstruction
(`equal_report_opposite_decision_no_decoder`). Representative
construction, coarsest partition, and minimum cardinality are
CONDITIONAL / owner-recovery-required — the owner theorem takes
representative+chosen as supplied witnesses and does not
construct them, and states neither coarsest partition nor |Q(X)|.

## Piece 3 statement-level diffs (016)

Owners re-read at statement level for every 016 claim touched:
`0.4.4.0.17.Compression` (`sigList`/`SigEq`, `Adequate` for a
declared question family on a represented domain `D`,
`factors_iff_fiberConstant`, signature quotient `pQ` with
`pQ_exact`/`pQ_adequate`/`pQ_coarsest`, `enlarge_refines`,
class-count and `chain_bounded` split bounds),
`1.2.0.0.46.SummarySufficiency`
(`summary_descent_iff_fibre_constant` constructive on a finite
carrier, `checkSummarySufficient_iff`, `summaryClosed_iter` for a
total step), `Discovery/TransformationDescent` (`Adequate`,
`BehavioralEquiv`, `behavioralEquiv_coarsest`, `profile_eq_iff`,
`adequate_iff_quotient` for total transitions) and
`Discovery/ObservationalAdequacy` (`piN`, `coarsest_adequate_
refinement`, `finite_stabilization_bound`,
`stabilized_coarsest_adequate`, `induced_transition_exists_on_
image`).

Verdicts: static signature/factorization/coarsest-adequate and
finite-carrier representative construction are owned — withdrawn,
not restated; cited as priced Terms where 016 needs them
(quotient sufficiency from a supplied section, split bound).
Residue built in piece 3: partial-action enablement, per-action
rational cost, word legality with accumulated cost,
resolution-cost-set preservation, future profile over partial
actions, signature splitting with cost/enablement, horizon and
word-class relativity.

GENERALIZATION row settled: 016 stability is exactly adequacy
for every totalised action plus fibre-constant label, enablement,
and enabled cost (`stable_implies_adequate_and_observables` /
`stable_of_adequate_and_observables`), and strictly stronger
than Discovery adequacy (`adequacy_not_stable_cost`: adequacy,
label, and enablement hold in the §4 table while stability fails
on cost alone).  Genuine generalization of the adequacy pattern;
not an instance; not owned.  Promotion home if accepted: beside
`Discovery/ObservationalAdequacy` (dynamic/cost extension), or
Discovery/Pfp-local pending Jeremy's review.

## Piece 4 statement-level diffs (015 + non004 gluing)

Owners re-read at statement level for every 015/non004 claim
touched: `0.3.2.3.0.JointReports` (`readout_eq_iff_forall`,
`crowd_joint_report_eq_iff` — joint feature-report equality on a
pair of states; **not** the scope-family gluing bijection, no
scopes/rows/overlaps in its statements),
`0.4.0.0.0.CyclePeriod` (fetched piece 4; the ANA005 Gluing
module per `DeclarationOwners.tsv` — three-edge cycle `period`,
`exact_iff_period_zero`, `nonzero_period_not_exact`,
`globallyGreen_iff_exact`; a scalar loop-sum obstruction on one
fixed triangle, distinct from assignment gluing over arbitrary
scopes and from restriction-system curvature),
`0.4.1.0.0.IntegerCochains` (`coboundary_nilpotent` — flat
triangle with trivial restrictions; non004 `d1 d0 = K` is the
curved generalization), `1.1.0.0.6.CechToHolonomyBridge`
(C5/QSqrt2-specific, unchanged verdict),
`Discovery/TransformationDescent` (`Descends`/`Adequate`/
`BehavioralEquiv` for total transitions; no scope gluing),
`Discovery/PartitionAppendObstruction` (partition-word append
obstruction; distinct), piece-3 future profile/splitting
(compression of one carrier; gluing is composition across
scopes — no overlap), piece-2 certificate binding (receipt
identity; glued-object authority explicitly not claimed).
`DeclarationOwners.tsv` searches: descent/curvature/holonomy/
compatible/overlap/sheaf/presheaf 0 hits; gluing hits are the
ANA005/CyclePeriod module above; joint/refinement hits are the
JointReports/LGGR readout family.  Joint refinement as least
distinguishing partition is **not** invoked by 015/non004 and
not claimed here (direction lesson from MUSE-001/003 retained:
no least/greatest claim is made for the glued assignment; it is
unique on covered variables, which is a different statement).

Verdicts: no owner states the 015 pairwise-agreement gluing
theorem, the disagreement checker, scalar descent curvature
identities, or the Bell marginal support obstruction — residue
built in `Gluing.lean`.  Withdrawn/not restated: general
factorization-through-quotient iff (ProposalAdmissionBridge,
packet instance only), triangle period exactness (CyclePeriod,
cited not reproved), flat-triangle nilpotence (IntegerCochains).
Priced Terms: Banach fibers/contractivity, general finite-poset
saturated-chain completion (diamond case proved), categorical
interface, all-degree curved algebra, LP duality and the Bell
`Γ = 0` criterion, gauge rectification, metric/cyclotomic
geometry, sheaf condition/infinite covers, authority of the
glued object.

## Piece 5 statement-level diffs (003 + 004 + non011 detectors/custody)

Owners re-read at statement level:
`1.1.0.0.10.DetectorAdmissionLemmas` (657 lines: Lemma C
screening `sound_all_iff`/`never_rejects_all_iff`/`both_all_iff`
+ self-panel + name-screen countermodel; two-signal
`gateBaseline`/`gateCurrent`/`tables_differ_iff`; Lemma A
`derived_decision_*`, `lemma_a_reach_baseline/current`,
`lemma_a_two_outcomes_*`; Lemma B Nat cleared-denominator
`hillFires`/`hill_iff_difference`/`hill_half_iff`/endpoint,
one-sensor, bounded-count minimum + attainment, negative
fixtures), `1.1.0.0.143.ReceiptAdmission` (`Licensed` =
received frame + scope equality + unique fibres;
`licensed_iff_received_scope_and_unique_fibers`,
`check_indexed_iff_licensed` — receipt licensing, not custody
chains or identity-bound receipts). `DeclarationOwners.tsv`
(1,757 declarations) searches: custody 0, detector 0,
calibrat 0, handoff 0, tamper 0, replay 0; chain 1
(CyclePeriod); admission 1 (Reports); receipt 214
(PointedRelations/FinitePractice/RecordedReceipts/CyclePeriod
— no custody-chain or bound-receipt owner); witness 38
(generic). Piece-1 core owns refuse-all, clean-scan coverage,
sort separation, `no_authorization_decoder`; piece-2 owns
certificate continuation refusals — cited, not reproved.

Verdicts: two-signal table, Lemma A, Lemma C are owned
EXACT (P3-08, P3-20A/C, P3-22 withdrawn as duplicates, bound
owned-external); Lemma B owned in Nat/integer-exponent form
only (P3-21A–D owned-external PARTIAL; real exponent, roots,
`5/2` default stay priced Terms, as the owner header itself
fences). Residue built in `DetectorCustody.lean`: calibration
completeness/sharpness (non011 §2.4 — no owner; screening
Lemma C is about panels, not partition representatives),
detector sound/complete composition directions, identity-bound
receipts and `BoundChecker` (settles the ScopedChecker
task/witness/checker binding priced in piece 1.1: exact
identifier equality checked by the verifier; identifier
authenticity/anchor custody remains a priced Term), finite
custody chain with detected vs undetectable tamper classes,
subset-verification blindness, rehash-vs-anchor, fail-closed
witness gate logic. Not formalized: object-capability
non-constructibility (non011 C04 — set-theoretic function
exists; priced Term), signature authenticity, host/package
implementation specifics, statistical calibration (P3-17
Bernoulli bound analytic Term), empirical detector effects.

## Piece 6 statement-level diffs (non010 + non012–016 authority)

Owners re-read at statement level (cached bodies):
`0.0.0.0.5.AuthIncompleteness` (`FactorsThrough`/`Adequate`,
`total_authorization_requires_adequacy`,
`split_fiber_blocks_total_authorization`, toy `Packet`/
`selfReceipt`/`self_receipt_blocks_authorization`,
`complete_receipt_decides_toy_contract` — authorization adequacy
and self-receipt split, not seven/eight-guard predicates, role
descent, NGD, selector, or boundary lift),
`1.1.0.0.156.ScopedAuthorization` (`knowsB`/`ScopedSound`/
`scoped_sound_le_knowsB`, `authorization_not_correctness`,
`determination_not_truth`, pair-claim outcome/persistence —
scoped-sound rules, not guard stacks or descent adjunction),
`1.1.0.0.141.ProposalAdmissionBridge`
(`factorization_iff_fiber_constancy`,
`equal_report_opposite_decision_no_decoder`,
`evaluation_does_not_determine_authorization`, admitted-step
replay — factorization/no-decoder owner, cited for quotient
sufficiency and holder non-determination, not reproved),
`1.1.0.0.143.ReceiptAdmission` (`Licensed` frame+scope+unique
fibres — receipt licensing, not authority grants).
`DeclarationOwners.tsv` (1,757 declarations) searches:
authority 60 hits (all `AuthorityEffect`/receipt-field noise in
CyclePeriod/BilateralRecordChecker families), grant 0,
delegate/delegat 0, revoke 0, attenuat 0, escalat 0, warrant 0,
mandate 0, imperson 0, role 0, capability 0, sovereign 0,
terminal 0.  Source bodies non010/012–016: delegat* only a
delegated enumerator (AF-10) and delegated-checking neighbour
(AF-19); revok*/attenuat*/escalat*/expir* 0 hits.  The papers
state no delegation/revocation/attenuation grant calculus, so
`AuthorityFirewall.lean` §8 is a labelled imported finite
extension bound to no ledger row.  COGOPS warrant/mandate
(PR #1275 sibling, Discovery/Cogops) not duplicated: no
warrant/mandate statements here.

Verdicts: residue built — seven-guard conjunction + asserted-
guard/no-decoder countermodels (AF-20A/B split; guard truth
priced), role/failure bijection, refusal pipeline, descent
adjunction/exactness/mixed-fibre/composition/conjunction/
empty-fibre (non012 C14A/B/C split, EXACT), finite NGD counts
(non013; probabilistic form priced), eight-gate conjunction
with necessity-as-policy and sufficiency-refused countermodels
(non014; gate minimality PL-027-1 still OPEN — conjunction
load-bearing is definitional, not a counterfeit catalog),
selector survivor taxonomy/singleton manufacture/plenitude
(non015), boundary descent policy/lift metric/ten roles
(non016; definitional/policy forms exactly as source fences).
AF-07/08/09 verdicts: all still OPEN — federation adapter,
MAJOR-3 coherence/bicategory data, and C4 verifier soundness
itself are the exact missing hypotheses (ledger notes);
finite analogues proved do not close them.  Not formalized:
guard/replay semantics, detector adequacy, exhaustion and
evidence-ceiling certificates, dependent `Auth(p)` registry
issuance, probabilistic NGD, physical authority, metaphysical
role necessity, signature/identifier authenticity, legal
authority.

## Piece 7 statement-level diffs (pfp001/002 + non001–003/009)

Owners re-read: `0.4.0.0.0.CyclePeriod` (`exact_iff_period_zero`
— fixed-triangle period exactness, owned, not restated; piece-7
Φ is the weighted least-cost generalization, triangle value 3
certified by dual circulation, not by period alone),
`0.4.1.0.0.IntegerCochains` (flat triangle `coboundary_nilpotent`
— owned; plaquette instance built), `Discovery/FiberDescent` +
`FiberWidth` (merged canonical; fiber obstruction and exact
side width owned — Φ does not determine width, countermodel
`phi_not_determine_width`, no storage bound claimed), piece-4
`Gluing` (curvature `K`, Bell support obstruction — Φ distinct
from both, `phi_curvature_distinct`; non002 C15 Bell
product-defect identification refuted at source, supplied
3/2 value), Compression/SummarySufficiency (static quotient,
piece 3 — no overlap with Φ). `DeclarationOwners.tsv`
searches: gauge 0, stoquastic 0, circulation 0, coboundary 0,
holonomy 0; cochain 1, l1 1 — no signed-gauge or general
Φ/certificate owner at declaration level.

Verdicts: residue built in `FiniteObstruction.lean` (55
theorems, scaled integers, no Classical.choice). Zero-iff
settled in attained form: `IsPhi edges 0` iff exact under
positive weights; attainment itself and strong duality are
EXTERNAL LP Terms, so the infimum form (non009 C3a) is not
promoted. Corrections from source ledgers: non002 C3/C5
3-step iterator refuted/withdrawn (C5 was OPEN in ledger,
now COUNTEREXAMPLE), C8/C9 withdrawn, C11 continuum EXTERNAL,
C15 negative boundary COUNTEREXAMPLE, C18 declared axiom at
source. Values: triangle 6/3/3, budget trace 010/[2,8),
Φ=1 tolerance cycle recomputed; Fock 192=96+96 and
W*=e^-1/384, caps 100,000, Bell defect 3/2 supplied, not
recomputed. Not formalized: LP attainment/strong duality/
basic-solution sparsity, Lp/Schatten/spectral/thermal/Fock
analytic claims, general graph gauge sufficiency (path +
triangle only), DetectorAdequacy (PL-014-2, still OPEN).


## Piece 8 — diagnostics (non006–008)

Statement-read owners: piece-7 `FiniteObstruction` (Φ attained
zero-iff, certificate optimality — non006 CERT bound
owned-external PARTIAL, not restated), piece-3
`FutureFaithfulCompression` (future profile/coarsest faithful
for partial action tables — distinct from Thm 6.1 relation
maximality for total maps), piece-5 `DetectorCustody`
(calibration/sharpness/composition — no overlap with
diagnostic-trace policy), piece-1 clean-scan coverage,
Discovery adequacy/TransformationDescent (preservation/coarsest
adequate — partial). `DeclarationOwners.tsv` (1,757) searches:
diagnostic 0, observer 0, continuation 0, lexicographic 0,
ranking 0, tolerance 0, calibrat 0, sensitivity 0,
specificity 0 — no diagnostic-policy owner at declaration
level. NON006 Prop 4.1 direction re-verified against body
line 138: same diagnostics + ratio value ⇒ SAME decision
(piece-1 inversion corrected in fetch-repair, confirmed).
Residue built in `Diagnostics.lean` (60 theorems, scaled
integers, no Classical.choice). Analytic Terms: real
attainment, induced operator norm, LP duality, float
interfaces, real-descent convergence.

## Piece 9 licence gate (verified at file level, base cf80c893)

No source code or text was copied or reused in piece 9; the
Lean module and controls are written from scratch about an
abstract interface.  Licence facts established from files, not
memory:

| Item | Licence (file-level evidence) |
|---|---|
| Repository root `LICENSE` | Apache-2.0 |
| Paper 018 package | `LICENSE` = CC BY 4.0 text; **no `LICENSE-CODE` in the package**, despite the pfp collection README stating code PolyForm Noncommercial 1.0.0 (`LICENSE-CODE` in each package) / text CC BY 4.0 — discrepancy recorded, not resolved |
| Operads paper folder (`atlas/.../operads/`) | **No licence file present** (README, paper, ledger, change log, docs, tests only); licence unspecified at folder level |
| OP-18 prototype `subcolours.rs` | Lone file at `experiments/anomalon/omega_engine_moscow/operads/pfp_operads/subcolours.rs`; no licence header, no adjacent manifest; the paper-cited path `experiments/pfp/operads/` does not exist at base |
| Live Moscow operads crate | `code/rust/omega_engine/moscow/operads/Cargo.toml`: `license = "PolyForm-Noncommercial-1.0.0"` — supplied split now verified |
| Standalone Woland manifests | `src/rust/omega_engine/woland_v013/Cargo.toml`: `license = "MIT OR Apache-2.0"` — verified (13 such manifests found by code search at current main) |

Consequence: statements were formalized from scratch; anything
requiring reproduction of licensed/unspecified code or text
beyond statement transcription stays EXTERNAL/NOT_PORTED.
Source suites were not rerun: the prototype's licence is
unspecified and the Moscow crate is PolyForm with workspace
dependencies; OP-18 witnesses remain 4.33.0-pinned in the
operads paper's Terms and were **not** rechecked under 4.35.0.

## Piece 9 owner diffs (018 + operads)

- DeclarationOwners.tsv (1,757 declarations): operad/colour/
  color/facet/compose/graft/subcolour all 0 hits; `port` 0
  word-boundary hits (251 substring hits are all `Report`).
  No Aleph owner for the operadic interface exists.
- OP-18/C₁₀ kernel (OP-01–OP-21, SW, WOL-OP rows): EXTERNAL
  owner, not duplicated.  Piece 9 binds ten rows PARTIAL to an
  abstract interface residue (checker separation, signature
  plugging, structural identity, slice/residual shape,
  quotient-not-strict) — the concrete ten-colour table, tree
  grafting, evaluation, hashing, and parity vectors are not
  restated.  The seven Woland v001 response colours are a
  distinct sort from C₁₀ and are not modelled.
- Prototype/live mismatches formalized as specification
  non-equivalence, not resolved by fiat: base-port acceptance
  (checkers_disagree_on_base), unlisted-subcolour refusal code
  COLOUR_MISMATCH vs OI2_PORT
  (settled_conventions_disagree_on_unlisted), facet
  missing-vs-unknown order (facet_order_disagrees), subcolour
  swap refusal (swap_passes_base_fails_exact).  Which convention
  is canonical remains Jeremy's/OP-18's call.
- Woland v014 OP-18 port binding is roadmap, not built; nothing
  here binds it.


## Piece 10 owner diffs (017/020/021 + publication/tools)

- DeclarationOwners.tsv: channel/workflow/frontier/attention/
  logit/provenance 0 hits.  Piece-9 admission
  (registered-unexecuted/provenance-only refused) and piece-1
  host_acceptance_sound cited, not reproved; piece-10 residue
  is channel substitution invariance, metadata-leak and
  vacuous-channel countermodels, identity-prefix invariance,
  tolerance verdicts, workflow ranking/stage discipline.
- 017 Theorems 2–11: finite residue already owned by pieces
  4/7/8/9 (cycle obstruction, diagnostics, operad interface)
  or analytic Terms; rows remain CONDITIONAL, empirical
  campaigns NOT_PORTED.  Theorem 3 operad ideal EXTERNAL
  (OP-18 kernel).  Theorem 12 bound PARTIAL (label vs
  certificate).
- 020: SO(4N)/SO(16) orthogonality, determinant, commutation
  defect, noise models EXTERNAL; proposer/provider/tournament
  empirical NOT_PORTED; identity-prefix + tolerance +
  parameter boundary kernel-checked PARTIAL, 23/1200 supplied.
- 021: WF1–WF5 runner claims source-claimed CONDITIONAL;
  WF6–WF23/WF49 OPEN designs; WF24–49 NOT_PORTED
  design/empirical; DAG acyclicity/stage sequence finite
  residue bound.  Workflow completion ≠ authority.
- Publication/tools: listings fetched (15 + 9 entries);
  NOT_PORTED duplicate rendering/tooling, no independent
  claims, source suites not rerun.
