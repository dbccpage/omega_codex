# Omega Codex Atlas

*A story of the cosmos in which every step carries its receipt, and every debt is written where it was incurred.*

This book follows the seven rungs of the [Codex spine](../dag/derivations/08_spine/codex_spine.md), then the work that sits beside them.

## Reading the Atlas

Bracketed IDs refer to nodes in the [derivation DAG](../dag/derivation_dag.json). The [claim ledger](atlas_claim_ledger.md) gives the recorded statement, status, evidence, and admissions for each node. The chapter prose includes known differences between DAG descriptions and their evidence. The [change log](atlas_change_log.md) records this consolidation and the repository revision it uses.

The DAG index below enumerates the active claims. The graph records each claim as DERIVED, OWED, or IMAGINED.

- **DERIVED** nodes are statements checked in constructive Lean 4 (no `sorry`, no `Classical.choice`) or by finite checks, in a model the node declares. The finite checks are now Rust; some older nodes were first checked by Python scripts, and those historical runs are not counted as Rust runs. Some are **conditional**: checked, but with a premise that is an owed node, which the chapter then names.
- **OWED** nodes are debts. Some are admissions supplied on purpose and priced, such as the host logic itself [OWE-01]. The rest are open obligations: statements the Codex needs and does not yet have.
- **IMAGINED** nodes are planned stages. They are named so that the plan is visible; nothing in this Atlas treats them as results.

Three habits run through every chapter, and they are the point of the exercise.

1. A receipt is a checked statement in a supplied model. Most are formal distinctions or structural obstructions; a few nodes declare themselves operational specifications of a procedure, and the chapters say which. None is a performed witnessing of anything in the world. Where a chapter borrows a word from physics, it is because a node makes a comparison with a known theory, and the chapter says so.
2. A minimum or a lower bound is stated with its task, its comparison class and its cost measure, as the node states it.
3. Where the story needs a gloss that no node states, the text marks it as a reading.

## Paper 000 finite memory bounds

The relational-memory archive is recorded on a side branch. Checked statements are DER-10500 through DER-10508 in `CognitiveWarfare.Paper000Relational`, with host admission from OWE-01. OWE-8000 keeps an unreconstructed contextual-fraction comparison. OWE-8001 keeps trial and native logs as host observations. OWE-8002 keeps async and rewiring notes. The note is [der_10500_paper000_relational.md](../dag/derivations/cw_migration/der_10500_paper000_relational.md).

## Paper 001 contextual prediction and self-certification

The contextual-prediction archive is recorded on a side branch. Checked statements are DER-10509 through DER-10512 in `CognitiveWarfare.Paper001Contextual`, with host admission from OWE-01. OWE-8003 keeps real Lipschitz envelopes and real simplex certificates unreconstructed. OWE-8004 keeps trial logs, deposit tooling, and campaign prose as host observations. OWE-8005 keeps statistical readings of the fibre and query files, which remain at DER-117, TFQ-0626, DER-152, and DER-153. The note is [der_10509_paper001_contextual.md](../dag/derivations/cw_migration/der_10509_paper001_contextual.md).


## Paper 002 institutions that can know

The institutions archive is recorded on a side branch. Checked statements are DER-10513 through DER-10516 in `CognitiveWarfare.Paper002Institutions`, with host admission from OWE-01. The fixed-bit side bound stays at DER-209. OWE-8006 keeps variance and institutional hypotheses unformalized. OWE-8007 keeps deposit logs and package prose as host observations. OWE-8008 keeps the choice-bearing image decoder unported. The note is [der_10513_paper002_institutions.md](../dag/derivations/cw_migration/der_10513_paper002_institutions.md).

## Paper 003 Bell extensions and research history

The Bell archive is recorded on a side branch. Checked statements are DER-10517 through DER-10520 in `CognitiveWarfare.Paper003Bell`, with host admission from OWE-01. CHSH repair stays at DER-200. Contextual fraction, the five-setting table, and the three-setting chain stay at DER-201. The Mermin table optima stay at DER-164. The fibre minimum stays at DER-153. The 3-window obstruction stays at DER-52. OWE-8009 keeps operator bounds and continuum shadows unformalized. OWE-8010 keeps extraction logs and package scripts as host observations. OWE-8011 keeps choice-bearing source proofs unported. The note is [der_10517_paper003_bell.md](../dag/derivations/cw_migration/der_10517_paper003_bell.md).

## Papers 004-008 institutional, warfare, observer, and first-contact drafts

The papers 004 through 008 archives are recorded on a side branch. Checked statements are DER-10521 through DER-10524 in `CognitiveWarfare.Papers004to008`, with host admission from OWE-01. The fixed-bit side bound stays at DER-209. The fibre criterion stays at DER-117. The kernel join stays at DER-158. OWE-8012 keeps campaign, dating, and institutional prose unformalized. OWE-8013 keeps host logs and the remaining search tables as observations. OWE-8014 keeps the choice-bearing transport direction unported. The note is [der_10521_papers004to008.md](../dag/derivations/cw_migration/der_10521_papers004to008.md).

## Papers 009-014 warrant, inquiry, correction, and evaluation drafts

The papers 009 through 014 archives are recorded on a side branch. Checked statements are DER-10525 through DER-10530 in `CognitiveWarfare.Papers009to014`, with host admission from OWE-01. The fibre criterion stays at DER-117. The query budget stays at DER-152. The report-only acceptor floor stays at DER-153. The fixed-bit side bound stays at DER-209. The 3-window obstruction stays at DER-52. Accountability instances stay at DER-349 and OWE-121. OWE-8015 keeps repair prose and the pedagogy note unformalized. OWE-8016 keeps host logs as observations. OWE-8017 keeps the all-step linear bound and the exhaustive searches unported. The note is [der_10525_papers009to014.md](../dag/derivations/cw_migration/der_10525_papers009to014.md).

## Research dossiers, curriculum, and archive indexes

The curriculum, archive indexes, and research dossiers are recorded on a side branch. Checked statements are DER-10531 through DER-10534 in `CognitiveWarfare.ResearchDossiers`, with host admission from OWE-01. The fibre criterion stays at DER-117. The query budget stays at DER-152. The fixed-bit side bound stays at DER-209. Accountability instances stay at DER-349 and OWE-121. Relational checks stay at DER-154. Bell checks stay at DER-200. The coboundary obstruction stays at DER-52. OWE-8018 keeps curriculum prose unformalized. OWE-8019 keeps host logs as observations. OWE-8020 keeps narratives and measured rates unformalized. The note is [der_10531_research_dossiers.md](../dag/derivations/cw_migration/der_10531_research_dossiers.md).

## Atlas spine manuscript and claim ledger

The atlas spine manuscript, the claim ledger, and the atlas change log are recorded on a side branch. Checked statements are DER-10535 through DER-10538 in `CognitiveWarfare.AtlasSpineLinks`, with host admission from OWE-01. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153. Bell checks stay at DER-200. The coboundary obstruction stays at DER-52. Relational checks stay at DER-154. OWE-8021 keeps manuscript prose unformalized. OWE-8022 keeps individual ledger rows owed. OWE-8023 keeps change-log replay pointers as observations. The note is [der_10535_atlas_spine.md](../dag/derivations/cw_migration/der_10535_atlas_spine.md).
## Code manipulation arena

The code-arena solver, the audit rungs, and the call-share routing are recorded on a side branch. Checked statements are DER-10539 through DER-10541 in `CognitiveWarfare.CodeArena`, with host admission from OWE-01. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153. The query budget stays at DER-152. The fixed-bit side bound stays at DER-209. OWE-8024 keeps seat names, transcript prose, and rumor text unformalized. The note is [der_10539_code_arena.md](../dag/derivations/cw_migration/der_10539_code_arena.md).
## Perception divergence cascades

The perception-divergence thresholds, residuals, and cascade counts are recorded on a side branch. Checked statements are DER-10542 through DER-10544 in `CognitiveWarfare.PerceptionDivergence`, with host admission from OWE-01. The fibre criterion stays at DER-117. Report-only acceptance stays at DER-153. The query budget stays at DER-152. OWE-8025 keeps actor names, flight labels, and the assumption essay unformalized. The note is [der_10542_perception_divergence.md](../dag/derivations/cw_migration/der_10542_perception_divergence.md).

## Deficiency LP and bounded loss

The half-L1 loss gap, the erasure and garbling numerals, the prior-weight bound, and the composition and support numerals are recorded on a side branch. Checked statements are DER-10545 through DER-10548 in `CognitiveWarfare.DeficiencyLp`, with host admission from OWE-01. The fibre criterion stays at DER-117. Bell checks stay at DER-200. The query budget stays at DER-152. Report-only acceptance stays at DER-153. OWE-8026 keeps pivot search order and named error enumerations unformalized. The note is [der_10545_deficiency_lp.md](../dag/derivations/cw_migration/der_10545_deficiency_lp.md).


## Probabilistic gluing and cycle repair

The triangle census, the losing-mass prices, the separator packing numerals, and the archived ray table are recorded on a side branch. Checked statements are DER-10549 through DER-10552 in `CognitiveWarfare.ProbabilisticGluing`, with host admission from OWE-01. The three-window obstruction stays at DER-52. Bell checks stay at DER-200. The contextual-fraction checks stay at DER-201. Report-only acceptance stays at DER-153. OWE-8027 keeps pivot limits, named error enumerations, the canonical empty-word choice, and amplitude-normalization prose unformalized. The note is [der_10549_probabilistic_gluing.md](../dag/derivations/cw_migration/der_10549_probabilistic_gluing.md).

## Cochain and context boundaries

The coboundary numerals, the archive boundary residuals, and the support-overlap counts are recorded on a side branch. Checked statements are DER-10553 through DER-10555 in `CognitiveWarfare.CochainBoundary`, with host admission from OWE-01. The three-window obstruction stays at DER-52. Bell checks stay at DER-200. The contextual-fraction checks stay at DER-201. Report-only acceptance stays at DER-153. OWE-8028 keeps named error enumerations, the exponential choice search, and the archived amplitude comparison unformalized. ## Guarded query and latency planning

The prefix-budget numerals, the query-gap and correction-window ticks, and the planner, latency, and partition fixtures are recorded on a side branch. Checked statements are DER-10556 through DER-10558 in `CognitiveWarfare.GuardedQuery`, with host admission from OWE-01. The depth-2 query fixture stays at DER-152. The three-window obstruction stays at DER-52. Report-only acceptance stays at DER-153. OWE-8029 keeps the process clock, named refusal enumerations, and the large searches unformalized. The note is [der_10556_guarded_query.md](../dag/derivations/cw_migration/der_10556_guarded_query.md).

## Report fibres, memory, and ranking

The checked-archive numerals, the shifted fibre midpoint, the joint-stop and memory numerals, and the ranking fixtures are recorded on a side branch. Checked statements are DER-10559 through DER-10562 in `CognitiveWarfare.ReportFibers`, with host admission from OWE-01. The unshifted width-31 midpoint stays at DER-219. Report-only acceptance stays at DER-153. The query budget stays at DER-152. OWE-8030 keeps the large searches and the named error lists unformalized. The note is [der_10559_report_fibers.md](../dag/derivations/cw_migration/der_10559_report_fibers.md).

## Cognitive warfare M16 to M35

The synthetic trials are DER-10563 through DER-10567 in `CognitiveWarfare.SyntheticTrials`, with OWE-8031 for the parts not checked. M17 to M35 are DER-10568 through DER-10586, one node each. Source Lean modules that no milestone node carries are DER-10587 through DER-10602. Each node has host admission from OWE-01. Milestones with no Lean receipt and no admitted Rust check stay owed. OWE-8032 keeps the five core-Rat Lean files, OWE-8033 the Rust port of the three replays (done in code/cognitive_warfare and checked by its crate test, with no Lean node to discharge it), and OWE-8034 the Institution module. The note is [der_10568_bulk_registration.md](../dag/derivations/cw_migration/der_10568_bulk_registration.md).

## Test civilization

The test civ builds the cognitive warfare actors and institutions up into a civilization of actors, institutions, claims and channels. Slice 1 is DER-10603 in `CognitiveWarfare.TestCiv.WitnessIndependence`: it counts the distinct declared observers upstream of a belief, so a thousand repeaters of one outlet that heard six sources go back to six observers. The count is provenance deduplication, not by itself signal independence; the general step budget is OWE-8035. Design note and proposed taxonomy: [der_10603_witness_independence.md](../dag/derivations/test_civ/der_10603_witness_independence.md).

## Theory of Finite Quantum Mechanics

The [TFQM migration record](tfqm_migration.md) inventories the source Atlas,
Rust workspace, Lean library, and DAG. The first slice brings over the exact
tensor-composition witnesses and checks the controlled shift on finite indices
in Lean. [Tensor composition crosswalk](../dag/derivations/integration/tfqm/tensor_composition.md)

The graph-variety slice checks marked-neighbourhood symmetry and the connected
cases on two, three, and four vertices [DER-15100]. Its independent Rust census
replays the labelled cases through seven vertices.
[Graph variety crosswalk](../dag/derivations/integration/tfqm/variety_graph.md)

The classical-action wave slice checks how doubled residuals add across
finite branch sums [DER-15101]. Its Rust package replays the retained
Laurent-polynomial cases, including cancellation of two nonzero residuals.
[Classical-action wave crosswalk](../dag/derivations/integration/tfqm/classical_action_wave.md)

The Ravera dressing-field slice checks ordered matrix dressing on a rooted
triangle [DER-15102]. Its separate Rust workspace replays the nine finite
dossier examples against TFQM's pinned fixture.
[Ravera dressing-field crosswalk](../dag/derivations/integration/tfqm/ravera_dfm_tree.md)

## LGGR: Local Green, Global Red (imported sub-DAG)

LGGR asks when passing every local check still fails to establish a declared global property. The whole repository was imported on 2026-11-16 from [`dbccpage/local_green_global_red_lggr`](https://github.com/dbccpage/local_green_global_red_lggr) at `771463b` and integrated directly into the canonical Omega Codex Atlas and derivation graph.

The sub-DAG records 70 unified nodes ([DER-16001](atlas_claim_ledger.md#der-16001), [DER-16002](atlas_claim_ledger.md#der-16002), [DER-16003](atlas_claim_ledger.md#der-16003), [DER-16004](atlas_claim_ledger.md#der-16004), [DER-16005](atlas_claim_ledger.md#der-16005), [DER-16006](atlas_claim_ledger.md#der-16006), [DER-16007](atlas_claim_ledger.md#der-16007), [DER-16008](atlas_claim_ledger.md#der-16008), [DER-16009](atlas_claim_ledger.md#der-16009), [DER-16010](atlas_claim_ledger.md#der-16010), [DER-16011](atlas_claim_ledger.md#der-16011), [DER-16012](atlas_claim_ledger.md#der-16012), [DER-16013](atlas_claim_ledger.md#der-16013), [DER-16014](atlas_claim_ledger.md#der-16014), [DER-16015](atlas_claim_ledger.md#der-16015), [DER-16016](atlas_claim_ledger.md#der-16016), [DER-16017](atlas_claim_ledger.md#der-16017), [DER-16018](atlas_claim_ledger.md#der-16018), [DER-16019](atlas_claim_ledger.md#der-16019), [DER-16020](atlas_claim_ledger.md#der-16020), [DER-16021](atlas_claim_ledger.md#der-16021), [DER-16022](atlas_claim_ledger.md#der-16022), [DER-16023](atlas_claim_ledger.md#der-16023), [DER-16024](atlas_claim_ledger.md#der-16024), [DER-16025](atlas_claim_ledger.md#der-16025), [DER-16026](atlas_claim_ledger.md#der-16026), [DER-16027](atlas_claim_ledger.md#der-16027), [DER-16028](atlas_claim_ledger.md#der-16028), [DER-16029](atlas_claim_ledger.md#der-16029), [DER-16030](atlas_claim_ledger.md#der-16030), [DER-16031](atlas_claim_ledger.md#der-16031), [DER-16032](atlas_claim_ledger.md#der-16032), [DER-16033](atlas_claim_ledger.md#der-16033), [DER-16034](atlas_claim_ledger.md#der-16034), [DER-16035](atlas_claim_ledger.md#der-16035), [DER-16036](atlas_claim_ledger.md#der-16036), [DER-16037](atlas_claim_ledger.md#der-16037), [DER-16038](atlas_claim_ledger.md#der-16038), [OWE-8101](atlas_claim_ledger.md#owe-8101), [OWE-8102](atlas_claim_ledger.md#owe-8102), [OWE-8103](atlas_claim_ledger.md#owe-8103), [OWE-8104](atlas_claim_ledger.md#owe-8104), [OWE-8105](atlas_claim_ledger.md#owe-8105), [OWE-8106](atlas_claim_ledger.md#owe-8106), [OWE-8107](atlas_claim_ledger.md#owe-8107), [OWE-8108](atlas_claim_ledger.md#owe-8108), [OWE-8109](atlas_claim_ledger.md#owe-8109), [OWE-8110](atlas_claim_ledger.md#owe-8110), [OWE-8111](atlas_claim_ledger.md#owe-8111), [OWE-8112](atlas_claim_ledger.md#owe-8112), [OWE-8113](atlas_claim_ledger.md#owe-8113), [OWE-8114](atlas_claim_ledger.md#owe-8114), [OWE-8115](atlas_claim_ledger.md#owe-8115), [OWE-8116](atlas_claim_ledger.md#owe-8116), [OWE-8117](atlas_claim_ledger.md#owe-8117), [OWE-8118](atlas_claim_ledger.md#owe-8118), [OWE-8119](atlas_claim_ledger.md#owe-8119), [OWE-8120](atlas_claim_ledger.md#owe-8120), [OWE-8121](atlas_claim_ledger.md#owe-8121), [OWE-8122](atlas_claim_ledger.md#owe-8122), [OWE-8123](atlas_claim_ledger.md#owe-8123), [OWE-8124](atlas_claim_ledger.md#owe-8124), [OWE-8125](atlas_claim_ledger.md#owe-8125), [OWE-8126](atlas_claim_ledger.md#owe-8126), [OWE-8127](atlas_claim_ledger.md#owe-8127), [OWE-8128](atlas_claim_ledger.md#owe-8128), [OWE-8129](atlas_claim_ledger.md#owe-8129), [OWE-8130](atlas_claim_ledger.md#owe-8130), [OWE-8131](atlas_claim_ledger.md#owe-8131), [OWE-8132](atlas_claim_ledger.md#owe-8132)), supported by the comprehensive derivation note [der_16001_lggr_atlas_integration.md](../dag/derivations/lggr/der_16001_lggr_atlas_integration.md) and the 19 byte-locked published paper packages directly under [atlas/archive/040_lggr/](archive/040_lggr/README.md):
- `DER-16001` through `DER-16037`: Core LGGR mathematical claims (collisions, decoders, evaluator gluing defect trichotomy, signed telescoping, linear repair, minimax bounds, finite geometry, and Bell/CHSH invariants).
- `DER-16038`: Constructive Lean inventory across `lean4/LGGR/` and 94 finite execution tests in `code/rust/lggr/`.
- `OWE-8101` through `OWE-8107`: Empirical workflow observations.
- `OWE-8108` through `OWE-8112`: Open proof obligations.
- `OWE-8113`: Choice-bearing and non-constructive Lean declarations retained as host admissions.
- `OWE-8114` through `OWE-8132`: The 19 archived paper package obligations.

The raw 662-record table is preserved in [the claim ledger](atlas_claim_ledger.md#lggr-claim-tables-662-records).

| Path | Contents |
|---|---|
| [`atlas/archive/040_lggr/`](archive/040_lggr/README.md) | The 19 published paper packages directly at root level (961 files, byte-locked) |
| [`atlas/archive/040_lggr/_support/`](archive/040_lggr/_support/) | Preserved differing monograph editions and comparison notes |
| [`dag/derivations/lggr/`](../dag/derivations/lggr/README.md) | LGGR integration note, custody manifests (`MANIFEST.sha256`, `provenance.json`), and receipts |
| [`lean4/LGGR/`](../lean4/LGGR/README.md) | Standalone Lake package: 235 theorems under Lean core |
| [`code/rust/lggr/`](../code/rust/lggr/README.md) | Standalone crate `lggr_derivations`: 94 exact tests including path mapping and archive byte preservation |
| [`atlas/archive/120_lggr_retired_code/`](archive/120_lggr_retired_code/README.md) | Retired code archive |


## Architecture review checkpoint

Start with the [short architecture review](../dag/derivations/architecture_review/2026-11-13/report/architecture_foundations_review_2026-11-13.md).

The [foundations-first review](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md) traces 33 mathematical spine nodes across seven pinned repositories and records gaps between those results and Woland’s runtime mechanisms. The [claim ledger](atlas_claim_ledger.md#architecture-review-checkpoint) records the checkpoint’s scope and links its evidence. The duplicate inventory records source classifications for all 3,360 indexed candidate blob pairs. [Latest checkpoint](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#disposition-of-the-renamed-lean-candidates) [LGGR development preflight](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#lggr-development-cohort-preflight) [Benchmark adapter preflight](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#benchmark-adapter-cost-and-checker-boundaries) [Woland transport replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#woland-offline-transport-replay) [RSI and Bell package custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#rsi-and-bell-package-custody) [Quorum transcript](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#quorum-transcript-and-target-recovery) [Codex–TFQ anchor audit](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#codex-and-tfq-proof-and-check-anchors) [Earlier-pin audit](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#checks-at-the-earlier-anomalon-pin) [PFP ablation identification](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#what-the-offline-ablation-can-measure) [Benchmark assignment freeze](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#freeze-the-benchmark-assignment) [H3 statement locks](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#minif2f-statement-locks-for-h3) [H3 statement-type replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#minif2f-statement-type-replay) [Minimum re-review](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#minimum-re-review-at-fixed-input-views) [Markdown claim and custody crosswalk](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#markdown-claim-and-custody-crosswalk) [Operad skill audit](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-skill-corpus-and-host-projections) [Operad rename lineage](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-skill-lineage-through-the-pfp-rename) [Later Operad edits](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-edits-after-the-pfp-rename) [Operad import tree](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-divergence-from-the-shared-import-tree) [Operad patterns and rules](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-pattern-and-rule-ancestry) [Operad receipt custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-receipt-custody-and-predecessor-manifests) [Operad catalog bindings](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operad-catalog-bindings-and-skill-identity) [LGGR paper custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#lggr-paper-and-release-custody) [LGGR cross-paper wording](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#shared-paper-wording-across-distinct-lggr-packages) [PCIV documentation editions](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#pciv-documentation-and-educational-editions) [PFP document and challenge custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#pfp-document-imports-and-tower-challenge-identity) [PFP education custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#pfp-educational-encyclopedia-and-lean-custody) [Density-lift release custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#density-lift-release-custody-and-lean-censuses) [Institutions paper and WDP custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#institutions-paper-wording-and-wdp-source-custody) [Host documents and curriculum templates](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#operads-and-eis-host-documents-and-curriculum-templates) [Final Markdown dispositions](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#final-markdown-source-dispositions) [Contract Markdown custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#contract-markdown-custody-and-packet-routing) [Rust contract admission](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#rust-contract-crate-admission-comparison) [Challenge package custody](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#challenge-package-identity-and-checker-custody)

[The three-arm LGGR development replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#lggr-three-arm-delivery-and-grading-replay) traces 840 scripted slot deliveries through assignment, freeze and host-only scoring. Rust agreed with the pinned LGGR grader on all 280 public development worlds. Production adapters and operating-system isolation remain open.

[The Woland native-intake replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#woland-operation-validation-and-the-v4-intake-gate) passed Hella’s bound operation check on the v4 run and identified the ensuing native gate action. The receipt preserves the narrow host and pinned source boundaries.

[The Woland retained gate batch audit](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#woland-retained-native-gate-batches) revalidated 123 batch receipts. The pinned Rust summary reported full coverage in all 123 batches and at least one HOLD in each.

[The fresh Woland predicate replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#fresh-replay-of-woland-gate-predicates) reproduced all 2,050 retained result objects with historical Rust sources. The review revision preserved every gate status and showed two exact provenance differences.

[The scholarly metadata audit](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#scholarly-metadata-and-package-identity) compares 22 pinned paper package pairs and distinguishes publication metadata identity from package file custody.

[The bound LGGR allocation verdict](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#a-bound-verdict-for-one-lggr-allocation-task) checks the task’s 27 worlds and proves that an honest four-unit read yields the frozen target. The result records observation honesty as a premise of the Woland verdict correspondence.

[The authenticated allocation replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#authenticated-process-observations-for-the-allocation-task) distinguishes a signature-bound checker execution from correctness of the admitted checker. It verifies the exact four-unit read on all 27 frozen worlds.

[The Woland host-verdict replay](../dag/derivations/architecture_review/2026-11-13/architecture_foundations_review_2026-11-13.md#woland-verdicts-for-the-two-allocation-checker-conventions) exercises the stock v3 recheck ledger and verdict on the frozen allocation worlds. The host verdict agrees with the target when the bound checker encodes its decision in exit status.

## The story in brief

**1. The Floor.** R1 starts with the supplied free single orbit U0 [OWE-203, DER-800]. Selecting an end and supplying equality decisions gives the oriented floor comparison [DER-802]. The fixed-carrier unordered extraction price is binary selection [OWE-202]. See [Chapter 1](#chapter-1).

**2. Distinction.** Each of the four cells into the located reading is now related in Lean to Boolean comprehension, and the locatedness schema is related to the weak law plus unique choice into Bool [DER-400]. This prices the principles; it does not establish their provability, refutability or independence in Lean core without choice [OWE-200, OWE-44]. The above-point Horn converse is now carried on every carrier without decidable equality [DER-403]; the older obligation [OWE-45] remains in the ledger without an automatic bucket promotion. The rung status is met with the price of excluded middle stated, not a claim that all these principles hold in the constructive host. See [Chapter 2](#chapter-2).

**3. Succession.** A supplied pointed-step structure is characterised by injectivity, a fresh origin and minimality; the composition law and counting are recovered under those clauses [DER-500]. Host Nat/List remain in use: neither an internally supplied step nor host-free naturals are obtained [OWE-07, OWE-250], and abstract recursion/sum as data functions remain open [OWE-251]. The original list-based cost-bound formulation [OWE-41] has a built counterexample at clearedRev [DER-503]; a replacement formulation stays open. The arbitrary integer sum-division axiom in [TFQ-0689] has no carrier with at least two elements. Its Rust artifact is an assumption diagnostic, not an instantiated multi-element sum theorem. A supplied per-step cost sums to the path action. Relabelling preserves the pairing when paths are pushed forward and costs pulled back. With natural-number costs, the path phase is a power of the supplied unit phase. The integers 1 and -1 give the constant and parity phases, respectively [DER-343]. Given the amplitude carrier [OWE-118], a list of middle configurations, and a one-step kernel, the amplitude sums the weights of the paths generated by the list. Each occurrence contributes, and the composition law sums over the declared cut [DER-344]. For odd periods, the quadratic sum factors through the stationary midpoint. At period four, two endpoint pairs give zero and a nonzero amplitude, respectively [DER-345]. The quadratic middle sum also factors for any integer coefficient satisfying the declared divisibility condition, with a nonzero Eisenstein example at period three [DER-347]. See [Chapter 3](#chapter-3).

**4. Information.** Kraft inequality, its canonical-code converse and unique decoding with nonempty codewords are carried [DER-501]. For positive integer source counts, the single-shot/known-symbol-count bound is n^n <= 2^(sum n_i*l_i) * product n_i^n_i, with Shannon lengths attaining the strict factor-2^n bound [DER-502]. The singleton empty code is allowed for that bound; an arbitrary-length stream needs the nonempty-codeword condition. Codebook, framing, externally supplied counts and encoder/decoder execution costs are excluded. Stage 5 adds exact integer graph cohomology (`H^0` walk-component constancy, constructive Warshall `compCount`, and spanning-forest chord-cycle bijection `Bij (H1Class G) (Fin k -> Int)` of rank `m + c - n`) [DER-14500, DER-13003] and finite `Z/2` Cech context-cover cohomology (`glues_iff_class_zero` and dual parity certificates classifying Mermin-Peres, GHZ, 3-window Specker, and `AllEven` odd-context tables alongside glueable controls) [DER-14501, DER-116, DER-52]. Stage 6 adds the coupled quadratic countermodel `qCoupled(m, n) = m^2 - m n + 2 n^2` separating `OWE-10304` across all `729` integer forms on `{-4..4}^3`, `DER-13001` observation-count scope guards, and `l1PairComparison : TwoMoves.Comparison` separating `OWE-15` and `OWE-14` (`NEEDED DER-14600`) [DER-14600, OWE-10304, OWE-15, OWE-14], together with idempotent `Z/2`-linear `ClassicalRetraction` zero-class projection `retractTarget t = t <-> classZ2 t = 0` across all `64/16/8` Mermin-Peres, GHZ, and Specker targets [DER-14603], while on Band `B-PHYS` Born readout is characterized as the dephasing-descended, unit-calibrated, inner-separable mixing readout (`NEEDED DER-14601` on `OWE-10306`) [DER-14601, DER-12400, DER-12304, DER-12305, OWE-10306] and quadratic path-sum interference is identified with step-graph `H1Class` holonomy [DER-14602, DER-347]. Stage 8 adds executable finite reasoning gates deciding report descent (`28/64` and `60/256` binary censuses), report closure (`copy_protocol` residues and `344/512` binary triples), rooted walk holonomy (`38` scream witness refused, `19/125` triangles), and pointwise record-fiber determination with claim-receipt binding and origin-deduplicated custody while refusing all five adversarial attack classes with zero false passes [DER-14800, DER-13000, DER-13001, DER-13002, DER-13003, DER-13004, DER-160], and constructively discharges `OWE-18` via the structural-recursion transcript evaluator `closureEval` across all `n` and `T` (`27` and `729` partial-transcript censuses) [DER-14801, DER-122, OWE-18]. Stage 9 constructively discharges `OWE-19` via promise-aware `cappedProbeProto` + `cappedEval` (`N(N - 1)/2 + (n - N)(N - 1)` worst-case probe count across all `1 <= N <= n`, matching Chartrand-Geller adaptive adversaries and `503` partitions over `18` cells `N = 1..4, n = N..6`) [DER-14850, DER-122, DER-14801, OWE-19], and formalizes the receipt-keeping swarm claim ledger contract enforcing local-checker elevation, zero-silence abstention accounting, frozen `32`-obligation held-out non-leakage, and distinct-checker Woland separation [DER-14852, DER-13000, DER-14800]. Real entropy, block asymptotics, Huffman optimality, McMillan and channel coding remain open [OWE-59]. The integer normalisation claim [TFQ-0552] is qualified by its dependency on the unsupported multi-element division axiom [TFQ-0689]. See [Chapter 4](#chapter-4).

**5. Presentation.** A shared presentation/compression/emission definition and adapters now connect the declared routes [DER-600]. For finite presentations with n and m states, a supplied finite exhaustive context list and decidable readout equality, the product-table procedure decides the stated sameness relation. The proved formulas price abstract readout comparisons and supplied lookup budgets; they are not Lean runtime theorems. Its Rust mirror agrees with brute-force word comparison on 37,380 declared presentation/start cases: (n,m)=(1,1),(1,2),(2,2) over two contexts, and (3,2) over one context, with Boolean readouts. Stage 7 mechanizes the `Thread` abelian group and injective `intThread` subgroup separated from `thirdThread` alongside 2-adic (`2^{v_2(M)}`, `48` total across `M = 1..=16`, trivial on `ModChar 3`) versus discrete (`M`, `136` total, including `mod3Generator`) modular characters, retiring both `dyadic_integer_thread_selection_terms` and `integer_thread_discrete_topology_terms` on `OWE-47` as `NEEDED DER-14703` [DER-14703, DER-177, OWE-47], while on Bands `B-PHYS` and `B-GEO` rational 1+1 cone-keeping linear maps and quadratic interval calibration are separated from `dilate 2` and `t^4 - x^4` (`NEEDED DER-14700` on `OWE-10600`) [DER-14700, DER-12601, OWE-10600], nonabelian `FrameGraph` commutator curvature in `[S_5, S_5] = A_5` (`13,560 / 14,400` pairs) and `SO(4, Z)` `foldTurn4` (`96 / 144` pairs) vanishes under every abelian `H1Class` shadow with shared-vs-independent end relabelling retiring `OWE-10707` (`NEEDED DER-14701`) [DER-14701, DER-12703, DER-12710, OWE-10707], and 1-component scalar shift graphs (`b1 = 0`) are separated from unitary 2-component Pythagorean spinor diamond loops (`b1 > 0`, `NEEDED DER-14702` on `OWE-10601`) [DER-14702, DER-12602, OWE-10601]. The rung is met for this finite class; infinite presentations and the admitted completion/limit bridges remain outside that result [OWE-10]. The active claim [TFQ-0571] uses supplied natural-number dimension and rank hypotheses, with attainment assumed for its observer formula. The supported observer expression uses dim(R intersect B_1), not the historical unsupported dim(R + B_1) expression; optimal completion existence is not proved. See [Chapter 5](#chapter-5).

**6. Identity of presentations.** The record-level associativity, unit and inverse laws of PresIso, and the failure of the pair map to determine its record, are now carried [DER-700]. Isomorphic presentations are identified in the quotient, while the untruncated form using Lean equality holds exactly at rigid presentations [DER-701]. Stage 3 constructs the witnessed 2-groupoid of presentations (`WPath A B := PresIso A.obs B.obs`, `WPath2 K L`) with 0-truncated hom spaces and non-trivial 1-loops [DER-14300, OWE-30], functorial heterogeneous carrier-crossing transport and finite equivalence between self-path invariance and orbit-report descent [DER-14301, OWE-29, DER-13002], and untruncated witnessed-path univalence `Bij (WPath A B) (PresIso A.obs B.obs)` at zero extra host-term cost while pricing non-UIP host identity specifically for built-in Lean equality on non-set presentations alongside exhaustive `|Aut(P)|` censuses across 334,349 `DiffObs` presentations and 26,122 unary presentations [DER-14302, OWE-350]. Stage 4 adds general `Coherent2Groupoid` Eckmann-Hilton 2-loop agreement and strict `refl2` Mac Lane pentagon and triangle coherence on ungraded `Pres` [DER-14400], heterogeneous family path 2-groupoids with `WPath2` soundness retiring `OWE-31` and `OWE-32` [DER-14401, OWE-31, OWE-32], and the `256`-table `Bool`-graded monoidal `xorPres` associator classification (`8` pentagon, `16` triangle, `2` coherent normalized `{strictAssociator, xyzAssociator}`) where `DER-206`'s `xyz` forces readout-obstructed weak coherence [DER-14402, DER-206]. Stage 5 unifies reasoning report closure, `Z/2` contextuality, and closed-walk holonomy under `LocalGlobalSystem`, discharging `OWE-33` constructively across `freeClosure` and `relatedClosure` and pricing `OWE-28` at `WLEM` on `SignPropFamily` with the 5-element `Fork5` Heyting separation [DER-14502, OWE-33, OWE-28]. R6 is met for the declared finite class. See [Chapter 6](#chapter-6).

**7. Own language.** A Boolean certificate checker is sound and complete for the declared word-rewriting reach relation [DER-702], and rules, certificates and whole inputs are encoded and decoded as words over marks [DER-703]. The Rust implementation refuses unsupported fixed-width marks rather than wrapping them, and its bounded census covers 119 rule systems and 15 starts. Stage 8 constructively discharges `OWE-22` on well-formed arity-one `RungRegime` carriers via single-hole context forcing (`unarySeparatedBool_iff_separable`, `not_unarySeparatedBool_iff_collapsed`, and symmetric-stake `hasDemandBool` and `firstDemandIndexOpt` alignment across `272` `data = 3` unary regimes vs `496/512` per-pair binary discrepancies) [DER-14802, DER-106, OWE-22]. Stage 9 constructively discharges both `OWE-21` via explicit general-arity context enumeration `allWfContexts` and choice-free `hasDemandGeneralBool_iff_hasDemand` (verified across `512` `data = 3` binary tables and `256` `data = 2` mixed-arity `[1, 2]` regimes) and `OWE-27` via mutual representative injections `class_rep_list_length_eq` and `classCount_iso` [DER-14851, DER-106, DER-137, DER-14802, OWE-21, OWE-27]. Stage 10 formalizes a held-out-hash-bound self-update adoption gate (`adoptChain_monotone_closed`, `adoptChain_zero_false_claims`) alongside unanchored diagonal self-certification countermodels across all `16` `Fin 2` tables and `256` snapshot pairs [DER-14900, DER-17, DER-108, DER-188, DER-14852], and writes `ReachCertificate.check` itself inside a fixed `57`-mark, `278`-rule deterministic Codex rewrite system `checkerRules` whose `Reach` judgement to `[acceptMark]` agrees bidirectionally with certificate checking (`reachChecker_iff_check`, `exists_reachChecker_iff_reach`, checked across `178,850` 1-rule and `2,916` 2-rule Rust parity tuples) as the first derived slice motivating `IMG-10` [DER-14901, DER-702, DER-703, IMG-10]. Checkers for judgements other than reach, a checker of its own encoding, `OWE-63`/`OWE-24`/`OWE-25`, and the Omega engine remain missing [IMG-10]. R7 remains not met. See [Chapter 7](#chapter-7).

**Off the ladder.** Three chapters cover the work the spine has not yet placed on a rung. [Chapter 8](#chapter-8) is the geometry of obstruction: cochains, coboundaries, the repair quotient and its first cohomology [DER-51], and the three-window parity cycle that is satisfiable on every window and on every overlap yet has no global section [DER-52]. [Chapter 9](#chapter-9) gathers the comparisons with physics and quantum theory, finite models in declared carriers, together with the planned stages that would carry the story further [IMG-04]; under the direction of 2026-11-12 these are targets to recover later, not foundations. Hypothesis H Wave 1 adds eleven `S0_lean_core_host`-only results across `B-GEO` and `B-PHYS` (`5` Lean modules, `906` theorems, zero new catalog terms, keeping `OWE-120` and `OWE-10701` open): Gate 0 finite correspondence descent separating shared binary obstruction status from abelian-shadow frame collisions and Regge-to-cut collisions on `W_6` and `K_5` [DER-15009]; Test 1a discrete Schrodinger Cayley time/space doubling (`T^6 B_3/(256 M^4)` and `T^2 L^4 B_2/(32 N^4)`), normalized dense modular action vs scalar-multiplier fixed-time Cayley separation (`>= 9/640000` at `M = p^2`, `>= 113/160` on `delta_0`, `>= 12/25` out-of-band, with cross-carrier operator adapter owed), and sufficient positive-gap `4/(g K^2)` cancellation vs gapless `>= 1/2` countermodel and `Q(i)` shrinking-gap positive control [DER-15000, DER-15001, DER-15002]; Test 1b `QuadExt D` mixed-radical separation and Cayley-Menger determinant normalization, radical-free rational `d = 3, 4` Schlafli and origin-stellar Regge Hessian `K = (1/4) 1 1^T` (with `SchlafliAngleBridge` documented as an abstract `Q`-valued cancellation interface whose geometric host/normalization realization stays owed), and the three 2-surface refinement readouts (exact `chi` Gauss-Bonnet, `4 N^4 / 3` torus-cap blowup, conditional cap distortion & conditional `[1/(4N), 6/N]` hemisphere discrepancy checked on finite Rust `N in {3, 4, 6}` and `N = 12` Delaunay fixtures while general-`N` geometric assembly stays owed, and `>= N/4` Schwarz lantern divergence) [DER-15010, DER-15011, DER-15012]; and Test 2 finite boost-closure negative, ray-dependent box escape and exact `2^(m+1)` lattice denominators in `(t, x)` coordinates, uniform `A x B` grid U-statistic moments (`V <= 1/(2N)`) vs boosted-grid `B = 1` collapse, and the exact finite `S_N x S_N` random 2D order (`E[C_N] = N(N-1)/4`, `Var(C_N) = N(N-1)(2N+5)/72`, explicitly separated from the continuous causal-diamond sprinkling reading) [DER-15030, DER-15031, DER-15032, DER-15033]. Hypothesis H Wave 2 adds seven `S0_lean_core_host`-only results across `B-GOV` and `B-PHYS` (`3` Lean modules, `477` theorems, zero new catalog terms, keeping `OWE-11004` and `OWE-11000` open): Test 1c reasoning refinement separating Regime A labelled-table optimal binary coding (`2^t R_t <= R_0`, `R_t / n^2 <= 1/2^t`, exact `minBits D` termination, sharp `n - 1` singleton prefix, and `n = 20` multiplicity-imbalance countercheck) from Regime B fixed-population sample coverage bounds (`1 / (1 + N p_min)` across three separated miss measures plus without-replacement binomial domination), Regime C row-preserving record-growth drift stalls (`R_N = N(N - 1)` refuting every `C / N^k` decay bound), and exploratory finite operational continuation recovery (`j <= m`, zero interpretive claims) [DER-15020, DER-15021, DER-15022]; Test 3 HaPPY three-readings bridge audit certifying signed `Z/4` stabilizer sewing (`Y^T = -Y`), frozen `PartnerCert` `ReportDescent` `2^M_partner <= K` bounds and three discriminating controls (Control 2 separating `M_partner = 0` from `S_QM = 1` at `t = 1`, Control 3 refuting `M_comp` on all `200` odd intervals), the complete `380`-interval and `410`-minimizer-pair joint audit (`30` tied intervals, `16` Lean `PartnerCert` witnesses), and deficit mechanism classification (`70/70` missing `Z`-probe domain plus `E`-probe collision `d_0_e = 1`, `H^1(star_6; F_2) = 0`, `|D_5| = 10` orbits `[10, 10, 5, 10, 5]`, and `TFQM` / Gate 0 `W_6` Regge scope) [DER-15040, DER-15041, DER-15042]; and Test 4 constructive engine obstruction gate adapter (`Factor`/`MinResidue` image-scoped decision, Stage A/B separation, `DER-14502`/`DER-13002..13004` adapters, and `F_2` dual-mask and conjunction soundness) linked to `anomalon#1715` (`bf2add1107`, frozen 60-case benchmark `TP=21, TN=39, FP=0, FN=0`, `544` Rust + `72` pytest passed) [DER-15050]. [Chapter 10](#chapter-10) holds the records about the work itself: audits, replays, authority boundaries and outside tools.

## Where the story stands

| Rung | Exit test | Status on the spine |
| --- | --- | --- |
| 1. Floor | The beginning is one object with a bill of what was supplied, and no smaller bill is known. | Met, with two-ness borrowed from the host |
| 2. Distinction | Boolean logic recovered from the difference, with the price of excluded middle stated. | Met with priced excluded middle |
| 3. Succession | Counting and the naturals recovered from succession, with the composition law priced. | Partly met |
| 4. Information | Shannon's source coding bound recovered in the Codex's terms. | Partly met |
| 5. Presentation | For two presentations of one thing, sameness decided or its price stated. | Met for the declared finite class |
| 6. Identity of presentations | A univalence statement for finite presentations, or a recorded obstruction to one. | Met for the declared finite class |
| 7. Own language | The Omega engine builds from the Codex alone. | Not met |

These statuses and counts follow the integrated spine after PRs #73–#77. The new results are cited above with their scope. Receipt-table checks validate references and generated tables; they do not establish mathematical entailment or close the remaining obligations.

## Gaps in the evidence

In each case below, a node's statement says more than, or something other than, what its own Lean file or the theorems recorded with it carry. Historical statements remain available in Git and in the recorded qualifications. The chapters report the actual evidence. The fixed-pair correction for rung 6 is now integrated; the other listed historical claim gaps remain explicitly qualified. Each node in this table carries a `claim_alignment` record in the DAG: `MATCHED` where the statement was restated on 2026-11-17 after an external review, `MISMATCH` where it still says something other than its evidence ([TFQ-0003], [DER-04]); a `MISMATCH` node is not counted as perfected in the [audit](../dag/tripartite_correspondence_audit.md).

| Node | What the statement says | What the recorded evidence carries | Chapter |
| --- | --- | --- | --- |
| [DER-132] (historical spine shorthand, now corrected) | Natural section iff trivial holonomy (earlier wording) | A pair fixed by every closed walk (constant roots) or the generator condition; trivial holonomy is not the criterion | [6](#chapter-6) |
| [DER-51], [TFQ-0003] | Each describes the other's filled-triangle fixture | Defect $(1,1,0)$ gives 2; defect $(1,0,0)$ gives 1 | [8](#chapter-8) |
| [DER-48] (historical wording, now corrected) | Earlier operator-norm claim | Natural-number recurrence, support and degree bounds | [8](#chapter-8) |
| [DER-67] (restated 2026-11-17) | Extensions $2k$ and $2k+1$ | Extensions $a$ and $a+N$ | [5](#chapter-5) |
| [DER-10] (restated 2026-11-17) | 1024 tables $F(x, m, e)$ | 1024 packets, $16 \cdot 4 \cdot 16$; no correspondence with arbitrary $F$ is stated | [3](#chapter-3) |
| [TFQ-0566] (restated 2026-11-17) | Cost floor 2 for irreflexive cuts | Theorems with no cost in them | [10](#chapter-10) |
| [TFQ-0606] (restated 2026-11-17) | Hölder bound on cumulative error | Two zero-norm lemmas | [9](#chapter-9) |
| [TFQ-0610] (restated 2026-11-17) | Pythagorean rate law | A Duhamel observable bound | [9](#chapter-9) |
| [TFQ-0611] (restated 2026-11-17) | Graph-state visibility gap | Presheaf and CHSH facts | [9](#chapter-9) |
| [TFQ-0612] (restated 2026-11-17) | Jordan product and Lie bracket on the trace-one slice, which is not closed under them | Retraction and residual facts | [9](#chapter-9) |
| [DER-04] | Identical outputs on both slots | Two supplied models compared, one referent or two | [2](#chapter-2) |
| [DER-33] (restated 2026-11-17) | Separation retained across composed histories | Endpoint readout; separation at the final regime is a premise, and an accepted event can collapse a separated pair | [10](#chapter-10) |

## The bill

The Codex keeps one ledger of what it was given. The host substrate is constructive type theory [OWE-01]. The first mark is an inhabited off-diagonal pair [OWE-02]. Four structural admissions follow it: symmetric closure, composition, a retention bit and an additive cost target [OWE-03]. After the seal, the ways of letting the frozen beginning move again (more carriers, an indexed family of contexts, or step dynamics) are choices, not consequences [OWE-04]. The bridge from the pre-genesis diamond to the root is still open [OWE-05]. Every later chapter adds the debts its own rung incurs, and names them where they are used.

## Scope of the Atlas

It does not claim that the universe is built this way, that any physical constant or law has been derived, or that any rung above the floor is complete. It claims only what its receipts hold: that certain statements have been checked in certain declared models, at a stated price, and that certain others are owed. The rest is story, and where it is story, it says so.

## Contents

1. [The Floor](#chapter-1)
2. [Distinction](#chapter-2)
3. [Succession](#chapter-3)
4. [Information](#chapter-4)
5. [Presentation](#chapter-5)
6. [Identity of presentations](#chapter-6)
7. [Own language](#chapter-7)
8. [Obstruction geometry](#chapter-8)
9. [Toward the cosmos: physics and quantum comparisons](#chapter-9)
10. [The ledger: receipts, authority and outside tools](#chapter-10)

## Roads tried and not needed

The external-witness side branch [DER-337, OWE-117] studies an admitted licence relation. An asserted licence, SelD, irreflexivity and the no-both-orientations law force three distinct places; the two-place Codex relation remains initial in its own comparison class. The side branch changes no rung status and makes no claim about witness before distinction.

<a id="chapter-1"></a>

## 1. The Floor

*Before anything can be counted, something must be told apart from something, and the telling apart has to be paid for.*

### Where the story starts

R1 starts with U0, a supplied host carrier with a free partner map and one propositionally inhabited orbit [OWE-01, OWE-203]. Freeness and coverage force the involution law. The point of the bill is to account for this supply and for the extra inputs used by each comparison [DER-800, DER-801].

`<>` is a mark from outside a system without outsides. “Outside” describes the receipt of the mark at the presentation boundary. Receipt alone confers no authority and supplies no exterior object in the system. For the task of asserting an unordered occurrence, a supplied carrier covered by two distinct ends suffices in Prop. Partner data, a selected end, and equality decisions are additional inputs for their respective tasks. A conditional interpretation on a supplied pair or U0 associates the token with its unique exchange class. The license to supply the floor remains open. [DER-9143, OWE-05]. [Derivation](../dag/derivations/01_pregenesis/owe_05/der_9143_first_things.md).

On a supplied byte frame, the exact spelling of the mark admits a receipt event into the presentation record. DER-33 makes that event inert on replay state. Lean checks preservation for every suffix, and Rust compares the complete short-frame census with Lean and replays the existing finite fixtures. The reason to associate a received mark with the two-ended floor remains owed [DER-9148, OWE-05]. [Derivation](../dag/derivations/01_pregenesis/owe_05/der_9148_boundary_receipt.md).

A report with one occupant in each of its two fibers licenses the received mark as one unordered occurrence when its supplied scope matches the frame's. The host supplies the carrier and trustworthy binding [DER-9149, OWE-05]. [Derivation](../dag/derivations/01_pregenesis/owe_05/der_9149_receipt_admission.md).

A supplied section turns a licensed report into a partner, and changing both labels leaves that partner invariant. Declared links between sites admit a locally distinct filling precisely when their generated equality leaves both poles distinct [DER-9150]. [Derivation](../dag/derivations/01_pregenesis/owe_05/der_9150_receipt_partner_incidence.md).

Pair labels modulo exchange give one occurrence. With a supplied end and the stated equality decisions, the label quotient and full-support symmetric relation give presentations of U0. Equivariant map classes are unique modulo target swap with source equality decisions. The raw maps retain the swap obstruction [DER-800, DER-801].

Two cautions apply to the whole chapter. First, the central results here are formal distinctions: statements proved in a supplied formal setting about relations, points and maps. None is an operational specification, and none is a performed witnessing. The central nodes say so in their own statements [DER-102, DER-331, DER-333, DER-335], and two of them add that a token is a term of a supplied sort and that nothing states that anything occurred [DER-331, DER-333]. Second, the word "beginning" names the first position in an order of dependence and not a moment [DER-333]. Nothing in this chapter is a claim about the physical world.

### The host

The first line of the bill is the host. All statements in the Codex are written and checked in the dependent type theory of Lean 4.33.0: types, functions, inductive types, equality, quotients, propositional extensionality and quotient soundness. This substrate is supplied by the formal environment. It is not derived from the mark `<>` or from empty nothingness alone [OWE-01]. The node that records this is an owed node, a debt entered on purpose, and most other nodes in the graph list it as a required admission.

The host is not a neutral page. It comes with an inductive type $\mathsf{Bool}$ that has two distinct constructors, and with $\mathsf{Unit}$, products, $\mathbb{N}$ and the finite types $\mathsf{Fin}\,n$ [DER-331, DER-333]. The fact that $\mathsf{false} \neq \mathsf{true}$ is therefore available before the story has said a word. What the host admission buys is a language in which the rest can be stated and checked. What it costs is that a two-element type is already on the table. The chapter is written so that this cost stays visible.

### The oriented comparison and its two places

The original oriented construction instantiates a mark from the inscription `<>` by supplying a type $\alpha$, a binary relation $R$ on it, and an inhabited off-diagonal witness: a pair $(a, b)$ with

$$R\,a\,b \quad\text{and}\quad a \neq b.$$

An empty or a singleton carrier admits no such witness [OWE-02]. This too is an owed node, a supplied admission named S1.

Several derived nodes show that this admission cannot be conjured from inside. No subsingleton image admits an irreflexive witness, and admitting a pair from an indexed family requires distinct indices $i \neq j$ [DER-03]. An empty supply admits no witness token; every inhabited distinction or pair witness requires an explicit supply admission; and no internal re-indexing or projection creates an inhabited off-diagonal distinction from an empty or un-supplied carrier [DER-45]. The same floor is recorded a second time as a refusal on subsingletons, carried by the theorems `endpoints_apart` and `no_cut_on_subsingleton` over declared finite carriers [TFQ-0630]. A related node records that a distinction step on a discrete carrier partition establishes apartness without requiring an external metric space [TFQ-0320]. The difference in question is a matter of being apart, not of being some distance apart (reading, no node).

The node that names the passage from one undivided mark to a two-ended root is an open obligation, and it should be read as one. It records, with reference to the reductions of [DER-56], what holds on either side of the gap. On the one-element carrier $\mathsf{Unit}$, which stands for a single undifferentiated mark, no single relation and no indexed family of relations is at once irreflexive and inhabited; every map $\mathsf{Unit} \to \mathsf{Bool}$ collapses any irreflexive relation on $\mathsf{Bool}$ to false; and every observable difference channel on $\mathsf{Unit}$ is false. On the two-element carrier, among the sixteen relations given by four truth values $r_{FF}, r_{FT}, r_{TF}, r_{TT}$, irreflexivity together with off-diagonal inhabitedness holds exactly when

$$r_{FF} = \mathsf{false}, \qquad r_{TT} = \mathsf{false}, \qquad r_{FT} = \mathsf{true} \ \text{ or } \ r_{TF} = \mathsf{true},$$

which leaves three relations: the one-way pair $D_2$, its reverse, and the symmetric pair $S_2$. The orientation condition $r_{TF} = \mathsf{false}$ selects $D_2$ uniquely, and the symmetry condition $r_{FT} = r_{TF}$ selects $S_2$ uniquely. The split of the mark into two endpoints remains an explicit owed admission [OWE-05]. The census of the two-point carrier it relies on is a derived result: of the sixteen relations on $\mathsf{Bool}$, four are irreflexive, namely the empty relation, $D_2$, its reverse and $S_2$ [DER-02].

So the first thing the Floor says is negative. One place is not enough, and no re-indexing or projection of one place makes two [DER-45, OWE-05].

### What a supplied pair gives

Suppose the pair has been supplied. The first derivation node of the graph works out what follows, under the host and the off-diagonal witness as admissions. Call a relation $R$ pairwise sound when every related pair is non-identical. Global pairwise soundness is equivalent to irreflexivity:

$$\bigl(\forall x\,y,\ R\,x\,y \to x \neq y\bigr) \iff \bigl(\forall x,\ \neg R\,x\,x\bigr).$$

A single local off-diagonal pair does not force irreflexivity on a larger carrier. On $\mathsf{Bool}$, the symmetric pair $S_2$ is irreflexive, symmetric and complete off the diagonal, and each of its two slots has a unique counterpart, given by an involution [DER-01]. The Lean names are plain: `irrefl_iff_soundness`, `local_pair_does_not_force_irrefl`, `counterpart_unique`.

The independence of the local fact from the global law is confirmed from the other side. On a finite carrier, a pointed relational distinction is logically independent of global reflexivity and symmetry, shown by countermodels on $\mathsf{Fin}\,1$ and $\mathsf{Fin}\,2$ [TFQ-0537]. Being related does not imply being distinct, and being distinct does not imply being related, unless irreflexivity is added (`related_not_implies_distinct`, `distinct_not_implies_related`, `irreflexive_related_implies_distinct`).

What happens when the two ends of a pair are pushed together is settled as a formal distinction about images of relations. The image of a relation under a replacement map $q$ has a loop exactly when $q$ merges the two ends of some asserted pair. For an irreflexive relation, merging $v$ into $u$ creates a loop exactly when $R\,u\,v$ or $R\,v\,u$. A loop, once present, survives every further replacement and every addition of pairs. From a loop witness, a legal target must miss an assertion of the source: only removal repairs it. From mere non-legality, constructively, only the double negation of that conclusion is carried [DER-87]. In the plain words of the story (reading, no node): an asserted difference cannot be glued shut and still be a difference, and nothing added afterwards undoes the gluing.

The question of symmetry is also raised at this level, with one further admission. Under swap-equivariance on $\mathsf{Bool}$, any non-empty irreflexive relation equals $S_2$, and no single off-diagonal pair is fixed by the swap. On $\mathsf{Fin}\,3$, a deterministic equivariant choice collapses to the fixed point $0$, while invariant multi-element offers retain the two-element orbit $\{1, 2\}$. The same node records that a one-element list must be extended by a non-empty remainder to reach length two [DER-03]. That node leans on the host and on an admitted step-and-history dynamics, one of the mechanisms listed under [OWE-04]. It tells us that if one insists on treating the two ends alike, the one-way pair is unavailable. The Floor does not insist on that. It keeps the direction, and the next sections say why that choice has a clean description.

### The pointing

A supplied pair $(a, b)$ on a carrier determines a smallest relation: the relation $\mathrm{edge}_{a,b}$ that relates $a$ to $b$ and nothing else. It is contained in every relation that relates $a$ to $b$ (`edge_least`). For this relation three propositions coincide:

$$\mathrm{edge}_{a,b}\ \text{is irreflexive} \iff \text{there is no edge back from } b \text{ to } a \iff a \neq b$$

(`edge_irrefl_iff`, `edge_oneway_iff`). Consequently the setting rebuilt from a carrier and a pair has reading A of the nine readings of [DER-103], and likewise the one-way property, exactly when $a \neq b$ [DER-331]. Everything on the left of these equivalences is bought by the single inequality on the right.

The same node then gives two independence results, one for the pointing and one for the law. The pointing is not fixed by carrier, relation and irreflexivity together: the path $0 \to 1 \to 2$, pointed once at its first edge and once at its second, shares all three, and there is no morphism between the two pointed objects in either direction (`k2_padoa`). Irreflexivity, in turn, is not recovered from the asserted edge, the inequality of endpoints and one-way-ness together: two settings on $\mathsf{Fin}\,2$ with the same pointing have all three, one with a loop and one without, and their relations differ at exactly one diagonal place (`k5_padoa`, `k5_padoa_off_diagonal`) [DER-331]. These are independence results in the manner of Padoa: two models that agree on everything else and differ on the item in question.

### One occurrence with unglued ends

The decisive move of the Floor is a change of description. Instead of starting from places and a relation between them, start from occurrences. A quiver is a sort of occurrences with a source map and a target map into a sort of places, and its relation says that some occurrence runs from $x$ to $y$. This relation is irreflexive exactly when no occurrence has equal source and target (`quiver_irrefl_iff`) [DER-331].

Now give each occurrence its own two ends and share them with nobody. Formally the sort of places is $\mathrm{Oc} \times \mathsf{Bool}$, and an occurrence $o$ has the two ends $(o, \mathsf{false})$ and $(o, \mathsf{true})$. For this constructed setting, given the host with $\mathsf{Bool}$, an occurrence sort and one token, no additional relation or pointing need be supplied for it to have reading A and the one-way property (`own_ends_a_o`). The inequality used is $\mathsf{false} \neq \mathsf{true}$ of the host (`own_ends_noloop`, `own_ends_bit_readout`). Every quiver relation is the image of the unshared-ends relation under the gluing of ends, and irreflexivity says precisely that the gluing never joins the two ends of one occurrence (`quiver_is_glued`, `irrefl_iff_glue_separates`) [DER-331].

It would be easy to overstate this, and the node forbids it in its own words. `own_ends_a_o` is a conditional sufficiency statement. It is not a construction of two-ness, of an occurrence, or of the representation $\mathrm{Oc} \times \mathsf{Bool}$, which is a chosen definition. No minimum is claimed, because no comparison class or cost measure has been fixed under which one token would be least [DER-331]. What the statement does achieve is a relocation of the bill. The relation and the pointing no longer have to be supplied as separate items; they are read off one token. The two-ness remains, and it has a definite address (reading, no node): the second factor of $\mathrm{Oc} \times \mathsf{Bool}$.

The node also examines the alternative of building from half-occurrences with a partner map. There the involution law makes the relation symmetric and excludes a one-way pair. With halves as vertices, irreflexivity is fixed-point-freeness of the partner map, which gives reading A without the involution law, and which the involution law alone does not give. The swap of the two unshared ends is a fixed-point-free involution, and its half relation is the symmetric closure of the quiver relation. The half relation forgets direction: a quiver and its reverse have the same half relation, while the one-occurrence quiver from $\mathsf{false}$ to $\mathsf{true}$ and its reverse have inequivalent quiver relations (`direction_not_recovered`) [DER-331]. Direction is thus additional information that the symmetric description does not contain.

Three facts about support and housing complete the picture. First, in any quiver a place that is the end of no occurrence is related to nothing, and related places are ends; a place is an end exactly when the gluing map reaches it; the ends modulo "glued to the same place" map injectively to the places, and onto them exactly when every place is an end; and support can fail. Second, along an injective map of places the quiver relation between images is the relation between originals, irreflexivity is preserved in both directions, places outside the image are no ends, and support is kept exactly when the map is onto. A map that sends both ends of one occurrence to one place makes a loop there, so injectivity is used. Third, with unglued ends the gluing is the identity, every place is an end, and no pair is related both ways, for every occurrence sort [DER-333]. The one-occurrence object has no idle place and no shared place. It can be moved into a larger house without change, and it cannot be folded.

### Initiality

The earlier nodes had already found the same object from the side of maps. Consider pointed witnessed relations: a carrier, a relation, two designated points, and one asserted edge between them. This signature is itself named and admitted. A morphism is a map of carriers that preserves both points and the relation. Let $d_2$ be the oriented two-point object. Then $d_2$ has exactly one morphism into every object, with existence and uniqueness, and with no irreflexivity assumed (`d2_initial`). If the target is irreflexive the unique map is injective; without irreflexivity the one-point target with a loop collapses it. The symmetric two-point object has no morphism to $d_2$ and is not even weakly initial. A family of wider objects $\mathrm{wideObj}\,(n+1)$ on $\mathsf{Fin}\,(n+3)$ has two distinct morphisms to $d_2$ and is not initial. The only endomorphism of $d_2$, or of the symmetric object, is the identity, and the swap of $\mathsf{Bool}$ preserves $S_2$ as a relation but is not a morphism, because it moves the points [DER-102].

That node adds something its legacy source did not have. The carrier of any initial object is in bijection with $\mathsf{Bool}$, by explicit inverse maps taken from the unique morphisms to and from $d_2$, matching the designated points, and with no use of choice (`initial_carrier_bool`). It also corrects a sentence of the legacy paper: $\mathrm{wideObj}\,0$, on the two-point carrier $\mathsf{Fin}\,2$, is initial, so the claim that every such structure admits two distinct morphisms out fails at $n = 0$, and $\mathrm{wideObj}\,n$ is initial exactly when $n = 0$. For the cardinality statement the node gives its terms as the rules require: the task is to map uniquely into every object; the comparison class is all pointed witnessed relations on types; there is no cost measure [DER-102].

A morphism that keeps the pointing only as an unordered pair may exchange the two designated points. In any class that contains the symmetric two-point object, no object is initial for these morphisms (`no_initial_unordered`). When the target's designated edge has no reverse, such a morphism is ordered (`uhom_ordered_of_oneway`), and among those targets $d_2$ is initial (`d2_initial_unordered_oneway`). On $\mathsf{Bool}$ the identity and the swap are two distinct unordered endomorphisms of the symmetric object, and the swap is not an unordered endomorphism of $d_2$. This is a formal distinction. It does not derive two-ness, it leaves the price of extracting an ordered pair from a symmetric edge open [OWE-202], and it fixes no comparison class and no cost measure under which an unordered pointing would be least [DER-704]. The node discharges [OWE-3010](atlas_claim_ledger.md#owe-3010), [OWE-3011](atlas_claim_ledger.md#owe-3011) and [OWE-3200](atlas_claim_ledger.md#owe-3200).

O says the designated edge runs from $a$ to $b$ and not back. That reading implies the witnessed reading and the distinct-endpoint reading (`imp_o_w`, `imp_o_d`), and it excludes the strong symmetric reading on every setting (`o_excludes_bs`). Sixteen countermodels separate it from readings A, Bs, Bc, Bl, C, E and F in both directions. The carriers are the named fixtures already used for the nine readings. This is a formal distinction. It adds no column to the matrix of [DER-103], it leaves the four open cells into Bl at [OWE-44](atlas_claim_ledger.md#owe-44), and it fixes no comparison class and no cost measure under which the reading would be least [DER-705](atlas_claim_ledger.md#der-705). The predicate O is the predicate OneWay of [DER-331], so the least relation on a supplied pair is one-way exactly when the endpoints differ (`o_iff_oneway`, `rebuild_o_iff`). That is N8, not a second rebuild and not a minimum [DER-706](atlas_claim_ledger.md#der-706). The node discharges [OWE-3976](atlas_claim_ledger.md#owe-3976). The fixture lemmas `oLoop_o`, `d2Bare_o`, `d2Merged_o` and `s2_back` are theorems of [DER-705](atlas_claim_ledger.md#der-705), and `uhom_ext` is a theorem of [DER-704](atlas_claim_ledger.md#der-704). That citation discharges [OWE-3977](atlas_claim_ledger.md#owe-3977). [OWE-44](atlas_claim_ledger.md#owe-44) stays open. The node discharges [OWE-3197](atlas_claim_ledger.md#owe-3197), [OWE-3198](atlas_claim_ledger.md#owe-3198), [OWE-3199](atlas_claim_ledger.md#owe-3199), [OWE-3201](atlas_claim_ledger.md#owe-3201) through [OWE-3216](atlas_claim_ledger.md#owe-3216), and [OWE-3261](atlas_claim_ledger.md#owe-3261).

The central node of this chapter joins the two descriptions. Let $\mathrm{oneOcc}$ be the pointed relation on $\mathsf{Unit} \times \mathsf{Bool}$, pointed at the two ends of the one token. Then

$$\text{for every pointed witnessed relation } X \text{ in the class of [DER-102] there is exactly one morphism } \mathrm{oneOcc} \to X$$

(`oneOcc_initial`). Its points differ, and its relation holds from the first to the second and nowhere else (`oneOcc_ne`, `oneOcc_edge_iff`). It is isomorphic to $d_2$ by mutually inverse morphisms (`oneOcc_iso_d2`). The node adds one control on the count: with two occurrences there are two distinct morphisms into the symmetric object, so uniqueness fails (`twoOccA_ne_twoOccB`, `twoOcc_not_initial`) [DER-333].

This is the sense in which the beginning is "stated as one object". It is one token whose two ends are unglued, and it maps in exactly one way into every setting that contains a pointed asserted pair. The statement is relative to a class of maps, and the node says that no class other than that of [DER-102] is considered in it, so it gives no ranking of the symmetric pair against the one-way pair [DER-333].

### How much depends on the choice of maps

Since initiality depends on what counts as a map, the Floor includes a node that varies the maps. The declared setting is supplied and not derived. Candidates are pointed relations on $\mathsf{Bool}$ with an asserted pair. Objects of the primary class are carriers with a relation, two points and the pair asserted, with no irreflexivity and with equal points allowed; objects of the secondary class are those with an irreflexive relation. A class of maps is a subset of a menu of five conditions: P (points preserved), E (edges preserved), NE (non-edges preserved), I (injective), S (surjective). That gives $2^5 = 32$ classes [DER-335].

Over the primary object class, a class of maps leaves some candidate initial exactly when it contains P, contains neither I nor S, and does not contain both E and NE. That is exactly three classes:

$$\{P\}, \qquad \{P, E\}, \qquad \{P, NE\}.$$

Over the secondary, irreflexive, object class the condition on I is lifted, so the answer is those three and the same three with I added, six classes in all (`admits_primary_exactly`, `admits_secondary_exactly`). Class by class over the primary objects: for $\{P\}$ a candidate is initial exactly when its two points differ, and the initial candidate is then not unique; for $\{P, E\}$ exactly when the points differ and it asserts only its designated pair, as $D_2$ does; for $\{P, NE\}$, with a decidable candidate, exactly when the points differ and it asserts every pair; for $\{P, E, NE\}$ never. The countermodels are small and named: the one-point object with a loop against injectivity, three points against surjectivity, two disjoint copies of the candidate against any class without P, and $D_2$ and $S_2$ against each other. The $\{P, E\}$ cell is shown equivalent, as a statement, to the initiality of $d_2$ in [DER-102] (`d2_initial_iff_P_E_cell`) [DER-335].

The reading of this table is modest (reading, no node): the one-way pair is the initial object for the edge-preserving, point-preserving maps that the Floor uses, and other reasonable-looking choices of maps either pick a different two-point candidate or pick none. The node states its own scope: the declared menu, the two declared object classes, candidates on $\mathsf{Bool}$, no cost measure, and no derivation of the pointing, of the pair or of the two-element carrier [DER-335].

### The bill

A bill is only useful if one can say what it does and does not force. The central node makes this exact. A fact is forced by a bill when it holds in every model of the bill; a single model in which the fact fails refutes its being forced (`not_forced_of_model`). Take the bill to be: the relation of a pointed witnessed relation is irreflexive. Then $\mathrm{oneOcc}$ is a model with no third place and no second edge, so neither a third place nor a second edge is forced (`third_not_forced`, `second_edge_not_forced`). The symmetric pair and a three-point object are also models, and they have these features, so neither is excluded (`bill_leaves_open`). What the bill does give is that the two designated points differ, and that every morphism from $\mathrm{oneOcc}$ into a model is injective (`ne_forced`, `beginning_embeds`) [DER-333].

So the beginning embeds in every model of the bill, and the bill neither forces nor excludes a third place or a second edge [DER-333].

The node goes one supplied step further, and marks it as supplied. If a relation on states strictly raises a count in $\mathbb{N}$, it has no loop and relates no pair both ways, and the pointed relation on the two states of one step is a model of the bill into which every morphism from $\mathrm{oneOcc}$ is injective. The hypothesis is satisfiable and its strictness is used (`succ_step_raises`, `loop_step_not_oneway`). It is not claimed that a step exists or must happen [DER-333]. An older node sounds the same warning from another direction: self-loops do not map to strict clocks, and observational adequacy does not imply state-minimality when a process may stutter or loop on itself [TFQ-0453]. Its title, "Minimal or initial refused", is a fair summary of the discipline at this rung (reading, no node). Initiality is proved in a stated class. Minimality is not claimed, because the node fixes no comparison class and no cost measure under which the bill would be least [DER-333].

### What the Floor does not say happened

The language of occurrences invites a slide from "a token of the occurrence sort" to "something occurred". The graph keeps these apart by an explicit ladder with five separate levels: asserted difference, irreflexive difference, readout separation, recorded occurrence, and retained observable consequence. Possible witnessing reduces to irreflexivity through the identity readout. Occurrence is not decodable from the witnessed relation and the readout, and a run that only reads out records nothing. Event-time receipts persist across later runs and come apart from present observability in both directions. Constructive cotransitivity of readout apartness follows from per-pair weak decidability or locatedness, while cotransitivity of the identity readout on propositions is equivalent to weak excluded middle [DER-86]. That node needs more admissions than the Floor has, among them a retention bit and a step-and-history dynamics [OWE-03, OWE-04], so its upper levels are read here as belonging to later rungs. It is cited for the boundary it draws (reading, no node): the Floor lives on the first two levels of the ladder. It asserts a difference and proves irreflexivity. It records no occurrence and retains nothing.

### What is forced, what is admitted, what is missing

**Oriented comparison, given a selected end.** The least relation on the pair, and the coincidence of its irreflexivity, its one-way-ness and $a \neq b$ [DER-331]. The initiality of the oriented two-point object among pointed witnessed relations, with the carrier of any initial object in bijection with $\mathsf{Bool}$ [DER-102]. The identification of that object with one occurrence whose ends are unglued, the failure of uniqueness with two occurrences, and the exact content of the irreflexivity bill [DER-333]. The classification of which of 32 classes of maps keep a two-point candidate initial [DER-335]. Around these: the equivalence of soundness and irreflexivity [DER-01], the refusal of subsingleton carriers [DER-03, DER-45, TFQ-0630], the independence of the pointed distinction from global laws [TFQ-0537], and the loop made by merging the ends of an asserted pair [DER-87]. The reconstruction from U0 prices pointed initiality by decidable carrier equality [DER-802].

**Admitted.** The Lean host and the free single orbit [OWE-01, OWE-203]. A selected end and decidable equality suffice for the oriented local bill [DER-802]. The original oriented route supplies an off-diagonal relation witness [OWE-02]. In its one-occurrence formulation the occurrence sort with one token is a parameter and the class of pointed witnessed relations is a supplied signature [DER-331, DER-333, DER-102].

**Prices and open questions.** For each supplied U0, existence in Prop of a locally characterized orientation is equivalent to unique choice into Bool [DER-803]. The uniform unordered extraction schema over fixed carriers is equivalent to binary selection [DER-800, OWE-202]. The ordered extraction has the separate unique-choice price [DER-402]. In the choice-free set interpretation of the formal Lean 3 theory, unique choice holds and binary selection fails. The transfer to sound Lean 4 rules remains open [OWE-200]. See the [OWE-200 comparison](../dag/derivations/01_pregenesis/owe_200/README.md). So do a host-wide supply theorem, the bridge from a single undivided mark to the two-ended root, and a common bill grammar [DER-401, OWE-201, OWE-05, DER-804].

**Verdict.** The floor exhibits one supplied orbit with its bill. The two-ness is borrowed. The C1 grammar refutes atomhood of both oriented bills in its declared comparison class [DER-804].

The first run of the maps test of Milestone 2 asks DER-600's question of a number family: which readouts descend along which maps. On Z/n with the step as the one context, the readout x mod d descends along the reduction x mod m, and a compression onto Z/m exists, exactly when d divides m, given m | n and d | n; with no divisibility terms descent holds iff d | m or the report is injective. A Rust checker decides each claim of a typed packet from its tables, refuses a packet with no negative control, and kept 259 counterexamples on the terms; its first run found the divisibility term of the first statement stronger than needed, which became the general theorem [DER-12200]. The other number families of the milestone are owed [OWE-10200]. The existence statement off the terms, where the run found only the identity, is checked by [DER-12202], which discharges [OWE-10201]. The second run asks the same of a phase histogram: its Flat readout descends to the characteristic-zero report Z[x]/(1+x+...+x^(p-1)), and the reduction to F_l is a map of reports exactly when l divides Phi_p(z); along the reduction x -> 3 to F_11 the readout stops descending, on PR #293's pair (0,0,0,2,3) against 0 [DER-12201].

### Toward the next rung

The partner law gives symmetry for U0. The original directed route lists the extension from D2 to S2 as an admission [OWE-03]; DER-331 also carries the symmetric half-occurrence comparison. The next chapter takes up the readings of primitive difference [DER-103], the price of observer apartness [DER-90], Boolean logic on the selected two-slot carrier [DER-183] and the exchange characters [DER-330].

### Comparisons registered with U0

DER-401 compares three ways of trying to obtain the required supply. The registration adds the apartness-first and higher-universe comparisons, with tightness and the declared catalogue where used [DER-805, DER-806]. The carrier comparisons treat half-exchange and diagonal coherence [DER-807, DER-808]. The supplied covers give the local difference and contextual gluing results [DER-809, DER-810]. The reflection branch uses supplied host presentations and the actual verdict image of the Reach checker [DER-811, DER-812]. The [registration record](../dag/derivations/08_spine/unnamed_structure/record/REGISTRATION.md) states each comparison’s scope.

DER-401's third comparison class is enlarged to one grammar that composes: carriers built from a sort with at most one point by Unit, Empty, the proofs of one proposition, product, arrow, subtype, quotient, Σ with a formed index, Π with formed fibres, single-constructor well-founded trees and onto images have at most one point, by one induction [DER-12100]. Bool, Prop, sums and Option stay outside as consequences, and dropping any one side condition gives two points. The proofs of a proposition are formed while Prop itself is not, so Prop used inside one proposition adds no two-ness. A host-wide statement stays open [OWE-201]. [Derivation](../dag/derivations/08_spine/milestones/m1_left_side/former_closure/README.md).

Stage 1 extends the DER-804 yardstick to a 14-bill R1 comparison class C_left_tail ordered by (twonessRank, extraPrice) with three-way constructive verdict (refutedCountermodel, requiresChoicePrice, constructivelyInterprets), comparing Type-witnessed apartness without carrier Eq, symmetric partner relations without function form, cycle-descent two-place bundles over Cycle3, and unary word rewrites over Unit: weaker candidates fail on explicit finite countermodels of size 3 or 4, uniform Type-valued partner reconstruction extracts UniqueChoiceBool, and constructively U0-interpreting candidates leave u0Floor and u0FieldEliminated minimal at cost (1, 0) while zero twonessRank = 0 bills interpret U0 [DER-14100, OWE-203, OWE-05]. Parameter-free OneClosed closure adds PEmpty, PUnit, ULift, PProd, PSigma, Quotient and SingleFieldWrapper retracts to DER-12100 while equating OffDiagonalPair, BoolEmbeds, SumUnitEmbeds and OptionUnitEmbeds in Type and pricing not-AtMostOne-to-OffDiagonalPair at DNE [DER-14101, OWE-02, OWE-201]. [Derivation](../dag/derivations/08_spine/der_14100_left_tail_stage1.md).

Stage 2 internalizes those formers into a reflected Tarski universe U F with decoding El : U F -> Type closed under empty, unit, floor, sigma, pi, subtype, quot, quotient, and wType, with choice-free two-sided equivalences to host carriers, structural NoFloor and AtMostOne F closure, and exact internal two-ness entry at active floor positions while external metatheoretic quantification over arbitrary multi-constructor user inductives outside U F stays open [DER-14200, OWE-201]. [Derivation](../dag/derivations/08_spine/der_14200_code_universe_stage2.md).

<a id="chapter-2"></a>

## 2. Distinction

*One difference can be read nine ways, and the readings do not all cost the same.*

### Where we stand

The floor supplies one free orbit U0 [OWE-203, DER-800]. Its partner relation is symmetric. Selecting an end gives the oriented comparison, including the one occurrence with two unglued ends and the pointed-initial two-point object [DER-802, DER-333, DER-102].

This chapter is the second rung of the spine. Its subject is what can be said about a difference once it is there: when two things count as apart, what sameness is when it is defined as the failure of apartness, what changes when the edge is allowed to run both ways, how the both-ways pair becomes a bit, and how much logic the bit carries. The exit test of the rung is stated in one line: Boolean logic recovered from the difference, with the price of excluded middle stated. The integrated verdict is met with priced excluded middle; the host-status obligations remain open.

Everything in this chapter is a formal distinction or a structural obstruction inside a supplied model, checked in Lean on declared carriers, with one bounded census that is a finite computation and not a Lean theorem [DER-166]. Nothing is an operational specification or a performed witnessing, and nothing is a claim about a physical system. The host itself is a debt: the dependent type theory in which every statement is written is supplied, not derived from the mark [OWE-01], and a concrete mark needs a supplied carrier, relation and off-diagonal witness [OWE-02].

### Difference before any law

The starting definition is deliberately poor. A relation $R$ on a carrier is *sound* as a difference when every related pair is non-identical, and this global soundness is equivalent to irreflexivity of $R$. A single off-diagonal pair does not force irreflexivity on a larger carrier [DER-01]. So "there is a witnessed pair" and "the relation behaves like a difference everywhere" are separate claims from the first step. On a finite carrier, pointed relational distinction is logically independent of global reflexivity and symmetry, with countermodels on $\mathrm{Fin}\,1$ and $\mathrm{Fin}\,2$ [TFQ-0537].

Several small nodes fix the same starting point from other sides. Distinguishing two presentations does not presuppose an ambient vector space or a metric; it originates in declared comparison predicates, and $\mathrm{Same}_K(p,q)=0$ implies that $p$ and $q$ are not interchangeable under the family $K$ and that $p \ne q$ [TFQ-0536]. Distinct inscribed marks are apart on declared finite carriers (`inscription_distinct_marks_apart`) [TFQ-0627], and difference parity separates distinct marks [TFQ-0538]. The additive neutral $0$ and the zero-gap relation, primal $=$ dual implies primal $-$ dual $= 0$, hold independently of particular valuation baselines [TFQ-0321]: the laws of "no difference" do not depend on which raw mark was taken as the reference.

One caution belongs here because it recurs through the whole Codex. Token identity is maintained by an underlying index, not by an observation profile; distinct tokens can share identical observation profiles (`distinct_indices_can_share_profile`) [TFQ-0452]. Being two and being told apart are different things, and the rest of the chapter is about the second.

### Nine readings of one difference

The central object of the rung is a single signature, called a Setting: a carrier $X$, an asserted relation $r$, two endpoints $a, b$, a retention store, a protected-demand store, and an admitted family of operations. On it nine propositions are defined, each a reading of "$a$ differs from $b$" [DER-103]. In the module they are as follows.

- $W$: the bare witnessed pair, $r\,a\,b$, with no law.
- $A$: $r\,a\,b$ together with irreflexivity of $r$.
- $B_s$: $A$ together with symmetry of $r$.
- $B_c$: $A$ together with cotransitivity, $r\,x\,y \to \forall z,\ r\,x\,z \lor r\,z\,y$.
- $B_l$: $A$ together with locatedness, meaning some Boolean function $f : X \to X \to \mathrm{Bool}$ realizes the relation, $r\,x\,y \leftrightarrow f\,x\,y = \mathrm{true}$.
- $C$: witnessed non-identification, $r\,a\,b$ together with the protected demand on the pair.
- $D$: the selection of $a, b$ does not factor through the one-point carrier.
- $E$: irreducibility under the admitted operation family.
- $F$: $A$ together with retention and the protected demand on the pair.

Reading $D$ is exactly endpoint inequality: a selection of $a, b$ factors through the one-point carrier if and only if $a = b$ (`factors_through_point_iff`, `D_iff_ne`) [DER-103].

Nine readings give $9 \times 8 = 72$ ordered off-diagonal cells, each asking whether one reading implies another over every Setting. All 72 are carried in a checked status table, with the tally

$$72 \;=\; 17 \text{ implications} \;+\; 51 \text{ countermodels} \;+\; 4 \text{ OPEN}.$$

The 17 implications hold over every Setting. They are what one would expect from the definitions: each of $B_s$, $B_c$, $B_l$ implies $W$, $A$ and $D$; $A$ implies $W$ and $D$; $F$ implies $W$, $A$, $C$ and $D$; $C$ implies $W$; and $E$ implies $D$. The 51 non-implications are witnessed by countermodels on the carriers $\mathrm{Fin}\,1$, $\mathrm{Fin}\,2$ and $\mathrm{Fin}\,3$ with decided relations [DER-103]. Among the negative fixtures are the oriented two-point relation, which is not symmetric (`d2_not_symm`), a three-point relation that is irreflexive but not cotransitive (`tri_not_cotrans`), its symmetric version, which still fails cotransitivity (`triSym_not_cotrans`), and the merger, which erases the difference for reading $E$ (`merger_erases`). The module also records that neither the protected demand nor retention follows from the witness alone (`prot_not_from_witness`, `ret_not_from_witness`), that an irreflexive relation on a subsingleton carrier has no witnessed pair (`no_witness_on_subsingleton`), and that every irreflexive relation on two points is cotransitive (`cotrans_auto_on_two`), both at the relation level only.

The four remaining cells are the ones that point into the located reading:

$$A \to B_l, \qquad B_s \to B_l, \qquad B_c \to B_l, \qquad F \to B_l.$$

They are OPEN. The node is explicit that they are not refuted, not shown independent, and not closed [DER-103]. The reason they resist the method used for the other 68 cells is itself a theorem. Every pointwise-decidable relation is located (`located_of_decidable`), so $B_l$ and $A$ coincide on decidable relations (`bl_iff_a_of_decidable`), and therefore no Setting with a decidable relation, hence no finite decided countermodel, can separate them (`no_dec_cm_a_bl`, `no_dec_cm_bs_bl`, `no_dec_cm_bc_bl`, `no_dec_cm_f_bl`). The node adds that no countermodel can be exhibited in Lean at all, since each implication holds under excluded middle together with unique choice into $\mathrm{Bool}$. We return to these cells when the bill is drawn up.

### What apartness costs

A classical reader will find the readings $B_c$ and $B_l$ strange as separate items, because classically every relation is located and every negated equivalence is cotransitive (reading, no node). The rung's second forced result says what that classical habit costs, and it does so as an exact equivalence, not as a slogan [DER-90].

The setting is an *observer*: a map $\delta : X \to X \to R$ with a predicate "zero" on $R$ that is reflexive, symmetric and transitive along $\delta$. Two points are zero-related when the observer reports zero between them, and apart when they are not zero-related. Three laws that one might want of every such apartness are then priced. The prices are stated over every observer on every type, with

$$\mathrm{WLEM}: \ \forall P,\ \lnot P \lor \lnot\lnot P, \qquad \mathrm{DNE}: \ \forall P,\ \lnot\lnot P \to P .$$

- Cotransitivity of every observer apartness is equivalent to $\mathrm{WLEM}$ (`cotrans_schema_iff_wlem`).
- Stability of every observer zero relation (points that are not apart are zero-related) is equivalent to $\mathrm{DNE}$ (`stability_schema_iff_dne`).
- Locatedness of every observer apartness implies $\mathrm{WLEM}$ (`located_schema_implies_wlem`).

In the node's words, $\mathrm{WLEM}$ and $\mathrm{DNE}$ are the price of the schema, never hypotheses [DER-90]. This is the sense in which the rung "states the price of excluded middle": to define sameness as not-apart and then recover sameness from the failure of apartness, uniformly for all observers, costs double-negation elimination; to demand that apartness always passes to a third point costs the weak law. (That the schema $\mathrm{DNE}$ over all propositions amounts to full excluded middle is a standard fact of logic; it is a reading here, no node.)

The cost lies in the unrestricted schema and not in any single example. Pointwise decidability discharges the laws at a single observer (`located_of_decidable`, `obsApart_cotrans_of_decidable`); the concrete Boolean observer is cotransitive and located by direct decision; and an oriented one-edge relation on three points is not cotransitive (`oriented_not_cotrans`), which shows that the law is a real constraint and not a triviality [DER-90].

One direction is missing. The converse of the third item, from $\mathrm{WLEM}$ to the locatedness schema, is not carried. The node says it would need a function-comprehension principle beyond $\mathrm{WLEM}$, and that no finite countermodel can settle it because every decidable relation is located [DER-90]. This is the same wall the nine readings met.

### Sameness as the zero of an observation

Apartness has been taken as primary; sameness is what an observation fails to separate. Every observation kernel $K : \alpha \to \beta$ induces an equivalence relation, the zero relation, relating two inputs when $K$ does not distinguish them. The canonical map factors injectively through the residual quotient of $K$, and the quotient is a subsingleton exactly when all pairs are zero-related [DER-05]. In the binary case the picture is as small as it can be: zero-relatedness is equality and there are two classes (`binary_zeroRel_iff_eq`, `binary_two_classes`). The same node carries a warning that later rungs depend on: static kernel equivalence does not determine terminal behaviour under admissible extensions. Two things that are the same to today's observation need not stay the same when contexts are added. That node leans on an admitted indexed family of contexts, one of the unfreezing mechanisms that are supplied rather than derived [OWE-04].

There is more than one candidate for "sameness" on a relation, and they must be kept apart. On any carrier and relation $E$, equality of complete incoming and outgoing profiles is an equivalence relation; mutual comparability is an equivalence whenever $E$ is a preorder; on a preorder the two coincide, and on an equivalence relation both coincide with $E$ itself. But the oriented two-point relation shows that profile equality strictly generalizes mutual comparability once reflexivity is dropped, and the Boolean order shows that a directed non-relation is not the same as class inequality. When a fine relation refines a coarse one, the collapse map between quotients is surjective, and injective exactly when the refinement reverses. Where a coarse identification fails in the fine relation, two distinct fine classes sit over one coarse class (`failed_identification_retains_two_classes`), and a coarse zero coexists with a fine nonzero defect (`coarse_zero_coexists_with_fine_nonzero`) [DER-21].

Not every comparison yields an equivalence at all. Threshold tolerance relations are reflexive and symmetric and compose with additive slack, but naive transitivity has counterexamples [TFQ-0700]. "Within tolerance" is a relation of failed apartness that is not a sameness (reading, no node).

Finally, a syntactic check on the starting definition. Over one chosen two-variable Horn grammar, a clause set *transfers* (every model on every type relates only non-identical points) if and only if it entails irreflexivity, if and only if it contains a falsum-headed clause; without one, the full relation on a one-point type is a countermodel, and no single atom-headed clause transfers. This is a structural obstruction over that grammar [DER-112]. Its refinement "above the point" has a forward direction on every type, but the converse is carried only with an explicit decidable-equality instance on the carrier; without it the converse is neither carried nor refuted, and stands as an open obligation [OWE-45]. Once more the missing step is a case split that constructive logic does not give for free.

### The both-ways pair

The original oriented comparison extends $D_2$ to symmetric apartness $S_2$ through the S2 admission [OWE-03]. The oriented object refutes the implication from $A$ to $B_s$ [DER-103]. In U0, symmetry follows directly from the partner law [DER-800]. Composition, retention and cost remain separate admissions inside OWE-03.

With S2 admitted, the two-position census is complete and short. Of the $16$ binary relations on $\mathrm{Bool}$, exactly $4$ are irreflexive: the empty relation, $D_2$, its reverse, and $S_2$. The oriented relation $D_2$ has trivial automorphism group. The symmetric relation $S_2$ has automorphism group $C_2 = \{\mathrm{id}, \mathrm{flip}\}$, acting freely and transitively, so the two-slot carrier is a $C_2$-torsor: any two slots are related by a unique displacement. Neither slot is marked as an origin (reading, no node). Idempotent closure and diagonal merger collapse the difference [DER-02]. The same module records, on a three-point carrier, that irreflexivity and symmetry do not force cotransitivity (`cotrans_not_forced_by_irrefl_symm`), in agreement with the matrix above.

Symmetry has a consequence for anything that looks at the pair from inside. Under swap-equivariant access on the symmetric pair, internal observation-only procedures give identical outputs on both slots, whereas external referent-indexed identity queries distinguish them [DER-04]. In the module this is stated over two supplied models of the same two presentations, one in which they name a single referent and one in which they name two. The accessible relation is the same swap-invariant difference in both, the observations are identical, and so no function of the observation alone returns the identity answer for both models (`mirror_non_identification`). What the inside cannot settle is whether the two presentations are one thing or two (reading, no node). The module also shows that, for observation values with decidable equality, a decoder exists exactly when the target is constant on observation fibres (`decodes_iff_fiber_constant`), and that an extra observation carrying the target bit suffices while a constant one fails (`target_bit_extra_suffices`, `constant_extra_fails`); the target bit is there supplied as an input, not obtained.

The group $C_2$ can be given a sign, and here the rung is careful about what is and is not forced. An exchange character is a map from $C_2$ to the polarities $\{+,-\}$ sending the identity to $+$ and products to products. There are exactly two: the trivial character and the sign (`exactly_two_characters`). The character laws allow the trivial one (`character_laws_do_not_force_nontrivial`). If operational nontriviality is *supplied*, meaning the exchange is not sent to $+$, then the exchange is sent to $-$, the character is the sign, and the chosen integer calibration gives $-1$ [DER-330]. Nontriviality is equivalent to faithfulness of the character and, at every basepoint, to the counterpart's relative value differing from the basepoint's value. A relative label on $\mathrm{Bool}$ is one of at most two; fixing the value at one basepoint determines it, and the two differ by global negation. The node insists that these equivalences relate two readings of one supplied character and are not evidence that nontriviality has been witnessed, and that none of this is a statement about a physical system. It also carries a small fact about three points: every involution there has a fixed point, so no fixed-point-free involution exists [DER-330].

What would make the sign more than a supplied input is an observation that does not already contain the character and yet determines which character is realised. That bridge is not built; supplying the sign, nontriviality, faithfulness or label separation as an input does not discharge it [OWE-110].

The exchange sign has a larger finite echo, recorded with its limits. A bounded census enumerated all $2 + 8 + 64 + 1024 = 1098$ labelled simple graphs on $2$ to $5$ sites and asked, for each, whether the two-occupant exchange configuration graph admits a diagonal $\pm 1$ rephasing; the cost measure is graphs examined. The counts are $249$ bipartite and rephasable, $177$ bipartite and obstructed, $672$ nonbipartite and obstructed, and $0$ nonbipartite and rephasable. On these graphs the verdict agrees with the condition that every component is a path or an isolated site, and bipartiteness alone fails on $177$ graphs, the smallest being the $4$-site star [DER-166]. A pass says nothing about six or more sites. The general statement, rephasable if and only if every component is a path or isolated vertex, for all finite graphs and for the diagonal $\pm 1$ class only, is an open proof obligation [OWE-20].

### The bit, and the logic it carries

The both-ways pair becomes a bit by choosing a basepoint. On any type with a fixed-point-free involution $c$ and a point $a$ such that every element is $a$ or $c\,a$ (the two-slot admission), reading $a$ as false gives mutually inverse maps to and from $\mathrm{Bool}$ that send $c$ to negation (the module's maps use decidable equality on the type); without the two-slot hypothesis the transfer fails; and the carrier of the primitive difference is such a carrier (`primitive_difference_two_slot`). The Boolean laws then hold by cases [DER-183].

The interesting part is what the difference does *not* give. Formulas built from the difference and constants denote affine functions (`xorForm_affine`), where the module states affineness as the law

$$f(x \oplus y \oplus z) \;=\; f(x) \oplus f(y) \oplus f(z)$$

for all inputs $x, y, z$, with $\oplus$ taken coordinatewise. (Over the two-element field these are the functions $c_0 \oplus c_1 x_1 \oplus \cdots \oplus c_n x_n$; that normal form is a reading, no node.) Two-input conjunction is not affine, so the difference alone does not express "and" (`and_not_xor_expressible`). In the other direction, formulas in "and", "or" and constants are monotone, so they do not express one-input "not" (`not_monotone_expressible`). Difference gives negation and parity; it does not give conjunction. That is a structural obstruction, and it is why conjunction enters as an admission (named `admitted_conjunction` in the module) and not as a consequence [DER-183].

With a NAND admitted, the recovery is complete. The multiplexer evaluates as stated, Shannon expansion holds,

$$f \;=\; (x \land f_1) \lor (\lnot x \land f_0),$$

and every $n$-input Boolean function has a NAND formula of size at most $\mathrm{budget}(n)$, where $\mathrm{budget}(0) = 3$ and $\mathrm{budget}(n+1) = 2\,\mathrm{budget}(n) + 7$, that is,

$$\mathrm{budget}(n) \;=\; 10 \cdot 2^n - 7 .$$

The node states that this is an upper bound for this construction, not a minimum [DER-183]. Finally the map $(x, y) \mapsto (x,\ y \oplus f(x))$ is a self-inverse injection that reads $f$ in its second slot when $y$ is false, so every Boolean function sits inside a reversible one (the last clause is a reading, no node). A worked instance of the size bound, as an illustration: for $n = 1$ the budget is $2 \cdot 3 + 7 = 13$. In the module's construction this is one multiplexer on $x$ over the two constant cofactors $f_1, f_0$, each a formula of size at most $3$, with $7$ added by the multiplexer.

Around this core the pack holds a small executable logic on finite atom sets, all of it Horn-shaped. Forward Horn derivability is sound and complete relative to least fixed-point models [TFQ-0702], and there is a decidable step checker with replay soundness for finite Horn derivations with explicit premise references [TFQ-0691]. These are logics of decided atoms, where the price discussed above is not incurred (reading, no node).

### What it takes to tell two things apart

The remaining nodes of the rung ask an operational-sounding question in purely formal terms: inside a regime of items, forms and instances, what makes a pair separable? They are grouped here because they share one answer, which is that separation is carried by contexts that mention the pair.

Separability in the six-component regime is independent of rule lists and mention tags and reduces faithfully to the four-component regime of items, forms, instances and evaluation; collapse there coincides with the joint zero-equivalence kernel over all instantiated forms; extensions preserve earlier separability and are invariant under bijections of items and forms [DER-06]. Without an admitted context family a static readout cannot separate states within an observation fibre, while admitting a separating context step refines the kernel [DER-46]; the supporting lemmas on masks, holes and plugging, including the one-instance touch criterion, are carried on declared finite carriers [TFQ-0631].

On the four-component regime, under a well-formedness hypothesis, a collapsed pair of distinct data is uncollapsed by one item exactly when the item is an instance new to the regime that mentions one of the two. A separated pair can be re-collapsed by an instance. And there is one stated minimum: for the task of separating any pair from a regime with no forms and no instances, over the comparison class of every item list on which the delta applies and whose result separates the pair, with item count as the cost measure, every such delta has at least two items, and two are attained [DER-124]. On histories, the corresponding structural obstruction is that from a well-formed base every accepted history turning a collapsed pair into a separable one contains an instance admission mentioning one of the two data; the node constructs no such history and does not say how a mentioning instance is obtained [DER-138].

For regimes whose forms all have arity two, separability is exactly visibility: two data are separable if and only if some form's self-instance, row or column at an admitted datum differs, and the constant and empty relations on two points leave the pair collapsed, so a witness alone is invisible [DER-140]. Rules cut the other way: a context whose form is covered by the rule list identifies every pair, full coverage removes all rule-separation, and the converse of "rule-separation implies separability" is false, with an explicit two-datum countermodel; no minimum is claimed [DER-104].

### What is forced, what is admitted, what is missing

**Forced.** Four results carry the rung. The nine readings and their implication matrix, with 17 implications, 51 countermodels and 4 OPEN cells [DER-103]. The apartness schema prices: cotransitivity is $\mathrm{WLEM}$, stability is $\mathrm{DNE}$, locatedness implies $\mathrm{WLEM}$ [DER-90]. Boole from the two-slot carrier, with the two inexpressibility obstructions, Shannon expansion and NAND completeness within the stated budget [DER-183]. And exactly two characters of the exchange, with the sign following only from supplied nontriviality [DER-330]. Each is checked in Lean over the supplied host [OWE-01].

**Admitted.** The original oriented comparison supplies the symmetry extension S2 [OWE-03]; the torsor, the mirror result and the characters all stand on it [DER-02, DER-04, DER-330]. Conjunction is admitted, not derived, and the obstruction that makes this necessary is itself proved [DER-183]. Wherever a located reading is used, a locating Boolean function for the relation is supplied per use; such a function gives excluded middle at each pair of points [OWE-44]. Nontriviality of the exchange character and a basepoint value enter only as hypotheses [DER-330].

Each of the four cells into the located reading is now related in Lean to Boolean comprehension, and the locatedness schema is related to the weak law plus unique choice into Bool [DER-400]. This prices the principles; it does not establish their provability, refutability or independence in Lean core without choice [OWE-200, OWE-44]. The above-point Horn converse is now carried on every carrier without decidable equality [DER-403]; the older obligation [OWE-45] remains in the ledger without an automatic bucket promotion. The rung status is met with the price of excluded middle stated, not a claim that all these principles hold in the constructive host. The operational choice of exchange character and the unrestricted graph rephasing criterion remain open [OWE-110, OWE-20].

**Verdict.** The exit test asks for Boolean logic recovered from the difference with the price of excluded middle stated. Boolean logic is recovered on the two-slot carrier, given an admitted conjunction. The price is stated exactly for cotransitivity and stability, and in one direction for locatedness. The rung is therefore partly met: what keeps it from being met is the exact price of the located reading, which is the content of the four OPEN cells [OWE-44].

### Toward the next rung

A bit is a difference held still. It has two values and one exchange, and everything proved here is about that frozen pair or about relations compared at a single moment of description. Two results of this chapter already point past it. Static kernel equivalence does not determine what happens under extension [DER-05], and a collapsed pair becomes separable only when a new instance mentions it [DER-124, DER-138]. Both speak of an "after": something admitted that was not there before. The two-element carrier cannot supply that by itself, since growth beyond it requires a chosen unfreezing mechanism, one of which is an external step or history index [OWE-04]. The next chapter, Succession, takes up that index: what it means for one thing to come after another, and what must be supplied before a difference can be repeated.

### Integrated rung results (2026-11-13)

Each of the four cells into the located reading is now related in Lean to Boolean comprehension, and the locatedness schema is related to the weak law plus unique choice into Bool [DER-400]. This prices the principles; it does not establish their provability, refutability or independence in Lean core without choice [OWE-200, OWE-44]. The above-point Horn converse is now carried on every carrier without decidable equality [DER-403]; the older obligation [OWE-45] remains in the ledger without an automatic bucket promotion. The rung status is met with the price of excluded middle stated, not a claim that all these principles hold in the constructive host.

Stage 1 collapses BinarySelection <-> UniqueChoice and U0FamilySection directly to BinarySelection <-> U0FamilySection by padding {y : Y // R i y} with a Bool flip coordinate, matches UniqueChoiceBool to PartialTests with an EM-free two-fibre Bool equality test, prices pointed initiality at DecidableEq p.H, U0 decidable equality at UniqueChoiceBool, Type-wide DecidableEq at BoolComp (scoped separately from OWE-45, discharged by DER-403), and unrestricted RelUndone totality across arbitrary transition systems at EM (with enumerated finite reachability decidable and OWE-36's concrete PairExcessCost task open), and separates unconditional finite-source Z/2-equivariant UniqueChoice on Fin n from global Z2Set selector obstructions on triv Unit -> flip Bool and Quot SameFlip -> flip Bool while Kripke-Joyal cover lifting holds [DER-14102, OWE-200, OWE-36]. [Derivation](../dag/derivations/08_spine/der_14100_left_tail_stage1.md).

<a id="chapter-3"></a>

## 3. Succession

*Give the mark a rule for what comes after, and it can never come back; but the rule is given, and so is the number that counts the steps.*

### Where we are

The second rung ended with a closed, two-position world. Among the sixteen binary relations on a two-element carrier exactly four are irreflexive, and the symmetric one carries a group of two elements, the identity and the flip, acting freely and transitively [DER-02]. That world is also sealed: a carrier with two elements and one non-identity involution cannot grow without a further choice [OWE-04].

This chapter is about what it takes to go further. Its subject is succession: one thing after another, steps composed into histories, histories compared, some of what happened kept and some of it cancelled, and the steps counted. The rung's exit test asks for counting and the naturals recovered from the succession of occurrences, with the composition law priced.

The verdict of the spine is that this test is partly met, and the chapter should be read with that verdict in view. Everything proved here has the form "given a step rule, then". Given a rule, there is no return [DER-18] and growth is bounded [DER-08]; what a system retains is its greatest bisimulation [DER-35]; given additions only, reachability is exactly containment and its length is exactly a difference of sizes [DER-149]; given a cancellative count, it completes uniquely to a group of formal differences [DER-60]. What no node supplies is the rule itself: every step rule in this chapter is supplied, not generated [OWE-07, OWE-13]. No node derives that anything happens next. And the numbers that index the steps are those of the host type theory, which is supplied and not derived from the initial mark [OWE-01].

Almost every statement below is a formal distinction or a structural obstruction inside a supplied model. A few are operational specifications of a change system, and the nodes say so. None is a performed witnessing, and none is a claim about the physical world.

### The price of a second step

The seal is stated as a debt. Because the symmetric two-position relation has exactly two elements and its symmetry group has one non-identity involution, any growth beyond cardinality two requires choosing at least one unfreezing mechanism: a carrier with three or more elements (M1), an indexed family of regimes or contexts (M2), or an external step or history index (M3) [OWE-04]. This is an admission made on purpose. Twenty-five of the rung's fifty-three derived nodes list one of M1, M2, M3 among their admissions, most often M3, the step index supplied from outside.

Two further admissions come from the rung below and are spent here. Equipping endomorphisms with a composition law (S3) and adding a state retention bit (S4) are explicit structural admissions, as is pricing by an additive norm (S5) [OWE-03]. The exit test asks that the composition law be priced. It is named and its use is tracked node by node, but it is admitted, not derived.

What can be had without leaving the two-position world is the swap. The core module records the finite-carrier involution `swapCore_swapCore`, a distinctness witness and integer summation primitives [TFQ-0689]. On two copies of the two-element carrier, the four-element pair space carries a diagonal swap, involutive and free, and a coordinate exchange whose fixed points are exactly the diagonal. It has two canonical surjections onto a three-element carrier, one collapsing the diagonal orbit and one the off-diagonal orbit to the fixed point of the three-element swap, and both intertwine the actions (`pairToFin3_surjective`) [DER-29]. So three can be reached from two by forming a pair and taking a quotient. The converse half is the obstruction: no map from a single two-element carrier to three elements is surjective, so pair formation, or external indexing by a three-element carrier, stays an explicit owed admission, together with the choice of oriented signs on a triangle [OWE-06].

### Histories

Over any supplied transition system the finite paths form a free category: the empty path is a two-sided identity, composition is associative (`Path.comp_assoc`), and every assignment into a target category extends to paths by a unique fold (`Path.fold_unique`) [DER-31]. The canonical chapter states the same fact: finite paths form a strictly ordered succession category with associative concatenation and additive step duration [TFQ-0550]. Additivity of a step weight, with exact reconstruction of a history from a prefix and a suffix, is recorded separately [TFQ-0693].

Duration here is a sum of step weights, so for histories $h_1, h_2$,

$$\mathrm{dur}(h_1 \cdot h_2) = \mathrm{dur}(h_1) + \mathrm{dur}(h_2).$$

When the step weight is the difference of a clock potential $t$ on states, a 0-cochain, duration depends only on the endpoints: exact path duration is path-independent under the potential [TFQ-0551]. On the path category the same telescoping appears as a vertex boundary that vanishes on a pair of parallel paths [DER-31]. The canonical module also carries `immediateSuccession_not_transitive_witness` and `constitutiveOrder_trans` [TFQ-0550]; that "next" is not transitive while "before" is, is a reading of those names (reading, no node).

Given local observers with retained readings and declared matches, independently supplied rational offsets admit a common correction exactly when every closed walk sums to zero. On a connected comparison graph the correction is unique up to a common constant. The three-clock loop has individually satisfiable pairs and a sum of $13/12$ invariant under independent origin shifts [DER-384]. Elapsed time along different physical histories needs a separate clock law.

Fix a question that can be asked of a history. Contextual equivalence is the greatest congruence that preserves the answer, stable under prefixing and suffixing (`greatest_question_preserving_congruence`), and the quotient by it, the compressed history, inherits identity and associative composition and factors the question [DER-31].

Histories can also be replayed: every accepted multi-event replay trace yields a typed transition history, replay commutes with appending event lists, refusal of a step is characterised exactly, and the literal root construction replays a list of supply events to a root state while preserving the event of the initial mark [DER-32]. The canonical chapter carries the same theorems over declared finite carriers [TFQ-0634]. Note the word "supply": the root is reached by replaying events that were supplied. Two neighbouring canonical nodes belong here: finite process composition, with `mmul_assoc` and `mdagger_involutive` [TFQ-0650], and the statement that transition matrix powers intertwine with a quotient projection at every step count if and only if they do at step one [TFQ-0594].

### No return

The central forced fact of the rung is short. Let a regime have items, forms and instances, and let

$$\mu(R) = |\mathrm{items}| + |\mathrm{forms}| + |\mathrm{insts}|.$$

Any append-only transition that strictly increases $\mu$ is irreflexive and asymmetric, and along a non-empty chain of such steps no prior state is ever reached again (`strict_measure_no_return`) [DER-18]. This is not an arrow of time found in nature; the measure rises because the transitions were declared append-only (reading, no node).

Every accepted item and every accepted trace on the regime carrier `Regime4` either returns the regime unchanged or strictly raises the measure; a trace $r \to s \to r$ forces $s = r$; accepted traces never remove an instance; and no left-invertible encoding carries a two-cycle $a \to b \to a$ between distinct points into accepted traces. The negative fixture matters as much: re-admitting an instance already present is the identity [DER-93].

Over total deterministic step functions, if a host has a supplied measure that no step lowers and a core kept by every measure-keeping step, then the core is the same at every state of a cycle (`cycle_core`). A commuting translation into such a host sends a source cycle to equal cores, and if the core of the encoding is injective the source has no cycle through two states (`acyclic_of_core_injective`). The Boolean toggle and a period-four quarter turn are declared toy instances whose cores collapse [DER-127]. The node also carries a refutation: every system with an injective numbering commutes into a register host with an injective encoding whose core is constant, so a commuting square with an injective encoding does not force the core to reproduce the source. The translation itself is supplied data; whether any rule selects its target event lists, or none can, is owed [OWE-34].

When the only moves are additions, the law is exact. On bounded states of terms and assertions, an additions-only step raises size by exactly one, so every sequence from $s$ to $t$ has the same length, reaching both ways forces equality, and a non-empty sequence never returns, the last by the imported strict-measure law. A legal, closed state $t$ is reachable from $s$ if and only if it contains $s$, and then

$$\text{length} = \mathrm{size}(t) - \mathrm{size}(s),$$

attained and unique (`reach_iff_contains`, `exact_length`). The minimum is stated in full: the task is to reach $t$ from $s$, the comparison class is additions-only step sequences, and the cost measure is the number of steps [DER-149]. The counted variant, with multiplicities, is a worked example that does not discharge the multiplicity admission. Negative fixtures show the hypotheses are needed: a loop assertion is contained but not legal, a dangling assertion is legal but not closed, and both are unreachable.

A similar law holds on a second carrier of regimes with replayed event histories. There the count of changing events equals the element count of the regime reached minus the base's, is independent of the path, and after a changing first event no history returns to the base. The count of changes is at most the count of admitting events and that at most the count of all events, and neither of the larger two is a function of base and endpoint [DER-139]. A finer tally splits changes into growths, where the datum count rises, and rest rounds, where it does not; counts of concatenated histories add, and a regime that recurs up to isomorphism recurs only by stutter [DER-134].

Counting steps also yields a floor. A regime that holds two has at least two data, one form and one instance, and each accepted event raises the relevant count by at most one. Hence the minimum: the task is to reach a regime for which the two-ness predicate holds, the comparison class is all accepted replay histories from the stated base, the cost measure is the number of events, and the value is four from the genesis regime and two from the two named later bases, each attained [DER-137]. On a well-formed regime an accepted supply, impose or form admission changes no demand of any stake, so along an inert accepted history from a well-formed base no successor index is a first-demand index [DER-136]. The event-by-event analysis of when exhaustion of a form is kept or ended on this carrier is owed [OWE-40].

### Growth, and where it stops

On a fixed carrier of size $n$, a run of quotient refinements in which each step raises the class count by at least one, starting from $c_0$ classes, has length $m$ with

$$c_0 + m \le n, \qquad m \le n - 1 \ \text{ when } c_0 \ge 1,$$

which is strictly below the explicit pair-demand bound $n(n-1)/2$ for $n \ge 3$ [DER-08]. The node preserves a counterexample: appending an instance of an existing form can re-collapse a pair nobody asked about. The link from actual regime transitions to class-count growth, once an owed bridge, is discharged: a strict regime transition raises the class count, fresh unary forms give such transitions, and an $m$-step refinement run obeys $m \le n - 1$ [DER-24]. The canonical chapter states that there is no endogenous demand generator: all-pairs demand on a finite presentation set is bounded by $n(n-1)/2$ and terminates at a zero-demand fixpoint [TFQ-0451]. Likewise, under closed baseline conditions the tree census of the two readings confirms that all branches terminate in finitely many steps [TFQ-0449].

To keep going one must supply a generator, and the node that does so is conditional. Under an externally supplied two-constructor item type, supplied transition rules, and external iteration indexed by the host's naturals, the reflective chain at round $n$ has $n + 1$ elements, $n$ successor edges $(k, k+1)$ and $n$ tags, and it outruns any finite set of valued marks. But local views do not keep up: interior vertices $i < j$ have identical radius-$d$ profiles whenever $1 + d \le i < j \le n - 1 - d$. The same node gives a lower bound of two steps for a closure witness, over all traces of the supplied rule from the empty state, measured by step count [DER-23]. This result is DERIVED_CONDITIONALLY, and it leans on two open obligations. The first is the internal acquisition and invocation of the witnessing rule: constructions exist in which a fresh slot is allocated or a guard self-triggers, but a two-state carrier or a period-two involution repeats by step two and a fixed point produces constant observations, so fresh-slot allocation or a carrier of at least three states, and active internal polling, remain owed admissions [OWE-07]. The second is acquiring non-supplied rules and keeping a repair across rounds: the exact radius-$d$ separation threshold is $n \le 2d + 2$, shortcut edges or indexed periodic landmarks restore separation, and bounded memory $m < 2^k$ has a positive shortfall $2^k - m \ge 1$ against full $k$-round history; acquiring the shortcuts or landmarks from inside stays owed [OWE-13].

What can be distinguished by running stabilises. For a finite machine with reports, let $R_n$ relate states that no word of length at most $n$ separates. The relations descend, and the horizon $N$ at which they stop satisfies the pigeonhole bound

$$N \le |S| - b_0,$$

with $b_0$ the initial number of blocks, and a chain witness shows it sharp. Four conditions are equivalent: $R_0$ is an update congruence, $R_1 = R_0$, $R_n = R_0$ for all $n$, and no separating word exists. The limit $R_\infty$ is the coarsest congruence and gives the minimal deterministic quotient [DER-34].

A deterministic step on a finite set must also repeat itself. For $g$ mapping $[0, n)$ into itself and $x < n$ there are $i$ and $k > 0$ with $i + k \le n$ and $\mathrm{orbit}(i + k + t) = \mathrm{orbit}(i + t)$; the task is to find a repetition of an orbit, the comparison class is every such $g$ and $x$, the cost measure is $i + k$, and the $n$-cycle attains $n$. The same node puts threads, compatible families of finite words under forgetting the last entry, in bijection with sequences, and shows that the shift is not a function of the observed 2-prefix while a 3-prefix suffices [DER-126]. A bounded census instantiates the orbit theorem: 192 runs on a recorded three-datum setting and every total function on $n \le 5$ points, 16,931 runs in all, with the bound $i + k \le n - 1$ refuted by the $n$-cycle. The node states that a pass shows nothing for larger carriers [DER-168].

Two canonical nodes close this part, both over declared finite carriers: certified progress and ranked termination (`rank_certificate_sound`) [TFQ-0652], and exact progress quotients (`exact_quotient_exists_iff`) [TFQ-0654].

### Retention

When the same thing arrives twice, what is kept? On a duplicate input there are five modes. Silent refusal and an external meta-marker leave the data state unchanged; recording a fact bit mutates the state without growing the item carrier; untagged and tagged reification each grow the carrier by one, and the tag bit separates their outputs [DER-09]. The canonical chapter files the hierarchy under seven witness roles, with non-reified data preserved under duplication [TFQ-0539].

How rare is a rule that remembers? The node counts $2^{10} = 1024$ truth tables, which it writes as $(x', m') = F(x, m, e)$. In the Lean file the ten bits are a packet of three tables for one memory bit $m$: a four-bit update $m' = U(m, i)$ under one input bit, a two-bit readout of $m$, and a four-bit comparison on pairs of readouts, so that $16 \cdot 4 \cdot 16 = 1024$. The count is a count of these packets. A correspondence between the packets and arbitrary tables $F(x, m, e)$ is a separate claim that the Lean file does not state. Exactly 16 packets satisfy two-step retention, and exactly 4 satisfy idle drift-freeness and slot symmetry, all 4 among the 16. A law among the remaining twelve that flips the memory on idle steps loses retention at two idle steps, while drift-free laws preserve memory across every idle horizon $k \ge 0$ (`oq03_retaining_count_eq_16`, `oq03_drift_free_symmetric_count_eq_4`, `rt02_drift_free_all_idle_steps`) [DER-10]. At the level of coordinates, under a product extension of the state the original coordinate is retained, while under destructive overwrite the same current value need not decode the original [TFQ-0697].

The second forced result says what retention is, once a step rule and reports are given. Report-respecting strong bisimulations are closed under identity, converse and relational composition, so there is a greatest one, bisimilarity, and it is an equivalence. The quotient by it has well-defined transitions independent of representatives, and any equivalence bisimulation factors through it uniquely. Bisimilarity is also the limit of a descending chain of approximations: a fixed point of the refinement is a bisimulation, and a stabilised approximation is exactly bisimilarity (`greatest_bisimulation`, `stabilized_approximation_iff_bisimilar`) [DER-35]. The canonical chapter carries the same module [TFQ-0668] and states for the behavioural quotient that there is a unique greatest invariant equivalence relation compatible with all admitted observations [TFQ-0541]. What a system retains, in this sense, is everything that some admitted future could tell apart, and nothing more (reading, no node). The same node ties retention back to no-return: generated reachability is a strict order exactly when it is acyclic, a cycle refutes any strict extension, and a swapping symmetry forbids an asymmetric pair [DER-35]. The swap of the previous rung is thus an obstruction to orientation (reading, no node).

The fields of a retention packet combine freely; all-word forward compatibility is the greatest forward-compatible relation; it is an equivalence, and so yields a quotient, exactly when it is transitive; a raw readout descends to classes exactly when it is constant on them; and a fixed-point-free symmetry of outputs refutes any invariant readout. A three-report countermodel under identity updates shows that a declared tolerance can be reflexive and symmetric without being transitive [DER-36, TFQ-0669].

Partial dynamics, where a step may be unavailable, fit the same frame by adding an absorbing sink. Partial equivalence of states is behavioural equality of the totalised machine, and the sink is alone in its class. Two events are independent at a state when both orders are available and end in equivalent states; a fixture shows that a swap valid at the start is not reusable after another prefix. The node also contains a finite model of counting: a bounded counter at depth $r$, where adding is always legal and removing is guarded at zero, has clipped value $\min(c, r)$ taking exactly $r + 1$ values, and two counts accept the same words of length at most $r$ exactly when their clips agree. The minimum: the task is to separate the continuation legality of two counts $a < b$ with distinct clips at depth $r$, the comparison class is all add and remove words, the cost measure is word length, and the minimum is $\min(a, b) + 1$, realised by $a + 1$ removals (`separator_minimal`) [DER-251].

### Changing, refusing, undoing

A family of nodes specifies small change systems on listed terms and assertions, with four kinds of change (add a term, add an assertion, remove an assertion, identify two terms), and asks what a rule does when a change would assert some $x \mathrel{r} x$. These are operational specifications, and the nodes state that they are not performed witnessings.

There are two readings of an obstructed change, by local cause and by outcome. The first implies the second on every state and they agree on loop-free states. From the node's given state, under refusal no unobstructed sequence of any length reaches a state asserting a loop; under performance, the obstructed identification is one change away. The cost bound is a lower bound only: the task is to reach $t$ from the given state, the comparison class is unobstructed sequences, the cost measure is the number of changes $n$, and $\mathrm{costA}(t) \le n + 3$. The same inequality over all sequences fails. Two cost measures, fewest changes and signed size difference, order two results oppositely, and renaming by an injective map commutes with the four changes [DER-95]. A bounded census over all labelled one-relation states with at most three terms found zero disagreements between the readings on 8,444 changes of loop-free states and 40,717 among 58,604 changes on states with a loop, none with the local-cause reading true and the outcome reading false; a pass shows nothing beyond its bounds [DER-165]. Attainment of the cost bound for every loop-free well-formed target is owed [OWE-41], as is additivity of the cost per relation on states with two given names [OWE-42].

Refusal can be given a memory: an attempt performs an unobstructed change, refuses and remembers an obstructed one not on its list, and performs anything on the list. From a loop-free state a loop is entered only by performing a remembered change, and the minimum is exact: the task is to reach, from the given state with an empty list, a result asserting some $x \mathrel{r} x$; the comparison class is all finite sequences of attempts; the cost measure is the number of attempts; the value is 2. A guard across two relations keeps their supports disjoint under additions and removals, and one identification bypasses it (`two_attempt_difference`) [DER-96].

Identifying two distinct terms is undone by one later change, up to renaming, exactly when one of the two is bare, occurring in no assertion (`undone_identify_iff_bare`) [DER-146]. A bounded census of 8,051 states (at most four terms and three assertions) and 86,850 ordered pairs found 31,898 undone and 54,952 not, with zero disagreements with the criterion [DER-172]. Totality of the three-way classification into nothing left, clearable and uncleared needs excluded middle on the undone relation and is owed [OWE-36]. In the system without removal, every change carries terms to terms and assertions to assertions, a loop is never cleared, an obstruction persists along any sequence, and the least number of classes needed to split the terms so that no asserted pair lies inside a class never decreases; the task there is such a split, the comparison class is colourings into $k$ classes, the cost measure is $k$ [DER-147]. A clique lower bound on that number is owed [OWE-38].

Not every supplied rule forbids return. On a state with a feedback record, mass never falls along a run, which gives one-way reachability between named fixtures, and yet every state with a term returns to itself in two changes, so runs of length $2k + j$ exist for every $k$; the empty state has no cycle and is never returned to [DER-145]. No-return is a property of the rule supplied, not of succession as such (reading, no node). Sufficiency of the carrying criterion for reachability between such states is owed [OWE-26], and so is a map from record states to aggregate totals that respects the steps [OWE-35].

Three smaller nodes belong here. The primitive passage factors active obstruction into four gates, each independent of the other three over arbitrary states (on reachable states the protection gate entails the retention gate), with retention and assertion append-only and a proposal distinguished from its execution; a disabled event is an inert identity, so availability cannot be read from the step [DER-250]. Rejection rules learned under one task can be reused under another only when transport preserves acceptance boundaries: filter reuse is sound if and only if the transported image is covered by the target filter [TFQ-0574], with the pullback along sectioned carrier towers and non-retraction counterexamples in a module of their own [TFQ-0696].

### Cancellation and the count

A signed sum cancels when its terms pair off. For a duplicate-free list closed under an involution that reverses sign and preserves weight, the signed sum is zero, and with a block of non-negative survivors the total equals the survivor sum. Each hypothesis has a negative fixture, and the contributions $+2, -1, -1$ total zero while none of the 27 self-maps of three elements is a valid pairing [DER-156]. A companion node gives the exact criterion for integer lists: a cancellation certificate, a rearrangement into exact-opposite pairs followed by a residual of one sign, exists if and only if the list is dominated per magnitude in one orientation. The list $[2, -1, -1]$ has total 0 and no certificate [DER-129]. Summing to zero is weaker than cancelling.

For integer histories, staying within a budget $B$ of the start at every prefix implies ending within it, and the converse fails. A prefix breach persists under every extension, so stopping early on one is sound; an endpoint breach does not persist. Per-step bounds give the endpoint bound

$$|x_{\mathrm{end}} - x_0| \le (\text{number of steps}) \cdot B,$$

where the task is to bound endpoint drift from per-step bounds, the comparison class is every integer history with all steps of magnitude at most $B$, the cost measure is $|x_{\mathrm{end}} - x_0|$, and the unit ramp attains it at every length with $B = 1$. The unsigned step report cannot decide the endpoint verdict, since $[0,1,0]$ and $[0,1,2]$ share the report $[1,1]$; the signed report can, for $B \ge 0$, by telescoping [DER-208].

The fourth forced result concerns the count itself. Let $M$ be a cancellative commutative monoid, a count in which $a + c = b + c$ implies $a = b$. Its completion $K(M)$ is constructed as the quotient of formal differences, and it has the universal property of the group completion: the factorisation of a monoid map into a group through $K(M)$ exists and is unique (`signed_is_difference`, `grothendieck_extension`). The same module formalises additive combination of costs for independent subsystems as a tensor with a unique factorisation. The port is constructive, 54 theorems with no use of classical choice [DER-60], and the canonical chapter carries the same module [TFQ-0648]. In the usual picture this is the passage from counting to signed counting (reading, no node). The monoid $M$ is supplied, cancellativity is a hypothesis, and the additive cost target is an admission. The completion is forced once those are in place; it does not produce the count.

### Action along a path

Once there are paths, a number can be carried along them. Finite typed paths compose associatively, and a value given on each step sums along a path and adds when paths are joined [TFQ-0550]; when the value is the difference of a function of the configurations, the sum depends on the ends alone [TFQ-0551]. Read as cost, that sum is the action of the path.

Relabelling sends paths forward and costs back. The totals obtained by these two routes agree, and a fixture shows that keeping the cost fixed can change the total. A path value that vanishes on empty paths and adds under joining is determined by its one-step values. For natural-number costs and a supplied associative phase carrier with a unit, the path phase is the unit phase raised to the action. Concatenation multiplies phases. A supplied positive period n makes the phase a function of the action modulo n [DER-343].

The cost of a step is supplied under the additive-cost admission [OWE-03]. The phase carrier is also supplied. Over the integers, 1 and -1 are the phases with a positive full turn. The first gives a constant phase and the second gives the sign by parity of the action. A carrier with a primitive root for a larger period is owed [OWE-49].

The path sum takes an amplitude carrier with commutative addition and multiplication that distributes over it on both sides [OWE-118]. It also takes a list of configurations and a one-step kernel. For fixed ends and n middle configurations, it sums the products of the step amplitudes over every word of length n drawn from that list, with multiplicity. The construction uses the full step relation. A kernel may assign zero to a step to remove its contribution. When the step amplitude is a power of the unit phase, the product along a path equals its phase. The amplitude with m + n + 1 middle configurations is the sum over the declared list at the cut of the amplitude before it times the amplitude after it [DER-344]. At odd periods, quadratic two-step composition factors into the phase at the unique stationary midpoint and a sum independent of the endpoints. The Gaussian-integer example at period four gives zero for one endpoint pair and a nonzero amplitude for another [DER-345].

On two configurations with signs and the squared difference as cost, the sum over the middle configuration is twice the sign of the direct step for every pair of ends. The single sums of the sign of y squared and of the sign of y both vanish. The stationary-action question for an odd period remains open here and requires a supplied carrier with the relevant root [OWE-49].

For the quadratic cost a ((x - x0)^2 + (x2 - x)^2), a sufficient condition for factoring the middle sum is that n divides 2a(2v - 1) for an integer v. This covers odd n and n = 2. The period-four Lean fixture fixes x0 = 0 and checks x2 in {0,1,2,3}; Rust checks all sixteen residue endpoint pairs. At period three, the Eisenstein-integer factor is -1 - 2w [DER-347]. The general converse, evaluation of the factor, and a link to the variation theorem of DER-107 remain open.

A finite Noether statement needs no phase. Take an integer cost on steps and a relabelling s with inverse t that keeps every step cost; it then keeps the action of every path. The charge of a step is its cost with the far end moved forward by s minus its cost with the far end moved back by t. A middle configuration is stationary for the relabelling, meaning that moving it forward and moving it back give the same two-step cost, exactly when the charge of the step into it equals the charge of the step out of it. Along a path whose interior configurations are all stationary, every step carries the charge of the first step. For the quadratic cost a (y - x)^2 and the shift of the integers the charge is 4a times the step, so for a not zero such a path has equal steps. The cost x y, which the shift does not keep, has a stationary configuration across which the charge changes [DER-348]. The statement over real configurations with a derivative stays owed [OWE-46].

### What is forced, what is admitted, what is missing

The exit test asks for counting and the naturals recovered from the succession of occurrences, with the composition law priced. The spine's verdict is partly met.

Forced, given a step rule: a strictly rising cumulative measure forbids return, and on a fixed finite carrier refinement stops within $n - 1$ rounds [DER-18, DER-08, DER-24]; retention is the greatest bisimulation and the limit of its approximations [DER-35]; additions-only reachability is containment, with length exactly the size difference [DER-149]; and a cancellative commutative count completes uniquely to its group of differences [DER-60].

Admitted: the composition law and the retention axis, along with the additive cost target [OWE-03]; at least one unfreezing mechanism out of multiplicity, an indexed family, or an external step index [OWE-04]; pair formation or an external three-element index to get past two [OWE-06]; and every step rule. The one node that exhibits unbounded generation is conditional on supplied constructors, supplied transition rules and iteration indexed by the host's naturals [DER-23], and the obligations to acquire and invoke a rule from inside, and to acquire and keep repairs across rounds, are open [OWE-07, OWE-13]. Smaller debts are named where they arose [OWE-26, OWE-34, OWE-35, OWE-36, OWE-38, OWE-40, OWE-41, OWE-42].

A supplied pointed-step structure is characterised by injectivity, a fresh origin and minimality; the composition law and counting are recovered under those clauses [DER-500]. Host Nat/List remain in use: neither an internally supplied step nor host-free naturals are obtained [OWE-07, OWE-250], and abstract recursion/sum as data functions remain open [OWE-251]. The original list-based cost-bound formulation [OWE-41] has a built counterexample at clearedRev [DER-503]; a replacement formulation stays open. The arbitrary integer sum-division axiom in [TFQ-0689] has no carrier with at least two elements. Its Rust artifact is an assumption diagnostic, not an instantiated multi-element sum theorem.

Stage 2 constructs W-code succession naturals NCode := El SuccCode, coded occurrence histories OccHistCode, computable Type-valued step recursion stepRec, and commutative cancellative addition addC inside U Bool (and SuccCodeU0 over any decidable Ends floor) with zero mention of host Nat or host List in the construction, while separating initiality from Prop-valued minimality on the 2-state Z/2 cycle (discharging OWE-250 over S0_lean_core_host and addressing OWE-251 on concrete NCode while OWE-251's abstract carrier recursion obligation and OWE-07's ungenerated step supply remain open) [DER-14201, OWE-250, OWE-251, OWE-07]. On R3 step translations and leftover-record states, Stage 2 establishes fixed-enc endpoint agreement, 5-state MonotoneHost event-list non-uniqueness (showing selection data is needed in the unrestricted class; NEEDED DER-14202 on OWE-34), run-injectivity on the encoded image as one sufficient condition for uniqueness (including occStep), and the all-states totals : RSt -> Totals step/run/potential/mass homomorphism with reachable non-reflection witnesses (discharging OWE-35) [DER-14202, OWE-34, OWE-35]. [Derivation](../dag/derivations/08_spine/der_14200_code_universe_stage2.md).

### Toward the next rung

What the rung does deliver is a vocabulary in which a question about a history has a definite cost. Some word separates two distinct states, and the shortest such word has a length. A report that forgets the signs collides. A memory of bounded size falls short of full history by a counted amount. These are statements about how many distinctions a record can carry and how many probes it takes to read them. The next chapter, "4. Information", takes that up directly, with the debts of this one still on the books: the composition law admitted, the step rule supplied, and the numbers borrowed from the host.

The continuum bridge remains owed. It calls for a real action and compatible phases, a normalized path-sum limit, a nonstationary cancellation estimate and a derivative under a declared class of variations [OWE-120].

<a id="chapter-4"></a>

## 4. Information

*To tell two things apart is to pay for it, and the first honest account of the payment is a count.*

### Where we are

The rung below, Succession, left us with stages that follow one another: a chain of states indexed from outside, each a step past the last. This rung asks what it costs to tell the members of such a family apart. The reflective chain `reflState n` on the carrier $\{0, \dots, n\}$ is reused here as a test bed: the capacity results import the chain and its first profile from the conditional generator of the earlier rung [DER-26, DER-100, DER-23]. Three standing admissions come up with it. The Lean host is supplied, not derived [OWE-01]. A cost target, an additive norm for pricing defects, is an explicit structural admission [OWE-03]. Growth beyond two elements requires a chosen unfreezing mechanism: carrier multiplicity, an indexed family, or an external step index [OWE-04]. Every derived node in this chapter lists the first of these, and about half list one of the other two.

The exit test asks for Shannon's source coding bound in the Codex's terms. The rung is partly met: the integer-count single-shot form is now carried, while a declared real-entropy and asymptotic theory remains open [DER-501, DER-502, OWE-59].

Nearly everything below is a formal distinction or a structural obstruction inside a supplied finite model, or an operational specification of a declared procedure. None of it is a performed witnessing, and none of it is a statement about a physical system. Every minimum is given with its task, its comparison class and its cost measure.

### Telling apart is counting

The simplest fact of the rung is the pigeonhole, proved constructively. If an encoder must keep apart all $2^k$ binary histories of length $k$ inside a memory carrier of size $m$, then $2^k \le m$, and when $m < 2^k$ a collision is mandatory [DER-26]. The task is separation of all histories, the comparison class is every encoder into that carrier, and the cost measure is the carrier's size. The same node fixes an exact threshold on the reflective chain: the bidirectional radius-$d$ endpoint-distance profile separates all pairs $i, j \le n$ if and only if $n \le 2d + 2$ (`graphProfileD_separates_all_iff`), and a radius read from the internal tag store, with no external round parameter, keeps full separation at every round [DER-26]. These results sit under the indexed-family and step-history admissions [OWE-04].

Coding makes the count explicit. For the task of coding $N$ letters injectively, over the comparison class of fixed-width letter codes into Boolean strings, with the width $w$ as the cost, an injective code exists if and only if

$$N \le 2^w$$

(`code_exists_iff`), so at $N = 2^k$ the exact width is $k$ [DER-184]. The legacy width $\lceil \log N \rceil + 1$ was one more than needed for letter codes. Letter codes extend to words: the word code is a monoid map of length $w \cdot |\text{word}|$, it is decoded by a fuel-bounded decoder, and it is injective; at width $0$ all words over one letter collapse, so for words the width $1$ at one letter is the least that decodes [DER-184]. The node is the counting form only, with no entropy or probability statement.

The same count governs signatures. For the task of giving $n$ indices pairwise distinct signatures, over maps into Boolean lists of length $w$, with $w$ as cost, two indices share a signature whenever $2^w < n$, and $2^w < n$ is the exact condition (`signature_capacity_exact`) [DER-100]. Local views obey a sharper bound that depends on how far they can see. Take the deep indices of the chain, those with $d < i$ and $i + d < n$, and ask a view to separate every pair of them while factoring through the radius-$d$ window of a colouring with values below $k$. The cost measure is the alphabet size $k$ at fixed radius. Once

$$k^{2d+1} + 2d + 2 \le n$$

two deep indices have equal windows and therefore equal views (`colour_window_collision`, `capacity_bound`) [DER-100]. The bound excludes a whole declared class: a local strategy with one finite alphabet for every chain length fails to clear the inherited obstruction from the threshold on. It is a bound for the class, not the failure point of each member; the supplied strategy `depthTwo` stops clearing at $n = 5$, far below its bound. Strategies with a growing alphabet, or views that are not window-local, lie outside the class and are not excluded [DER-100].

Is the threshold exact? At radius $0$ it is, for every $k \ge 1$: a $k$-colour member clearing chain length $n$ exists exactly when $n < k + 2$. For two colours it is attained at radii $1$ and $2$, the latter by a supplied member that clears exactly the chain lengths $n < 2^5 + 6 = 38$ [DER-100]. Beyond those cases the matching construction is a debt: a colouring one below the threshold for every $k$ and $d$ would follow from the de Bruijn sequence theorem, which is an external classical result not carried in core Lean, and until it is discharged the exactness of the threshold may be cited at the carried cases only [OWE-43]. A bounded census supplies finite evidence and nothing more: for the twelve pairs $(k, d)$ with $k \le 4$ and $d \le 2$ it exhibits lists of $k^{2d+1} + 2d + 1$ positions with pairwise distinct interior windows, and the general statement is not claimed [DER-167].

Symmetry lowers capacity in a countable way. Take the task of giving $k$ indices below $N$ pairwise different values, over integer readouts invariant under the reversal $j \mapsto (N - j) \bmod N$, with the order $N$ as cost. Such a readout factors through the $\lfloor N/2 \rfloor + 1$ orbits of the involution, so it separates at most that many indices; for $N \ge 1$ some invariant readout separates $k$ indices if and only if $2k - 2 \le N$ [DER-111]. Order $4$ separates three values and not four. The node labels itself a standalone involution-orbit count and not progress on any amplitude bridge.

Capacity also bounds how long anything can keep getting better. For the task of improving strictly at every step, over trajectories under a transitive, irreflexive relation that is grounded in a report (unchanged when a state is replaced by one of equal report), with the number of consecutive improving steps as cost: if every report lies below $n$, no trajectory improves at every step $k < n$, and the bound is sharp. If each improvement also lowers a natural-number budget $B$, some step below $\min(n, B_0 + 1)$ fails, with both parts of the minimum attained [DER-154]. Grounding is needed; the node carries the countermodel.

Finally, the observers themselves are ordered by what they keep apart. Observer resolution kernels form a preorder, and the finest resolution is equivalent to an injective presentation [TFQ-0553]. That is the order-theoretic face of every count above (reading, no node).

### Circuits: fewer descriptions than things described

Shannon's counting argument for circuits is the same pigeonhole at a larger scale, and the Codex carries it as a new core derivation. A NAND straight-line circuit on $n$ inputs with $s$ gates is a gate list with a declared output wire. The well-formed circuits are listed explicitly, and their number is

$$\mathrm{circuitCount}(n, s) = \Big(\prod_{i < s} (n + i)^2\Big)(n + s) \le (n + s)^{2s + 1}.$$

There are $2^{2^n}$ truth tables. If $\mathrm{circuitCount}(n, s) < 2^{2^n}$, some truth table is the table of no circuit with at most $s$ gates (`shannon_counting`) [DER-185]. The task is computing a given $n$-input Boolean function on every input, the comparison class is NAND straight-line circuits with at most $s$ gates, and the cost is the gate count. The decided instances make it tangible: $\mathrm{circuitCount}(4, 2) = 2400 < 65536$, so some four-input function needs at least three gates; and no one-gate circuit on two inputs computes xor. A countermodel is carried for the hypothesis: at $n = 1$, $s = 3$ there are $144$ circuits and all four tables are computed. The asymptotic $2^n / n$ form and the matching upper bound are imported, not derived [DER-185].

### Reports, fibres and what a record determines

An observer rarely sees a state; it sees a report. The basic criterion is choice-free: over a finite list of histories, the state factors through the report if and only if the state is constant on report fibres, and the decoder is a first-match lookup built without `Classical.choice`. On the report image the decoder does not depend on list order, duplication or the fallback default; off the image it returns the default [DER-11]. The same node separates global congruence from fibre constancy on one fixed list, which is strictly weaker.

The local version gives the rung its first obstruction that is not a bare count. Decoding criteria for observation maps modulo a repair equivalence are established in section-backed and quotient form, with a concrete three-bit XOR recovery set against a blind observer's collision, and with integer bounds on locality, conditioning and two-state common-report error in cleared denominators [DER-52, TFQ-0646]. The same module holds an explicit three-window parity cycle that is locally satisfiable and pairwise compatible on every shared vertex and yet admits no global section (`three_window_frustrated_parity_obstruction`) [DER-52]. Local agreement is necessary for a global section and is not sufficient.

Fibres also define what a record settles. Say a proposition $p$ is determined at $x$ by a record map $r$ when $p$ holds at every $y$ with $r(y) = r(x)$. Determination is factive, positively introspective, preserved by refinement of the record, and constant on record fibres; a true proposition need not be determined [DER-160]. This is a formal distinction and the node disclaims any epistemic reading. Acceptance follows the same shape: whole-fibre acceptance is sound and contains every sound report-only acceptor, and a report-only evaluator is wrong at one point of every colliding pair [DER-153].

When the target is a number, the fibre has a width, and the width is the price. On a finite history set with an integer target $f$, the task is to predict $f(x)$ from the report, the comparison class is every report-only evaluator at every integer scale, and the cost is the worst absolute error over the listed states. The least worst error is half the maximal fibre width, attained by the midpoint decoder (`decoder_minimax`) [DER-219]. In the decided fixture two states share a report with values $112$ and $143$: the width is $31$, the midpoint is $255/2$, and the worst error is $31/2$. The pair floor behind this, with supplied bounds, is in the earlier module [DER-153].

The [LGGR rational transport](../dag/derivations/09_information/lggr_minimax_recovery/README.md) derives common-denominator coverage and applies those computed extrema to arbitrary finite rational targets and every rational report decoder [DER-219, DER-9124, DER-9125]. It retains the empty-table convention and attains the least uniform error bound at the fiber midpoint. Integer predictions instead attain the ceiling of half the width; an odd endpoint sum gives a strict rounding gap. The source proofs, checked Rust adapter and native replay are linked in the package. Together with rational C14 under [DER-115], this addresses O02 mathematically; publication custody, interfaces and repository retirement remain separate.

When the target is a profile, the price is paid in side bits. Let $C$ be a summary and $s$ a profile on a finite list, and let $\mathrm{maxMult}$ be the largest number of distinct profiles in any fibre of $C$. For the task of recovering $s(x)$ exactly from $C(x)$ and a side record, over every side encoder with values below $2^b$ together with any decoding table, with the side length $b$ as cost and the cost of the shared table excluded, a $b$-bit side record recovers the profile if and only if

$$\mathrm{maxMult} \le 2^b,$$

so the least $b$ is $\lceil \log_2 \mathrm{maxMult} \rceil$ (`side_record_iff`, `side_record_min`) [DER-209]. The worked case is the three-bit record summarised by its sum. The fibres over sums $1$ and $2$ each hold three profiles (an illustration of the node's count), so $\mathrm{maxMult} = 3$ and exactly two side bits are needed; one fails. All eight profiles are recovered with two bits, which shows the bound is per fibre and not a count of the total. A second minimum in the same node counts codes instead of bits: any encoding that decodes a query $Q$ attains at least as many distinct codes as $Q$ takes values, and $e := Q$ attains it. Codebook pricing and variable-length or probabilistic side records are left open there.

Two classification results close this section. Zero-tolerance observers are faithful, and every single-frame blind spot is resolved by a linked continuation observer [DER-69]. Built on that, a census decides which combinations of six retention properties and five functional properties can occur at all: $19$ of $64$ retention signatures and $20$ of $32$ functional signatures are realisable, each accepted one with a small witness and each excluded one with a necessity theorem over every carrier [DER-252].

### Asking: the cost of probes

Reports are given; probes are asked. The headline result prices the asking exactly. An actor is a map on $\{0, \dots, n-1\}$, a probe asks whether two points are treated alike, and a protocol may choose each probe in light of earlier answers. The task is that every actor gets an evaluator sharp on the whole range; the comparison class is adaptive equality-probe protocols with an external rule; the cost is the number of probes in the worst case. The cost is exactly

$$\frac{n(n-1)}{2}$$

(`acquisition_cost_exact`) [DER-122]. For the lower bound, a transcript shorter than the number of pairs leaves some pair unprobed, and then the actor that merges that pair has the same transcript as the identity, so two actors of different capability are indistinguishable. The upper bound is the complete table of all pairs. As an illustration, for $n = 3$ the three pairs $\{0,1\}, \{0,2\}, \{1,2\}$ must all be asked. The bound belongs to the unrestricted family; for the fixed family $\{\mathrm{id}, \text{merge } 0\ 1\}$ on two points one probe suffices. The node labels its own layer an operational specification: it prices a declared probing procedure with a supplied protocol and rule, under the additive cost admission, and is not a performed witnessing [DER-122, OWE-03].

An exhaustive minimax over partitions of at most six points, where acquisition is read as fixing the partition, agrees: the game values for the family of all partitions are $0, 1, 3, 6, 10, 15$ for $n = 1, \dots, 6$ [DER-171]. That census is a finite computation and shows nothing for $n \ge 7$. Two debts hang from the probe result. The converse direction, an evaluator computed from the transcript alone that is sharp for every actor consistent with a partition-fixing transcript, is owed; only the necessity half and the complete-table case are carried [OWE-18]. And the count under a promise of at most $N$ classes, conjectured as $N(N-1)/2 + (n-N)(N-1)$, was observed in all $21$ cells with $n \le 6$ and is owed for general $n$ and $N$; it may not be cited outside the finite model [OWE-19, DER-171].

Several observers together can know what none knows alone. For families of presentations on a list carrier, a family knows a question $q$ when the joint signature determines $q$, and information is the number of distinct joint signatures, a class count and not bits. Adding $q$ leaves the information unchanged exactly when the family already knows $q$. A nonempty family that knows $q$ while no member does needs at least two members and three pairwise distinct data, and that minimum is attained; the shared indexing of the data is itself an admission, since re-indexing one member destroys the knowledge [DER-101]. Redundancy has an exact threshold of the same kind: under replacement or deletion of at most $k$ seats, with $k$ the only cost, every reachable family still knows $q$ if and only if every $q$-separated pair has at least $k + 1$ separating seats [DER-109]. A bounded census checks the knowledge statements on three and four points with no violations [DER-167].

A cluster of smaller minima follows the same discipline. Calibrating a class-constant detector against a class-constant specification on position-wise disjoint classes needs at least as many probes as classes, one representative per class attaining it, over all probe lists with list length as cost [DER-119]. On one four-world fixture, identifying the world takes worst-case depth $2$ over adaptive plans and $3$ queries over fixed panels, both for that fixture only [DER-152]. On another fixture, among the nine non-repeating adaptive trees on two tests and with cost the worst-case total price of tests on the path, the cheapest tree that suffices for acting costs $1$ and the cheapest that identifies the model costs $11$, a ratio specific to that fixture and those prices; there, pairwise shareable permissions with no common action block any policy on a constant report [DER-117]. For lists of sensors capped at $u$ feeding a threshold gate with constant $K$ at one half, with the number of positive entries as cost, $\lceil K/u \rceil$ sensors are needed and suffice [DER-157]. For an integer matrix $Q$, the Gram response $Q^{\mathsf T} Q x$ vanishes exactly when $Qx$ does and is recovered exactly from an energy oracle with at most $2^c$ distinct sign-cube queries; neither count is a minimum, since $2c$ coordinate queries suffice and no lower bound is stated [DER-213].

Probing also has blind sides that no count repairs. For supplied contractive watchers the read mass never exceeds the mass, yet on a scaled three-patch family the first-coordinate watcher reads zero while the mass is $6|\lambda|$, so no function recovers the mass from the reading on that family [DER-110]. A jointly adequate bundle of observers bounds every coordinate through an observer that weights it, while a supplied bundle with an unweighted coordinate admits a transfer of any size into it [DER-151]. An integer table whose sums around every triple of distinct terms vanish need not be trivial on three or four terms, but with five or more terms and zero loops it is [DER-98].

### The price of change

A second family of costs counts changes instead of questions. It begins at the very first separation. For any arity weight with $\varphi(1) \ge 1$ and $\varphi(1) < \varphi(k)$ for $k \ge 2$, no response of total cost at most $1$ separates the pair $(0, 1)$ on the regime R2L4, and among two-item responses within the stated cost the unary separator is unique up to regime isomorphism; if $\varphi(1) = 0$ is allowed and length is not fixed, a three-item countermodel separates at cost zero [DER-07]. The batch record states the same floor with its degeneracies: first separation requires cost $2$, with exactly six $\mu_1$ ties and two $\mu_2$ unary minima [TFQ-0381].

From there the counts become exact minima over runs. In each case the cost measure is the number of changes, the comparison class is every finite run of the declared changes, and the task is to reach a target from the empty state. On aggregate totals $(n, r, s, l)$, each of the eight steps raises the potential $n + r + s + 2l$ by at most one and never lowers the mass, and the potential is the exact minimum; no budget conservation law is stated [DER-70, TFQ-0629]. At the level of pairs the minimum is $\varphi = n + \sum_{x,y} |\mathrm{excess}(x, y)|$, and each change flips the parity of $\varphi$, so no single change returns a state to its own result [DER-88]. With results taken up to raising a term it becomes $n + \min_g \sum_{x,y} |e(x,y) + g(x) - g(y)|$ over all ordered pairs, loops included, which for two terms is $2 + |e_{00}| + |e_{11}| + |e_{01} + e_{10}|$; the translation of this carrier to edge cochains is owed inside the node [DER-97]. With filled marks the minimum is that raise-a-term cost plus the number of filled terms or filled triples, and parity fails: identifying two filled terms moves the cost from $4$ to $2$ [DER-148]. For reaching a well-formed two-relation state itself the minimum is its size, attained by additions only, and the two single-relation minima sum to the two-relation minimum plus the number of terms [DER-99]. With a record of leftovers it is the potential, size plus twice the record length, and shortest runs contain no admission and no identification [DER-144].

One distinction keeps these honest. A cost additive along a route is the sum of its single-move costs, and a cost that is the difference of a state functional agrees on routes with equal endpoints. The two notions separate: the span cost on a commuting square is additive and not exact, and a small passage machine has a count that is closed on every commuting square and still not exact, because a loop returns to its start at cost $2$ [DER-125]. The change counts above are counted along a run, and so are of the additive kind (reading, no node); the additive cost target itself is admitted [OWE-03].

### Counting forces an $\ell_1$ cost

How much of the cost is forced once counting is taken seriously? The answer is a formal statement on a declared window: bare counting with disjoint additivity forces an $\ell_1$ cost with declared weights (`counting_cost_forced`, `counting_cost_forced_weighted`) [DER-76]. In the seam module the hypotheses are spelled out. On a declared repeat-free sector list, a cost that is additive over disjoint supports, nonnegatively homogeneous and sign-symmetric equals the counting cost

$$c(u) = \sum_i w_i \, |u_i|,$$

with the weights read off single cuts and equal along any cost-preserving relabelling [DER-83]. What is declared is the sector list, the three cost laws, the probe bound and the readout prescription. What is forced is the shape of the cost.

The counting cost then turns out to be too generous and too rigid at once. Take two sectors, the stagings $(1,0)$ and $(0,1)$, and the probes $(1,1)$ and $(1,-1)$. The four correlators are $(1, 1, 1, -1)$ and the readout sum $e_{00} + e_{01} + e_{10} - e_{11}$ reaches $4$, with nonnegative normalised tables whose marginals are both $1/2$ and a basis defect of $+4$ [DER-83, DER-77]. The normalised tables are finite valuations in the plain sense: nonnegative multiplicities summing to $1$ [TFQ-0552]. Against this, a capacity-respecting readout is bounded by the integer inequality $(a + b)^2 \le 2(a^2 + b^2)$, which gives $s^2 \le 8$; the ceiling table has squared sector sum $8 > 4$ and violates capacity, while the all-agree table meets it [DER-79]. So the counting account reaches $4$ where capacity allows only $s^2 \le 8$. The Lean name `chsh_sq_le_eight_of_bitClause` [DER-84] shows the comparison in view (reading, no node); the statements are integer inequalities and nothing more.

Three further defects are carried. Independence under the counting cost is one-way: $(1, 0)$ is independent of the probe $(1, -1)$ for every rational scaling, and the reverse fails [DER-78]. The bookkeeping is reducible and nearly rigid: the nonnegative cone is self-dual and splits into single-sector parts with zero cross-pairing, and only eight integer linear maps, the signed permutations, preserve the cost [DER-81]. And the readout is not selected: on $(3, 4, 0)$ the two-sector comparison conserves the quadratic total and breaks the quartic one, while over $\mathbb{Z}[\sqrt 2]$ the standard quadratic readout and its Galois conjugate are both nonnegative, both conserve, both normalise to $1$, and disagree, with the sector order reversed [DER-80].

### Capacity and the two moves

The repair is not derived. It is bought, in two moves, each with a recorded price.

Let a capacity be a map $\mathrm{cap}$ from stagings to integers, and write the law

$$\mathrm{cap}(u + v) + \mathrm{cap}(u - v) = 2\,\mathrm{cap}(u) + 2\,\mathrm{cap}(v).$$

Over abstract comparison data, and using no continuity and no ordering beyond the integers, the following are derived. The upper half of the law together with doubling gives the full law. From the law, the polarised pairing $\mathrm{pol}(u, v) = \mathrm{cap}(u + v) - \mathrm{cap}(u - v)$ is symmetric, additive in each argument and integer-homogeneous, with $\mathrm{pol}(u, u) = 4\,\mathrm{cap}(u)$. Under the law and nonnegativity, independence in cleared denominators holds exactly when the pairing vanishes, and so independence becomes symmetric. For additive probes bounded by the capacity and stagings of capacity at most $1$, the law gives the bit clause $(e_{00} + e_{10})^2 + (e_{01} - e_{11})^2 \le 4$ and hence $S^2 \le 8$ [DER-84]. The node states that the law and reciprocity themselves are propositions, not derived there.

They are the two admissions. Move 1 admits presentation-observation reciprocity, which prices the symmetry of mutual probe independence that bare counting lacks [OWE-14]. Move 2 admits witness capacity conservation under two-sector re-presentation, which prices the quadratic law against the $+4$ defect and the capacity-violating table [OWE-15]. A third admission is needed because no integer scalar squares to $2$: normalised two-sector comparison requires scalars $a + b\sqrt 2$, conjugation then yields a rival readout, and integer homogeneity does not select an embedding, so a fixed real-embedded $\sqrt 2$ action is admitted [OWE-16]. A fourth is narrower: $\sqrt 2$-homogeneity $g(\sqrt 2\, x) = 2 g(x)$ of an abstract readout is admitted where the normalised comparison is used; it is derived for the quadratic readout and witnessed for the conjugate readout on a grid, and the ordering argument that would force it in general is not written [OWE-17].

Conditional on reciprocity, capacity conservation and the scalar action, the closure is derived: full conservation from its upper half, bi-additivity and integer homogeneity of the polarised pairing, the discrete integer Cauchy-Schwarz bound

$$\mathrm{pol}(u, v)^2 \le 16\, N(u)\, N(v),$$

reciprocity from the law, and uniqueness of the polarised readout on the integer carrier (`polar_is_the_readout`) [DER-82]. This result is conditional and must be cited as such; it leans on [OWE-14, OWE-15, OWE-16].

The bridge module shows what the admissions do and do not select. The two-sector quadratic capacity satisfies the law, is nonnegative and is reciprocal, while the counting capacity violates the law. The quadratic readout conserves the comparison total on all pair scalars and is $\sqrt 2$-homogeneous; the quartic rival moves from $1348/2500$ to $2402/2500$; the conjugate readout reverses the order declared by the cost. Three finite boundaries are fenced: the third-order sum of the counting cost vanishes on nonnegative stagings even though that cost reaches $4$; an indefinite capacity satisfies the law yet is negative on $e_1 - e_2$, so weak positivity does not give a pairing; and no cost-preserving symmetry of the counting account mixes the sectors [DER-85]. The continuous forms of those boundaries stay supplied.

### A finite Fisher form

One node looks toward the quantity that statistics calls Fisher information, and it does so with integers only. A table $a$ of integers stands for the square roots of a positive table, $\rho_k = a_k^2$, and the energy is the sum of squared neighbouring differences, $\sum_k (a_{k+1} - a_k)^2$. Moving the middle of three entries $p, c, q$ by $e$ changes the two terms that contain it by exactly

$$2e\,(2c - p - q) + 2e^2$$

(`amp_step`), and on a chain the whole sum changes by the same amount when an interior entry moves. The coefficient of $e$ is minus twice the second difference. It vanishes exactly when $p + q = 2c$, and then every nonzero move raises the two terms [DER-336]. The minimum is stated in full: the task is to choose the middle entry given its neighbours, the comparison class is all integer moves of that entry, and the cost is the sum of the two squared differences containing it. Three ways of writing one term from the squares alone are compared: dividing by the square of the mean of the two roots is exact, dividing by the left square leaves a third-order remainder of either sign, and dividing by the mean of the squares leaves a fourth-order remainder that is never positive [DER-336].

These are formal identities on finite integer tables, and the node says they are not statements about a physical system, an integral, a derivative, a limit or an equation of motion. What is owed: the source equations checked against the published text, the closed ring as a Lean statement, the quotient by the square root, the choice among the three forms, and every limit [OWE-116].

### What is forced, what is admitted, what is missing

**Forced, given the admissions.** The exact worst-case probe cost $n(n-1)/2$ for sharp acquisition by adaptive equality probes, an operational specification [DER-122]. The exact fixed width $N \le 2^w$ for injective letter codes [DER-184]. The circuit-counting obstruction: fewer circuits than truth tables leaves a function uncomputed [DER-185]. The side-record minimum $\lceil \log_2 \mathrm{maxMult} \rceil$ bits, per fibre, with the codebook unpriced [DER-209]. The $\ell_1$ shape of a cost that counts with disjoint additivity on a declared window [DER-76]. Around these stand the capacity bounds [DER-26, DER-100, DER-111, DER-154], the fibre results [DER-11, DER-153, DER-219], and the exact change minima [DER-70, DER-88, DER-97, DER-99, DER-144, DER-148].

**Admitted.** The cost target itself, an additive norm, is an admission and not a theorem [OWE-03]. Reciprocity and capacity conservation are admitted as the two moves [OWE-14, OWE-15], with the scalar action and $\sqrt 2$-homogeneity beside them [OWE-16, OWE-17], and the closure under the two moves is conditional on them [DER-82]. Smaller debts are open obligations: the transcript-computed evaluator [OWE-18], the promised-class probe count [OWE-19], the matching window construction [OWE-43], and the open items of the finite Fisher form [OWE-116].

Kraft inequality, its canonical-code converse and unique decoding with nonempty codewords are carried [DER-501]. For positive integer source counts, the single-shot/known-symbol-count bound is n^n <= 2^(sum n_i*l_i) * product n_i^n_i, with Shannon lengths attaining the strict factor-2^n bound [DER-502]. The singleton empty code is allowed for that bound; an arbitrary-length stream needs the nonempty-codeword condition. Codebook, framing, externally supplied counts and encoder/decoder execution costs are excluded. Real entropy, block asymptotics, Huffman optimality, McMillan and channel coding remain open [OWE-59]. The integer normalisation claim [TFQ-0552] is qualified by its dependency on the unsupported multi-element division axiom [TFQ-0689].

### Toward the next rung

Everything in this chapter measured the cost of telling things apart. The next rung, Presentation, turns the question around and asks when two presentations are of one thing, and whether that sameness can be decided or its price stated. The material for that question is already on the table. Several of the change minima were computed for a result taken up to some notion of sameness: up to list order, up to raising a term, up to rewriting [DER-88, DER-97]. The decoding criteria were stated modulo a repair equivalence [DER-52]. The readouts of the last sections differed precisely on whether two presentations of one comparison total receive the same value [DER-80, DER-85]. Information, as this rung has it, is the count of classes that a family of presentations keeps apart [DER-101]. Presentation asks what those classes are.

### Integrated rung results (2026-11-13)

The Fisher node now has 32 Lean declarations, including the six cross-multiplied density-coefficient statements [DER-336]. They price the coefficient for G itself; the finite checker reports the slope of 4G, hence four times that coefficient. Integer existence is not guaranteed, uniqueness needs a nonzero amplitude, and continuum/physical interpretations stay open [OWE-116].

Stage 6 separates three open R4/B-PHYS readout terms and builds the classical zero-class retraction on R4 alongside Born readout characterization and step-graph path holonomy on B-PHYS: `qCoupled(m, n) = m^2 - m n + 2 n^2` (`10` coupled non-split survivors among `11` positive-definite mixing coprime forms in the `729`-form `{-4..4}^3` census) separates `inner_separability_terms` (`OWE-10304`), Guards A and B separate `DER-13001` duplicate-idempotent `witnessCount` from `MixLaw`, and `l1PairComparison : TwoMoves.Comparison` refutes both `CapacityConservation` (`OWE-15`) and `Reciprocity` (`OWE-14`, `0/136` forward vs `48/136` reverse probe failures) [DER-14600]; `ClassicalRetraction` projects any `Z/2` context target onto `im(d0Mod2)` with `retractTarget t = t <-> classZ2 t = 0` across all `64` Mermin-Peres, `16` GHZ, and `8` Specker targets [DER-14603]; on B-PHYS, Born readout is characterized as the dephasing-descended [DER-12400], unit-calibrated [DER-12305], inner-separable [DER-12304] mixing readout with non-redundancy countermodels retiring `coprime_counting_terms` (`OWE-10306`) [DER-14601]; and multiplicative walk-phase transport `walkPhase` identifies relative path-sum interference with step-graph `H1Class` holonomy and reproduces `QuadraticPathSum` middle sums [DER-14602]. [Derivation](../dag/derivations/08_spine/der_14600_quantum_stage6.md).

<a id="chapter-5"></a>

## 5. Presentation

*A thing is met only through some way of writing it down, and two writings must either be reconciled or be charged for.*

### Where we are

The rung below this one counted. It asked what it costs to tell things apart, and it answered with exact counts on declared tasks: $n(n-1)/2$ equality probes in the worst case, for adaptive probe protocols that must acquire every actor on $n$ points [DER-122], and $N \le 2^w$ as the exact condition for an injective fixed-width code of $N$ letters at width $w$ [DER-184]. Those results take the things to be told apart as already given. This rung withdraws that convenience. Nothing in the Codex is handed over bare. A state arrives as a word of steps that produced it, a group arrives as a tower of finite stages, an observer arrives as a record of fields, and a relation arrives as a list of generating pairs. Each of these is a presentation: a carrier, some way of acting on it, and some way of reading it. The same thing can be presented twice, and the two presentations need not look alike.

The exit test of the rung is therefore a question about sameness. For two presentations of one thing, either sameness is decided, or the price of deciding it is stated. The integrated verdict is met for the declared finite class [DER-600]. The chapter tells the story in the order the dependencies run: first what a report can and cannot carry down to a quotient, then the coarsest quotient that behaviour allows, then completion by congruence, then normal forms, then transport between representations, and last the infinite presentations, where the finite stages are in hand and the limit is a debt.

A word on the kind of claim made here. Almost every node in this chapter is a formal distinction or a structural obstruction inside a model that was supplied, usually a small finite carrier under the Lean core host admission [OWE-01]. None is a performed witnessing, and none is a claim about the physical world. Where words such as "gauge", "Haar" or "circle" occur, they are the nodes' own names for finite algebraic objects or for objects that are explicitly owed.

### Reports, fibres, and what descends

The simplest presentation is a report map $q : X \to Y$: the carrier $X$ is seen only through $q$. Two points with the same report lie in one fibre. The first question of the rung is which statements about $X$ survive being told through $q$.

The answer is the same at every level of generality at which the nodes ask it. A function $f : X \to Y$ descends to the quotient $X/{\sim}$ if and only if $f$ is constant on every equivalence class [TFQ-0324]. Observation decoders descend to quotient report spaces if and only if they are constant on repair-equivalence fibres [TFQ-0556]. The second node adds a two-sided loss: event multisets and final states each lose information that the other keeps (`event_multiset_loses_final_state`, `final_state_loses_occurrence_count`) [TFQ-0556]. Neither report is a refinement of the other, so neither can stand in for the pair.

Fibre constancy is a condition on the function, and the nodes are careful about what is not a substitute for it. A section $s : M \to X$ of a surjective projection $p : X \to M$ selects one point per fibre, and that one point is not the full fibre $p^{-1}(m)$ [TFQ-0323]. A chosen representative is extra data. In the same vein, a comparison residual cochain $R$ is independent of the choice of gauge potential until an explicit observer gauge is chosen [TFQ-0322]: the choice of gauge is again supplied, and the residual does not depend on it before that.

For predicates the sharpest form is an adjunction. Given $q : X \to Y$ and a predicate $A$ on $X$, define the all-along image

$$(\forall_q A)(y) \;:=\; \forall x,\; q(x) = y \rightarrow A(x).$$

This is right adjoint to pullback along $q$ (`allAlong_adjunction`), it is sound, and it is the greatest sound predicate on $Y$ (`allAlong_greatest_sound`) [DER-118]. Exact descent, $(\forall_q A)(q(x)) \leftrightarrow A(x)$ for every $x$, holds exactly when $A$ is constant on fibres (`allAlong_exact_iff`). The construction composes, $\forall_{r \circ q} = \forall_r \forall_q$, and distributes over conjunction [DER-118]. The node states its own limits as negative fixtures. Off the image of $q$ the predicate holds vacuously even when $A$ holds nowhere, so it says nothing about reports that no state produces. A mixed fibre defeats exact descent. The disjunction analogue of the conjunction law is false. The node declares that it carries no authority or institutional reading, and it leaves open the equality forms of the composition law and the existential left adjoint [DER-118].

The transfer laws give the same criterion for observer answers: there are necessary and sufficient fibre-compatibility conditions for transferring an answer across a quotient map (`compatible_iff_lifted`), and where two states with different answers can produce the same report, no decoder from reports to answers is correct (`shared_report_forces_abstention`) [TFQ-0701]. Relative control of a presentation completion is stated in the same terms (`relative_control_fiber_constant`, `imageQuery_agrees`) [TFQ-0642], and a factorization through a refinement requires a kernel condition (`factorization_requires_kernel`, `section_factorization`) [TFQ-0645].

Taken together (reading, no node): a report is a lossy presentation, and the fibres of the report are the exact measure of what it has lost. Everything later in the chapter is a more structured version of this one fact.

### The coarsest quotient that behaviour allows

A report map looks once. A presentation that can also act, that is, a carrier with transitions driven by finite words and a readout, can be looked at after any word. Two states may share a readout now and be separated later.

The behavioural quotient is the answer to how far such a presentation can be compressed without losing anything an observer of finite words can see. Behavioural equivalence $\mathrm{BehavioralEq}$ is established as the greatest context-invariant relation inside readout equality (`greatest_invariant_relation`) [DER-39]. It is approached from above by bounded-depth relations: depth zero is equality of readout (`bounded_zero_iff_observation`), each successor depth asks for agreement after one more step (`bounded_succ_iff`), and a bounded relation that has stabilized is the behavioural one (`stabilized_bounded_relation_iff_behavioral`) [DER-39]. Transitions and observations descend to the quotient, two states are equal in the quotient exactly when they are behaviourally equal, and two unequal classes always have a distinguishing word (`unequal_classes_have_distinguishing_word`) [DER-39].

The word "coarsest" is earned by a universal property. From any readout-respecting transition congruence there is a comparison map onto the observable behavioural quotient; it preserves the readout, intertwines the action, is surjective, and is unique (`comparison_surjective`, `comparison_unique`) [DER-39]. Every honest compression of the presentation sits above this one and maps onto it in exactly one way.

This is the first place where the exit test is met in a strong form. For two states of one presentation under this observer, sameness means behavioural equivalence, and difference comes with a receipt, a finite word after which the readouts differ. The admissions are stated on the node: the Lean core host, a retention state bit, and step-history dynamics [DER-39, OWE-01, OWE-03, OWE-04]. The carrier and the observer are supplied. What is forced is the quotient, once they are.

The same construction appears in the compression nodes for histories. Paths compose with identity and associativity laws, and the node on generative history compression names a `greatest_question_preserving_congruence` on them, with context-equal paths being exactly those with equal compressed classes (`contextEq_iff_equal_compressed_classes`) [TFQ-0657]. A compressed presentation, in the sense of that node's Lean file, is a history taken up to the largest prefix- and suffix-compatible relation that keeps every declared question's answer.

Compression has a horizon. Clipped signed counts are injective on event traces if and only if $T \le 2h$ [TFQ-0575]. In the Lean file each count is clipped at the cap $h$, and $T$ bounds the total of the counts: for totals up to $2h$ the clipped counts together with the signed total determine the count vector, and at total $2h+1$ the vectors $(h, h+1)$ and $(h+1, h)$ collide (`general_horizon_clipped_signed_counts_unique`, `general_horizon_sharp_collision`). Beyond the bound the statistic is no longer lossless. The Lean file of the node on native future compression carries the case $h = 2$, with uniqueness for totals up to $4$ and a collision at $5$ (`clipped_signed_counts_unique`, `bound_five_clipped_collision`) [TFQ-0664]. In a declared 8-state model, the optimal costs of evaluating future observations from finite histories satisfy $15/4 < 4 < 6$ [TFQ-0573]; the comparison is inside that one model and is not a general minimum.

### Completion by congruence, and the completion that cannot exist

Often a presentation comes with a relation that is not yet compatible with its contexts: two things are declared the same, but placing them in the same context gives things not declared the same. The repair is to close the relation.

Systems carrying an equivalence relation and a context action form a category with extensional arrows [DER-40]. The closure reflection of a system is congruent, the unit into it preserves the closure, and for arbitrary carriers the reflection is initial among arrows from $S$ into congruent systems (`reflection_initial`). It is functorial and the unit is natural [DER-40]. This is the forced half: there is a least way to make a presentation congruent, and every other way factors through it.

The other half is an obstruction. One might hope for a completion that also reflects, so that nothing not already identified in $S$ becomes identified. The node shows that a profile-reflecting arrow into a congruent system forces $S$ to be congruent already (`reflecting_unit_requires_congruence`), so a noncongruent system has no reflecting completion (`no_reflecting_completion`), and it exhibits a 3-state countermodel [DER-40]. Completion by congruence is therefore never free for a system that needs it: it merges something. The batch node for the same Lean file records the categorical laws [TFQ-0677], and the refinement-factorization node carries the companion statement `reflecting_unit_requires_source_congruence` [TFQ-0645].

When two observers $O$ and $P$ present one carrier, the corresponding object is the join of their kernels. $\mathrm{Join}(O,P)$ is the equivalence relation generated by the two kernels; every common invariant of $O$ and $P$ is constant on join classes; the quotient observer is itself a common invariant and is finer than every other, so it is the least upper bound of $O$ and $P$ in the kernel order (`join_is_least_upper_bound`) [DER-158]. A non-constant common invariant exists exactly when some two points are not joined.

The small countermodel is worth writing out. On $\{0,1,2\}$ take the readouts with classes $\{0,1\}\mid\{2\}$ and $\{0\}\mid\{1,2\}$. Each is non-constant. The first joins $0$ to $1$, the second joins $1$ to $2$, so the join is total, and every common invariant is constant (`fin3_join_total`, `fin3_common_invariant_constant`) [DER-158]. Two observers that each see something can share nothing.

The same node states a price in the sense of the exit test. On readouts $\mathrm{Fin}\,3 \to \mathrm{Bool}$, no function of the left readout alone returns whether the kernel order holds, and no function of the pair does either when the second readout is composed with an unknown surjective relabelling; with aligned data a Boolean function decides the kernel order for all such readouts (`kernel_le_decided_aligned`) [DER-158]. On $\mathrm{Fin}\,4$, a readout paired with its partner on the same occurrence recovers parity, and the same pair misaligned by the transposition of $1$ and $2$ does not. Alignment of occurrences is the supplied datum. The node claims no minimum and leaves open how occurrences are aligned in any concrete channel [DER-158].

### Normal forms

A quotient says when two presentations are the same. A normal form says it by computation: rewrite each to a canonical representative and compare.

Over an arbitrary declared step relation, the constructive Newman lemma holds: if every state is accessible under the converse step (termination) and the steps are locally confluent, then they are confluent (`local_to_global_confluence`) [DER-89]. Confluence gives unique reachable normal forms. For confluent steps the equivalence closure coincides with joinability (`eqv_iff_joinable`), and two states are equivalent exactly when their reachable normal forms coincide (`canonical_minimizer_elimination`) [DER-89].

The node's fixture shows that the termination hypothesis is doing work. On $\{0,1,2,3\}$ take the steps

$$0 \leftrightarrow 1, \qquad 0 \to 2, \qquad 1 \to 3.$$

Every local divergence can be rejoined, since from $0$ or $1$ one can always step across to the other. Yet $2$ and $3$ are both reachable from $0$, both are stuck, and they are different. The system is locally confluent, not confluent, and not terminating, because of the loop between $0$ and $1$ (`kleene_locally_confluent`, `kleene_not_confluent`, `kleene_not_terminating`) [DER-89].

This is the second place the exit test is met, and the node is exact about the terms. Termination, local confluence and confluence are supplied hypotheses, not derived [DER-89]. Where they are supplied, sameness of two presentations under the step relation is decided by comparing normal forms. Where they are not, the node gives nothing, and the Kleene fixture shows that this is not timidity.

### Transport between representations

The last finite question is what happens when a problem posed in one presentation is carried to another. The nodes separate two properties that are easy to run together. Soundness says that whatever the target accepts is right for the source. Coverage says that whatever the source has, the target can reach.

Soundness transports along every history of witness-system transports (`every_history_sound`) [DER-41]. With soundness and forward coverage, a solution exists if and only if the final system accepts a certificate, and emptiness of the target reflects back only with coverage. Soundness alone can discard the sole solution (`soundness_does_not_give_coverage`) [DER-41]. Finite scans are sound and exhaustive. Fair enumerations test every certificate within a finite prefix and give search completeness relative to coverage. The node also specifies a guarded reentry: it keeps its anchor and ceiling, spends one unit per step within the ceiling, refuses a changed anchor, and cannot reset. These are invariants of a specified procedure inside the model, not a performed run (reading, no node). Finally, a whole-space formal repair need not solve the problem, while a realized zero candidate is sound [DER-41]. The chapter-level nodes for the same Lean file restate the transport: every history admitting a certificate transports soundly across faithful representations under observer indexing [TFQ-0597], with `transported_sound` and `solution_iff_certificate` recorded again in the batch node [TFQ-0655].

Two constructive ports give faithful representation a concrete target. An observer readout factors through a candidate adapter if and only if the adapter kernel refines the observer kernel, proved with explicit section witnesses and without classical choice, alongside finite witness models [DER-59]; the batch node records `unique_factorization_iff` [TFQ-0638]. And every finite separation system embeds faithfully into Boolean constraint evaluation vectors, using the explicit sum index $\mathrm{AugIndex}\,V\,I = I + V$ and a canonical singleton cover in place of choice [DER-66]; the batch node records the restriction and gluing laws (`restrict_compatible`, `glue_restrict`) [TFQ-0656].

One node transports structure itself and prices the edits. Pushing an incidence matrix forward along an arbitrary vertex map $q$, written $P M P^{\mathsf T}$, agrees pointwise and as an operator with summing over endpoint fibres, including when $q$ identifies vertices or has empty fibres [DER-37]. All five declared edit steps (identify, remove, fill, add a term, add an assertion) are preserved and reflected, as are refusals of partial runs, intermediate state sequences, and the separate prices of term and assertion addition (`every_partial_run_and_paid_trace_preserved`) [DER-37]. The batch node records the summation laws underneath [TFQ-0628]. The cost target is an admission here [OWE-03].

The observer as a presentation gets its own treatment. The six-field signature (initial, update, profile, context, grammar, terminal) is formalized over unbounded finite-word histories; a typed-layer adapter recovers the exact source fields without inventing missing evaluator or policy layers; and context descends to the reachable-memory quotient under an exact compatibility condition (`unique_reachable_context_adapter_iff`) [DER-44]. The criteria O1 and O2 depend only on the first four fields and are invariant under replacing grammar and terminal, with parity-observer witnesses and countermodels [DER-44]. The batch nodes record the history-update laws [TFQ-0635], repair invariance as annihilation and the indistinguishability of erased packets (`repair_invariance_iff_annihilates`, `erased_packets_identical`) [TFQ-0636], and the reindexing of lower bounds and infima under a policy adapter (`lowerBound_reindex_iff`, `infimum_reindex_iff`) [TFQ-0637].

Completing an observer has a stated size. When an observer must reconstruct realization states and quotient repair classes at once, the joint completion dimension equals

$$\dim(R + B_1) \;-\; \dim\big((R \cap B_1) \cap \ker O_0\big)$$

[TFQ-0571]. In the Lean file the dimensions enter as supplied natural numbers with the inclusion inequalities as hypotheses; no vector space is constructed there. The node on distinct image completion carries the surrounding kernel and defect statements, including that a quotient row can hide a realizable defect (`quotient_row_hides_realizable_defect`) [TFQ-0666].

### Infinite presentations: the stages are in hand, the limit is owed

Everything so far is finite or stated for arbitrary carriers without a limit. The remaining nodes present something infinite by a tower of finite stages, and here the rung's ledger turns from results to debts.

#### The dyadic tower

The dyadic presentation formalizes cell refinement towers: inclusions $\mathbb{Z}/2^n \to \mathbb{Z}/2^{n+1}$, $m \mapsto 2m$, restrictions in the other direction by reduction modulo $2^n$, and the fact that each residue $a < 2^n$ has exactly two extensions below $2^{n+1}$, namely $a$ and $a + 2^n$, which are distinct, so there is no unique adjacent extension (`restriction_fiber`, `extensions_distinct`, `no_unique_adjacent_extension`) [DER-67]. The node's own statement names the two branches as $2k$ and $2k+1$; the form given here is the one in the Lean file. The batch node records injectivity of the inclusion [TFQ-0662]. The node states projective restriction compatibility and relates it to the owed completion bridge [DER-67, OWE-10].

A finite stage has an exact duality. A character of $\mathbb{Z}/N$ is an additive map determined by its value at $1$; it equals the pairing $\mathrm{pair}_N(k, x) = kx \bmod N$ for a unique index $k$, so the index map $\mathbb{Z}/N \to \mathrm{Hom}(\mathbb{Z}/N, \mathbb{Z}/N)$ is an additive bijection, and characters separate points [DER-174]. The same holds for $\mathbb{Z}/N_1 \times \mathbb{Z}/N_2$ with index pairs below the periods. The node is explicit that the circle is not constructed: a character value is a residue $j < N$ standing for the turn $j/N$, and injectivity of the bidual evaluation is stated while its surjectivity is not [DER-174].

Orthogonality is exact as well. Over scalars satisfying the commutative ring laws with no zero divisors, a character of $\mathbb{Z}/N$ with one value different from $1$ sums to zero, and the trivial character sums to $N$ copies of $1$ [DER-175]. The premise is needed: in the group ring $\mathbb{Z}[C_2]$, which satisfies every ring law and has zero divisors, the character $x \mapsto g^x$ has sum $1 + g \ne 0$ (`group_ring_cancellation_fails`) [DER-175].

Over scalars without zero divisors, given a primitive $N$-th root of unity $\zeta$ and an inverse of $N$ ones, the normalized character sum of an integer frequency $k$ with $|k| < N$ is

$$\frac{1}{N}\sum_{x < N} \zeta^{kx} \;=\; [k = 0],$$

a value that does not depend on $N$ (`normalized_alias_free`) [DER-176]. With a primitive $2^n$-th root at each level, the normalized level-$n$ sum is $[k=0]$ at every level with $2^n > |k|$, hence constant from the first such level on, and every finite Laurent polynomial sums, normalized, to its constant coefficient [DER-176]. This is stabilization of finite values. It is not an integral.

The node then states what it cannot instantiate. Over the integers $-1$ is a primitive square root, and no level $n \ge 2$ has a primitive $2^n$-th root (`no_integer_dyadic_root`), so no scalar ring of the repository instantiates the whole tower of roots [DER-176]. That gap is a named debt: one exact scalar ring without zero divisors carrying a compatible family with $\zeta_{n+1}^2 = \zeta_n$, primitive at every level, for which the node suggests the cyclotomic quotients $\mathbb{Z}[x]/(x^{2^{n-1}} + 1)$ and their direct limit as a constructive route [OWE-49].

#### Threads that no integer makes

Dualizing the tower gives the sharpest statement in the chapter about the price of a limit. Restricting the character of index $k$ at level $n+1$ gives the character of index $k \bmod 2^n$ at level $n$ [DER-177]. A thread is a compatible choice of one index per level. Every integer gives a thread. So does the inverse of three: the indices $t_n$ with $3 t_n \equiv 1 \pmod{2^n}$. As a worked illustration (the arithmetic is ours, the theorem is the node's), the first few are

$$t_1 = 1,\quad t_2 = 3,\quad t_3 = 3,\quad t_4 = 11,\quad t_5 = 11,$$

since $3 \cdot 3 = 9 \equiv 1 \pmod 8$ and $3 \cdot 11 = 33 \equiv 1 \pmod{32}$. This thread is the thread of no integer (`third_thread_not_integer`), and yet each finite prefix of every thread, this one included, agrees with the thread of a natural number (`prefix_agrees_with_natural`) [DER-177]. The node's conclusion is that the finite tower does not single out the integers among its dual threads, and that reading the dual as $\mathbb{Z}$, hence its dual as the circle, is a further choice.

The companion obstruction looks at the same phenomenon from the side of equations. For the integer thread $x_n = -\sum_{k<n} (-2)^k$ one has $3x_n + 1 = (-2)^n$, so $2^n$ divides $3x_n + 1$ and $2^n$ divides $x_{n+1} - x_n$: the equation $3z + 1 = 0$ is solvable at every stage, compatibly. Yet for every integer $z$ some $n$ has $2^n \nmid 3z + 1$ (`local_solvable_global_unsolvable`) [DER-163]. As an illustration (the arithmetic is ours), the first values are $x_1 = -1$, $x_2 = 1$, $x_3 = -3$, $x_4 = 5$, and indeed $3 \cdot 5 + 1 = 16 = (-2)^4$. The node also gives a finite criterion: for a complete list of states, a defect fails to factor through a stage map exactly when a pair of the list collides at that stage, and it descends through no stage exactly when every stage has a collision. An incomplete list with no internal collision can still fail to factor, so completeness of the enumeration is a real admission [DER-163]. The node declares that the 2-adic limit $-1/3$ and the completion are not constructed.

#### What reaching the circle costs

The owed node that follows separates three constructions. On the discrete route, the dual of the dyadic direct limit $A = \mathbb{Z}[1/2]/\mathbb{Z}$ is the group of compatible threads $\mathbb{Z}_2$, whose dual is $A$ again, not $U(1)$. Reaching $U(1)$ takes two separate admissions: selecting the subgroup $\mathbb{Z}$ of $\mathbb{Z}_2$, which by itself changes no dual because the continuous dual of $\mathbb{Z}$ in its inherited 2-adic topology is $A$ again; and then giving the selected $\mathbb{Z}$ the discrete topology, which is the step that produces the circle. On the topological route, $A$ is given the topology of the dyadic roots of unity inside the circle, and the topology, the characterization of continuous characters, and the completion to $U(1)$ are all owed [OWE-47]. The mathematics of this node is an argument written in the repository's documents and not mechanized; it is a debt with a stated discharge, and it leans on [DER-177] for its countermodel.

The circle itself, its characters $e_k$, normalized Haar measure, and the integral of $e_k$ equal to $[k=0]$ as the value that the stabilized finite sums take, are owed in turn, and are carried today only in a legacy file that depends on a library the core-only Lean of this repository cannot import [OWE-48]. The general bridge collects the pattern: at each step of a projective tower the fibre over a residue $a$ modulo $N$ is $\{a, a + N\}$ modulo $2N$, a branch bit fixes the lift, and any observable that factors through truncation modulo $N$ assigns the same value to $x$ and $x + kN$. Infinite projective and continuum completion, and carrier multiplicity beyond the small declared carriers, remain explicit owed admissions [OWE-10].

Several chapter-level nodes sit in this region and are recorded by their theorem names over declared finite carriers, without further statement: a character-extension node (`character_pc_of_lipschitz`, `unique_character_extension_to_completion`) [TFQ-0643], an annihilator-closure node (`subgroup_le_doubleAnnihilator`, `character_vanishes_closure_iff`) [TFQ-0644], a rational-bisection node for component completion (`inv_start`, `inv_step`) [TFQ-0658], and a dyadic-circle node (`mem_dyadicCircle_iff`, `dyadicPoint_tendsto`) [TFQ-0663]. Their statements in the DAG say no more than this, and the chapter does not read more into them.

### What is forced, what is admitted, what is missing

The exit test asks that, for two presentations of one thing, sameness be decided or the price of deciding it be stated. The verdict is met for the declared finite class [DER-600].

Forced, given the admissions, are four results. The behavioural quotient is the coarsest observable quotient, with a unique comparison from every readout-respecting congruence and a distinguishing word for every pair of unequal classes [DER-39]. Congruence completion is initial among arrows into congruent systems, and a reflecting completion of a noncongruent system does not exist [DER-40]. Termination and local confluence give confluence, and under confluence two states are equivalent exactly when their normal forms coincide [DER-89]. Soundness transports along every history of representations, and coverage is the separate condition under which absence reflects back [DER-41].

In each of these the test is met in one of its two forms. Either sameness is decided, by a distinguishing word or a normal form, or the price is named: the supplied hypotheses of termination and confluence [DER-89], forward coverage [DER-41], occurrence alignment [DER-158], a complete enumeration of states [DER-163], fibre constancy [DER-118, TFQ-0324].

Admitted are the carrier of each presentation and its observer, which every node takes as given under the host and model admissions [OWE-01, OWE-03, OWE-04], and the completions and limits: infinite projective and continuum completion [OWE-10], the selection and retopologization of integer threads [OWE-47], the circle and its Haar integral [OWE-48], and a scalar ring with a compatible tower of primitive dyadic roots [OWE-49]. All four are open obligations. What they would buy is the right to speak of the limit object that the finite stages approximate. What the derived nodes show in the meantime is that the finite tower does not single out the integers among its dual threads [DER-177], and that compatible solvability at every stage does not give an integer solution [DER-163].

A shared presentation/compression/emission definition and adapters now connect the declared routes [DER-600]. For finite presentations with n and m states, a supplied finite exhaustive context list and decidable readout equality, the product-table procedure decides the stated sameness relation. The proved formulas price abstract readout comparisons and supplied lookup budgets; they are not Lean runtime theorems. Its Rust mirror agrees with brute-force word comparison on 37,380 declared presentation/start cases: (n,m)=(1,1),(1,2),(2,2) over two contexts, and (3,2) over one context, with Boolean readouts. The rung is met for this finite class; infinite presentations and the admitted completion/limit bridges remain outside that result [OWE-10]. The active claim [TFQ-0571] uses supplied natural-number dimension and rank hypotheses, with attainment assumed for its observer formula. The supported observer expression uses dim(R intersect B_1), not the historical unsupported dim(R + B_1) expression; optimal completion existence is not proved.

### Toward the next rung

The next rung now carries record-level isomorphism laws and quotient identification [DER-700, DER-701]. Its status is partly met. The natural-section criterion remains a pair fixed by every closed walk, not trivial holonomy [DER-132], and the univalent-host track remains open [OWE-350].

What this rung hands upward is modest and definite. It hands up universal properties that pin a quotient or a completion down to unique comparison [DER-39, DER-40], a computational criterion for sameness under supplied hypotheses [DER-89], a separation of soundness from coverage that any notion of transport will have to respect [DER-41], and a list of places where sameness could not be had without extra data: a section, an alignment, a complete list, a chosen subgroup, a chosen topology. The next rung will have to say which of those data an identification of presentations is allowed to carry.

<a id="chapter-6"></a>

## 6. Identity of presentations

*Two descriptions may be carried onto one another; whether they may then be called one is a further question, and here it is still open.*

### Where we stand

The rung below ended with presentations: a carrier, an observer on it, and a quotient that keeps exactly what the observer can tell apart. Its nodes decide sameness inside one presentation, by a coarsest behavioural quotient [DER-39] and by transport along a faithful representation [DER-41]. This rung asks the next question. Given two presentations and an invertible map between them, what is carried across, what is not, and may the two be treated as the same thing?

The rung studies isomorphism, transport, natural sections, holonomy and gluing. Its integrated status is partly met: record laws and quotient identification are now carried, with the rigid-host condition and the univalent-host question kept distinct [DER-700, DER-701, OWE-350].

Almost everything below is a formal distinction or a structural obstruction in a supplied finite model, verified in Lean 4 core with accompanying finite checks. The nodes say so themselves, and several add "no physical reading". Words such as gauge, flux, plaquette and intensity appear because the nodes use them as names for finite algebraic objects; none of them is a claim about a physical system.

### Isomorphisms and the readings they carry

The first thing an isomorphism of presentations must do is carry the readings. Three nodes establish this for the regimes of the lower rungs.

On the four-tuple regime `Regime4`, the relation `Iso4` is symmetric and transitive, and the two basic readings, `collapsed4` and `separable4`, transport along any `Iso4` in both directions on admitted data [DER-105]. They are also preserved under a bijective renaming of data that keeps the admitted range, under a bijective renaming of forms, and under the two combined [DER-105]. The node is careful about what each statement needs. Bijectivity is needed (`non_injective_does_not_transport`). Ordered requirements are needed for a regime to be `Iso4` to its own relabelling, yet collapse transport does not need them (`collapse_transport_without_ordered_reqs`). And one thing does not transport at all: the collapse relation is carried by a renaming, but the selection of the index-least collapsed pair does not commute with it (`least_pair_selection_not_congruent`) [DER-105]. A relation can be invariant while a choice made from it is not. That distinction returns throughout this rung.

On the richer carrier `RungRegime`, an isomorphism `Iso r s` consists of datum and form maps with explicit inverses on the admitted ranges, keeping arity and carrying instances, rules and sorted requirement pairs forward and backward [DER-106]. `Iso.refl` (for ordered requirement pairs), `Iso.symm` and `Iso.trans` make it an equivalence (`iso_equivalence`). Every `Iso` keeps the datum count and the form count with no hypothesis on either regime; on clean regimes it yields equal component counts; and well-formed contexts, derivability, separability and collapse transport in both directions on admitted data [DER-106]. Demands transport under a uniform stake, and the first counts of class-matched histories then agree (`matched_first_counts_equal`). The node states its minima as first counts with their terms: for `swap_histories_first_count` the task is to reach a regime carrying a demand under `allApartStake`, the comparison class is the prefixes of two named histories from the genesis regime of length at most 5, the cost measure is prefix length, and the value is 2. Under a non-uniform stake two class-matched histories have first counts 6 and 5 (`first_count_needs_uniform`), so uniformity is used [DER-106]. Whether it is necessary is a separate debt: it is not known whether two-way demand transport along every rung isomorphism forces a uniform stake, or whether a strictly weaker condition suffices [OWE-39]. The node also records, among its admissions, that the `Iso` is a supplied datum: no `Iso` is constructed from two regimes [DER-106].

The third node lifts this to the stake rules. Orbit membership (some automorphism of $r$ sends $i$ to $j$) and requirement membership of a sorted pair are carried forward and back along every `Iso` at admitted data. A reading is a pair of predicates (apart, same); it is *Carried* when both are invariant under every `Iso` at admitted data. The readings E1, E3, E4 and E8 are Carried, a reading is carried iff its flip is, and the demands of a carried reading are carried [DER-135]. At the regime of two data and nothing else, the swap is an automorphism and the pair $(0,1)$ is collapsed, so E4 demands there and E3 does not [DER-135]. The node limits itself explicitly: it states invariance of the Lean-side readings, E6 has no reading and no result, and the five other menu rules have no reading there. That gap is an owed node: readings for E2, E5, E6, E7 and E9, each the one the source rule defines, with a carried-under-`Iso` theorem or a carried countermodel; until then no invariance of those five rules may be cited as derived [OWE-23].

Automorphisms, the isomorphisms of a regime with itself, change as a regime grows. Admitting a datum or a form loses none, under the node's hypotheses that the indices already listed in the regime are admitted: every automorphism has an agreeing extension that fixes the new index. For a new instance, rule or requirement with admitted form and arguments, an automorphism survives exactly when it fixes the new element (`inst_meet`, `rule_meet`, `req_meet`), and six witnesses show that for each adding kind symmetry can be both lost and gained [DER-141]. No count of automorphisms is stated, and composition along a history is left open [DER-141].

### Symmetry leaves no preferred point

Why should identity of presentations be delicate at all? One answer is in a short obstruction: the action of $\mathrm{Sym}(n)$ on $n$ distinct items has no fully invariant point, so an equivariant selection is obstructed without symmetry breaking [TFQ-0540]. Whatever is chosen from a symmetric presentation is moved by some symmetry.

Groupoid coordinates make the same point quantitatively. In a groupoid, being joined by an arrow is an equivalence relation. Given connectors $p_x : R \to x$ and $p_y : R \to y$ as data, the maps

$$\mathrm{coordinate}(f) = (p_x \,;\, f) \,;\, p_y^{-1}, \qquad \mathrm{reconstruct}(h) = (p_x^{-1} \,;\, h) \,;\, p_y$$

are mutually inverse, so $\mathrm{Hom}(x,y)$ is in bijection with $\mathrm{Aut}(R)$, computably; coordinates send identities to the identity, composites to products in the same order, and inverses to inverses; changing connectors translates coordinates on the left and right [DER-256]. With connectors from $R$ to every object, the groupoid is connected-thin (exactly one arrow between any two objects) iff $\mathrm{Aut}(R)$ is a subsingleton [DER-256]. So the ways of identifying two connected objects are as many as the symmetries of one of them, and they are unique only when there are no symmetries. The fixtures show both cases: a two-object groupoid with $|\mathrm{Hom}(0,1)| = |\mathrm{Aut}(0)| = 6$, and the action groupoid of $C_2$ on Bool, which is connected-thin and whose every arrow $x 	o y$ is the displacement `c2Displacement x y` of an earlier rung [DER-256]. Connectors cannot be dropped: two objects with identities only have trivial $\mathrm{Aut}(0)$ and are not connected-thin [DER-256].

The marked-neighbourhood graph gives a third form. A graph is a symmetric Boolean adjacency table on $\mathrm{Fin}\ n$ with a false diagonal; two vertices are *told apart at $m$* when no marked isomorphism exists between their $m$-step neighbourhoods. If every two distinct vertices are told apart at some $m$, the only symmetry is the identity, with no connectedness assumed; in a connected graph whose only symmetry is the identity, every two distinct vertices are told apart; so for connected graphs the two are equivalent (`leibnizian_iff_asymmetric`) [DER-332]. The node's one minimum is the relative indifference $K_{ij}$: the task is to tell vertex $i$ from vertex $j$, the comparison class is all marked isomorphisms between their $m$-step neighbourhoods, and the cost measure is the least $m$ at which none exists. It is at least 1. With every pair told apart on at least two vertices, each vertex has an absolute indifference $R_i$, and

$$\sum_i \frac{1}{R_i} \le n$$

[DER-332]. On the path $0 - 1 - 2$ the ends are exchanged by a symmetry, are never told apart, and have no absolute indifference [DER-332].

This node carries five debts, and they bound what may be said. Its definitions follow a paraphrase of the cited source, not the text word for word [OWE-111]. The bound $K_{ij} \le n-1$ and any decision procedure cheaper than a search of $n^n$ maps are not established [OWE-112]. The equivalence for graphs that are not connected is a proposed proof, not a Lean result, though the finite check finds no counterexample on up to 6 vertices [OWE-113]. No statement relates "told apart" to the behavioural quotient of the previous rung [OWE-114]. Nothing is established about the variety for large $n$, a maximising graph, or an action built from it [OWE-115].

### Natural sections: one object

A section is a choice; a natural section is a choice that every declared isomorphism respects. The founding statement of the rung is the fixed-pair criterion. For an observer `obs` on a carrier $\alpha$ and an endomorphism $\sigma$, a natural section $\mathrm{sec} : \mathrm{Unit} \to \alpha \times \alpha$ of admissible pairs exists iff $\sigma$ fixes both components of an admissible pair (`natural_section_exists_iff_fixed_pair`) [DER-15]. On Bool with the identity observer and $\sigma$ the counterpart map, the raw admissible selection $(\mathrm{false}, \mathrm{true})$ exists while naturality is obstructed (`selection_is_possible_naturality_is_not`). On $\mathrm{Fin}\ 3$ a single fixed carrier point under a swap is insufficient: a pair must be fixed, not a point [DER-15].

The same node gives the first gluing picture. On a three-locus Bool triangle, untwisted transports glue uniquely, while twisted transports are pairwise solvable with no global section; and faithful network descent forces trivial loop holonomy [DER-15]. Local agreement on each edge does not decide global existence.

The presentation-family base makes this general. A presentation isomorphism `PresIso` comes with `refl`, `symm` and `trans`; `mapPair` is its action on non-zero pairs; a flat `Family` declares arrows, with sections `Sec` and the predicate `IsNatural` [DER-130]. Closing a family under formal inverses and composites changes nothing about naturality: a section is natural for the closure of $D$ iff natural for $D$, a natural section exists for $D$ iff for its closure, and closing twice adds nothing [DER-130]. Bool with negation has no natural section before or after closing; the identity family has one before and after. The node then states its own limit in one sentence that matters for the verdict of this rung: *the laws are on `mapPair` only, not on equality of `PresIso` records* [DER-130].

A flat family embeds into a heterogeneous one, whose $\mathrm{Hom}(a,b)$ is the subtype of arrows from $a$ to $b$, and the same section is natural for one iff for the other, so natural-section existence is preserved both ways (`natural_section_iff_embed`) [DER-131]. At one object a natural section of the embedding exists iff the arrows fix an admissible pair. The bridge back to the fixed-pair criterion of DER-15, which is stated over a plain observer map on a bare carrier, is not carried [DER-131].

### Many objects: walks, generators, closed walks

Over an arbitrary declared heterogeneous family, walks of declared arrows taken forwards or backwards transport admissible pairs, the reverse walk undoes the transport both ways, and a natural section is carried to itself along every walk [DER-132]. Two criteria follow. For a forest given as data (no tree, acyclicity or spanning property required or encoded), a natural section exists iff some choice of pairs satisfies the generator condition for every declared arrow (`section_iff_generators`). When the roots are constant along arrows, a natural section exists iff some choice of pairs at the roots is fixed by every closed walk at its root (`section_iff_loops_fixed`) [DER-132]. The one-object family is the trivial-forest case and recovers the fixed-pair criterion in the node's own carriers; no bridge theorem to the module of DER-15 is stated [DER-132].

It is worth being exact about what "holonomy" means in this criterion, because the node is. The condition is that the closed walks *fix a pair*, not that they act trivially. At four labels the square-plus-edge closed walk moves the pair $(0,1)$, yet the constant pair $(2,3)$ is natural (`loop_moves_pair_yet_section`); at three labels a square's closed walk is an even 3-cycle fixing no index and there is no natural section (`even_loop_no_fixed_pair`). So parity of the holonomy and triviality of the holonomy are each not the criterion [DER-132]. Trivial holonomy is not necessary for a natural section. The current spine uses this fixed-pair criterion; the earlier trivial-holonomy shorthand is retained only as a historical discrepancy.

The hop fixtures show the shape of the obstruction: for hard-core particles on four sites with a flip map, the chain has a natural constant section for every flip map, while the square and the star have none when the flip map moves every pair [DER-132]. Pointwise re-presentation does not change whether a natural section exists (`section_iff_represent`). The sharper covariance law is that under a change of labels $g$ at every object, the re-presented transport of a pair along a walk is

$$g_{\text{first}}^{-1} \;\text{then the transport}\; \text{then}\; g_{\text{last}},$$

and a pair is fixed by every closed walk at $a$ exactly when its image under $g_a$ is fixed by every closed walk of the re-presented family [DER-198]. A change at one end only is refused on a three-label triangle fixture: the open walk still satisfies the covariance equation, yet no change at every corner whose maps meet the left-inverse law realises it, because the closed walk would intertwine an involution with a fixed-point-free 3-cycle. The node calls this a fixture, not a general result [DER-198].

A bounded census supports the two criteria as a finite computation: over 665064 assignments of permutations to the arrows of small chains, a triangle, a square, a star and a ladder, an exhaustive section search and the holonomy criterion agree with 0 disagreements, and all 23816 chain assignments admit a section [DER-169]. The node warns that a pass shows nothing about the criterion without the constant-roots hypothesis or for larger graphs.

For arbitrary roots, loop-fixed assignments at the roots and at all objects are equivalent. With a representative and routes in each component, loop-fixed values extend uniquely. The unrestricted gluing principle implies weak excluded middle [DER-361, OWE-28]. The crossing from a Boolean observer to a `Fin 2` observer has a natural section when the single supplied isomorphism is the only arrow. A second, flipped crossing rules that out [DER-360, OWE-29].

### Flux, faces and the price of repair

When the transports are elements of a group, the criterion becomes a statement about flux. Over a group structure with no commutativity field, the chord square (four vertices, five edges, two declared faces) has outer flux equal to the face-1 flux followed by the face-2 flux, and a natural section exists iff both face fluxes are the identity (`section_iff_faces_flat`) [DER-133]. The outer flux alone does not suffice: for every $\Phi$ different from the identity there is an assignment with identity outer flux and no section (`outer_zero_but_obstructed`). The node then prices the failure. The task is to make the phase assignment a coboundary by changing edge values within its gauge class; the comparison class is the gauge repairs $w - d_0\theta$ of the fixed five-edge chord square; the cost measure is support mass, the number of edges whose residual is not the identity. Mass 0 is possible iff a section exists; mass at most 1 iff $f_1 = 0$ or $f_2 = 0$ or $f_2 = -f_1$; mass at most 2 always; and $\mathbb{Z}_3$ fixtures attain exactly 0, 1 and 2 [DER-133]. A census over $\mathbb{Z}_N$ for $N \le 4$ agrees with the two-face test and with the closed price rule with 0 disagreements; there the comparison class is all assignments on the same five arrows and the cost is the number of arrows changed. The outer-cycle-only criterion is wrong on 8, 54 and 192 assignments [DER-170].

On a torus $\mathrm{Fin}\ L \times \mathrm{Fin}\ M$ with $L, M > 0$, the same group record gives the plaquette laws: reversal inverts a plaquette's product, a basepoint shift conjugates it, and a gauge conjugates each plaquette and keeps flatness. For the seam connection carrying $a$ and $b$, the corner plaquette is $b\,a\,b^{-1}a^{-1}$, the connection is flat exactly when $ab = ba$, and it is gauge-trivial exactly when $a = b = e$ [DER-197]. Every homomorphism into a commutative group record returns the identity on every seam plaquette, so no such readout decides flatness of the $S_3$ seam corner (`abelian_readout_not_decides_s3`). The node claims no minimum; it calls this an unsoundness result for the task of testing flatness over that comparison class of readouts [DER-197].

Three smaller results belong to the same picture. Marked gauge transformations over rooted spanning trees annihilate tree-edge potentials while preserving fundamental cycle holonomies and identifying marked balance records [DER-64], with the cyclic diagnostic recorded in the canonical chapter node [TFQ-0633]. Coboundary holonomies on closed loops are trivial by telescoping [TFQ-0699]. And tolerance does not rescue an edge-by-edge test: if every edge is green, $|\varepsilon_e| \le \tau_e$, then $|H| \le \sum_e \tau_e$, the bound is attained, and for $k \ge 1$ edges and $0 < m \le \tau$ the field $\varepsilon = \mathrm{sign}\cdot m$ is green on every edge with $|H| = k\,m \ne 0$ (`local_green_global_red`) [DER-121]. No minimum is claimed there.

One level up, coherence itself can be obstructed. Over $\mathbb{Z}/2$ with trivial action, the three-table $a(x,y,z) = xyz$ satisfies the five-term coherence at all 16 quadruples and is the coboundary of no two-table; every coherent table is a coboundary or differs from $xyz$ by a coboundary [DER-206]. An associator that is coherent but not trivial is the kind of datum a full account of identity between presentations would have to carry (reading, no node).

### Hidden sheets and relative phase

Holonomy may live in a fibre the observer does not see. For any lift $\mathrm{step} : \mathrm{Bool} \times \mathrm{Bool} \to \mathrm{Bool} \times \mathrm{Bool}$ whose first coordinate follows the counterpart map, two steps restore the visible coordinate, and the two-step map at every state either fixes it or flips the hidden sheet. Hence the step has period 2 everywhere iff its two-step sheet holonomy is trivial everywhere, and exact period 4 everywhere iff the holonomy flips the sheet everywhere [DER-25]. The canonical sheet-coupled lift is equivariantly isomorphic to $(\mathrm{Fin}\ 4, \mathrm{step4}, \mathrm{proj2})$. The same node finds $n = 3$ to be the least slot count of a binary stick carrier on which one-stick configurations show both mirror collapse and positive reflection residual: at $n = 1$ there is no mirror collapse, and at $n = 2$ there is collapse but zero reflection residual on all one-stick pairs [DER-25].

What is not derived is which lift occurs. The ten-slot reflection residual and the four-step phase lift are conditional results (status DERIVED_CONDITIONALLY): a trivial two-step lift also intertwines the counterpart map (`trivial_two_step_lift_also_intertwines`), so the choice of non-trivial sheet-flip holonomy, and of carrier size 10 over the minimal 3, lean on an owed node [DER-22]. That node records that all 16 base-intertwining lifts produce identical visible base projections at every horizon; the hidden-fibre irreflexivity and the disjoint three-probe allocation that would select the sheet flip and the size 10 remain owed [OWE-08]. Two presentations with the same visible behaviour and different hidden holonomy are exactly the case an identity principle must rule on (reading, no node).

Relative phase gives a worked example of data that factor through holonomy. For two Gaussian-integer amplitudes, the weights do not determine the mix readout, weights and mix do not determine the quadrature readout, and the three readouts together decode the relative data [DER-173]. For three parallel edges with phases in sixths of a turn, the task is to minimise the sum of absolute residuals, the comparison class is every integer potential difference and every lift of each phase by a multiple of 6, and the cost measure is the unweighted sum; the triples $(0,0,2)$ and $(0,1,2)$ both have minimum 2, with intensities 3 and 4 [DER-173]. The second slice builds the common space: at order 6 the minimum cost and the intensity both factor through the relative holonomy in $\mathrm{Fin}\ 6 \times \mathrm{Fin}\ 6$, the general minimum at order $N$ is $N$ minus the largest cyclic gap, and no decoder exists from the minimum cost to the intensity. At order 6 the cost is a function of the intensity; at order 24 it is not [DER-195]. Both nodes take as an imported reading, not derived, that amplitudes of alternatives add and that a readout is a squared modulus.

### Gluing and descent

Identity across presentations has a local-to-global side. A target function factors through a quotient map iff it is constant on presentation fibres [TFQ-0593]. A decoder exists iff the report is fibre-constant and is then unique, and in the node's Lean file compatible local sections on a cover, given a cover-index selector, glue to exactly one function (`glue_exists_unique`) [TFQ-0660]. The cover sheaf condition is equivalent to existence plus separation of glued sections; with an explicit owner selector, compatible local sections have a pointwise union that is the unique glued report; a constrained target family admits a glue exactly when that union is admissible; and a Bool countermodel has compatible sections with no admissible global glue, so compatibility does not force admissibility [DER-43, TFQ-0678].

Obstructions of the triangle kind recur. On a three-window cover, presentation descent exhibits a frustrated parity obstruction when overlap cycles sum to odd parity [TFQ-0588]. In the other direction, every covering-edge assignment extends to a unique strict functorial completion on saturated chains [TFQ-0601]. Guarded chain transport is recorded by its additive vector cancellation relations [TFQ-0639].

Gluing can also be measured after the fact. For a triple of Boolean verdicts $(e_1, e_2, e_g)$ with defect $\delta = e_g - e_1 e_2$, $\delta \in \{-1, 0, 1\}$ and exactly one of three defect classes holds; on a list, global passes minus local passes equals the defect sum [DER-162]. The node's minimum: the task is to key the (local, global) classes exactly, the comparison class is keys into Bool, $\mathrm{Fin}\ 3$ and $\mathrm{Fin}\ 4$, the cost measure is the number of key values; 2 do not suffice, 3 do not suffice, 4 do [DER-162]. The node gives this no organisational reading.

The exact five-trace fixture in LGGR Volume I B2 is carried with its original Lean count proofs [DER-365] and checked adapters [DER-364]. Its ordered rows include two separate occurrences of (1,1,0). They give local and global pass rates 3/5 and 1/5, mean defect -2/5, and NGD 2/5. An independent Rust contingency-table calculation agrees with executable Lean output. These are fixed-sample fractions, not empirical estimates. Every reused source proof and adapter, including the canonical rational fractions, has an empty axiom set. See [the derivation and custody evidence](../dag/derivations/09_information/der_364_lggr_i_b2_five_trace.md). The rest of Volume I and every LGGR file remain in place.

### Histories that commute

A last group concerns identity of histories: when two orders of the same events present the same outcome. Guarded history coherence holds across parallel path comparisons, with exact boundary annihilation on coherent 2-cells and a positive defect lower bound whenever parallel guarded histories disagree on a declared cochain functional [DER-42]; its swap invariance is the canonical chapter node [TFQ-0640]. For supplied read and write footprints that are disjoint in the Bernstein sense, respected by the operations, the two operations commute, and this discharges the commutation hypothesis of the guarded swap. Yet on a two-point system two schedules reach the same datum and record different tapes (`square_on_the_outcome`, `square_fails_on_the_tape`) [DER-128]. Sameness of outcome is not sameness of record.

In the guarded 3-cube all six paths commute, and puncturing a 2-face breaks coherence [TFQ-0568]. Star-shaped guarded swap complexes have trivial 1-holonomy, and puncturing the centre generates an obstruction [TFQ-0572]. The exact 5-gate guard topology and the one-bit retention automaton fix the positive-cost boundaries of commutation [DER-57], with prefix safety recorded separately [TFQ-0641]. Finally, in a simplified horizon model guarded refinement commutes with projection at zero admission and retention cost; this is a conditional result (DERIVED_CONDITIONALLY) because the alignment for non-singleton multi-locus views is owed to a node of another chapter, OWE-12, as the statement itself says [DER-12]. Multi-step trace replay commutation and the exact singleton-view guard equivalence narrow that debt without closing it [DER-28].

### What is forced, what is admitted, what is missing

**Forced, given the admissions.** A natural section exists iff an admissible pair is fixed: at one object by the endomorphism [DER-15], and over declared many-object families by the generators of a forest or, with constant roots, by every closed walk at each root [DER-132]. Readings are invariant under isomorphism: collapse and separability on `Regime4` [DER-105], counts, derivability, separability, collapse and uniform-stake demand on `RungRegime` [DER-106], and the readings E1, E3, E4, E8 [DER-135]. Hom-sets of a connected groupoid are coordinatised by the automorphisms of a root, uniquely iff those are trivial [DER-256].

The models take per-arrow isomorphisms, declared families, forests and connectors as data [DER-106, DER-132, DER-256]. Heterogeneous closure preserves naturality. Equations between parallel walks descend when their isomorphism records agree, and the related closure preserves the same natural sections [DER-360, OWE-31, OWE-32]. Free closure preserves all closed-walk actions on pairs. One action can become a single endomorphism after closure through the composition of two crossings [DER-360, OWE-33].

The record-level associativity, unit and inverse laws of PresIso, and the failure of the pair map to determine its record, are now carried [DER-700]. Isomorphic presentations are identified in the quotient, while the untruncated form using Lean equality holds exactly at rigid presentations [DER-701]. Nontrivial automorphisms exhibit a limit of that host identity type; they are not a general obstruction for the Codex. A host with univalent identity types remains an explicitly open track [OWE-350]. The record laws discharge the historical obligation [OWE-30]. With Stage 3 below, R6 is met for the declared finite class.

The off-image example gives two PresIso records with the same pair map but different forward maps [DER-700]. The Bool xor automorphism supplies the stated limit of Lean equality [DER-701]. Neither is a general obstruction to identifying presentations in another host; that is the open track [OWE-350].

Stage 3 lifts R6 to a witnessed 2-groupoid on bundled presentations (`WPath A B := PresIso A.obs B.obs`, `WPath2 K L`) with vertical/horizontal composition, interchange, 0-truncated hom spaces `WPath2 K L <-> K = L`, and distinct 1-loops on `xorPres` and `offImagePres` (retiring `presentation_record_equality_terms` on `OWE-30` as `DISCHARGED_BY`) [DER-14300, OWE-30]; establishes functorial heterogeneous carrier, readout, and `NonZeroPair` transport across distinct carrier types (retiring `heterogeneous_crossing_carrier_terms` on `OWE-29` as `DISCHARGED_BY`) and equates finite self-path invariance with `OmegaCodex.Reasoning.ReportDescent.Descends` on an automorphism-orbit report [DER-14301, OWE-29, DER-13002]; and establishes untruncated witnessed-path univalence `Bij (WPath A B) (PresIso A.obs B.obs)` at zero extra host-term cost alongside `HostEqUnivalentAt A A <-> IsSetPres A` (retiring `univalent_identity_host_terms` on `OWE-350` as `NEEDED` specifically for built-in host `Eq`, with nothing landed on the Cubical Agda comparison track) and exhaustive finite `|Aut(P)|` censuses across 334,349 `DiffObs` presentations and 26,122 unary `OmegaCodex.Presentation` instances, advancing R6 to `MET_FOR_FINITE` [DER-14302, OWE-350]. [Derivation](../dag/derivations/08_spine/der_14300_witnessed_identity_stage3.md).

Stage 4 extends R6 to finite higher categories: `Coherent2Groupoid` yields general Eckmann-Hilton 2-loop agreement and commutativity (instantiated on non-0-truncated `Int` 2-loops alongside an `S_3` interchange refutation) while ungraded presentations `(Pres, WPath, WPath2)` carry strict `refl2` Mac Lane pentagon and triangle coherence verified across 9,984,502 composable 4-tuples on 88,154 `DiffObs` and 26,122 unary presentations [DER-14400]; heterogeneous `HFamily` diagrams lift to syntactic path 2-groupoids with `RespectsEquations <-> WPath2` soundness and full section and closed-walk loop-action preservation across `freeClosure` and `relatedClosure` (retiring `family_arrow_relations_terms` on `OWE-31` and `heterogeneous_family_closure_terms` on `OWE-32` as `DISCHARGED_BY`) [DER-14401, DER-360, OWE-31, OWE-32]; and on the `Bool`-graded monoidal presentation family over `xorPres`, exhaustive census over all 256 3-tables and 16 rebracketings yields 8 `PentagonXor` tables (4 coboundaries + 4 non-coboundaries), 16 `TriangleXor` tables, and 2 coherent normalized tables `{strictAssociator, xyzAssociator}`, where `DER-206`'s `xyz` satisfies both pentagon and triangle while no permitted rebracketing strictifies `xyz` and replacing it with any strictifiable table changes `monoidalParityReadout` [DER-14402, DER-206]. [Derivation](../dag/derivations/08_spine/der_14400_higher_categories_stage4.md).

Stage 5 unifies local-section / global-obstruction reasoning across R6, R4, and B-GEO: `LocalGlobalSystem` and `CompleteLocalGlobalSystem` instantiate report-closure residue pairs [DER-13004], `Z/2` Cech contextuality classes and dual parity certificates [DER-116, DER-14501], and closed-walk `NonZeroPair` holonomy [DER-361], constructively discharging `obstruction_witness_under_closure_terms` across `D`, `freeClosure D`, and `relatedClosure D E sound` (`DISCHARGED_BY DER-14502`) while establishing `(forall p : Prop, LocalLoopPairs (SignPropFamily p) -> exists s, HIsNatural (SignPropFamily p) s) <-> WLEM` (`PRICED (WLEM / DER-14502)` on `OWE-28`) alongside the 5-element `Fork5` Heyting countermodel [DER-14502, OWE-33, OWE-28]. [Derivation](../dag/derivations/08_spine/der_14500_cohomology_stage5.md).

### Toward the next rung

The next rung asks whether the Omega engine builds from the Codex alone. It now has an external certificate checker and a word encoding [DER-702, DER-703], using the shared presentation and record results below it [DER-600, DER-700]. Self-hosting remains open [IMG-10].

For locally distinct incidences, the minimum occupant budget is the colouring
budget of the quotient incompatibility graph whenever a finite colouring exists.
For a rooted connected parity graph with decidable odd reachability, two occupants
suffice exactly when every closed walk has even parity [DER-346]. In the other direction, every graph gives an incidence system with the same colourability for each budget of at least two. A clique on n vertices forces n occupants in its encoding [DER-362].

<a id="chapter-7"></a>

## 7. Own language

*A system that can write down its own rules has still to be read by someone, and here the reader is a guest from outside.*

### Where we are

Six rungs lie below. The sixth now carries record-level isomorphism laws and quotient identification, together with the rigid-presentation condition for its Lean-equality statement [DER-700, DER-701]. Its natural-section criterion is an admissible pair fixed by every closed walk, not trivial holonomy [DER-15, DER-132], and the univalent-host question remains open [OWE-350]. The seventh asks whether the structure can state its syntax, run its rewriting, check its proofs and compile itself.

The spine gives this rung one exit test: *the Omega engine builds from the Codex alone.* The verdict is recorded as not met, and this chapter does not soften it. Every theorem cited below is checked by Lean 4, and the dependent type theory of Lean is a supplied host that is not derived from the first mark [OWE-01]. The self-hosting syntax, type checker and reflective stage compiler that would replace that host exist only as a plan [IMG-10].

What the rung does hold falls into two groups. The first is internal metatheory: a small kernel whose step function is described by a six-bit descriptor and recovered by an interpreter, together with diagonal arguments that say what no such description can exhaust [DER-16, DER-17, DER-108, DER-142, DER-143]. The second is computation in the ordinary sense: word rewriting over admitted marks, Turing machines simulated by rewriting in both directions, a diagonal halting obstruction, and polynomial-time classes over a declared cost model [DER-182, DER-186, DER-187, DER-188, DER-191]. Around these sit four finite combinatorial results that the atlas reads against complexity theory [DER-192, DER-193, DER-210, DER-211] and fifteen debts.

A word on kinds. The repository keeps four things apart: a formal distinction, a structural obstruction, an operational specification, and a performed witnessing. The computation nodes name their own kind and I repeat it. The older metatheory nodes [DER-16, DER-17, DER-68, DER-92] carry no such label; I read them as formal statements about a supplied model (reading, no node). Nothing in this chapter is a performed witnessing, and nothing is a physical claim.

### A kernel that describes itself

The internal metatheory works on a model called `World`, driven by events through a step function, with a history replayed from a `genesis` world. Its first result concerns what an observer of the kernel needs to keep. A readout `supp`, the operational support, determines single-step and multi-step replay (`support_determines`, `support_determines_replay`) [DER-16].

Self-description enters through a descriptor. A value `kernelDesc`, six booleans, is executed by a family interpreter `interpStep`, and the result is exactly the sealed step function (`interp_describe`) [DER-16]. Six booleans give $2^6 = 64$ descriptors, listed completely in `allDescs`. Six behavioural probes are declared, one for each guard: `dedupAdmit`, `guardRequire`, `guardAccept`, `gateBudget`, `gateLicense`, `certRefusal`. Among the 64 descriptors, `kernelDesc` is the only one that passes all six (`d20_unique_compliant`), and each guard has its own countermodel that fails only its dedicated probe, so no guard is redundant among the six (`guard_independence_six_countermodels`) [DER-16].

The node is careful about what this uniqueness is, and the chapter must be too. It is uniqueness relative to the 64-descriptor six-probe class. It is not an initiality theorem. The node records that a legacy census over 1024 event grammars refutes initiality of the full controller, and that this larger class is not modelled here [DER-16]. The same node adds a conservativity statement: a kernel extended with panels, `CWorld`, retracts conservatively to `World` on base events (`extension_retract_to_U0`). The result leans on two admissions, the Lean host [OWE-01] and an inhabited off-diagonal pair of marks [OWE-02], and it descends from the two-position relation census [DER-02].

One channel of the kernel is examined on its own. The world carries a list `reqs` of requirement pairs, and the event `require i j` is its only guarded writer. Every other event leaves `reqs` unchanged; `require i j` appends $(i, j)$ exactly when the guard `reqOkB` holds and does nothing otherwise; and for every history $h$,

$$p \in (\mathrm{replay}\ h\ \mathrm{genesis}).\mathrm{reqs} \iff \text{a successful } \mathtt{require}\ p \text{ occurs in } h$$

(`replay_reqs_iff_successful_require`) [DER-92]. Fixtures show that out-of-range, duplicate and diagonal requires leave the list alone, and that the bare occurrence of a `require` in a history is not enough. The node states its own limits. It adapts a legacy result whose writer was a partial step into a total one, and it leaves open the instance channel, requirements read from instance-encoded data that never enter `World.reqs`. It also says that one audit suite hardcodes the expected equality as an assertion and is not evidence for the node [DER-92]. This result uses the step-and-history mechanism, which is itself an admitted way of growing past the two-element seal [OWE-04].

### The diagonal, three times sharpened

A system that interprets descriptors invites the question whether its codes exhaust its behaviours. The rung answers with one diagonal argument stated at three levels of strength.

The first statement lives in the kernel itself. Worlds that agree on operational support replay to identical support and identical violation and quiescence verdicts, while re-entry of a panel grows the represented view store by the size of the re-entered panel (`effectual_outside_dichotomy`); agreement of panel signatures is an equivalence relation (`panel_equiv`) [DER-17]. Then the diagonal: no internal evaluator $\mathrm{eval} : \mathrm{Code} \to \mathrm{Code} \to \mathrm{Bool}$ represents its own diagonal negation, and for any finite list of codes $cs$ and evaluator $ev$, the event `diagEvent cs ev` differs from every code in the list at the point (genesis, note 0) (`diagonal_non_exhaustion`, `tower_persists`). A typed refusal extension is supplied through `Option ConstitutionDesc` [DER-17]. The node then limits its own reach. The diagonal world changes only the `notes` field, which lies outside `supp`. So `tower_persists` exhibits a support-invisible difference, in the length of the notes, and not a semantic incompleteness of the operational support [DER-17].

The second statement isolates the mechanism. For any index type $I$, value type $V$, family $F : I \to I \to V$ and map $\mathrm{flip} : V \to V$, put

$$\mathrm{diagFlip}\ \mathrm{flip}\ F\ i \;=\; \mathrm{flip}\,(F\ i\ i).$$

If flip has no fixed point, the diagonal differs from every row (`diagFlip_ne_row`), hence no family $F$ is onto the functions $I \to V$ (`no_onto_family`) [DER-108]. This is a structural obstruction, and the node says so. Its instances are Bool with negation and $\mathrm{Fin}\ c$ for $c \ge 2$ with an explicit flip, and the earlier kernel theorem is re-derived as an instance of the generic lemma. The negative fixtures mark the boundary exactly: a one-point value type and $\mathrm{Fin}\ 1$ admit onto constant families, and the identity flip on Bool leaves a row equal to its diagonal. Still owed inside the node are a single common lemma covering two related forms and an instantiation at the binders of the primitive difference [DER-108].

The third statement repairs the weakness the first one confessed. The notes-only diagonal agrees in `supp` with the step at (genesis, note 0), so it says something about `step` alone (`diagEvent_supp_agrees_with_step`). A different world function, `opDiag`, differs *in support* from every coded evaluator, for every code list (`opDiag_escapes`, `tower_persists_operational`). The price is lawfulness: `opDiag` is not `Lawful` for any code list (`opDiag_not_lawful`). The clean form is a criterion. Some support-lawful function escapes a catalogue if and only if no code in the catalogue agrees with `step` in support everywhere (`lawful_escape_iff`), and one lawful code closes escape (`lawful_no_escape`) [DER-142]. The escape is therefore available only to the unlawful or against a catalogue with no lawful code. This too is a structural obstruction, with the chosen readout, carrier, evaluators and datum named as admissions in the module.

The last node in this line moves from functions to verdicts. At the point (genesis, `require 0 0`), the quiescence verdict of `interpStep c` reads the `guardRequire` bit of the code $c$. Hence for every step function some code disagrees with it on quiescence there, and every coded member is separated from its guard flip (`interp_not_step`, `coded_member_separated`) [DER-143]. A quiescence difference is a support difference, and an interpreter that is support-lawful keeps `guardRequire`. On reflective worlds $\mathrm{RWorld} = \mathrm{ConstitutionDesc} \times \mathrm{World}$, with two laws `Interprets` and `Quotes` taken as admitted definitions, any step satisfying both equals the reference step `rstep` pointwise, and as functions at the cost of function extensionality; `Quotes` is needed, since `Interprets` alone does not give uniqueness [DER-143].

The same node derives an apartness relation `VSep` on `Option ConstitutionDesc`. It is irreflexive, symmetric and cotransitive, and the uncoded value `none` is apart from every coded `some d`. Identifying `none` with a coded member is a fidelity obstruction relative to irreflexivity (`collapse_obstructed`). The countermodel keeps the claim honest: flipping `dedupAdmit` is never visible to the verdict, and separation needs a failing guard. A second part shows that the separation is not an artefact of ill-formed worlds: a world `accWorld` is well formed and reachable by the kernel in 5 events, and separation holds there with well-formed outcomes (`vsep_uncoded_wf`). No minimum is stated. The node lists what stays open: locatedness of `VSep`, evaluators of other types, and a denotational bridge [DER-143].

### What cannot be seen now can be reported later

A second strand concerns reports a system makes about its own state. A presentation with a blind spot forces any evaluator to be invariant on the pairs of states it does not distinguish (`presentation_blind_spot`) [TFQ-0591]. That is the obstruction side.

The constructive side is a set of ten theorems on partial readouts. Partial readout factorization is formalized through explicit `Option` sections, and self-referential state distinctions that are obstructed within the current observation frame become witnessable through a deferred linked report at the next step (`linked_report_available`, `successful_linked_report_exists_iff`, `later_collision_obstruction`) [DER-68]. The canonical chapter version states the availability of the linked report and the constancy of deterministic links on fibres, over declared finite carriers [TFQ-0647]. The bridge node uses an indexed family of contexts and a step history, both admitted mechanisms [OWE-04]. I read the pair as the rung's small answer to self-reference: a frame cannot report on itself at once, and the next step can (reading, no node). Both this strand and the diagonal one are named as starting points of the imagined self-hosting checker [IMG-10].

### Words over admitted marks

Computation on this rung starts from one definition. Given a declared rule relation $R$ on words over a type of marks, a step replaces an occurrence of a left side by its right side inside a context,

$$u \mathbin{+\!\!+} l \mathbin{+\!\!+} v \;\longrightarrow\; u \mathbin{+\!\!+} r \mathbin{+\!\!+} v \qquad \text{for } (l, r) \in R,$$

`Reach` is the reflexive transitive closure, `inRules` reads a finite rule list as a relation, and a word is `Irreducible` when no step applies. One step is a reach, reaches compose, a step can be put in front of a reach, and steps and reaches survive being placed in a context [DER-182]. This is an operational specification with no physical reading. The rule relation is an input of every statement, and the closure is the repository's own inductive type in place of a library one.

The larger word-rewriting node builds on it in four parts [DER-186]. First, separation of data by unary forms is decidable by an explicit search, and for every $n$ a canonical regime with $n$ data and $n-1$ unary forms is pairwise separated and is reached from the empty regime by an explicit history of length

$$n + 2(n-1),$$

namely $n$ datum admissions, $n-1$ form admissions and $n-1$ diagonal instances. A regime with no forms collapses every pair. The node declines to call $n-1$ a minimum: it is the cost of this construction.

Second, renaming. A letter map carries steps and reaches forward. For an injective map every step or reach from a renamed word is the image of one from the source. The constant map on Bool shows injectivity is needed. A context with exactly one hole is exactly a split $u, \square, v$, uniquely [DER-186].

Third, a decision procedure with an honest verdict. For $k$ listed letters, the words of length at most $L$ form an explicit list of length

$$\mathrm{powSum}\ k\ L \;=\; \sum_{i \le L} k^i,$$

so two letters and $L = 2$ give $1 + 2 + 4 = 7$ words (my arithmetic, as an illustration). Bounded reach is decided by an explicit Boolean search, correct both ways over a complete enumeration, with sufficiency by loop removal and a constructive pigeonhole. The verdict is three-valued. *Reachable* always gives a reach. *Unreachable* gives no reach at any length when the alphabet is complete. *Bound exceeded* means the start is longer than $L$ or comes with a witness: a bounded reach to a listed word and a step from it to a word longer than $L$. The fixture at $L = 1$ shows why the third value exists: with the single rule $[t,t] \to [f]$, the start $[t,t]$ reaches $[f]$, but not within the bound, and the verdict is bound exceeded, not unreachable [DER-186]. The structural obstruction in this node is that a regime reaching words of every length from its start is closed at no bound, and its verdict is never unreachable.

Fourth, supply. In the event semantics, $k$ datum admissions raise the data count by exactly $k$ and no event lowers it. For sequences with $s(n+1) = s(n) - d(n) + b(n)$ and $d(n) < b(n)$ one has $s(n) \ge s(0) + n$, but the births $b(n)$ are an input, and with $d = b = 0$ the bound fails [DER-186]. The recurrence states growth given births. It does not produce them.

### Machines as rewriting, and back

The next node shows that this word model carries Turing machines faithfully. It defines its own core machine model: a tape alphabet $\Gamma$ with a declared blank, states $\Lambda$, a machine $\Lambda \to \Gamma \to \mathrm{Option}(\Lambda \times \mathrm{Stmt})$ with statements write, move left and move right, and configurations made of a state, a head symbol and two lists of cells. Configurations are compared up to trailing blanks by a relation `CfgEq`, which is an equivalence, is respected by the machine step, and leaves halting invariant [DER-187].

Over the marks $\Gamma + \Lambda + \{\mathrm{lend}, \mathrm{rend}\}$, a configuration is written as the word

$$\mathrm{lend}\;\; \mathit{left}^{\mathrm{rev}}\;\; q\;\; a\;\; \mathit{right}\;\; \mathrm{rend},$$

and the rules are local:

$$q\,a \to q'\,b \ \ (\text{write}), \qquad q\,a\,c \to a\,q'\,c, \quad q\,a\,\mathrm{rend} \to a\,q'\,\square\,\mathrm{rend} \ \ (\text{right}),$$
$$c\,q\,a \to q'\,c\,a, \quad \mathrm{lend}\,q\,a \to \mathrm{lend}\,q'\,\square\,a \ \ (\text{left}),$$

with $\square$ the blank. The simulation holds in both directions. A machine step is one rewrite step from every representing word (`step_fwd`). Every rewrite step from a representing word is the machine step and lands on a word representing the next configuration (`step_bwd`). Rewriting is deterministic on configuration words, and a represented word is irreducible if and only if the machine has no transition. For the closures, the machine halts from $c$ if and only if some word reachable from a word representing $c$ is irreducible (`halts_iff`) [DER-187]. For explicit lists covering $\Gamma$ and $\Lambda$, a finite rule list is equivalent to the rules, and the mark list has exactly $|gs| + |qs| + 2$ entries. The node calls this an exact count of the declared mark type and claims no minimum.

Two small machines calibrate the result. The right-runner has one state over Bool and always moves right. From the blank tape it reaches a word of length $n + 4$ for every $n$, so no length bound holds on its reach set, and it never halts. As a positive control, `writeOne` halts from the blank tape and reaches an irreducible word. The countermodels show which hypotheses carry weight: the empty word is irreducible for the runner, which never halts, so `halts_iff` needs the representation hypothesis, and one word can represent two list configurations that differ by a blank, so uniqueness holds only up to `CfgEq` [DER-187]. This is an operational specification of a declared machine model, with no physical reading.

Here the first debt of the computation line appears. The right-runner needs a new blank at every step. The carried theorems need no supply, because Lean's inductive lists already contain words of every finite length; the statements are about that abstract word model. An inexhaustible supply of fresh marks is a host admission that attaches only to claims about realised machines, and the node that prices it records that the closed Genesis system saturates and that no derived node of this wave makes a realisation claim. No discharge is planned [OWE-56].

### The halting diagonal, relative to a class

The diagonal of the kernel returns at the level of programs, and this time the result is conditional. The node works with a declared program system: codes, inputs, a predicate $\mathrm{halts} : \mathrm{Code} \to \mathrm{Input} \to \mathrm{Prop}$, a coding `quote` of codes as inputs, and a declared class of allowed Boolean deciders. The diagonal premise `Realises` says that every allowed predicate on codes is a row $c \mapsto \mathrm{halts}\ e\ (\mathrm{quote}\ c)$ of some code $e$ [DER-188].

Under `Realises` and closure of the class under the flipped diagonal, no allowed pair decider is correct even on quoted codes, and this form is derived from the generic lemma of the previous section [DER-108]. Under `Realises` and closure under negation, no allowed decider decides self-halting $\mathrm{halts}\ e\ (\mathrm{quote}\ e)$ (`self_halting_no_allowed_decider`). Each premise is shown to be needed by a countermodel system, and the result is shown to be non-vacuous and class-relative at once: a two-code system has no constant decider of its self-halting, while the function $e \mapsto \lnot e$, outside the class, decides it [DER-188]. A transport theorem carries the obstruction along a map $m$ with $h\,x \iff \mathrm{valid}\,(m\,x)$, provided allowed deciders precomposed with $m$ stay allowed, and applied to rewriting it concerns `NFReach R w`, the existence of an irreducible word reachable from $w$.

The bridge to rewriting is where the condition sits. Under the owed admission `fixed_interpreter_in_rewriting_model`, `NFReach R` has no allowed decider (`nfReach_undecidable_of_fixed_interpreter`). The admission bundles `Realises`, negation closure, a simulation equivalence and closure of the word class under the start map. The node shows that the start-map and simulation parts are each needed, and it notes that the composition with the machine simulation of the previous section is not stated in the module and is left to integration [DER-188, DER-187]. This is a structural obstruction with no concrete machine model, and the node states that no minimum or lower bound is claimed.

Three debts follow. The fixed interpreter itself is owed: a single machine over one finite mark set that halts on an encoded program and input exactly when evaluation terminates. A legacy repository obtains it from a library's computability theory and compiler chain; none of that is core Lean, so the Codex does not carry it [OWE-55]. Even with the interpreter, its output form at the machine level is open: that the halted tape lets the value be read off, and not only that halting matches definedness [OWE-57]. And the passage from "no allowed decider" to "no computable decider" is a separate obligation, because a toy instance meets the abstract bundle with constant deciders while the predicate is decided outside that class [OWE-63]. Until both the interpreter and this bridge are met, the result is a class-relative obstruction and must not be quoted as unconditional undecidability [OWE-55, OWE-63].

### Budgets, P and NP over a declared cost model

The last main node is also conditional. A budget $f$ is polynomially bounded when

$$f(n) \le c\,(n+1)^k \quad \text{for some } c, k.$$

Such budgets are closed under sum, product and composition, and $2^n$ is not among them. The node is exact about that last statement: it is a growth comparison of pointwise values against every $c(n+1)^k$, and not a lower bound for any task [DER-191].

Over a declared cost model, with programs, a total run giving an output word and a step count, and laws for composition and size, P is the languages decided within $c(|w|+1)^k$ steps, and NP, for a pairing function, is the languages with $x \in L$ exactly when some $y$ with $|y| \le c(|x|+1)^k$ is accepted with $x$ by a P-verifier. The derived facts are the expected ones: polynomial time gives polynomial output size, composition stays polynomial, P and NP are closed under preimages along polynomial programs, P is contained in NP (`p_sub_np`), and membership transports along a polynomial round trip $g \circ f = \mathrm{id}$. The round trip is shown to be needed, as is the projection law for P in NP [DER-191].

The node then blocks the tempting reading. The proposition `PEqualsNP` is NP contained in P *within the declared model*. It holds in a degenerate model `fnModel` in which every decidable language is in P (`fnModel_PEqualsNP`). So it is not the Clay question, and no theorem here bears on that question [DER-191].

Two further pieces concern rewriting directly. For an abstract step system with at most $b$ successors, an accepting run of length at most $t$ exists if and only if some choice sequence of length at most $t$, replayed deterministically, accepts; this is choice replay only, with no time bound and no link to NP. And for a finite rule list, a certificate of (position, rule index) steps is accepted by a Boolean checker exactly when its replay goes from $a$ to $b$, with checker work bounded above. The node states the bound in the required form. Task: check a certificate of at most $t$ steps. Measure: per step, a scan of the current word, the rule sides and the rule list, plus one final comparison. Upper bound, with $c$ bounding the right sides and $L$ the left sides of the rules:

$$\mathrm{checkWork} \;\le\; (L + 3c + |RL| + 3)\,(|a| + |b| + t + 1)^2$$

(`checkWork_poly`) [DER-191]. Membership of bounded rewriting in NP is not stated.

The condition is the cost model. An instance of the laws for the Turing machines of this chapter is owed in three parts: a clocked or provably halting evaluator with step counts and a binary coding, machine programs for sequencing, pairing, projection and the guard with explicit polynomial bounds, and the instance itself [OWE-54]. Meeting it would still not identify these classes with the standard P and NP, since `fnModel` meets every law; that identification is a separate debt whose discharge must use properties of the Turing instance beyond the laws [OWE-62]. The P versus NP question for the Turing cost model is recorded as open, neither derived nor refuted, with no node depending on its answer and no discharge expected [OWE-51]. The Cook-Levin theorem, that SAT is NP-complete, is imported from the literature and not derived; the Codex needs it only to read its combinatorial results against NP-completeness, and none of those theorems depends on it [OWE-52].

### Four finite results read against complexity

Four nodes are finite combinatorics with decided fixtures and no running-time claim. On a graph, a $b$-bit tag differing across every edge exists if and only if a proper $2^b$-colouring exists; one-bit tags are decided by a gauge check through the signed-graph balance node [DER-155]; and for the all-negative signing, frustration equals $|E|$ minus the maximum cut (task: fewest negative edges after switching; comparison class: the $2^n$ switchings; cost: negative edges at unit weights) [DER-192]. That $q$-colouring for $q \ge 3$ and MAX-CUT are NP-complete is imported, not derived [OWE-53]. For a well-formed $\mathbb{F}_2$ polynomial $p$ with $m$ monomials on $n$ variables, a CNF on $n + 2m$ variables has one model over each zero of $p$ and none elsewhere, so $\sum_x (-1)^{p(x)} = 2\,\#\mathrm{models} - 2^n$, with no minimum claimed [DER-193]. If $k$ words are pairwise separated by suffixes for a language, every complete deterministic automaton recognising it has at least $k$ states (task: recognise a supplied language; comparison class: complete DFAs on $\mathrm{Fin}\ m$ or coded injectively into it; cost: number of states); this structural obstruction uses the behavioural quotient of an earlier rung [DER-210, DER-39]. Every oriented comparator network sorting all Boolean inputs contains each adjacent comparator, and five comparators are the minimum on four channels (task: sort every Boolean input on channels 0 to 3; comparison class: oriented comparator lists within range; cost: list length) [DER-211].

### Fixed-basis tensor fit and the cost of a presentation

For an admitted basis, a tensor fit quadratic in the weights becomes linear in the Gram matrix $G = ww^T$. Its squared residual is convex on the positive semidefinite cone; the rank bound is nonconvex when $1 \le C < B$. Exact Rust checks cover two rational instances and their refusal controls [DER-363]. The [worked example](../dag/derivations/07_computation/der_363/evidence/fixed_basis_fit_worked_example.md) gives written general identities, separate from the finite checks. No Lean proof is recorded. Reported local fits give upper bounds on the minimum residual, and no hardness reduction for the structured free-basis family is supplied.

The price of finding the admitted basis is unmeasured. Whether searching a specified family of presentations can reduce a specified task's complexity remains an open question requiring a problem, family, cost model and comparison class [OWE-119]. Neither node supplies evidence about P versus NP or changes OWE-51.

### Debts carried up from the regimes below

Five owed nodes ask for decisions and counts over the regimes and engines of earlier chapters. Owed are: a Boolean decision of a stake demand at a rung regime, decidability being an admitted hypothesis for now [OWE-21]; the converse of the unary separation check for well-formed regimes whose forms all have arity one [OWE-22]; equal length of any two representative lists of one regime, so that its class count is a number [OWE-27]; a behavioural simulation between the 144 engine declarations, defined through runs, with a decision whether the class has an initial member [OWE-24], only the absence of one under inclusion being carried [DER-74]; and a finer capability count separating two rules that read one observable with opposite label maps [OWE-25]. What is carried toward them sits in the transport, locality and representative-list nodes [DER-106, DER-135, DER-136, DER-137].

### What is forced, what is admitted, what is missing

*Forced, given the admissions.* Word rewriting has the expected algebra of steps, reaches and contexts [DER-182], and it simulates a declared Turing machine model step for step in both directions, with halting equal to reaching an irreducible word [DER-187]. A flip without fixed points defeats every enumeration by rows [DER-108], and under stated premises no allowed decider decides halting [DER-188]; that second result is conditional. A six-bit descriptor is interpreted to the exact step function and is unique in its 64-member class [DER-16]; that uniqueness is class-relative and not initiality.

*Admitted.* A fixed interpreter machine in the rewriting model is owed, and the halting obstruction leans on it [OWE-55]. Unbounded fresh marks are a host admission priced for any future claim about realised machines [OWE-56]. The Turing instance of the cost-model laws is owed, and the P and NP of this rung lean on it [OWE-54]. Around these stand the bridges to the standard notions [OWE-62, OWE-63], the open output form [OWE-57], the open question [OWE-51], two literature imports [OWE-52, OWE-53], and the five regime and engine debts [OWE-21, OWE-22, OWE-24, OWE-25, OWE-27]. Above all of them stands the host: the Lean statements use a supplied type theory [OWE-01], while the Rust-only fixture trusts its toolchain and exact-arithmetic dependencies [DER-363].

*Missing.* The Omega engine does not yet build from the Codex alone. The external Rust certificate checker and word encoding are present [DER-702, DER-703], with Lean soundness and completeness for the declared rewriting relation, and Stage 10 delivers the first derived slice motivating [IMG-10]: a fixed `57`-mark, `278`-rule Codex rewrite system `checkerRules` deciding `ReachCertificate.check` as `Reach` (`reachChecker_iff_check`, `exists_reachChecker_iff_reach`), paired with the held-out-hash-bound self-update adoption gate and unanchored diagonal negative [DER-14900, DER-14901]. Checkers for the other judgments, a checker of its own encoding, `OWE-63`/`OWE-24`/`OWE-25`, and a self-hosting compiler remain absent. The full internal syntax, type checker and reflective stage compiler remain planned [IMG-10]; the new reach-checker result does not establish that whole plan.

### Toward the next rung

There is no next rung. The ladder ends here with its top test unmet, and the honest shape of the climb is a verdict per rung, not a summit.

What remains in the Atlas lies off the ladder. The bands gather material that no single rung owns: obstruction geometry, the comparisons with physics and quantum theory, authority and receipts, replay and ledgers, and outside models and analysis. Several threads from this chapter run into them. The gauge check behind one-bit tags and the frustration count belong with the signed-graph and cochain material [DER-192, DER-155]. The signed sums over $\mathbb{F}_2$ are the objects whose amplitude reading the node cites and does not carry [DER-193]. And the deferred reports of this rung are among the listed sources of the imagined self-hosting stage [DER-68, IMG-10]. The bands should be read with the same rule as the rungs: a result where a node holds it, a debt where one is owed, and a plan where nothing yet exists.

### Integrated rung results (2026-11-13)

A Boolean certificate checker is sound and complete for the declared word-rewriting reach relation [DER-702], and rules, certificates and whole inputs are encoded and decoded as words over marks [DER-703]. The Rust implementation refuses unsupported fixed-width marks rather than wrapping them, and its bounded census covers 119 rule systems and 15 starts. It is an external Rust implementation, with a Lean correctness statement; a Codex rule-system implementation, other judgment checkers and the engine remain missing [IMG-10]. R7 remains not met.

<a id="chapter-8"></a>

## 8. Obstruction geometry

*Every step may be allowed and the walk still fail to come home; what the walk leaves over has a size, and the size has a witness.*

### Where this band stands

This chapter is not one of the seven rungs. It is a band: a body of results that the first sort of the DAG placed off the ladder, and the largest such body, with 67 derived nodes, three owed and one imagined. When local records cannot be assembled into one global record, it asks what fails, what mending costs, and what finite object proves that no cheaper mending exists.

Because this is a band, it has no exit test. The spine gives exit tests to rungs only; of this band it says that the ladder does not yet say where cost geometry enters, and that it could be a rung between Information and Presentation. So nothing here is "met" or "not met".

The band inherits three admissions from below. The first is the host: the type theory of Lean is supplied, not derived [OWE-01]; every derived node here names it. The second is the cost target: pricing a cochain defect by an additive norm is an explicit structural admission [OWE-03]. The third is multiplicity: growth beyond two elements needs an unfreezing mechanism, and a carrier of three or more elements is one such choice [OWE-04]. A triangle has three corners, so the smallest example here already spends it.

It also inherits a puzzle. The Information rung holds an explicit 3-window parity cycle that is locally satisfiable and pairwise compatible on every shared vertex yet admits no global section [DER-52], and a neighbouring node has a 3-locus Boolean triangle whose twisted transports are pairwise solvable with no global section [DER-15]. The legacy name for this is "local green, global red" [TFQ-0558].

Everything below is a formal distinction or a structural obstruction in a supplied finite model, integer or Boolean tables on declared complexes, with one operational specification noted where it occurs. Words such as curvature, monopole, flux and light cone are names or comparisons the nodes use, not physical claims.

### Cochains, and the rule that twice is nothing

A cochain is a list of numbers on the cells of a shape: a 0-cochain on corners, a 1-cochain on edges, a 2-cochain on faces. The coboundary $d_0$ sends a corner labelling $c$ to its differences along edges, and $d_1$ sends an edge labelling to its sum around each face. On the triangle with corners $0,1,2$ and edges ordered $(01, 02, 12)$,

$$ d_0 c = (c_1 - c_0,\; c_2 - c_0,\; c_2 - c_1), \qquad d_1 h = h_{01} - h_{02} + h_{12}. $$

The differences cancel around the face, so $d_1 d_0 = 0$. The cancellation is not free. On the 3-cycle and the tetrahedron, unsigned incidence satisfies $d^2 = 0$ over $\mathbb{F}_2$ but fails over $\mathbb{Z}$; signed orientation satisfies $d_1 \circ d_0 = 0$ and $d_2 \circ d_1 = 0$ over $\mathbb{Z}$; and the cyclic edge orientation intertwines with the simplicial boundary signs through $\mathrm{diag}(1,1,-1)$ [DER-13].

The same node carries the first obstruction: the unit vortex 1-cochain has curl $d_1(w_{\mathrm{vortex}}) = 1$ and its minimum $\ell_1$ coboundary defect is at least 1 [DER-13] (`oq02_vortex_not_in_im_d0`, `oq02_vortex_l1_defect_pos`).

The cancellation holds in every dimension. For lists of naturals as cells, with facets given by deleting position $i$ and the declared sign $(-1)^i$, the composite of two boundaries has coefficient zero at every list, with no well-formedness hypothesis [DER-91] (`d2_zero_unrestricted`). The signless composite on $[0,1,2]$ has coefficient 2 at each vertex, so the vanishing rests on the declared signs [DER-91]. It is a chain identity only: it states no cochain exactness and does not discharge the imagined higher complexes [DER-91]. The oriented boundary matrices of the elementary triangle, with $d_1 \circ d_2 = 0$ and a rank-2 column span, are carried separately [TFQ-0692].

When values are pushed along restriction maps, $d_1 d_0$ need not vanish. For Int-valued restriction maps that are additive, $d_1(d_0 s) = K s$ on a triple, where $K$ is the curvature of the restriction system, and $d_1 d_0$ vanishes everywhere exactly when $K$ does; one degree up, $\delta_2 \delta_1$ equals a commutator, derived from additivity with no cancellation hypothesis, and countermodels show additivity is needed [DER-120]. The node calls this an algebraic identity with no geometric reading. A legacy node records that curvature accumulated along a chain is monotone under extension, so a prefix that breaches a budget condemns the whole chain [TFQ-0614].

Maps preserving the declared operation and commuting with the coboundary carry repairs forward; a backward commuting map that is a left inverse reflects repairs [DER-38, TFQ-0673] (`repair_transport`, `retraction_reflects_repair`). Edge-sign changes of orientation intertwine with the coboundaries and preserve quotient $\ell_1$ residuals [TFQ-0543]. On any presentation with three levels and $d_1 d_0 = 0$, maps commuting with both coboundaries fix the top zero and preserve cocycles and coboundaries [DER-178].

### Locally green, globally red

Put a bit $c_e$ on each edge of a graph, read as "the two ends must differ" when $c_e = 1$. A gauge is a colouring $\alpha$ of the vertices with $\alpha(u) \oplus \alpha(v) = c_e$ on every edge. If a gauge exists, every walk from $a$ to $b$ has parity $\alpha(a) \oplus \alpha(b)$, so every closed walk is even, and therefore a single odd closed walk rules out every gauge [DER-155] (`odd_closed_walk_no_gauge`). For a ring of any length $n$ with labels $l_0, \dots, l_{n-1}$, an assignment exists exactly when the xor of the labels is false [DER-155] (`cycle_parity_iff`):

$$ \exists s:\; s_i \oplus s_{i+1 \bmod n} = l_i \ \text{for all } i \quad\Longleftrightarrow\quad l_0 \oplus l_1 \oplus \dots \oplus l_{n-1} = 0. $$

The Information rung's 3-window cycle is an odd ring of length three: in the Lean file its windows ask $x_0 = x_1$, $x_1 = x_2$ and $x_2 \neq x_0$, each is satisfiable, each shared vertex is compatible, and no global assignment exists [DER-52] (`three_window_frustrated_parity_obstruction`). The legacy line calls this a frustrated parity obstruction of a 3-window cover whose overlap cycles sum to odd parity [TFQ-0588]. The all-odd triangle is a second odd ring, a negative fixture of the balance node [DER-155]. (That the 3-window cycle is the case $n = 3$, labels $(0,0,1)$, of `cycle_parity_iff` is a reading, no node.) The converse, that a gauge exists when every closed walk is even, is proved under a named admission of supplied root paths; the frustration index is listed as open [DER-155].

The band also prices the all-odd triangle. The task is to satisfy the three antiferromagnetic bonds of the triangle; the comparison class is all 8 spin assignments; the cost is the Hamming weight of the residual. Every assignment leaves weight at least 1, weight 1 is attained, the possible weights are 1 and 3, and 6 of the 8 assignments attain the minimum, so the minimiser is not unique [DER-155].

A sibling fact concerns charges at vertices instead of labels on edges. On any edge list, each edge touches two ends, so for any Boolean assignment to the edges the vertex parities xor to false; hence if the total charge is odd, no edge assignment meets every vertex constraint [DER-161] (`tseitin_odd_unsat`). Only this direction is a theorem; two disjoint triangles with even total charge are unsatisfiable, so the converse needs connectivity [DER-161].

Over $\mathbb{F}_2$ the fate of an edge labelling can be decided with a witness in hand. A classifier first checks the chain law $D_1 D_0 = 0$ of a gauge board entry by entry, then returns one of: a face of non-zero syndrome (local curvature), a gauge (exact), or a separator $z$ with $A^{\mathsf T} z = 0$ and $\langle a, z\rangle = 1$ (a global class). The three sectors cover every board, on a valid board they exclude one another, and the readout is gauge invariant [DER-254]. A column recursion returns, for every target, a preimage or a separator, so $\operatorname{im} A = (\ker A^{\mathsf T})^{\perp}$ over $\mathbb{F}_2$ [DER-254]. The module states a minimal repair only at weight one and leaves the degree-tower values to a Python check.

"Local green, global red" is also an acceptance rule: the quotient adapter accepts exactly when $\Phi_1 = 0$ and $\Gamma_2 = 0$, two quantities defined in the next two sections, and the node adds that boundary leakage fails to detect non-trivial harmonic cycles [TFQ-0558].

### The repair quotient $Q^1$ and the first cohomology

Over the integers the question becomes whether $h$ is a coboundary. Two 1-cochains are repair-equivalent when their difference is $d_0$ of some corner labelling. The repair quotient is

$$ Q^1 = C^1 / \operatorname{im}(d_0), $$

constructed in Lean as a quotient type without classical choice [DER-51] (`mk_repair`). Because $d_1 d_0 = 0$, the closure map $d_1$ does not see the choice of representative and descends to $\kappa : Q^1 \to C^2$ [DER-51] (`kappa_well_defined`); the legacy line states the same thing as the quotient defect $\kappa$ being independent of intermediate potential choices [TFQ-0542]. The first cohomology is the part of the quotient where $\kappa$ vanishes, and the node proves exactness of

$$ 0 \longrightarrow H^1 \longrightarrow Q^1 \xrightarrow{\ \kappa\ } \operatorname{im}(d_1) \longrightarrow 0 : $$

the inclusion is injective, its image is $\ker \kappa$, a class has zero closure charge exactly when every representative is closed, and $\kappa$ maps onto $\operatorname{im}(d_1)$ [DER-51, TFQ-0546] (`kappa_exact_sequence`).

On an abstract cochain window, $d_1$ descends to the quotient if and only if $d_1(d_0 a) = 0$ for all $a$, with explicit countermodels in which representatives of one class disagree when the law fails [DER-54] (`kappa_descends_iff`). Every 1-cochain of a window falls into one of three sectors, Exact, ActiveClosureFailure or ClosedResidual, and an active closure failure survives every 0-cochain repair [DER-54] (`sector_trichotomy`, `active_closure_survives_every_repair`). Exact means repairable at no cost; active means some face already shows red; closed residual means every face is green and the cochain is still not a coboundary, the integer form of the parity puzzle (reading, no node). The legacy statement sorts each signature $(\Phi_1, \Gamma_2)$, repair cost and obstruction charge, into exactly one of three categories [TFQ-0547]; the Lean port proves the classifier unique [DER-54]. Closure cannot be read in degree 1 alone: it requires a degree elevation, and the quotient charge is bounded by the operator norm of $d_1$ times the 1-norm of the residual [TFQ-0545, DER-51] (`closure_charge_le_opnorm_mul_phi`). On the filled triangle that operator norm is $\lVert d_1 \rVert_{1 \to 1} = 1$ [DER-51].

On a complete integer table $e(x,y)$ with a chosen root, define the potential by reading the column into the root; the normal form $e(x,y) - p(x) + p(y)$ is invariant under every gauge shift, is idempotent, and two tables have equal normal forms if and only if they differ by a gradient [DER-47, TFQ-0632] (`normal_after_shift`, `equal_normal_iff_gradient_difference`). On tables over naturals below $n$ with root 0 it vanishes exactly when loops, ascending two-way sums and ascending three-term cycles vanish, a finite obstruction certificate [DER-47]. The gauge is the star at one root of a complete table; the module has no spanning tree or cycle basis and does not state uniqueness of the potential.

Three smaller results fill in the picture. Coboundary edits of a vertex potential preserve closed-walk circulation sums and act as an abelian group on edge cochains [DER-71, TFQ-0672]. Every weighting of a leaf-peeling order, the node's form of a forest, is exact by a prefix-sum potential; two parallel edges carrying $+1$ and $-1$ have weight sum 0 and are not exact, while a single edge of weight 1 is exact, so a zero sum is neither necessary nor sufficient [DER-214]. On $K_4$ with a unit cochain on one edge, the holonomy sum computed from four spanning trees is 1, 3, 2, 2, while the unweighted $\ell_1$ distance to coboundaries over rational potentials is 1 on all four orderings, attained at the zero potential [DER-214]. The cycle rank of the complete graph $K_n$ is $(n-1)(n-2)/2$, which is 3 for $K_4$ [TFQ-0516]. Gauge-equivalent 1-cochains share identical cycle holonomy charges, and dual pairings bound every repaired residual from below across the gauge class [DER-50].

### The price of repair

The quotient says whether a cochain can be mended; the cost says how far it is from mendable. With weights $w_e \ge 0$ on edges, define

$$ \Phi_1([h]) = \min_{c \in C^0} \lVert h - d_0 c \rVert_{1,w} = \min_c \sum_e w_e\, \lvert h_e - (d_0 c)_e \rvert . $$

This is well defined on classes, an exact seminorm on $Q^1$ [TFQ-0326, TFQ-0544]; the Lean window proves shift invariance, uniqueness, non-negativity and the characterisation of zero for the quotient defect [DER-54] (`isPhi_shift`, `isPhi_zero_iff`).

Three nodes evaluate $\Phi_1$ on the filled triangle, and their statements give two values. The window node proves $\Phi_1 = 2$, $\Gamma_2 = 2$ for the defect $(1,1,0)$ on edges $(01, 12, 02)$ with unit weights, attained at the potential $(0,1,1)$ [DER-54] (`tri_phi`, `tri_gamma2`). The legacy calculus states 2 on the triangle with $H = (1,1,0)$ and 1 on the unfilled 4-cycle, with zero duality gap [TFQ-0003]. The quotient node's statement lists a dual witness $z = (1,1,1)$ and $\Phi_1 = 1$ [DER-51]. The statements do not say why these differ; the Lean files they name do. The file of DER-51 works the same defect $(1,1,0)$ with dual $(1,1,-1)$ and proves a residual of at least 2, attained (`tri_residual_lower_bound`, `tri_residual_at_witness`). The witness $(1,1,1)$ with optimum 1 belongs to the file TFQ-0003 names, `ZeroGap.lean`, whose fixture is the unit defect $(1,0,0)$ on the cyclically oriented triangle. So there are two fixtures, $(1,1,0)$ with circulation 2 and $(1,0,0)$ with circulation 1, and each of these two statements describes the fixture of the other's file. Both values fit the triangle formula that follows.

Any repair leaves a residual $r = h - d_0 c$, and $d_1 r = d_1 h$ because $d_1$ is invariant under all 0-cochain shifts [DER-30] (`d1SignedCycInt_residual_invariant`). Hence $\lvert d_1 h \rvert \le \lVert h - d_0 c \rVert_1$ for every $c$ [DER-30] (`triangle_l1_weak_duality_bound`). And a rooted primitive $c^*$ pushes the whole defect onto one edge, attaining $\lVert h - d_0 c^* \rVert_1 = \lvert d_1 h \rvert$ with zero gap [DER-30] (`triangle_l1_strong_duality_attained`). So, for the task of repairing $h$ on $\Delta^2$ by a 0-cochain, over all integer 0-cochains, at unit-weight $\ell_1$ cost:

$$ \min_{c \in C^0} \lVert h - d_0 c \rVert_1 = \lvert d_1 h \rvert . $$

The same node establishes exactness, $\ker d_1 = \operatorname{im} d_0$ on $\Delta^2$ over $\mathbb{F}_2$ and $\mathbb{Z}$ and $\ker d_2 = \operatorname{im} d_1$ on the tetrahedron over $\mathbb{Z}$, by explicit rooted primitives [DER-30].

Remove the face and take a ring of any length. Task: zero the circulation $h$, the sum of the claims around a $k$-cycle. Comparison class: all integer potentials. Cost: $\sum_e w_e \lvert c_e - (u_{e+1} - u_e) \rvert$. Every potential costs at least $w_{\min} \lvert h \rvert$; a potential leaving the whole residual on one edge $j$ costs $w_j \lvert h \rvert$; so with a lightest edge the minimum is $w_{\min} \lvert h \rvert$, and for unit weights it is $\lvert h \rvert$ [DER-114] (`cycle_minimum`, `cycle_unit_minimum`). If one edge is strictly lightest, every minimiser puts the whole residual there [DER-114] (`cycle_unique_residual`). Under ties uniqueness fails: on the unit triangle two potentials with different residuals both reach the minimum 4, so a "nearest coboundary" is not unique; and on weights $(1,2,2)$ a cut residual costs 8 and a spread residual $(2,1,1)$ costs 6 against the minimum 4 [DER-114].

On a declared annulus with 6 vertices, 12 edges and 6 triangles, a declared cochain is closed on every triangle, has circulation 3 round the hole while every coboundary has circulation 0, and is therefore not exact; for the task of repairing it to a coboundary, over all integer vertex potentials, at unit-weight $\ell_1$ cost, the minimum is 9, and the zero potential attains it, so the best repair is no repair [DER-159]. Over rational potentials, carried as integer numerators at every positive scale, the minimum is again 9 [DER-218].

Three further nodes mark the edges of the idea. First, with a one-parameter repair line in $\mathbb{Z}^2$ (rational data with denominators cleared) the $\ell_1$, squared $\ell_2$ and $\ell_\infty$ minima are computed exactly with their attainment sets: on the diagonal line every repair leaves $\ell_1$ at least $\lvert a - b \rvert$, attained on an interval of repairs while the other two are attained only at the midpoint [DER-212]. Second, $\Phi_1 = 0$ is not fidelity. On a directed triangle where a proposal is admitted exactly when it is complete and $\Phi_1$ does not increase, the all-zero proposal is always admitted with $\Phi_1 = 0$ and is faithful only when the ground claims vanish on the shared edges, so no function of the $\Phi_1$ value after an admitted step decides fidelity [DER-215]. That node is a formal distinction with an operational specification of one repair step. Third, strict decrease is not termination: a run of iterates with $\Phi_1 = 2/2^n$ is accepted at every step by a strict-decrease gate and never reaches zero [DER-255].

### Repair with an editable or hidden chord

On the square with two triangular faces sharing a chord, supply five edge bits and a mask of permitted flips. A repair makes each edge bit the XOR of its vertex labels. Among subsets of the mask, the minimum number of flips is zero for zero face defect, one when an allowed edge toggles exactly the defect, and two when only a pair of the other edge types can toggle it. If no such subset exists, the record is infeasible [DER-342].

Hide the chord and keep the visible bits and mask fixed. When both hidden completions are feasible, a report permits a decoder to return a minimum repair exactly when it separates them. Either full face parity or the chord bit separates them, even on pairs for which the minimum cost agrees [DER-338]. Give each of those three reads a price. Among deterministic read trees that return a minimum edit for both completions, the minimum worst-case read cost is the cheapest of the three prices [DER-339].

For a general finite state set with free reports, required answers, and deterministic measurements that leave the state unchanged, a fixed suite must separate every pair with equal reports and different answers. An adaptive strategy can choose its next read from the results so far. The Bellman recursion gives the minimum worst-case sum of prices among decision trees on each report fiber, with the same feasibility condition as for fixed suites [DER-340].

OBL-04 is closed for the declared finite scope. Anomalon's Lean evaluator and Rust solver agreed on all 376,306 declared instances, including all 368,464 in family F. The Fano witness covers fixed suites only. The tie-break, max-to-min, and off-by-one mutations each failed the comparison, and the restored solver passed [DER-340]. [Execution record archived in PR #97](../dag/derivations/03_finite_obstruction/der_340/evidence/anomalon/observation_cost_pilot.obl04_record.json) · [Pinned Anomalon mutation report](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine/crates_rs/omega_contracts/evidence/obl04_correspondence.md#mutations-each-inside-f-each-failed-by-name-and-passed-when-reverted)

### Certificates: how a minimum is witnessed

When a plan only needs a common admissible action, it can stop as soon as one action works across the remaining situations. Exact local Bellman checks determine the least worst-case total read price and distinguish impossibility from an insufficient budget. In the DER-117 three-way fixture one read at cost 1 suffices. Lean checks all seven nonempty rows and the pinned Anomalon and Codex solvers agree on those rows and on the larger finite replay [DER-9135]. [Derivation and replay](../dag/derivations/09_information/der_9135_common_action_bellman.md).

A minimum over infinitely many potentials is witnessed from the other side. A dual witness is a vector $z$ on the edges that annihilates every coboundary, $\langle z, d_0 u\rangle = 0$, and lies in the weight box, $\lvert z_e \rvert \le w_e$. Then for every repair $u$,

$$ \langle z, \varphi \rangle = \langle z, \varphi - d_0 u \rangle \le \lVert z \rVert_\infty \, \lVert \varphi - d_0 u \rVert_1 , $$

which is weak $\ell_1$–$\ell_\infty$ duality, and when a repair and a witness have equal values both are optimal [DER-51] (`dual_certificate_lower_bound`, `matching_certificate_is_optimal`). That node's filled-triangle witness is the one discussed above: $(1,1,1)$ with $\Phi_1 = 1$ in its statement, $(1,1,-1)$ with $\Phi_1 = 2$ in its Lean file [DER-51]. The legacy line records the filled triangle as carrying an exact dual circulation certificate with zero gap [TFQ-0548]. The annulus minimum is this pattern: a supplied dual pairs with the cochain to 9 and a supplied primal has residual 9 [DER-159].

The legacy modules had assumed the weak-duality inequality as a field supplied by whoever built a certificate [TFQ-0326]. That debt is paid: for every discrete linear system with residual $K - M\gamma$, box feasibility together with the cocycle condition $\langle Y, M\gamma\rangle = 0$ gives dual objective at most primal objective for every $\gamma$, and a certificate is built with no weak-duality argument [DER-115] (`weak_duality_of_box_cocycle`). Countermodels show that weak duality fails without the box or without the cocycle condition. The node is a certificate-shaped inequality, not a solver and not an existence claim for witnesses.

The [C14 rational extension](../dag/derivations/09_information/lggr_rational_duality/README.md) now proves this bound for arbitrary finite rational matrices, weights, duals and potentials, using the existing finite-sum, absolute-value and constructed-rational results [DER-344, DER-9125, DER-9124]. It also proves optimality of a supplied zero-gap potential and obstruction by a positive annihilating dual. The source-compatible typed Rust checker reuses the canonical matrix and zero-gap verifier. This extends [DER-115]; its O02 minimax companion is under [DER-219]. Strong duality and the Python/CLI/publication migration remain separate.

Weaker checks do not certify. On the filled triangle with claims $(1,2,3)$, the sign witness $(1,1,1)$ is box feasible and has zero gap at gauge 0 with value 6, yet another gauge has value 0: the witness is not a cocycle [DER-150] (`box_and_zero_gap_do_not_certify`). In a fixture of overlapping cycles the summed holonomies give 2 while the $\ell_1$ optimum is 1 [DER-150]. Integrality has its own gap: for $M g = 2g$, $K = 1$ over integer gauges, the primal minimum is 1 and no certificate exists [DER-150], whereas over rational gauges the gauge $1/2$ repairs exactly, the optimum is 0, and a certificate exists at scale 2 [DER-218].

When a witness is tight, its shape is forced. For a dual in cleared-denominator form $\varphi = P/q$ with $\lvert \varphi_e \rvert \le 1$, the slack $q\lVert h \rVert_1 - \langle P, h\rangle$ is non-negative term by term; zero slack forces $\varphi_e = \operatorname{sgn}(h_e)$ on the support of $h$; and a zero-slack witness against a non-zero $h$ has $\ell_1$ mass at least 1 [DER-216] (`forced_sign`, `dual_mass_at_least_one`). The task is meeting $\langle \varphi, h\rangle = \lVert h \rVert_1$ with $h$ non-zero, the class is witnesses $P/q$ on the fixed edge list, the cost is the mass $\lVert P \rVert_1/q$, and the bound is attained.

The same soundness pattern is carried for neighbouring certificate shapes over the integers, as checks and not solvers: for linear programmes, weak duality, zero-gap optimality, Farkas infeasibility, left-null refutation and unboundedness along a ray [DER-202]; for networks and assignments, flow value at most every $s$–$t$ cut, zero-gap assignment potentials and a Hall violator [DER-203]. Two legacy lemma packs sit underneath: integer summation lemmas in the empirical-repair module, whose sum the linear-programme node uses, and absolute-value lemmas in the component-repair module [TFQ-0667, TFQ-0659].

One node compares raw and quotient obstruction values. If every sign vector has a vertex extension the two agree at every point; a supplied Farkas certificate exhibits an explicit gap; the necessity direction is open. In a duplicated-repair fixture raw is 2 and quotient is 1. On a filled triangle with a pendant cycle, weights $(1,1,1,5,5)$, the minimum over closed residuals is $16/3$ against an unconstrained 4, a premium of $4/3$ [DER-255]. These hold on integer carriers at a common denominator, for rational data only.

### Why $\ell_1$, and with which weights

Measuring residuals by a weighted sum of absolute values is an admission [OWE-03], and the band holds arguments for this choice. Extensivity across disjoint replicas singles out $\ell_1$: it satisfies disjoint additivity and degree-1 homogeneity, while squared $\ell_2$ violates scaling and unsquared $\ell_2$ violates disjoint additivity [TFQ-0357]. Under admitted observer hypotheses H1 to H5, edgewise weighted $\ell_1$ is the unique admissible aggregator of differences [TFQ-0353, TFQ-0602]. Under maximal symmetry across transitive orbits the compatible norm collapses to uniform weighted $\ell_1$ [TFQ-0603], and local $SO(k)$ invariance forces Euclidean norms on stalks while cycle-wise additivity selects $\ell_1$ as the outer aggregation [TFQ-0604]. All of these are conditional on their hypotheses. On the ladder, the Information rung derives that bare counting with disjoint additivity forces an $\ell_1$ cost on a declared window with declared weights [DER-76].

The debt sits in the words "declared weights". On the 3-cycle, positive weights are forced equal under cyclic edge-transitive symmetry; under an involution swapping only edges 2 and 3, the unequal weights $w = (1,2,2)$ remain invariant and tilt the minimum-cost repair toward edge 1 [DER-14]. In general, on $n$-edge cochains, invariance on unit cochains under an edge map $\sigma$ forces $w$ constant on every $\sigma$-orbit, any action transitive from edge 0 forces uniform weights, and uniform weights factor out of the cost [DER-27] (`symmetry_forces_orbit_equal_weights_general`, `transitive_action_forces_uniform_weights_general`). On three edges, one involution leaves a two-parameter family and the two swaps together, generating $S_3$, force all three weights equal [DER-27].

What symmetry does not reach is the ratio between orbits, and that is owed. Calibrating two fundamental cycles with incidences $(1,1)$ and $(2,1)$ fixes $(w_1, w_2) = (c_2 - c_1,\, 2c_1 - c_2)$ uniquely, positive exactly when $c_1 < c_2 < 2c_1$; collinear incidences leave a one-parameter family; and on the triangle under the non-transitive swap, arbitrary positive $(w_1, w_2)$ survive while the minimum-cost repair flips between orbits according to which is lighter. Cross-orbit calibration of cycle cost remains an open obligation, resting on an admitted canonical pricing functional [OWE-09]. Until it is paid, every weighted minimum in this chapter is a minimum for declared weights.

### Torsion: when twice a cochain is a coboundary

Over the integers a further failure is seen only modulo $m$. On a finite integer incidence table $D$, the pairing satisfies $\langle u, \delta h\rangle = \langle \partial u, h\rangle$; hence if $\partial u \equiv 0 \pmod m$ on every column and $\langle u, g\rangle \not\equiv 0 \pmod m$, then $g$ is not $\delta h$ for any integer cochain $h$ [DER-204] (`not_int_coboundary_of_mod_certificate`). On the declared ten-triangle table for the projective plane, the sum of the triangles has even boundary on every edge, so an integer 2-cochain is a coboundary of the table if and only if its total is even: the cokernel of the table is $\mathbb{Z}/2$, and twice every integer 2-cochain is a coboundary [DER-204]. This is a statement about the table, not derived for the space, and only soundness of a given certificate is carried.

The legacy node on higher-degree balance reports a strict half-integer against integer repair gap on $\mathbb{R}P^2$, and its correction note records that an identity once read as $H^2 = 0$ over the integers gives only a rational right inverse; the single-triangle indicator is not an integer coboundary while twice it is [TFQ-0549]. Smith certificates with supplied inverses make the criterion mechanical: given $UAV = D$ diagonal with supplied integer inverses, $z$ lies in the image of $A$ exactly when $d_i$ divides $(Uz)_i$ on every row, and each row of $U$ is a torsion witness; the node decides $H_1$ for cell models of the projective plane, Klein bottle and torus, and shows a $\mathbb{Z}/3$ face invisible mod 2 [DER-253]. Rank and uniqueness of invariant factors are not Lean statements there.

### Curvature, Gauss–Bonnet and the Hodge split

On the tetrahedron, the cochain curvature of a coboundary vanishes, is gauge invariant and scales linearly, and the oriented sum of $d_1\omega$ over the four faces is zero, the node's Bianchi identity [DER-53] (`tetrahedral_bianchi_identity`). The node separates two things that share a name. Cochain curvature is scale-linear; the Regge vertex deficit, an angle defect, is scale-invariant; and each can vanish while the other does not (`obl_r03_flat_hinge_with_arbitrary_cochain_curvature`, `obl_r03_zero_cochain_curvature_with_positive_regge_deficit`). The combinatorial theorem follows, for closed triangulated surfaces and the Platonic solids:

$$ 6V - \sum K = 6\,(V - E + F) $$

[DER-53] (`discrete_gauss_bonnet_triangulated_surface`). The same module records, as comparisons on a lattice model, that a light-cone slope can be set to anything by calibrating the spacing and that Manhattan and Euclidean cones differ [DER-53].

A deficit can also be read as a map. A frame carried over a cube's surface, turned only when it crosses a fold, comes back from a loop around a corner turned by a quarter turn about the face normal, of order four; around a point of a fold away from the corners it comes back unturned. With loops taken counterclockwise seen from outside, that turn is one quarter turn in the positive sense, and the corner's deficit is one quarter turn; reading the deficit as the turn, sign included, is a reading. Counterclockwise, the loops around all four corners of one face give the same quarter turn, and at every corner the loop gives the positive quarter turn about the face it starts on; the same corner traversed clockwise gives the inverse turn. The fold rule sends every fold crossing to one of the six quarter turns about the coordinate lines. Among the products of the six quarter turns about the coordinate lines, those that fix the face normal are the four powers of one quarter turn and commute. Two quarter-turn hinges along different lines do not commute, and the product of their turns turns about a diagonal that neither line supplies. With the vertex counts supplied, the quarter-turn deficits add to $4\chi$ on the cube and on its subdivision; no transport reads a length (reading, no theorem). The fold rule is the receipt [DER-11301, OWE-9300]. [Derivation](../dag/derivations/03_finite_obstruction/floor_and_joints/der_11301_corner_holonomy.md).

A sum of deficits times hinge sizes can be varied once its terms are declared. On a complex of box cells, with integer lengths on zones (the edges tied together by being parallel in a cell) and the deficit at an edge counted as four minus the number of cells in quarter turns, no deficit reads a length, so the step is exact: moving a zone changes the action by the move times the sum of that zone's deficits. The finite Euler–Lagrange equation is one equation per free zone, weaker than flatness at every hinge. A flat complex such as the cubical three-torus fixes no length; the boundary of the four-cube, every edge in three cubes, has zone totals 8 and no stationary geometry. That each box gives a quarter turn whatever its sides is a term [DER-12700, OWE-10700]; angles that depend on lengths need the Schläfli identity, and a boundary term is owed [OWE-10701]. [Derivation](../dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md).

Two loop-gravity targets are kept as finite fixtures, not as a theory of gravity. On every weight of a spin ladder, with the squared raising coefficients supplied, the Casimir is one number, four times $j(j+1)$; its levels $n(n+2)$ are $0, 3, 8, 15, \dots$ and none past zero is a perfect square [DER-12701, OWE-10702]. SU(2) 6j symbols computed by the supplied Racah formula, kept exactly as a rational times a square root, meet their closed form, all 24 tetrahedral symmetries and orthogonality [DER-12702, OWE-10703]. Units, matter and any limit are owed, one line each, in the [gravity register](../dag/derivations/03_finite_obstruction/gravity/README.md) [OWE-10704, OWE-10705, OWE-10706].

A step cost that is not a translation-invariant quadratic may still be only a coordinate change. Read the cost through its plaquettes, the mixed second differences over two sources and two targets; a bilinear cost $k\,\varphi(x)\psi(u)$ then carries a transport $T=\psi\circ\varphi^{-1}$, and its class in $\mathrm{Aff}(p)\backslash\mathrm{Sym}(p)/\mathrm{Aff}(p)$ cannot be moved by one site relabelling on both ends, onsite terms or a constant. Its trivial class is the coordinate changes; there are 1, 2 and 7 classes at $p=3,5,7$. At $p=5$ all 144 dephased mass keepers carry a transport, and every self-composer lies in the trivial class: the place-dependent costs self-composition allows there are coordinate changes [DER-12703, OWE-10707]. A loop over several steps is owed before any class is compared with a curvature [OWE-10708].

In four dimensions, integer box-frame fold transport returns unturned around four orthogonal cells and turns by order four around three; an open n x n x n block becomes stationary on every slab zone under the boundary counterterm -(8n + 4), while positive integer length rescaling fixes no gravitational unit, coupling a zone source J exposes zero metric stiffness (either no length assignment is stationary or every length assignment has zero variation, separating fixed-angle box Regge from discrete Einstein equations while Schlafli length-dependence stays open in OWE-10701 and refinement stays open in OWE-10706), and multi-step closed-loop transport conjugates cleanly by basepoint relabelling [DER-12710, OWE-10704, OWE-10705, OWE-10708]. Alongside this, elaborated-expression floor dependencies and ten-rule former closure with Fin 3 partner-vs-involution separation are recorded in [DER-12101, DER-12102]; recursive 2^k Sylvester PSD quadratic forms, cyclic C_4 isotropic selection, non-separable H_2 seed orbits, Born phase erasure with the Z[i]^4 Mermin-Peres square, and the four-run tally cap c_4 = 2/3 with rational non-attainment of 1/sqrt(2) in [DER-12310, DER-12311, DER-12312, DER-12410, DER-11101]; all-modulus root-order divisibility, place-indexed degree-two mass keeping, destination-indexed quadratic rigidity, n x n Q(i) matrix Cayley unitarity, and differential-algebra Madelung residuals in [DER-11510, DER-11511, DER-11512, DER-11513, DER-11514, OWE-9501, OWE-9503, OWE-9504]; special-relativity causal cones, bipartite no-signalling vs PR-box, and exact 2D diamond Myrheim-Meyer ordering fractions in [DER-12610, DER-12611, DER-12612]; report-fibre cardinality invariance across finite carriers and Phi_1 unimodular vs half-integral certificate fixtures in [DER-12802, DER-12910, OWE-10800]; and summary sufficiency, multi-context inconsistency, rational 2 x 2 error covariance with custody lineage, and the zero-float omega_solvers gate benchmark in [DER-13010, DER-13011, DER-13012, DER-13013, OWE-11001].

For every finite 2-complex given by integer tables, with the declared unweighted inner product, $d_0$ and $d_1$ are adjoint to their transposes; $d_0 p$, a harmonic $h$ and $d_1^{\mathsf T} q$ are pairwise orthogonal; a split has square norm equal to the sum of its parts; and two splits of one load agree [DER-199]. On the filled triangle scaled by 3, $d_0 d_0^{\mathsf T} + d_1^{\mathsf T} d_1 = 3\,\mathrm{id}$ on $C^1$, so nothing harmonic survives; on a two-hole complex a rank certificate gives $b_1 = 2$ [DER-199]. Existence of a split is checked on fixtures only. This is a formal distinction on rational data with denominators cleared.

### One and two degrees up

On the filled triangle every cocycle is a coboundary [DER-30]. Hollow out the tetrahedron and an obstruction appears one degree higher. On the boundary of $\Delta^3$, a 2-cochain $F$ is exact if and only if its Bianchi charge vanishes, a unit "monopole" witness is not exact, and

$$ \min_{\omega \in C^1} \lVert F - d_1 \omega \rVert_1 = \lvert \mathrm{bianchiCharge}\, F \rvert $$

with weak and strong duality, for the task of repairing $F$ over integer 1-cochains at unit $\ell_1$ cost [DER-55] (`hollow_tet_l1_strong_duality`). The node also proves $d_3 \circ d_2 = 0$ and $\ker d_3 = \operatorname{im} d_2$ on the filled 4-simplex by a cone primitive, and carries Euler characteristic checks and discrete Cayley identities [DER-55].

The pattern repeats twice more. On the boundary of $\Delta^4$, $\lvert d_3 H \rvert \le \lVert H - d_2 F \rVert_1$ with equality at the cone primitive, closed 3-chains are exactly the integer multiples of $W = (1,-1,1,-1,1)$, and the signed $W$ is a closed, boxed dual attaining the bound; on the boundary of $\Delta^5$, a 4-cochain $G$ is exact if and only if $\langle G, v^*\rangle = 0$ and $\lvert\langle G, v^*\rangle\rvert$ is the minimum $\ell_1$ repair [DER-217]. For two disjoint hollow tetrahedra the minimum is the sum of the magnitudes of the two shell charges, and total flux only bounds it from below: a target with charges $+4$ and $-4$ has total flux 0 and is not exact [DER-217]. In each of these minima the task is to make the target exact by subtracting a coboundary, the class is every integer cochain one degree down, and the cost is the unit-weight $\ell_1$ norm of the residual.

What comes next is a plan. Arbitrary $k$-simplex cochain complexes for $k \ge 5$ and non-abelian presheaf cohomology for compatibility tables are imagined, under a higher simplicial carrier admission [IMG-01]. Stage 5 delivers the first derived slice [DER-14503]: degree-generic alternating simplicial cochain complexes `SCochain V k` and `SCochainMod2 V k` satisfying $d_{k+1} \circ d_k = 0$ and cone-homotopy exactness for all $k \in \mathbb{N}$ (with adapters to [DER-13003], [DER-55], and [DER-206], and exact integer Betti and torsion replay up to $\Delta^6$ and $\mathbb{R}P^2$), while general subcomplexes past the finite fixtures and non-abelian presheaf cohomology remain planned on [IMG-01]. The general boundary cancellation says of itself that it does not discharge this [DER-91], and the hollow-sphere node lists general complexes as open [DER-217].

### Transport bounds and neighbouring results

The active scope of [DER-48] is conditional size and growth bounds over the naturals. Its Rust checks include geometric-sum and coefficient-mass fixtures. The earlier operator-norm wording survives in Git history. Its geometric-sum declarations are also catalogued in [TFQ-0665]. The list-sum pack historically described as subdivision residual invariance is recorded in [TFQ-0671]. For products of $3 \times 3$ integer matrices, trace, determinant and the full characteristic polynomial are invariant under cyclic permutation of the word and under reversal with transpose, and non-cyclic reorderings can split trace and characteristic polynomial [DER-49].

Beside the cochain strand, a Boolean retraction is idempotent, and a supplied ambient step can create a leftover while its projection looks unchanged [TFQ-0600]; an oblique tangent projector preserves all single-site marginals, is idempotent and annihilates 1-local variations [TFQ-0607]; higher-cell tangent isolation and support locality hold for degree-$k$ cochain projectors on finite cellular complexes [TFQ-0685]. One node is a refusal: the sequence $S(n)$ cannot be the Postnikov tower of a single space, because such towers preserve $\pi_0$ and $S(0)$, $S(1)$ differ there [TFQ-0520]. One concerns precision: a classifier working on thickened affine intervals avoids false verdicts by abstaining in the boundary zone [TFQ-0581].

For binary pair marginals, the signed reconstruction and the existence of a nonnegative joint are separate checks. The isotropic family gives an exact minimum negative mass, and another report has a positive joint despite negative entries in its chosen section [DER-9159]. [Derivation](../dag/derivations/03_finite_obstruction/signed_bell_reconstruction/README.md).

For noisy binary triangle reports with uniform singles, the three mismatch triangle inequalities and the perimeter bound give exact positive joint feasibility. Full pair support alone can pass on an infeasible report [DER-9160]. [Derivation](../dag/derivations/03_finite_obstruction/noisy_triangle_marginals/README.md).

Retaining each fragment's feasible boundary interval detects incompatibility that separate success bits lose. For the supplied isotropic Bell reports the intervals overlap exactly at visibility at most one half; at three fifths each fragment succeeds separately but no common boundary completes both. This concerns a candidate reconstruction interface, and supplies no phase or physical selection rule [DER-9161]. [Derivation](../dag/derivations/03_finite_obstruction/bell_fragment_boundary/README.md).

Integer path discrepancy does not select a rational rotation. Within a supplied proper orthogonal transport model, a calibrated first component leaves two branches at 3/5, identical under the entire first-component history. A signed second calibrated component distinguishes them relative to its reference [DER-9162]. [Derivation](../dag/derivations/03_finite_obstruction/transport_identifiability/README.md).

A finite reconstruction certificate can check its own metric and orbit without trusting the producer. Finite symmetry, inverse, isometry, basis and receipt equations yield a nondegenerate rational bilinear realization and shift invariance in the observed window. Both positive and indefinite examples are admitted. A nonsymmetric table that passed the old arithmetic checks is rejected independently; future operation remains supplied [DER-9163]. [Derivation](../dag/derivations/03_finite_obstruction/reconstruction_certificate/README.md).

A rational transport can preserve a rational positive-definite form without any realization in standard rational coordinates. For H=[[1,c],[c,1]] and T=[[0,-1],[1,2c]], such a realization exists exactly when 1-c^2 is a rational square; at c=1/2 it does not, while T has order six over the integers. The rotation carrier of DER-9162 is exactly the square case [DER-9164]. [Derivation](../dag/derivations/03_finite_obstruction/rational_form_transport/README.md).

The same isotropic Bell fragments also glue at every common boundary value. Dividing the product of the two fragments by their shared table cancels, and the result is the signed section plus the shared character; it is nonnegative exactly on the common interval. This fills the arbitrary-boundary gap stated in DER-9161 for the supplied reconstruction interface [DER-9165]. [Derivation](../dag/derivations/03_finite_obstruction/bell_fragment_gluing/README.md).

When the triangle report has no positive joint, the cost of a signed one is exact: the larger of zero, the perimeter excess and the three triangle-inequality excesses, divided by twice the denominator. The full-support report p=q=r=3, d=4 costs one eighth [DER-9166]. [Derivation](../dag/derivations/03_finite_obstruction/triangle_negative_mass/README.md).

Repeating each test and keeping only tallies moves the gluing threshold up from 1/2 at two and three runs, and never past 1/√2 at any number of runs N ≥ 1. With two runs per context the four tallies have one positive joint with the convolved pair tables exactly when p²+4pd ≤ 3d², that is c ≤ √7−2; with three runs exactly when c³+3c ≤ 2, because CHSH on majority votes is at most 2 and two explicit joints at eight times the table scale reach that cap. At every number of runs N ≥ 1 gluing forces 2p² < d² (at zero runs every report glues), so every gluing rational c is below 1/√2: a square of the tallies pairs with the tables to 2R(d²−2p²), and d²=2p² has no integer solution with d ≠ 0. The certificates are integer inequalities checked on every assignment of tallies, and the joints are explicit [DER-11100]. Whether the ladder tends to 1/√2, and whether a rung at N ≥ 4 can sit exactly at 1/√2, is open. [Derivation](../dag/derivations/03_finite_obstruction/tally_ladder/README.md).

The accompanying [Alpha source assessment](../dag/derivations/03_finite_obstruction/evidence/action_projection_research/gemini_alpha_2026_11_16/README.md) distinguishes this checked extraction from the broader reconstruction. It records Sol's chunk reviews, recovered equations and Astra's final assessment. Existing conditional capacity constructions remain credited; the proposed independent-noise and pointed-cone adapters remain research candidates.

### What is forced, what is admitted, what is missing

The spine gives these lists to rungs only; the nodes support the following.

Forced, given the admissions. Signed incidence closes over $\mathbb{Z}$ and unsigned does not [DER-13, DER-91]. The closure map descends to the quotient $Q^1 = C^1/\operatorname{im} d_0$ exactly when $d_1 d_0 = 0$, and the exact sequence follows [DER-51, DER-54]. Odd closed walks obstruct every gauge [DER-155]. On the filled triangle, the $k$-cycle, the hollow spheres in degrees 2, 3 and 4 and the declared annulus, the $\ell_1$ repair minimum is computed and certified by a matching dual, each with its task, class and cost stated [DER-30, DER-114, DER-55, DER-217, DER-159]. A box-feasible cocycle is a sound certificate, and the box alone, or the box with zero gap, is not [DER-115, DER-150]. Transitive symmetry forces uniform weights [DER-14, DER-27].

Admitted. The host [OWE-01]; an additive cost target [OWE-03]; carrier multiplicity [OWE-04]. Each node also declares its complex, orientation and weights, and usually a supplied primal and dual. The arguments that $\ell_1$ is the only admissible aggregator are conditional on admitted hypotheses H1 to H5 [TFQ-0353, TFQ-0602].

Missing. The ratio of weights between orbits on carriers without transitive symmetry is not selected [OWE-09]. The translation between the least shift sum over ordered pairs, which the Information rung carries as an exact change minimum, and $\Phi_1$ is now stated: for every table, at each shift $g$ the shift sum is the loop sum plus the objective on the complete graph at $g$ for $e(x,y)$ plus the same objective at $g$ for $-e(y,x)$, an identity at each $g$ that does not pass to least values (a two-term table has least shift sum $2$ while both least objectives are $0$); for antisymmetric tables it is exactly $2\,\Phi_1$ on $K_n$ with the same minimisers; loops and two-way sums bound it from below and no shift moves them; and it differs from $\Phi_1$ on the path $0-1-2$ already on three terms [DER-11300], discharging [OWE-37] for antisymmetric tables; for other tables the relation between least values is open [OWE-9301]. And the complexity of $\Phi_1$ is a conjecture plus imports: polynomial time over $\mathbb{Z}$ or $\mathbb{Q}$ by imported linear programming, conjectured NP-hard over $\mathbb{Z}/p$ on 2-complexes and checked on small instances only [OWE-58]. Past the debts, the general complexes are imagined [IMG-01]. Nodes also list their own open items: existence of dual witnesses and strong duality in general [DER-115], and real-valued statements and graphs other than the cycle for the weighted minimum [DER-114].

### Where this band touches the ladder

At the floor and at Succession, it spends admissions those rungs record: the host [OWE-01], and an unfreezing mechanism, here a third corner beyond the two-element seal [OWE-04].

At Information the contact is closest. That rung holds the 3-window parity cycle [DER-52], the counting argument that forces an $\ell_1$ cost on a declared window [DER-76], and the cost target itself as an admission [OWE-03]. The joint between the two carriers is now checked: the least shift sum of that rung is twice $\Phi_1$ of this band on the complete graph for antisymmetric tables, with the loop and two-way residue named [DER-11300].

At Presentation, the contact is the quotient. That rung's exit test asks that for two presentations of one thing, sameness be decided or the price of deciding it be stated. $Q^1$ identifies edge records that differ by a relabelling of corners, the root normal form decides that sameness by computation on complete tables [DER-47], and $\Phi_1$ is a price for the distance from sameness (reading, no node). Pullback and repair transport [DER-38] are what a change of presentation does to all of this. A zero price does not establish fidelity to what was proposed [DER-215].

The spine's sentence stands: the ladder does not yet say where cost geometry enters. The band uses the cost target and the parity cycle of rung 4 and produces quotients and normal forms of the kind rung 5 studies, which is consistent with that placement (reading, no node). But a rung needs an exit test, and none has been written for this material. The owed nodes mark what any such test would have to face: the weights [OWE-09] and the cost of computing the answer [OWE-58]; the joint to the Information rung's carrier is checked on the complete graph [DER-11300]. Whether to promote the band is not something these results settle.

<a id="chapter-9"></a>

## 9. Toward the cosmos: physics and quantum comparisons

*A name borrowed from physics is a promise to compare, and a comparison is not yet a debt repaid.*

### Where this band stands

This chapter is a band, not a rung, and it has no exit test of its own. Its 75 nodes are the places where the Codex sets one of its finite tables beside a statement that physics already knows by name: the CHSH inequality, the Tsirelson bound, the Pauli group, the canonical anticommutation relations, the toric code, Regge calculus, Noether's theorem, no-cloning. Under the direction of 2026-11-12 these are comparisons with known theories and targets to recover later. They are not foundations, and nothing on the ladder is allowed to stand on them.

The reader should hold one rule through the whole chapter. Every result below is a finite formal statement in a declared carrier: integer matrices, Gaussian integers $\mathbb{Z}[i]$, lists of Booleans, tables of sixteen cells. The reconstructed nodes say what kind of statement they are, almost always "formal distinction" or "structural obstruction", with a phrase such as "no physical reading" or "not a statement about quantum mechanics"; one lists operational specification among its layers [DER-259]. Many of the older nodes name no layer, and this chapter reads them as formal statements about their Lean carriers (reading, no node). None records a performed witnessing. When this chapter writes "Tsirelson" or "Born" or "gauge", it is naming the known theory the node is compared with. What the node checks is always narrower than the name, and each section says how.

Every derived node here requires the admission of the Lean core host [OWE-01]: the type theory in which the statements are written is supplied, not derived. Some older bridge nodes add the cost target, a choice of how the two-element seed is allowed to grow (carrier multiplicity or an indexed family), or both [OWE-03, OWE-04]. Beyond that, each node declares its own carrier and its own tables, and those declarations are admissions too.

### The classical corner, and what leaving it costs

The comparison begins on the classical side. On finite column-stochastic matrices, preserving the probability simplex is the same as being stochastic, and a stochastic matrix with a stochastic inverse is a permutation matrix; signed weights leave the nonnegative cone [TFQ-0686, TFQ-0595]. The Lean names are plain: `preservesStates_iff_stochastic`, `reversible_iff_permutation`, `signed_weights_break_the_corner`. Classical kernels are closed under identity, composition and intertwined coarse-graining [TFQ-0687], and on finite presentations local recoverability is equivalent to injectivity, with explicit countermodels showing that composition does not preserve it [TFQ-0688]; one of its theorems is named `no_signalling_does_not_force_the_local_composite`.

Against this corner one node draws the boundary that organises the rest of the band. It separates the integer permutation isometries, which discrete difference supports, from a list of eight imports labelled unforced: `import1_unforced` through `import8_unforced`, closed by `quantum_reconstruction_boundary` [TFQ-0695]. The statement calls them "unforced continuum quantum imports". Its Lean file heads them: the complex field, the circle group $U(1)$, the spectral theorem, Gleason frame continuity, a unique tensor product, CPTP channels with Stinespring dilation, continuous one-parameter unitary dynamics, and the dual cone completion. That is the shape of the whole chapter: these are things one brings to the table, and the nodes below record what some of them buy and what fails without them (reading, no node). A companion node on instrument adapters states nonnegative quadratic-variation norms and subadditive error propagation, and carries a theorem named `povm_does_not_determine_the_instrument` [TFQ-0694].

### Contextuality as a missing table

The first physics name the band borrows is contextuality, read as a family of local tables that are the marginals of no single nonnegative global table. A Popescu-Rohrlich box exceeds the deterministic CHSH bound of 2, and the node that says so describes contextuality as a missing nonnegative global table [TFQ-0596]. The empirical-model node gives the surrounding algebra: marginalisation of a global table, no-signalling compatibility, and the algebraic CHSH separation between deterministic local models and the PR table [TFQ-0690], with `noncontextual_iff_global_table` and `chsh_le_two_of_global_table` among its theorems.

Two nodes then turn the missing table into a parity argument. The first fixes one supplied table: 18 rays in $\{-1,0,1\}^4$ and 9 contexts, each context four pairwise orthogonal rays under the integer dot product, each ray in exactly two contexts. Double counting gives

$$\sum_{\text{contexts}} \sum_{r \in C} v(r) \;=\; 2 \sum_{r} v(r),$$

which is even, while nine contexts each summing to 1 would give 9. So no valuation $v : \mathrm{Fin}\,18 \to \mathbb{N}$ gives every context the sum 1 (`cabello_valuation_obstruction`) [DER-94]. The node is explicit about its scope: finite combinatorics over natural-number valuations, "not a Born-rule or Gleason result". A negative fixture deletes one context and exhibits a valuation on the eight that remain.

The second node states the argument once for all tables. For contexts given as lists and any valuation, if every ray has even degree then the total over contexts is even, so with an odd number of contexts no valuation gives every context sum 1 (`parity_certificate_sound`) [DER-116]. Its decided instances are tables that carry the names Mermin-Peres, GHZ and Specker: a $3 \times 3$ Boolean table with even row parities and column parities (even, even, odd) has no assignment; the sign pattern $x_1x_2x_3 = +1$, $x_1y_2y_3 = y_1x_2y_3 = y_1y_2x_3 = -1$ has no solution; three pairwise anti-correlated marginals have no global table with the two diagonal cells nonnegative. What is checked is the parity of bits supplied as data, and the node lists the derivation of that data from Pauli operators as open. So the name "Mermin-Peres" marks which table was typed in; that it is the table quantum mechanics produces is not part of the claim.

A neighbouring node in the projection-obstruction line states a visibility gap for graph states: at an optimal cluster time all two-site reduced states are unentangled while the global state has a nonzero obstruction distance [TFQ-0611]. The Lean theorems recorded with it are the presheaf and CHSH facts `presheaf_marginalization_commutes`, `bell_chsh_deterministic_bound` and `pr_box_non_lhv`; the node records no theorem named for the graph-state claim, so its statement and its theorem names do not match, and this chapter relies only on the CHSH part (reading, no node).

### Measuring the gap: repair floors and contextual fractions

Three nodes measure, on an integer scale, how far a table is from a local one, and each states its optimisation as task, comparison class and cost.

For CHSH, a table is an integer function on the sixteen cells $(x, y, a, b)$ at a scale $D$, and a local table is the marginal of a natural-number-weighted list of the sixteen deterministic assignments. The score is 1-Lipschitz in cellwise $L^1$ distance, local scores lie in $[-2D, 2D]$, and therefore

$$|S(p)| - 2 \;\le\; 8\,\mathrm{TV}(p, \ell)$$

for every table $p$ and every local $\ell$ (`repair_floor`) [DER-200]. The task is repairing a table to a local one; the comparison class is every local table at the same scale, and for the isotropic family every local table at every scale, that is all rational local tables; the cost is uniform-setting total variation $\ell_1/(8D)$. On the isotropic family at visibility $v$ the minimum is matched exactly: local when $v \le 1/2$, and at distance $(2v-1)/4$ otherwise (`iso_matched`). The worked fixture is $v = 3/4$ at scale 16, where the minimum $1/8$ is attained. The node also carries an uncertainty form: with a supplied enclosure $E$ around the observed table, $2D + E < |\text{score}|$ excludes every local table at scale $D$, and a boundary fixture shows the exclusion is sharp.

For three parties, two declared no-signalling tables, the legacy $p^*$ and the Mermin point $Q_{5/8}$, are carried as integers at scale 768. Weak-duality lemmas turn a feasible point and a dual certificate into an optimum over all rational points. The contextual fractions come out as $19/64$ and $1/4$ and the minimal negative masses as $25/256$ and $1/8$, so that

$$\mathrm{CF}(p^*) > \mathrm{CF}(Q_{5/8}) \quad\text{while}\quad N_{\min}(p^*) < N_{\min}(Q_{5/8}),$$

a ranking reversal between two measures of the same gap (`ranking_reversal`) [DER-164]. The comparison class is all rational feasible points, not all real ones, and quantum realisability of either table is listed as open.

The third node puts the relation between the two measures in certificate form. From any signed extension with negative mass $N$, on an incidence whose columns sum to $m$, an integer greedy split builds a nonnegative packing of total at least $\sum q - (m-1)N$ (`packing_from_signed`), which is the primal form of $\mathrm{CF} \le (m-1)N$ [DER-201]. On the 8-context scenario this gives $\mathrm{CF} \le 7 N_{\min}$; on the three-setting chained line $\mathrm{CF} = 3v - 2 = 4 N_{\min}$ for rational $v$ in $[2/3, 1]$. The node notes that the contextual fraction is never defined as a supremum there; it appears only through certificates.

### The ceiling at eight

The PR box reaches CHSH value 4. The comparison theory says quantum correlations stop at $2\sqrt{2}$. What the Codex holds under that name is an algebraic identity in any ring with a star map, with no commutativity, scalars or order assumed. For $a_i^2 = b_j^2 = 1$, every $a_i$ commuting with every $b_j$, and $S = a_0(b_0 + b_1) + a_1(b_0 - b_1)$,

$$S^2 + [a_0, a_1][b_0, b_1] = 4, \qquad S^*S + (1+p)^*(1+p) + (1-q)^*(1-q) = 8,$$

with $p = a_0a_1b_0b_1$ and $q = a_0a_1b_1b_0$ (`landau_identity`, `chsh_sos_eight`) [DER-257]. For an integer-valued functional $\varphi$ that is additive and nonnegative on every $x^*x$, this gives $\varphi(S)^2 \le 8\,\varphi(1)^2$, and $\varphi(S) = 4\varphi(1)$ forces $\varphi(1) = 0$ (`tsirelson_state_value`, `pr_value_refused`). The node states the task (bound the CHSH value), the comparison class (hermitian involution settings with commuting legs, read by integer-valued positive functionals) and the measure, and adds "No minimum is claimed". The premises are each shown needed: a non-involution and non-commuting legs each break the Landau identity, and a non-hermitian involution breaks the sum of squares.

Two limits belong here. The commuting of the two legs is admitted as a hypothesis; tensor products derived rather than admitted are listed as open. And a positivity order on the ring, with $S^2 \le 8$ as an order statement, is also open. The node does carry an exact certificate over $\mathbb{Z}[\zeta_8]$, where $\sqrt{2} = \zeta_8 - \zeta_8^3$ exists, and it links to the earlier component node whose `sos_identity` is this certificate divided by $\sqrt{2}$ [TFQ-0661].

### Gaussian-integer readouts in a declared carrier

To speak of amplitudes at all, the band declares a carrier with a square root of $-1$. The dagger on finite relations is contra-involutive, $(R\,;S)^\dagger = S^\dagger ; R^\dagger$, and the observer pairing built on it has self-adjoint diagonal positivity [DER-61]; the canonical-chapter node for the same module records the same theorem list, including `no_rank_one_integer_complex_structure` and `positive_pairing_not_unique` [TFQ-0649]. The second is a small fact in the Lean file: $x^2$ and $2x^2$ are both nonnegative on the integers and differ at $x = 1$, so positivity does not single out one pairing.

Over $\mathbb{Z}[i]$ one node gathers a set of finite identities that carry physics names [DER-62]. The central one is the two-point Parseval identity

$$|z_0 + z_1|^2 + |z_0 - z_1|^2 = 2\left(|z_0|^2 + |z_1|^2\right),$$

and beside it stand projector norm completeness, the anticommutation $XZ = -ZX$, uniform overlap for three qubit bases, a nonzero Schmidt determinant for the Bell vector against zero for product vectors, conservation of a discrete charge, and the non-invertibility of a two-to-one merger. The node describes these as finite constructive model discharges "across IMG-02 through IMG-10". That phrase needs care. Each item is an identity in one finite model over $\mathbb{Z}[i]$, admitted with carrier multiplicity. The plans it names keep the status IMAGINED, and the graph's edges from this node to them are of kind "extends_to" and reach only some of them. Nothing here discharges a plan (reading, no node). The label "Landauer" there names a two-to-one erasure whose stated property is non-invertibility.

The same node holds the band's cleanest obstruction: $2a^2 \ne b^2$ for $b > 0$ over the integers, so no unscaled integer Hadamard matrix exists. The scaled matrix $\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ doubles norms; removing the factor needs $\sqrt{2}$.

The passage to a field is itself a declared step. $\mathbb{Z}[i]$ is not a field ($1+i$ has no inverse) while $\mathbb{Q}(i)$ is, and orthogonal complex structures on $\mathbb{Q}^2$ are classified as $\pm J_0$ [TFQ-0293]. A bilinear tensor balancing quotient identifies pairs under opposite phase shifts on the two factors, so composite norm readouts are well defined [DER-63]; the canonical-chapter node for the same Lean file names `balance_section` and `twice_project_square` [TFQ-0670]. A finite hermitianization gives a sesquilinear pairing with conjugate symmetry and a radical matching the form's radical, and one of its theorems is named `positive_form_does_not_select_complex_orientation` [TFQ-0617]. Projective frames are rigid in the sense of `frame_scalars_equal` and `mixed_ray_branch_rigidity` [TFQ-0618]. A finite state-effect readout is nonnegative and normalised (`frobenius_nonnegative`, `probability_normalized`) [TFQ-0619]. Certified preservers and unit-norm phases are treated with `form_positive` and `form_smul_self` as the named anchors [TFQ-0651]. Reachability of one ray from another by an exact rational unitary reduces to a two-squares condition, with the Pythagorean rotation taking $(5, 0)$ to $(3, 4)$ as the fixture [TFQ-0623]. Realification maps $\mathbb{Q}(i)$ matrix mechanics faithfully into real matrices by an injective algebra homomorphism preserving multiplication, transpose and Hermitian balance [TFQ-1027].

Several of these statements are terse in the DAG: they say only that the module "formalizes exact relations verified by Lean theorems" and name two to four. This chapter repeats the names and does not enlarge the claims.

### Non-selection of the Born rule, and the Hadamard obstruction

Two short nodes matter here. The first says that the quadratic rule $\mathrm{tr}(\rho E)$ is not uniquely selected by probability axioms alone: without contextuality or Gleason-type constraints the axioms admit a one-parameter family of valid readouts (`born_rule_nonselection_gen_wdp_65`) [TFQ-0579]. The second says that Hadamard unitarity is obstructed over $\mathbb{Q}$ by the irrationality of $\sqrt{2}$ [TFQ-0580].

The neighbours sharpen both. The amplitude-bridge node proves phase holonomy gauge invariant and records `phaseU_no_square_root` and `no_rational_exponentiation` [TFQ-0615], and one of its theorems is named `gauge_invariance_does_not_select_the_readout`. To work around the $\sqrt{2}$ obstruction, an exact rational bridge uses the Pythagorean unit $u = (3+4i)/5$, which has norm exactly 1 and generates an infinite non-torsion subgroup of $\mathbb{Q}(i)$ [TFQ-1026]. Interference is handled through the Sorkin quantities (`sorkin_I2_cross`, `sorkin_I3_biadditive`) [TFQ-0620], and rational phase boundaries through telescoping coboundaries and a gauge-invariant triangular holonomy [TFQ-0621].

Two later nodes replace slogans with witnesses. The first asks when a squared report descends to a function of the input squares. For an integer matrix $M$ the map $u \mapsto (Mu)_j^2$ is a function of the squares $u_i^2$ exactly when every row of $M$ has at most one nonzero entry (`descendsSq_iff_rowSparse`), and the same holds over $\mathbb{Z}[i]$ with the norm readout [DER-263]. The Hadamard map is the counterexample: the equal-square inputs $(1,1)$ and $(1,-1)$ go to squares $(4,0)$ and $(0,4)$. Averaging over a list of unit Gaussian integers with zero sum keeps the diagonal and kills every off-diagonal entry (`phase_average_dephases`), and a signed transfer matrix descends to report blocks exactly when it is lumpable. The layer is structural obstruction for the descent statements and formal distinction for the fixtures.

The second node supplies "drop-one" witnesses as actual matrices [DER-262]. The swap $S$ has no square root over the Boolean semiring and none over $\mathbb{Q}$, while over $\mathbb{Q}(i)$ there are exactly four, $W/2$ with $W^2 = 4S$, each with a non-real diagonal entry. Among these three carriers a half step of the toggle exists only in the one with $i$. The matrix $F_3 = \begin{pmatrix}1 & -1+i\\ 1+i & 1\end{pmatrix}$ satisfies $F_3^{H}F_3 = 3I$ and preserves every transition probability, yet no Gaussian-rational unitary and no nonzero antilinear map induces its ray map. A conditional conjugation passes the calibration tests and is not linear. The node says where it stops: real statements are carried over $\mathbb{Q}$ only, and continuity and Stone's theorem are open.

### Pauli strings and the anticommutation relations

The component node already holds the single-qubit `pauli_relations`, the CHSH sum of squares and a Choi-transpose fixture [TFQ-0661]. The band then builds the carrier properly. A Pauli string is a phase in $\mathrm{Fin}\,4$ with two Boolean lists, denoting $i^{\text{phase}} X^x Z^z$ with $Y = iXZ$. For every length $n$ the product is the matrix product on every basis state, the action is faithful, and the commutation sign is the symplectic form

$$\mathrm{symp}(a, b) = z_a \cdot x_b + x_a \cdot z_b,$$

so $ba = ab$ when it is false and $ba = -ab$ when it is true (`act_mul`, `act_faithful`, `mul_swap`) [DER-260]. The node's layer is formal distinction, with "no physical claim and no Hilbert-space completion"; linear combinations of strings, traces and the Clifford group action are left to later slices.

On that carrier, for every number of modes $n$, the Jordan-Wigner strings $\gamma_{2j} = Z^j X I$ and $\gamma_{2j+1} = Z^j Y I$ anticommute pairwise exactly when their indices differ, square to the identity and are Hermitian, so

$$\{\gamma_a, \gamma_b\} = 2\,\delta_{ab}\, I,$$

and on occupation lists the signed lowering and raising rules satisfy $\{c_j, c_k^*\} = \delta_{jk} I$ and $\{c_j, c_k\} = 0$ entrywise (`jw_clifford`, `car_matrix`) [DER-261]. Three fixtures carry the comparative weight. Without the $Z$ strings the family $XI, YI, IX, IY$ first fails at the pair $(0, 2)$, where the strings commute. One-mode parity superselection is not forced: the all-ones matrix $J = 2\rho$ is positive and does not commute with parity. And on the star graph $K_{1,3}$ the six hops through the two-particle masks close with sign product $-1$, although the site graph is a tree, while on a path no exchange exists. The node declares "no performed witnessing and no physical superselection law"; an abstract Clifford-algebra identification and the Fock construction are open. An earlier node on the CAR response witness records `eigenvector_equations` and `full_orthogonal_basis` over its finite carrier [TFQ-0616].

### Composites, cloning, and why the parameter is two

A unique tensor product is one of the eight unforced imports [TFQ-0695], and two nodes examine composites from outside. The first is a counting identity. With $K_d(n) = n + d\binom{n}{2}$,

$$4\left(K_d(nm) - K_d(n)K_d(m)\right) = d\,(2-d)\; n\,m\,(n-1)(m-1)$$

for all $n, m$ (`dimension_identity`), so for $n, m \ge 2$ the count is multiplicative exactly when $d = 0$ or $d = 2$, and among positive $d$ only $d = 2$ [DER-259]. For two qubits the real count is $9$ against $10$. The node shows what the real deficit hides: $\Delta = Y \otimes Y$ is trace-orthogonal to every product of real symmetric matrices, and the two states $I \pm \Delta$ agree on all such products and differ on $\Delta$. No integer $2 \times 2$ matrix that anticommutes with $X$ and $Z$ squares to $k^2 I$ with $k \ne 0$, which the node's title reads as Pauli $Y$ needing $i$. The node claims no minimum or bound, and it states a limit on its entanglement fixtures: separability is over $\mathbb{Q}(i)$, which is weaker than separability over $\mathbb{C}$. Its composite pairing is a declared admission, `composite_tensor_pairing_terms`.

The second node holds no-cloning as a Gram obstruction over $\mathbb{Z}[i]$. If a map preserves the Gram matrix of two inputs $\psi \otimes e$, $\phi \otimes e$ and sends them to $\psi \otimes \psi$, $\phi \otimes \phi$, then $z = \langle\psi, \phi\rangle$ satisfies $z z = z\langle e, e\rangle$, and because $\mathbb{Z}[i]$ has no zero divisors the two vectors are orthogonal or equal (`no_cloning_pair`) [DER-258]. Neither linearity nor unitarity is assumed. The same node bounds classical storage of a qubit: the task is transfer of an unknown qubit through a finite classical alphabet, scored on four equiprobable probes; the comparison class is all such letter lists, that is every measure-and-prepare qubit channel with rational data; the cost measure is the average survival $S$; and the value is $\max S = 3/4$, attained by $Z$ storage (`storage_bound`, `z_storage_attains`). The measure-and-prepare form is taken from the source as an admission, and the additivity of cloning maps enters as a hypothesis under `frame_additivity_terms`.

### Conservation and commutators as finite identities

Two nodes carry famous names with unusually explicit disclaimers. The discrete Noether ladder is "a finite Int identity with no physics reading": over dual numbers on the integers, with a two-point weight, if the weight is invariant under a supplied generator and the history is stationary at every interior point, then the charge $D_2L \cdot \xi$ is constant along the history (`charge_const`) [DER-107]. Each premise has a negative fixture. Angular momentum and energy are named as non-claims. The smooth tier over real configurations is owed, and the debt says exactly what it needs: an analysis host with real numbers and derivatives, entering as a declared host admission, with each premise again shown needed [OWE-46].

The commutator node is a trace identity. For all $n$ and all integer matrices $\mathrm{Tr}(AB) = \mathrm{Tr}(BA)$, so $\mathrm{Tr}(QP - PQ) = 0$ while $\mathrm{Tr}(cI_n) = nc$; hence for $n \ge 1$ and $c \ne 0$ no $Q, P$ satisfy $QP - PQ = cI_n$ (`no_ccr`) [DER-113]. It is a structural obstruction over the class of $n \times n$ integer matrices, "not a statement about quantum mechanics", and infinite-dimensional carriers are listed as owed. The obstruction is about finite integer matrix carriers and says nothing about nature (reading, no node).

### Gauge, toric and Regge models

The gauge-flavoured nodes are finite parity and rank statements on small complexes. On lattice models, adjacent dual plaquette syndromes uniquely identify the flipped bond between them [TFQ-0585]. Toric star syndromes sum to zero mod 2; tree errors are correctable while cycle errors lie in the syndrome kernel [TFQ-0586]. A toric syndrome correspondence records `commutation_quotient_dimension` and `quotient_at_L3` [TFQ-0622].

The fuller node works on finite cell complexes with star rows and plaquette rows over $\mathbb{F}_2$ and $k = E - \mathrm{rank}\,A - \mathrm{rank}\,B$. Its general statements are parity facts: the product of all star rows is the identity, an odd flux pattern is not the walk-parity syndrome of any configuration when every edge is traversed an even number of times, and an odd total charge gives Gauss-law sector count 0 [DER-205]. Everything else is decided on fixtures: five small cell surfaces with $k = 0, 2, 1, 1, 2$ and $k + V + F = E + 2$ on each, and sector counts $2^{E - V + 1}$ for even charge on five small connected graphs. The node is careful about what it did not derive: the identity $k = \dim H^1(S; \mathbb{Z}_2)$ for every closed surface and the sector formula for every connected graph are open, and the correctness of its rank function as a rank "is not a theorem". No minimum is claimed.

Constants for a thermodynamic comparison are held as exact cleared-denominator rational bounds for plaquette frustration, meron half-flux action deficits and scaling constants [DER-65], with the convergence side recorded under `connected_series_converges` and `s1_denominator` [TFQ-0676]. An instrument repeatability node gives zero criteria for norm and matrix numerators [TFQ-0675].

On the geometric side the projection-obstruction line holds a discrete Regge-Bianchi identity and a flat hinge characterisation on finite simplicial complexes, in two checked declarations [TFQ-0682], and a discrete quaternion algebra with a gauge-invariant trace of plaquette holonomy, where `commutator_is_neg_one` witnesses non-commutativity [TFQ-0683]. One node in this group corrects itself. Its headline speaks of curvature concentrating on codimension-2 bones in a relational spacetime complex, and its own scope note then says that its single checked theorem has a hypothesis equal to its goal after unfolding, "so on its own it carries no identity"; the additive cochain identity lives in a later node, and "no deficit angle and no spacetime reading is derived here" [TFQ-0608, DER-120]. The Schatten 1-norm is additive on orthogonal operators while the Schatten 2 and infinity norms are not [TFQ-0605].

### Boosts as maps that keep a supplied cone

With the interval $t^2 - x^2$ ($c = 1$) and the boost form supplied as terms [OWE-10600], a rational boost with $a^2 - b^2 = 1$ keeps the interval [DER-9708]. The boosts themselves form a commutative group: applying $(c, d)$ and then $(a, b)$ is the boost $(ac + bd,\ ad + bc)$, $(1, 0)$ is the identity and $(a, -b)$ undoes $(a, b)$. The Doppler factor $k = a + b$ multiplies under composition, $a - b = 1/k$, and every nonzero rational $k$ gives exactly one normalized pair $\bigl((k + k^{-1})/2,\ (k - k^{-1})/2\bigr)$, so the normalized rational boosts are the nonzero rationals under multiplication; positive $k$ keeps the time direction [DER-12600]. Velocity addition is that composition law read through $v = b/a$. Nothing here derives the interval or why the maps are linear; that is owed to a declared walk or step relation [OWE-10600]. [Derivation](../dag/derivations/09_information/rational_boost_group/README.md).

The scale is a separate readout. The dilation $(t, x) \mapsto (Lt, Lx)$ with $L > 0$ keeps the future cone exactly and multiplies the interval by $L^2$; it keeps every interval only when $L^2 = 1$, is then no boost, and commutes with every boost. The events $(1, 0)$ and $(2, 0)$ are both in the future cone with intervals 1 and 4, so the interval is not a function of cone membership [DER-12601], discharging [OWE-6393] in one spatial dimension. In two spatial dimensions the Euclidean and Manhattan cones are both kept by dilations and still differ, so dilation invariance fixes neither scale nor isotropy (Rust check). [Derivation](../dag/derivations/09_information/cone_dilation/README.md).

A declared walk gives finite propagation but, with one component, no mixing. On one Gaussian-rational amplitude per site of $\mathbb{Z}/p$ with the update $(Uf)(x) = a f(x-1) + b f(x) + c f(x+1)$ [OWE-10601], $U^n f$ at $x$ reads $f$ only within distance $n$, for any taps. If $U^\dagger U$ fixes one point mass and $p \ge 5$, then $\bar c a = 0$ and $\bar b a + \bar c b = 0$, so at most one tap survives and $U$ is a phase times the shift, the stay map or the shift back [DER-12602]. The bound $p \ge 5$ is needed: $\mathbb{Z}/3$ and $\mathbb{Z}/4$ have exact mixing circulants, and a two-component coined walk with the rational coin $\begin{pmatrix}3/5 & 4/5\\ -4/5 & 3/5\end{pmatrix}$ spreads (Rust checks). Nothing here ties the radius-$n$ cone to the interval of OWE-10600.

### Certified dynamics: bounds on declared models

A cluster of nodes concerns error bounds for a scheme the sources call certified adaptive quantum dynamics. One node states that under Hölder duality and contractive dual propagators the cumulative observable error is bounded by $B_O(K) = \|O\|_\infty \sum_k \|R_k\|_1$ [TFQ-0606]. Its recorded Lean theorems are only two zero-norm lemmas, so the Hölder bound is the node's statement and not one of its named theorems. A sibling node states the Pythagorean rate law $\nu_{\text{global}}^2 = \sum_e \nu_e^2$ across cut edges [TFQ-0610]. The theorem recorded with it, `duhamel_observable_bound`, is a Duhamel observable bound, not that rate law, and no theorem named for the rate law is recorded; the rate law is the node's statement and an open evidence gap. Step-error accumulation and refinement monotonicity, the edge-sum decomposition of trajectory residuals, and the short-time alignment of single-step residuals with summed edge rates are each three checked declarations [TFQ-0679, TFQ-0680, TFQ-0681].

The lower bound in this cluster is conditional in form and states its terms. Under an explicit Taylor remainder envelope $E_2(t) \le 24 g^2 t^2$, any nonnegative trace defect with initial slope $\nu_e$ satisfies

$$D_e(t) \ge \nu_e t - 24 g^2 t^2$$

(`short_time_two_site_defect_lower_bound`), with the envelope discharged on finite operator models and inhabited by $2\times2$, $4\times4$ and $8\times8$ witnesses [TFQ-0609]. Its sibling records the boundary: the full operator-valued derivation on general lattices lies beyond those formalised models [TFQ-0613]. A further node states the Jordan product, Lie bracket and traceless tangent space on the space it calls $A_1$ [TFQ-0612]; the theorems recorded with it are retraction and residual facts from a factorization module, so statement and theorem names do not match, and the Jordan-Lie statement is best read as the node's description of its setting, not as a checked theorem (reading, no node). Two Trotter nodes complete the group with `paired_bound` and `pair_normalization` [TFQ-0624] and the dimension and zero-mode laws `m1_dim_eq_8m` and `m1_zero_mode_law` [TFQ-0625].

### The imagined Cosmos extensions

Eight nodes in this band are plans. Their status is IMAGINED, they have no Lean file and no receipt, and each names the admission it would need.

The observer plan would build a functor from finite posets of local observer windows to residual quotients and transport holonomies, and read proper-time ticks from irreducible state-update counts; it needs `causal_poset_window_terms` [IMG-02]. The amplitude plan would bridge $L^1$ cochain transport defects to $L^2$ inner-product amplitudes by a discrete Parseval duality, and its own statement explains why it stays imagined: integer polarization uniqueness requires pricing reciprocity, capacity conservation and a fixed real-embedded $\sqrt{2}$ scalar action, and capacity conservation is a priced admission refuted by the counting capacity [IMG-03, OWE-14, OWE-15, OWE-16]. The finite quantum mechanics plan would connect to frame-function additivity, Born weights, Stinespring dilation and CPTP channels, and stays imagined because full frame additivity across multi-outcome projectors still requires discharging `frame_additivity_terms` [IMG-04]. The composite plan covers tensor products, Weyl-Heisenberg operators and mutually unbiased bases, and notes that in dimension 6 the existence of four such bases is open [IMG-05]. The variational plan would formulate path sums over finite cochain histories with Noether currents and conjugate commutation relations, under `discrete_variational_stationarity_terms` [IMG-06]; among the derived nodes with edges to it are the integer Noether identity and the finite no-go for the commutation relation [DER-107, DER-113]. The gauge plan would extend $C_2$ link holonomy to non-abelian gauge groupoids, Wilson actions, Gauss constraints and anomaly checks, under `gauge_group_fiber_terms` [IMG-07]. The gravity plan would couple dynamical edge lengths on 3D and 4D triangulations to a Regge-type action, building on the tetrahedral Bianchi identity and the combinatorial Gauss-Bonnet theorem, under `simplicial_metric_edge_terms` [IMG-08, DER-53]. The constructor plan would connect retention laws, merger erasure and strict measure monotonicity to finite constructor tasks and erasure bounds, under `bath_partition_terms` [IMG-09].

Two open obligations sit beside these plans. Uniform quantum circuits and BQP are owed as a conditional branch: phases, superposition, tensor products and the probability rule are "new premises (IMG-04), not forced by the classical route", and the node adds that neither a finite gate simulation nor a factoring algorithm decides whether NP is in BQP [OWE-60]. What is carried today is the classical reversible embedding $(x, y) \mapsto (x, y \oplus f(x))$ [DER-183]. Trace-distance contraction under depolarizing noise and qubit Bloch decay are owed because they need complex matrices; the models "are recurrences, not a physical device" [OWE-61], and the node carrying the neighbouring fault-tolerance recurrences lists the same two items as owed [DER-194].

### What is forced, what is admitted, what is missing

A band has no exit test, so the verdict here is a statement of standing. The spine's note is that these nodes are comparisons with known theories, targets to recover later, not foundations.

What is forced, inside each declared carrier, is a set of obstructions and identities. No valuation gives every context sum 1 on the 18-ray table, or on any context list with an odd number of contexts and every ray of even degree [DER-94, DER-116]. A repair floor and matched minimum for CHSH over rational local tables [DER-200]. The algebraic ceiling $\varphi(S)^2 \le 8\varphi(1)^2$ for commuting hermitian involutions [DER-257]. No unscaled integer Hadamard and no rational one [DER-62, TFQ-0580]. No finite integer solution of $QP - PQ = cI$ [DER-113]. The symplectic commutation sign and the anticommutation relations on Pauli strings for every length [DER-260, DER-261]. The dimension identity selecting $d = 2$ among positive parameters [DER-259]. These are forced in the sense that Lean checks them from the core host; they are forced about integers and lists.

What is admitted is everything that makes the comparison a comparison. The host [OWE-01], the cost target and the growth mechanism [OWE-03, OWE-04], and then, node by node, the carrier, the supplied tables, the cleared denominators, the commuting legs, the composite pairing, the additivity of maps, the measure-and-prepare form of storage. Above all the eight imports are unforced [TFQ-0695], the quadratic readout is not selected by probability axioms alone [TFQ-0579], and the complex field is a declared carrier [TFQ-0293].

What is missing is the passage from any of this to the theories named. Real and complex carriers, continuity, and infinite dimension are listed as open or owed by the nodes that reach for them. The smooth Noether tier is owed [OWE-46]; quantum circuits and noisy-history contraction are owed [OWE-60, OWE-61]. The eight extensions are plans [IMG-02, IMG-03, IMG-04, IMG-05, IMG-06, IMG-07, IMG-08, IMG-09]. Quantum realisability of the declared tables is listed as open by the nodes that use them [DER-164, DER-201]. No node in this band records a performed witnessing, and this chapter reads none of them as a claim about the physical world.

### Where this band touches the ladder

The band touches the ladder at three kinds of joint, and in each the direction of support runs from the ladder to the band (reading, no node).

The first is parity. The contextuality certificates, the Gauss-law sector counts and the toric flux obstruction are the same double-counting argument that the ladder's obstruction rungs use on edge lists; the toric node reads its odd-charge result off the Tseitin parity node, and uses the torsion pairing certificate to show that a single odd triangle of its projective plane is not an integer coboundary [DER-205, DER-161, DER-204].

The second is cost. The repair floors and contextual fractions are $L^1$ distances and negative masses with certificates by weak duality [DER-200, DER-201], the same cost language as the ladder's local-global and $L^1$ geometry layer, and the Schatten 1-norm additivity reads as an operator form of it [TFQ-0605] (reading, no node).

The third is the bridge at $\sqrt{2}$. The Hadamard obstruction, the Parseval identity and the algebraic ceiling at 8 all meet the ladder's conditional closure: the amplitude plan states that a pairing exists under capacity conservation, that capacity conservation is a priced admission, and that the counting capacity refutes it [IMG-03, DER-84, DER-85, OWE-15]. That is where the comparison with quantum theory is, at present, stuck. Recovering the theories from the first mark is the target. This chapter records how far away it is.

<a id="chapter-10"></a>

## 10. The ledger: receipts, authority and outside tools

*A story that asks to be checked must keep its own books, and must say who is allowed to sign them.*

### Where we are

The seven rungs of the spine tell the story from the first mark upward. This chapter stands beside the ladder and holds none of its results. It covers three small bands that the spine sorts off the ladder: replay, ledgers and syntheses (19 nodes), authority and receipts (10 nodes), and outside models and analysis (8 nodes). The spine describes them in plain terms. The first band holds records about the work. The second was carried from the governance repositories and is not part of the theory's spine. The third holds tools that assume a host with rationals or reals.

Bands have no exit test, so there is no verdict of met or not met to report here. What the bands share with the ladder is the bill. Every derived node in this chapter leans on the host admission [OWE-01]: the dependent type theory of Lean 4.33.0 is supplied and is not derived from the first mark. Several ledger nodes also lean on the supplied symmetry, composition, retention and cost admissions [OWE-03] and on the post-seal mechanisms of multiplicity, indexed family and dynamics [OWE-04].

Why does a story with receipts need a chapter like this? A receipt is only as good as three things outside it (reading, no node). Someone must be able to replay the record and get the same endpoint. The check that passes a receipt must not be mistaken for permission to act on it. And when the story borrows a number from the rationals or the reals, the loan must be written down with its terms. The three bands hold those three things, in that order.

### Replay, ledgers and syntheses

#### Preserved records and the audit chain

The oldest record is the plainest. The historical seed audit of 1 November 2026 is preserved with SHA-256 integrity checks and normalized claim-class counts, and it keeps the historical narrative separate from constructive Lean verification [DER-20]. This node has no Lean file. It is a record that a record exists unaltered, checked by a standard-library Python script, and it asserts nothing about the theory.

The minimal chain audit is a record of disagreement between two versions of the same world. It exhibits four concrete regressions in which the legacy `Represented.World` refuses an `addView` event that the simplified `HWorld` accepts, among them `oq08_singleton_discrepancy_regression` and `oq08_duplicate_view_regression`, and it shows that an adapted five-gate world commutes with the legacy one when the admission and retention costs are zero, $c_{\mathrm{adm}} = c_{\mathrm{ret}} = 0$ [DER-19]. The extension to multi-step traces lives on rung 6 [DER-28].

#### Replay as an equivalence

The central node of the band says what replay means. An adapter bridges the four-item minimal separation regime to the history-compression construction and proves that replaying a transition system is exactly applying the delta, `replay_eq_applyDelta`, with acceptance equivalent to the existence of a history (`accepted_iff_history`) and refusal equivalent to its absence (`refusal_iff_no_history`) [DER-33]. Occurrence pricing is additive across composed histories (`composed_cost`), and two histories may reach the same endpoint with different occurrence counts (`same_endpoint_different_occurrences`), so the endpoint alone is not the record. An accepted idle step is not a refusal (`accepted_idle_not_refusal`). The same node carries a four-pool multi-ledger world whose steps commute with the represented world under positive event cost and funded auxiliary pools, and it is paired with 365 bounded corpus cases and six kernel negative mutation controls [DER-33]. It reads as an operational specification with formal equivalences inside a supplied model (reading, no node); it uses the cost target, carrier multiplicity, indexed family and step dynamics admissions [OWE-03, OWE-04].

A canonical-chapter node states the summary claim: the tripartite architecture achieves synthesis closure under rooted accepted history replay across all 22 chapters [TFQ-0557]. Its Lean receipts are the same replay theorems, so it is best read as a ledger entry pointing at [DER-33], not as a separate result (reading, no node).

#### The debt the ledger cannot close

The band has one owed node. The source-level bridge between the prose definition WDP-CH01-D03 and the pinned legacy represented world remains open [OWE-12]. Much has been reduced. The five-gate world commutes at zero admission and retention cost, multi-locus view boundedness decomposes into singleton loci (`multi_locus_view_bounded_iff_all_singleton_loci`), positive auxiliary costs reduce to event-only admissibility under budget compensation (`positive_cost_budget_compensation_iff`), and a synchronized replenishment protocol bridges traces of arbitrary length from zero initial pools. What remains is named: the monotone exhaustion of unreplenished pools, the dominance of constituent singletons that blocks later multi-locus augmentation, the collapse of internal co-membership, and the degenerate case of zero event cost $c_{\mathrm{Ev}} = 0$. The node calls these irreducible admissions, and they keep it owed [OWE-12].

#### A ledger of obligations

One node turns the bookkeeping itself into a small algebra. It ports a five-obligation status ledger with three statuses, Open, ControlOnly and Discharged, in which a ledger whose five entries are all control-only passes the controls check and is still not closed end to end (`control_only_not_discharged`), and end-to-end closure fails when the first obligation is not discharged (`not_endToEnd_of_not_discharged`) [DER-56]. It then gives minimal-premise reductions and obstruction boundaries for eight open bridge obligations. A few examples show the grain. On a two-state carrier every autonomous deterministic orbit repeats by step 2. Among $k \ge 3$ disjoint probes of size $s \ge 3$ with $a \ge 1$ anchor slots, the inequality $ks + a \le 10$ holds only at $(k, s, a) = (3, 3, 1)$. Cycle calibration on incidences $(1,1)$ and $(2,1)$ fixes the weights uniquely,

$$ (w_1, w_2) = (c_2 - c_1,\; 2c_1 - c_2), \qquad 0 < w_1, w_2 \iff c_1 < c_2 < 2c_1, $$

while collinear incidences leave a one-parameter shift free. Of the 16 binary relations on Bool, irreflexivity with an inhabited off-diagonal holds exactly when $r_{FF} = r_{TT} = \text{false}$ and $r_{FT} \lor r_{TF}$ [DER-56]. These are formal distinctions and structural obstructions on small declared carriers. They sharpen the debts; they do not pay them. The DAG records the node as motivating the obligations, which stay owed.

A companion port of 18 theorems formalizes substrate admission certificates: a single-element carrier supports zero non-trivial distinctions, a monotone bounded refinement chain terminates within $N$ steps, and a transitive automorphism action forces uniform $\ell_1$ cochain edge weights [DER-58]. The same module supplies the receipts for a ledger entry that matters to the next band: the genesis bridges zero out authority effects and verify mathematical receipts without self-authorization (`mathematical_receipt_zero_authority`, `no_self_authorization`) [TFQ-0554].

#### Batch syntheses

Four nodes are batch ports, each a constructive Lean module with zero `sorry` and zero `Classical.choice`. They are collections, and the chapter reports them as such.

Batch 10 has 18 theorems. Composite dimension multiplicativity $K_d(4) = K_d(2) \cdot K_d(2)$ selects $d = 2$, and the Gaussian norm is multiplicative; the first-demand index is unique without decidability and is not a function of the reached regime; every valid step keeps the regime or adds one element [DER-72]. Batch 11 has 12 theorems on succession counts and duration readings. Its node is careful about one hypothesis: `size_iso` derives equal element counts from an assumed equality of component counts, which it does not construct from a regime isomorphism [DER-73]. Batch 12 has 19 theorems. A census of 144 engine declarations has capability counts between 6 and 10 and no initial member; a uniform rule erases separation without return; and an exact Gaussian-integer $2 \times 2$ numerator identity is stated with a diagonal-readout countermodel. The node adds that no simplicial Bianchi, curvature-holonomy or Gauss-Bonnet statement appears in the module [DER-74]. Batch 13 has 13 theorems and completes the Batch 9 to 13 synthesis chain across distinction floor, retention choice, tree gauge normalization, simplicial cohomology and Gaussian-integer readout invariants [DER-75].

#### Bridges between source texts

The remaining entries reconcile texts. One keeps two source lines apart: the Primitive Difference walk tracks minimal carrier state transitions, whereas Paper PO-000 establishes the factorized projection obstruction calculus [TFQ-0325]. One states an obstruction of the same shape as the one the governance band proves in its own module (reading, no node): if two states share a report projection but disagree on an independently declared validity bit, no report-level decider factors through the report projection alone [TFQ-0319]. The sameness refinement ledger records that $\mathrm{Same23}$ preserves triangle circulations while $\mathrm{Same24}$ and $\mathrm{Same25}$ enforce facial balance [TFQ-0391]. The sealed terminal statement bundles clauses (a) through (f) on inertia, non-spontaneous demand and refusal boundaries, satisfied by the terminal state [TFQ-0454].

Three bridge entries close the band. Antisymmetrization maps potential raising to a coboundary shift $2\,d_0 g$ and filters out symmetric defects [TFQ-0555]. The next node says, in its own words, that irreflexive cuts require cost at least 2 and that inert seeds require external supply to generate distinctions [TFQ-0566]. It names no task, comparison class or cost measure for that figure, and its Lean receipts carry no cost at all: `carrier_cut_challenge_floor_iff` states that an irreflexive cut whose related pairs are all separated by some observation exists if and only if some observation separates some pair, and `inert_seed_cannot_generate_irreflexive_cut` states that no such cut exists when every observation is constant. The figure 2 is therefore the node's wording and is not reported here as a minimum. The last says that asymmetric transition step costs prevent the reflection of an observation defect without what the node calls "physical compensation" [TFQ-0567]. That phrase is the node's own wording. Its receipts are finite: on a two-point carrier the two directed step costs differ (`asymmetricStepCost_ne`), and no symmetric pair defect equals that cost (`orientation_sensitive_pair_defect_nonreflection`). Neither receipt mentions compensation, and no physical claim follows.

### Authority and receipts

The witness-role adapter gate uses seven supplied tags. A same-tag request passes directly. A change of tag requires a declaration for that ordered pair, and an undeclared change is refused. The gate establishes declaration membership. The declared hypothesis and construction of the resulting token remain separate obligations [DER-341].

#### Reports and split fibers

This band was carried from the governance repositories. Its one idea is that checking and authorizing are different acts, and that a report can be too thin to support either (reading, no node). The idea enters as a factorization obstruction separating passive evaluator readout kernels from administrative authorization boundaries, stated over ten checked declarations [TFQ-0684]. A proposal-admission node supplies the two theorems that the ladder later takes up, `factorization_iff_fiber_constancy` and `equal_report_opposite_decision_no_decoder`, over declared finite carriers [TFQ-0626].

The fullest statement is a structural obstruction with finite fixtures, and its node says it carries no physical, organizational or LLM reading [DER-189]. Let $\rho$ be a report map and $v$ a validity predicate. A decision that reads only $\rho(x)$ is totally correct only if

$$ \rho(x) = \rho(y) \;\Longrightarrow\; v(x) = v(y), $$

so one fiber with two validity values blocks every report-only decision (`split_fiber_blocks_total_authorization`), while the identity report decides every validity. For a terminalizer into three values, authorized, rejected and unresolved, the acceptance bit decides validity if and only if the terminalizer is acceptance-sound and acceptance-complete (`acceptance_bit_decides_iff`). Under a supplied premise that no total decider exists in a declared class, no terminalizer whose acceptance bit lies in that class is acceptance-sound, rejection-sound and closed at once, and countermodels on Bool show that each of the five hypotheses is needed [DER-189]. The premise is an input. The node says in terms that no Rice or halting theorem is used and that no minimum is claimed. It also records that site labels play no part: report-only authorization does not read them, so separation of sites is neither needed nor sufficient in the toy model, by definition. Over the zero-equivalence kernel of rung 2 [DER-05], a decision reading only the residual class exists if and only if validity is constant on its classes (`pd_quotient_decision_exists_iff`) [DER-189].

The finite observer table checks which claim labels can coexist and gives an indifferent policy that agrees with the witness. An intact payment gate requires its external grant for every proposal [DER-366]. The [observer derivation](../dag/derivations/06_wdp/observer_readout/README.md) records the Lean declarations and the 300 rows compared with Rust.

A passing Woland recheck can describe two run endings with different final manifests. A decoder of that report alone must withhold a pass to stay sound. A trusted observation of manifest equality resolves both verdicts [DER-367].

When an admitted successor changes the command and source, a passing recheck applies only while the original acceptance is current and its checked manifest remains final. Stale acceptance takes precedence over a stale manifest. Either comparison alone loses a verdict distinction [DER-368].

Once the successor has its own replayed recheck, that result controls the verdict. A blocked or mismatched check stays open, as does a check of a stale manifest. A correctly bound check on the final manifest passes at exit zero and fails otherwise [DER-369].

Woland selects the newest eligible recheck by replaying each candidate observation against its historical prefix and the continuations effective there. A blocked matching pair is eligible. A later continuation cannot rebind an earlier observation [DER-370].

Only the selected pair determines the verdict. A stale acceptance takes precedence over blocking. For a current unblocked pair, receipt binding and the final manifest determine whether the exit status can decide [DER-371].

The stale-acceptance reason identifies the first mismatch in checker, command, or source. Receipt binding checks the initial task between command and source. An unbound action source imposes no receipt source comparison [DER-372].

#### Machines, codes and replay binding

The extension to machines is an operational specification with finite obstructions, and it disclaims Turing completeness, any halting or Rice statement and any P versus NP statement [DER-190]. A direct machine with a declared halt state halts in one step exactly when its configuration is in that state. A machine encoded as a halt token followed by one five-token frame per rule decodes back to itself, so the encoder is injective, with length

$$ |\mathrm{encode}(M)| = 5 \cdot \#\mathrm{rules}(M) + 1. $$

A control-only report takes one value on two halting presentations that a content contract separates, so it cannot decide that contract, while a reading observer can on halting presentations. In the finite replay model a replayed status implies that the observed submission equals the bound one (`replayed_status_requires_bound_submission`), verification ignores the self-pass field (`verify_ignores_selfPass`), and a verified result receives either authorized or open from two different policies (`terminal_policy_is_not_selected_by_verification`). The node notes that replay equality here is structural, not a digest [DER-190].

#### Receipts without authority

Four canonical-chapter nodes say the same thing at the level of receipts. Observation receipts record evaluator status without conferring authority, so acceptance does not entail authorization (`acceptance_does_not_entail_authority`) [TFQ-0589]. Measurement packets require an unbroken calibration chain with non-negative uncertainties and documented procedures [TFQ-0590]. Receipt verification is logically independent of administrative jurisdiction or policy authority [TFQ-0592], and the model check of deterministic witnesses is invariant under jurisdiction flags [TFQ-0570]; both list the theorem `receipt_verification_independent_of_jurisdiction` among their receipts.

#### Assert or demur

The policy node is a formal distinction, and its words knows, authorization, determination and truth are labels for definitions [DER-123]. The response policy asserts a claim if and only if the family knows it, and otherwise demurs with a retained residual list; a demurral carries a pair of data with equal signatures and unequal claim (`demur_carries_witness`). Under the named admission ScopedSound, which is a hypothesis on the rule, no rule authorizes a claim with a residual. On a nonempty carrier the rule `knowsB` authorizes two constant claims that agree nowhere (`authorization_not_correctness`), and every family knows two claims that agree nowhere (`determination_not_truth`). For pair claims, sameness is never supported and apartness is never refuted, and sameness survives all extensions if and only if $x = y$ (`same_survives_iff_eq`). No minimum is claimed, and any derivation of ScopedSound is listed as open [DER-123].

The last entry concerns games: a belief game quotient over declared finite carriers, with the transport theorems `reach_transport` and `budget_transport` [TFQ-0653].

#### No change, and what is owed

One entry writes the fibre criterion out for four situations that the governance repositories name separately, and adds no criterion of its own [DER-349]. Local green with global red is three situations: a wrong rule with nothing lost, where one red all-green presentation makes every all-green presentation red (`lggr_all_green_red`); lost information, where a red and a green presentation share the all-green report and no decoder exists (`lggr_mixed_green_no_decoder`); and a report that no presentation gives, which earlier nodes hold [DER-15, DER-117].

In a two-situation routing experiment the same public report requires two different actions. A responder satisfying DER-349's `Correct` contract must request more information. Repeating the report costs 1 and leaves the obstruction in place. Inspecting the route costs 3 and is optimal among the declared finite plans. A separate grant still governs dispatch. The experiment records which inputs are supplied and where both inferences fail [DER-9134]. [Derivation and replay](../dag/derivations/integration/der_9134_actor_report_observation.md).

A response is an action or a request for more observation. With $Q$ the report and $f$ the needed action, a responder $\rho$ is correct when

$$ \rho(Q(p)) = \mathrm{act}(a) \Rightarrow a = f(p), \qquad \rho(Q(p)) = \mathrm{ask} \Rightarrow \exists q,\; Q(q) = Q(p) \wedge f(q) \ne f(p). $$

A correct responder answers $f$ where it is constant on the report class and asks where it is not, so two correct responders agree on every occupied report (`correct_unique`). Saying "nothing to change" on a class that holds a presentation needing a change is refuted, and so is asking on a class with one needed action (`silent_answer_refuted`, `reflexive_ask_refuted`). No action is singled out: no change is one value of $f$.

An obligation is outstanding, discharged, waived, superseded or refused, and only a discharge establishes what was owed. Under a supplied certification rule, an obligation that is not discharged anywhere along a dependency path blocks certification at the start of the path (`no_promotion`). Two ledgers with one summary that differ in what is established refute every decoder of that from the summary (`handoff_no_decoder`). Fifteen simulated control-room fixtures are recomputed in Rust, with planted errors refused; their rules for an empty report class, stale evidence, authority labels and handoff have no Lean statement [DER-349].

The statements are over supplied models. A proposal type with a no-change variant in a running engine, authority beyond supplied labels, time and stale evidence, dependent sensors, and whether the admitted model contains the actual situation are owed, and the last cannot be discharged by replay inside the model [OWE-121].

#### Glossary of the six accountability names

The governance repositories use six short names for these situations. Each is one reading of the fibre criterion above or a debt beside it, and none adds a criterion (reading, no node). The expansions are the ones the source repositories use.

| Name | Stands for | In plain words | In the theory |
| --- | --- | --- | --- |
| LGGR | Local Green, Global Red | Every local check passes, and the whole is still wrong. | Three kinds: a wrong rule with nothing lost (`lggr_all_green_red`), lost information (`lggr_mixed_green_no_decoder`), and a report that no presentation gives [DER-349, DER-162, DER-117]. |
| SPT | Silent Parrot Test | The right answer may be "change nothing", and saying so needs a reason. Neither a needless change nor reflexive waiting passes. | No change is one value of the needed action. A correct responder answers where the action is constant on the report class and asks where it is not (`correct_unique`, `silent_answer_refuted`, `reflexive_ask_refuted`) [DER-349]. |
| KWIK | Know What It Knows | Keep what is established apart from what is assumed, observed or guessed, and state its scope. | A conclusion survives fewer presentations or a finer report, and can break under more presentations or a coarser report (`fiberConstant_restrict`, `fiberConstant_refine`, `enlarge_breaks`, `coarsen_breaks`) [DER-349, TFQ-0626]. Whether the actual situation is among the admitted presentations is owed [OWE-121]. |
| KWIO | Know What It Owes | Every open obligation stays visible, and closing one is not the same as meeting it. | Five states, and only a discharge establishes (`closed_not_establishes`). An undischarged obligation on a dependency path blocks certification (`no_promotion`), and a handoff summary that loses what is established has no decoder (`handoff_no_decoder`) [DER-349]. |
| PEA | Proposal, Evaluation, Authorization | Three separate roles. A passing check never by itself ends, merges or ships anything. | One report class with two validity values blocks every report-only authorization (`split_fiber_blocks_total_authorization`) [DER-189, TFQ-0684]. Authority beyond supplied role labels is owed [OWE-121]. |
| CRC | Control Room Collapse | The local displays reassure while the global state is unsafe or unjustified. | No new mechanism: lost information, as in the second kind of LGGR, followed by an ending the evaluation does not support. Simulated control-room fixtures are recomputed in Rust [DER-349]. Time, stale evidence and dependent sensors are owed [OWE-121]. |

### Outside models and analysis

#### Enclosures

The third band is where the story borrows arithmetic. Its nodes compute with exact rationals and anchor the computation in Lean statements over the integers with cleared denominators. Sums, negatives and differences of enclosures enclose, products of nonnegative enclosures enclose, and outward rounding to a grid only widens (`add_encloses`, `mul_encloses_nonneg`, `round_down_le`, `round_up_ge`) [DER-179]. The check then works at stated points and orders: Machin enclosures of $\pi$ for 2 to 12 terms lie inside the Archimedes bracket

$$ \tfrac{223}{71} < \pi < \tfrac{22}{7}, $$

and $\ln(\exp x)$ contains $x$ for 17 rationals in $[-4, 4]$. The port also repairs two defects of its source in the logarithm enclosure. The amplitudes $3/\pi$ and $9/\pi^2$ are reported as host-value enclosures, numbers of the continuum host and not outputs of a finite cochain. Soundness at other points or orders, mixed-sign products in Lean, and any physical reading of $3/\pi$ are open and not carried [DER-179].

#### Defect carriers and the constant that must be true

A defect carrier encloses the exact value whenever the declared constant is a true bound [DER-180]. The worked case is the trapezoid rule for $x^2$ on $[0,1]$ with $N$ panels and $h = 1/N$, whose error against $1/3$ is exactly

$$ \frac{1}{6N^2} = \frac{M_2}{12}\,h^2, \qquad M_2 = 2, $$

for every $N$ (`trapezoid_square_error`), and with the understated constant $M_2 = 1$ the enclosure misses $1/3$ at every $N \ge 1$ (`understated_constant_misses`). Refinement refuses carriers whose declared observables differ, because two valid enclosures of different values can meet in a set containing neither [DER-180].

Extrapolation gets the same treatment. Neville's tableau at $x = 0$ returns $f$ exactly on 40 polynomials of degree below the node count in $x = L^{-p}$, and data $f + c/L^3$ with $c \ne 0$, extrapolated as if the power were 1, do not return $f$ (`neville_wrong_power`). Every output is labelled an uncertified extraction proxy, the value at zero of an interpolating polynomial and not a certified limit, and the label travels with the value [DER-181].

Both nodes point at the band's debt. That a declared constant bounds the defect, or that an observable has a polynomial finite-size expansion with bounded remainder, is not derived for any observable of the programme; the source modules take the constants as constructor arguments [OWE-50]. The admission buys an enclosure or a proxy for a named observable. The discharge asked for is a stated regularity bound or a finite certificate of the constant.

#### One check for every $n$

Forward-difference certificates work over a rational carrier $Q$ and make no real-valued claim [DER-207]. If the $d$-th forward difference of a polynomial is constant and the polynomial and its first $d$ differences are nonnegative at $n_0$, then it is nonnegative at every natural $n \ge n_0$ (`nonneg_from`). The instance is

$$ \frac13 - \frac{2/3}{n} \;\le\; \frac{n+2}{3n} \;\le\; \frac13 + \frac{2/3}{n} \qquad (n \ge 1). $$

The node states its bound in full. The task is to bound $|a_n - 1/3|$ for $a_n = (n+2)/(3n)$; the comparison class is the constants $C$ with $|a_n - 1/3| \le C/n$ for every $n \ge 1$; the cost measure is the value of $C$ in $Q$. Every $C$ in the class satisfies $C \ge 2/3$ (`third_rate_constant_least`), and $C = 1/3$ fails at $n = 1$. The rate fails at $n = 0$, where $0^{-1} = 0$ in $Q$. Refined Riemann sums at every depth and any real-valued limit are open [DER-207].

#### Recurrences and routing

The fault-tolerance recurrences are declared recurrences, not physics, and say nothing about any device, code or noise model [DER-194]. Rationals are carried with cleared denominators and limits are explicit bounds. The repair queue $q_{t+1} = \max(0,\, q_t + d)$ is bounded for every start if and only if $d \le 0$. For the concatenation recurrence $p_{k+1} = c\,p_k^2$ with $c = C/E$ and $p_0 = P/F$, the sequence tends to zero if and only if $CP < EF$, with a fixed point at ratio 1 and divergence above it (`threshold_trichotomy`). A viability conjunction joins the supply drift condition to an overhead growth criterion (`model_viable_iff`). The trace-distance and Bloch-decay sections of the source need complex matrices and are owed elsewhere [OWE-61].

Two routing entries complete the band: finite routing over declared finite carriers, with the theorems `transports_closed` and `fixed_point_stationary` [TFQ-0674], and a separation between unprofiled routes and refuted routes under declared profile predicates (`outside_profile_ne_refuted`, `refuted_route_requires_profile`) [TFQ-0698].

### What is forced, what is admitted, what is missing

Nothing in these bands is forced in the spine's sense, because none of them is a rung. Given their admissions, the bands establish equivalences and obstructions in supplied finite models: replay equals delta application [DER-33], a totally correct report-only decision requires validity constant on fibers [DER-189], and enclosure arithmetic is sound at the stated operations [DER-179].

Admitted throughout is the host [OWE-01]. The ledger band also uses the cost, retention, multiplicity, family and dynamics admissions [OWE-03, OWE-04]. The governance band supplies its no-decider premise and the ScopedSound hypothesis as inputs [DER-189, DER-123]. The analysis band admits the reading of integer statements as rational ones and treats continuum numbers as host values [DER-194, DER-179].

Missing are three named debts. The bridge from the prose world to the legacy represented world is open, with four residual admissions listed [OWE-12]. The regularity constants behind every defect carrier and extrapolation are declared, not derived [OWE-50]. The operational and institutional layer of the accountability instances is open in every item [OWE-121]. The spine counts 18 derived and 1 owed in the ledger band, 18 derived and 1 owed in the governance band, and 7 derived and 1 owed in the analysis band.

### Where these bands touch the ladder

The ledger band is tied to the ladder at many points. The replay adapter draws on rung 2 and rung 3 nodes [DER-06, DER-08, DER-24] and feeds rungs 4, 5 and 6 [DER-70, DER-37, DER-57]. The chain audit draws on rung 7 and rung 3 [DER-16, DER-17, DER-18] and feeds rung 6 [DER-28]. The obligation reductions motivate owed nodes on rungs 1, 3, 5 and 6 [OWE-05, OWE-06, OWE-07, OWE-13, OWE-10, OWE-08], and the open bridge is required by a rung 6 node that is derived only conditionally on it [OWE-12, DER-12]. The batch syntheses feed rung 3 and rung 6 [DER-136, DER-134, DER-106] and motivate two rung 7 debts [OWE-24, OWE-25].

The governance band touches the ladder less often, and in both directions. The authorization boundary uses the zero-equivalence kernel of rung 2 [DER-05], and the authorization machines extend a rung 7 node [DER-187]. Fiber constancy for proposal admission is taken up on rungs 4 and 6 [DER-117, DER-173, DER-195]. The assert-or-demur policy draws on a rung 4 node [DER-101].

The analysis band touches the ladder almost only through the host [OWE-01]. Its certificates and its debt have no downstream edges in the DAG [DER-207, OWE-50]. That is the shape of a toolbox (reading, no node): the ladder may pick these tools up when a rung needs rational bounds, and until it does they are recorded as available, with their terms.

### Integrated rung results (2026-11-13)

The integration adds the following 19 nodes, without converting their open obligations into derived results:

- [DER-400] (DERIVED): Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool.
- [DER-401] (DERIVED): Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers.
- [DER-12100] (DERIVED): Former closure: one grammar of carriers (Unit, Empty, proofs of one proposition, product, arrow, subtype, quotient, Sigma with formed index, Pi with formed fibres, single-constructor W types, onto images) built from a sort with at most one point has at most one point.
- [DER-402] (DERIVED): Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table.
- [DER-403] (DERIVED): Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality.
- [OWE-200] (OWED): Host status of the pricing principles: whether excluded middle, Boolean comprehension, unique choice and unique choice into Bool are provable, refutable or independent in Lean core without choice.
- [OWE-201] (OWED): Two-ness outside the three comparison classes of DER-401: a host-wide statement that no construction from a one-point supply yields two distinct points.
- [OWE-202] (OWED, discharged by DER-800): The fixed-carrier unordered pointing schema has the binary-selection price.
- [DER-600] (DERIVED): One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced.
- [DER-500] (DERIVED): Naturals Recovered from Succession: Three Priced Clauses, the Forced Composition Law, and Counting as the Count of Occurrences.
- [DER-501] (DERIVED): Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding.
- [DER-502] (DERIVED): Single-Shot Source Coding over Integer Counts: n^n <= 2^(sum n_i l_i) * prod n_i^n_i for Prefix Codes, Met within One Bit per Symbol by Shannon Lengths.
- [DER-503] (DERIVED): OWE-41 as Worded on Listings Is Refuted: the Fixture clearedRev Meets Every Hypothesis and Misses the Cost Bound.
- [OWE-250] (OWED): Naturals Recovered without the Host's Nat as Iteration Index or the Host's List as Histories.
- [OWE-251] (OWED): Recursion and the Sum on an Abstract Succession Structure as Functions rather than Relations.
- [DER-700] (DERIVED): Presentation Isomorphisms Are Fixed by Their Two Forward Maps; Associativity, Units and Inverses as Equalities of Records; the Pair Map Does Not Fix the Record.
- [DER-701] (DERIVED): Univalence for Presentations Relative to the Host: Isomorphic Presentations Are Identified in the Quotient; with Lean's Equality the Untruncated Form Holds Exactly at Presentations with No Automorphism but the Identity.
- [OWE-350] (OWED): Untruncated Univalence for Finite Presentations in a Host with Univalent Identity Types, and Whether It Arises from the Codex Itself.
- [DER-702] (DERIVED): A Checker of the Codex's Own for Reach: Certificates of Moves, a Boolean Checker, Sound and Complete for Word Rewriting over Admitted Marks.
- [DER-703] (DERIVED): The Checker's Inputs Are Words over Marks: Rule Systems, Certificates and Whole Inputs Encoded with One Separator, Decoded Back, and Checked from One Word.

The OWE-41 refutation is linked as [DER-503]; OWE-41 remains open for an explicit replacement. The active TFQ-0689 and TFQ-0552 integer-division claims are qualified, and the TFQ-0571 dimension claim is narrowed to its actual theorem. These are scope corrections, not new bridges.

<a id="dag-index"></a>

## Foundation audit corrections

For supplied incidences with two poles and declared links, agreement on local equality leaves cross-incidence recurrence underdetermined. A locally distinct filling respecting the links exists exactly when the generated equivalence keeps each local pair distinct. Every respecting filling factors uniquely through the quotient, which records the forced equalities. Adding a proposed equality tests its possibility. The Rust finite cases exercise the shared and fresh fillings, link completion, and the three-link obstruction. [DER-9140]. [Derivation](../dag/derivations/09_information/der_9140_incidence_identity.md).

An end exchange assigns to each incidence an involution of the two end labels. The generated identification keeps each local pair apart exactly when the renamed links do (`no_local_collapse_iff_renamed`), and a completion exists for the links exactly when one exists for the renamed links (`completion_invariant`). This is a formal distinction. It selects no end, it states no minimum, and it fixes no comparison class and no cost measure [DER-707](atlas_claim_ledger.md#der-707). The node discharges [OWE-3978](atlas_claim_ledger.md#owe-3978). [OWE-44](atlas_claim_ledger.md#owe-44) stays open.

On `k` incidences the poles are `0 .. 2*k`, and each subset of the unordered pairs is one presentation. The presentation is faithful when the two poles of each incidence stay in different classes, and two-point when it is faithful and has exactly two classes. The kernel checks give `(2, 1, 1)` and `(64, 7, 2)`. Three incidences have 15 unordered pairs, so 32768 presentations. The Rust loop on the same presentations returns `(32768, 243, 64)`. This count is not a minimum: no comparison class and no cost measure are fixed [DER-708](atlas_claim_ledger.md#der-708). The node discharges [OWE-3979](atlas_claim_ledger.md#owe-3979). [OWE-44](atlas_claim_ledger.md#owe-44) stays open.

A carrier tagged by `k : Bool` is the pair `(k, b)`. Each tag has one point per bit, and both tags share the frame numeral 7. The two points with the same bit differ. The readout-preserving map from tag false to tag true is `sect true` composed with `read false`, and every other such map agrees with it on every point. The seven theorems use no axioms. This distinction is not a minimum: no comparison class and no cost measure are fixed [DER-709](atlas_claim_ledger.md#der-709). The node discharges [OWE-3980](atlas_claim_ledger.md#owe-3980). [OWE-44](atlas_claim_ledger.md#owe-44) stays open.

With a supplied rational Hamiltonian and a five-state fixture, momenta minus one and one have equal energies and opposite polynomial slopes. Identity updates preserve that collision. One admitted clamped shift separates the pair and is a shortest separating word. For the supplied Compression data, the behavioral relation pulls back along the compression. Rust compares the declared small grids with Moore refinement, covering 14,040 pairs. The formula, grid, and updates are supplied modelling inputs. [DER-9141]. [Derivation](../dag/derivations/09_information/der_9141_energy_slope_recovery.md).

For a supplied finite list in the constructed rational field Q, summation commutes with division by a common denominator. Dividing each entry by the nonzero sum of the list gives total one. The two-unit fixture gives two halves; the integer-quotient counterexample gives total zero. Rust checks exact reduced fractions on finite nonnegative count lists and refuses zero or overflowing totals and invalid indices. The Lean result establishes the rational sum identity under its stated premise. [DER-9142]. [Derivation](../dag/derivations/09_information/der_9142_rational_multiplicity_normalization.md).

### Finite repair and return derivations

The finite repair results cover rational weight blocks and the joint attainment of cycle minima [DER-9136, DER-9137, DER-9138, DER-9139]. The supplied weights and repairs also support Gaussian-rational width, sector readouts, and a pairing that the aggregate repair cost can erase [DER-9200, DER-9201, DER-9202, DER-9203]. The paired-cycle and return derivations check polarization, the four-position identity, and the additional premises for an exact four-step orbit [DER-9144, DER-9145, DER-9146, DER-9147].

Two supplied free partners on the same carrier can generate a four-step return through composition. Eight positions suffice and are necessary for that task in the indexed comparison [DER-9151]. [Derivation](../dag/derivations/06_wdp/paired_partner_return/README.md).

Two cycle charts with one shared root and one additional shared vertex attain their separate repair minima together exactly when the feasible overlap intervals meet. Unit-price shared-root cycles also realize the stated normalized rational profiles [DER-9152]. [Derivation](../dag/derivations/06_wdp/repair_mass_bridge/README.md).

The paired-partner orbit supplies the four-return order. Shared staging and a common anchor preserve the pairing, while squared-coordinate readout descends for exactly the row-sparse matrices in the denominator-cleared comparison [DER-9153]. [Derivation](../dag/derivations/06_wdp/return_pairing_bridge/README.md).

A declared scalar field with the required normalized roots and unit pairs gives the same sector masses as the finite rational refinement. The checked lift recovers the conditional normalization statement with its carrier and phase inputs exposed [DER-9154, IMG-03]. [Derivation](../dag/derivations/06_wdp/conditional_coordinate_lift/README.md).

For three supplied split cycles sharing a root and overlap, pairwise attainment yields one overlap value and a separate attaining potential for each. For four nonempty closed intervals, the twelve directed inequalities give a common point and each is needed in the specified grammar [DER-9155]. [Derivation](../dag/derivations/06_wdp/four_interval_gluing/README.md).

The Lean replay enumerates all 4,096 masks for the four-interval criterion. Its acceptance test is equivalent to soundness for arbitrary integer endpoints, and the unique accepted mask selects all twelve cross inequalities [DER-9158]. [Derivation](../dag/derivations/06_wdp/interval_candidate_search/README.md).

Pairwise joint attainment in a supplied finite family of split cycles gives one potential attaining every minimum when only the root and overlap are shared. Identifying another vertex can prevent joint attainment [DER-9156]. [Derivation](../dag/derivations/06_wdp/shared_carrier_gluing/README.md).

On a supplied carrier whose charts share only the root and overlap, the costs of one jointly attaining potential give normalized weights equal to the squared coordinate masses under supplied rational roots and unit pairs [DER-9157]. [Derivation](../dag/derivations/06_wdp/attained_carrier_coordinate_lift/README.md).

## DAG index

Each row corresponds to one DAG node. The ledger carries its exact recorded statement and evidence references. “In chapters” indicates a citation in the consolidated prose.

## Omega Engine evidence and resource contracts

A retained journal pin rejects a strict prefix and identifies the recoverable single-segment tail [DER-373, DER-374]. Fresh reservations preserve call, token and cost limits. Unresolved charges remain counted, and settlement within a reservation preserves the limit [DER-375, DER-376]. Learned guards depend on scoped observations and the external admission and health results [DER-377].

Acknowledged requests replay their stored outcome. Child receipts require all bound parents, and signed attestations stay expired as the verifier clock advances [DER-378, DER-379, DER-380]. True-negative counts are needed to identify a false-positive rate. Panels under the same false-discovery bound can be pooled by adding their counts [DER-381, DER-382].

A crash before a non-idempotent effect and a crash after the effect can leave the same durable journal and pin. Retry then either omits the effect in the first history or repeats it in the second. A trustworthy per-effect readback supplies the missing distinction [DER-383].

<!-- atlas index: generated by tools/atlas_receipts -->
| Claim | Bucket | Place | In chapters |
| --- | --- | --- | --- |
| [DER-52 · Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration](atlas_claim_ledger.md#der-52) | DERIVED | Information | Yes |
| [DER-53 · Tetrahedral Bianchi Identity, Cochain Curvature vs. Regge Deficit Split, Combinatorial Discrete Gauss-Bonnet, and Lattice Light-Cone Calibration](atlas_claim_ledger.md#der-53) | DERIVED | Obstruction geometry | Yes |
| [DER-54 · Abstract Cochain Window Trichotomy, Degree-1 Quotient Descent iff d1 o d0 = 0, and Three-Class Diagnostic Classifier](atlas_claim_ledger.md#der-54) | DERIVED | Obstruction geometry | Yes |
| [DER-55 · Hollow-Tetrahedron H^2(S^2; Z) Monopole Obstruction and Primal-Dual L1 Duality, 4-Simplex Pentachoron Exactness, and Discrete Cayley Orthogonality](atlas_claim_ledger.md#der-55) | DERIVED | Obstruction geometry | Yes |
| [DER-56 · Constructive Five-Obligation Ledger Algebra and Minimal-Premise Reductions for OWE-05 through OWE-10, OWE-12, and OWE-13](atlas_claim_ledger.md#der-56) | DERIVED | Replay, ledgers and syntheses | Yes |
| [OWE-01 · Constructive Type-Theoretic Host Substrate (S0)](atlas_claim_ledger.md#owe-01) | OWED | Floor | Yes |
| [OWE-02 · Oriented Off-Diagonal Mark Witness (S1)](atlas_claim_ledger.md#owe-02) | OWED | Floor | Yes |
| [OWE-03 · Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5)](atlas_claim_ledger.md#owe-03) | OWED | Distinction | Yes |
| [OWE-04 · Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)](atlas_claim_ledger.md#owe-04) | OWED | Succession | Yes |
| [DER-01 · Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution](atlas_claim_ledger.md#der-01) | DERIVED | Floor | Yes |
| [DER-02 · Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra](atlas_claim_ledger.md#der-02) | DERIVED | Distinction | Yes |
| [DER-03 · Root-to-Two-Point Carrier Bounds, List-Length Radix Bound, and Symmetry Floor (OQ-01 / RT-03 / N16)](atlas_claim_ledger.md#der-03) | DERIVED | Floor | Yes |
| [DER-04 · Mirror Non-Identification and Internal-vs-External Asymmetry](atlas_claim_ledger.md#der-04) | DERIVED | Distinction | Yes |
| [DER-05 · Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination](atlas_claim_ledger.md#der-05) | DERIVED | Distinction | Yes |
| [DER-06 · Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge](atlas_claim_ledger.md#der-06) | DERIVED | Distinction | Yes |
| [DER-07 · Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01)](atlas_claim_ledger.md#der-07) | DERIVED | Information | Yes |
| [DER-08 · Quotient-Refinement Round Bound and Explicit-vs-Derived Accounting Gap (OQ-05 / RT-09)](atlas_claim_ledger.md#der-08) | DERIVED | Succession | Yes |
| [DER-09 · Five-Mode Refusal Hierarchy and Tagged vs Untagged Reification](atlas_claim_ledger.md#der-09) | DERIVED | Succession | Yes |
| [DER-10 · Exact 16/1024 Two-Step Retaining Laws, 4/1024 Drift-Free Law, and Multi-Step Idle Drift (OQ-03 / RT-02)](atlas_claim_ledger.md#der-10) | DERIVED | Succession | Yes |
| [DER-11 · Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)](atlas_claim_ledger.md#der-11) | DERIVED | Information | Yes |
| [DER-12 · Simplified-Model WDPWorld / HWorld Guarded Commutation at Zero Admission/Retention Cost (OQ-08)](atlas_claim_ledger.md#der-12) | DERIVED | Identity of presentations | Yes |
| [DER-13 · F2 vs Z Triangle/Tetrahedron Coboundary d^2 = 0, Orientation Intertwiner, and Vortex Defect (OQ-02 / RT-04)](atlas_claim_ledger.md#der-13) | DERIVED | Obstruction geometry | Yes |
| [DER-14 · Edge-Transitive vs Non-Transitive Positive L1 Weight Forcing (OQ-07 / RT-11)](atlas_claim_ledger.md#der-14) | DERIVED | Obstruction geometry | Yes |
| [DER-15 · Off-Diagonal Fixed-Pair Criterion for Natural Sections and Twisted Holonomy Obstruction (RT-07 / RT-08)](atlas_claim_ledger.md#der-15) | DERIVED | Identity of presentations | Yes |
| [DER-16 · Six-Guard Constitutional Self-Description, Class-Relative Uniqueness over the 64-Descriptor Six-Probe Class, and Conservative Retract](atlas_claim_ledger.md#der-16) | DERIVED | Own language | Yes |
| [DER-17 · Effectual-Outside Dichotomy, Panel Equivalence, and Interpreter Diagonal Non-Exhaustion](atlas_claim_ledger.md#der-17) | DERIVED | Own language | Yes |
| [DER-18 · Monotonic Cumulative Measure and Strict No-Return Law](atlas_claim_ledger.md#der-18) | DERIVED | Succession | Yes |
| [DER-19 · Minimal Chain Audit, OQ-08 Guard Discrepancy Regressions, and Adapted 5-Gate Commutation (OQ-01 to OQ-08, RT-01 to RT-12)](atlas_claim_ledger.md#der-19) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-20 · Anchored Historical Seed Audit Record and Hash Manifest](atlas_claim_ledger.md#der-20) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-21 · Profile-Equality vs. Mutual-Comparability Preorder and Quotient Retention Bridge (N19)](atlas_claim_ledger.md#der-21) | DERIVED | Distinction | Yes |
| [DER-22 · Conditional Ten-Stick Reflection Residual and Four-Step vs. Two-Step Phase Lift Models (N19-N20)](atlas_claim_ledger.md#der-22) | DERIVED | Identity of presentations | Yes |
| [DER-23 · Conditional Supplied-Rule Generator Growth, Lower Bound, and Radius-d Profile Collision (N21-N22)](atlas_claim_ledger.md#der-23) | DERIVED | Succession | Yes |
| [DER-24 · General Regime4 Transition-to-Class-Count Growth Bridge and Fresh-Unary Refinement Bound (OQ-05 / RT-09)](atlas_claim_ledger.md#der-24) | DERIVED | Succession | Yes |
| [DER-25 · Exact Period-4 Two-Sheet Holonomy Characterization and Minimal n = 3 Reflection-Residual Carrier Threshold (N19-N20)](atlas_claim_ledger.md#der-25) | DERIVED | Identity of presentations | Yes |
| [DER-26 · Exact Radius-d Separation Threshold, Endogenous Tag-Count Adaptive Horizon, and 2^k Memory Capacity Scaling (N22)](atlas_claim_ledger.md#der-26) | DERIVED | Information | Yes |
| [DER-27 · Orbit-Decomposed Automorphism-Invariant L1 Cochain Weights on 3-Edge and General n-Edge Cochains (OQ-07 / RT-11)](atlas_claim_ledger.md#der-27) | DERIVED | Obstruction geometry | Yes |
| [DER-28 · FullWDPWorld Multi-Step Trace Replay Commutation and Exact Singleton-View HWorld-to-Represented Guard Equivalence](atlas_claim_ledger.md#der-28) | DERIVED | Identity of presentations | Yes |
| [DER-29 · Endogenous Pair-Quotient Multiplicity Bridge (Bool × Bool → Fin 3) and S2Bool × S2Bool Symmetry-Floor Intertwiners](atlas_claim_ledger.md#der-29) | DERIVED | Succession | Yes |
| [DER-30 · Triangle and Tetrahedron Simplicial Cochain Exactness (ker d1 = im d0 on Δ², ker d2 = im d1 on Δ³) and Primal-Dual L1 Minimum Defect Theorem](atlas_claim_ledger.md#der-30) | DERIVED | Obstruction geometry | Yes |
| [DER-31 · Witnessed-Difference Free Path Category, Question-Preserving Context Congruence, and Compressed History Quotient](atlas_claim_ledger.md#der-31) | DERIVED | Succession | Yes |
| [DER-32 · Witnessed-Difference Genesis Replay, Typed History Extraction, and Literal Supply Root Construction](atlas_claim_ledger.md#der-32) | DERIVED | Succession | Yes |
| [DER-33 · Omega Regime4-to-WitnessedDifference Admission Replay Adapter, Occurrence Pricing, and 365-Case Bounded Corpus](atlas_claim_ledger.md#der-33) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-34 · Witnessed-Difference Finite Horizon Relations, Stabilization Pigeonhole Bound, No-Escape Congruence, and Minimal Deterministic Quotient](atlas_claim_ledger.md#der-34) | DERIVED | Succession | Yes |
| [DER-35 · Witnessed-Difference Relational Retention, Greatest Bisimulation Quotient, Descending Refinement Stabilization, and Reachability Acyclicity](atlas_claim_ledger.md#der-35) | DERIVED | Succession | Yes |
| [DER-36 · Witnessed-Difference Structural Retention Packets, All-Word Tolerance Compatibility, Readout Descent, and Nontransitive Tolerance Countermodel](atlas_claim_ledger.md#der-36) | DERIVED | Succession | Yes |
| [DER-37 · Witnessed-Difference Seed-25 Pair Transport across Identification/Projection and Paid Partial-Run Trace Equivalence](atlas_claim_ledger.md#der-37) | DERIVED | Presentation | Yes |
| [DER-38 · Cochain Repair Transport, Retraction Reflection, and Homotopy on Closed Classes](atlas_claim_ledger.md#der-38) | DERIVED | Obstruction geometry | Yes |
| [DER-39 · Witnessed-Difference Finite-Word Behavioral Equivalence, Bounded Refinement Stabilization, and Coarsest Observable Quotient](atlas_claim_ledger.md#der-39) | DERIVED | Presentation | Yes |
| [DER-40 · Witnessed-Difference Relation-Coarsening Reflection: Congruence Completion Initiality and Reflecting-Unit Obstruction](atlas_claim_ledger.md#der-40) | DERIVED | Presentation | Yes |
| [DER-41 · Witnessed-Difference Faithful Representation: Transported Soundness, Coverage-Relative Search Completeness, and Guarded Reentry Budget](atlas_claim_ledger.md#der-41) | DERIVED | Presentation | Yes |
| [DER-42 · Witnessed-Difference Guarded History Coherence, Exact Boundary Annihilation, and Paid Defect Lower Bound](atlas_claim_ledger.md#der-42) | DERIVED | Identity of presentations | Yes |
| [DER-43 · Witnessed-Difference Constrained Pointwise Observer Descent: Sheaf Condition Split, Unique Union Glue, and Admissibility Countermodel](atlas_claim_ledger.md#der-43) | DERIVED | Identity of presentations | Yes |
| [DER-44 · Witnessed-Difference Six-Field Original Genesis Observer, Reachable-Memory Quotient Descent, and O1/O2 Grammar-Replacement Invariance](atlas_claim_ledger.md#der-44) | DERIVED | Presentation | Yes |
| [DER-45 · Witnessed-Difference Primitive Terms Floor, Non-Empty Token Supply Requirement, and No-Phantom-Reduction Witnesses](atlas_claim_ledger.md#der-45) | DERIVED | Floor | Yes |
| [DER-46 · Witnessed-Difference Primitive Context Floor, Context-Driven Separation, and Non-Collapsible Guarded Readings](atlas_claim_ledger.md#der-46) | DERIVED | Distinction | Yes |
| [DER-47 · Witnessed-Difference Root-Star Gauge Normalization on Complete Integer Tables, Shift Invariance, and Finite Obstruction Certificate](atlas_claim_ledger.md#der-47) | DERIVED | Obstruction geometry | Yes |
| [DER-48 · Sparse transport recurrence, coefficient-mass, and degree bounds](atlas_claim_ledger.md#der-48) | DERIVED | Obstruction geometry | Yes |
| [DER-49 · Witnessed-Difference Cyclic Product Trace/Determinant Invariance, 3x3 Characteristic Polynomial Identity, and Word-Reversal Transpose Law](atlas_claim_ledger.md#der-49) | DERIVED | Obstruction geometry | Yes |
| [DER-50 · Witnessed-Difference Batch-9 Primal-Dual Repair Synthesis, Quotient Descent Stability, and Holonomy Defect Certification](atlas_claim_ledger.md#der-50) | DERIVED | Obstruction geometry | Yes |
| [DER-51 · Witnessed-Difference Repair Quotient Q^1 = C^1 / im(d0), First Cohomology H^1 = ker(kappa), Exact Sequence 0 -> H^1 -> Q^1 -> im(d1) -> 0, Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm](atlas_claim_ledger.md#der-51) | DERIVED | Obstruction geometry | Yes |
| [OWE-05 · Pre-Genesis Diamond-to-Root Bridge Obligation](atlas_claim_ledger.md#owe-05) | OWED | Floor | Yes |
| [OWE-06 · Genesis-to-Window Multiplicity and Finite Carrier Selection Bridge](atlas_claim_ledger.md#owe-06) | OWED | Succession | Yes |
| [OWE-07 · Operational Internal Witness Acquisition and Endogenous Rule Invocation (N21)](atlas_claim_ledger.md#owe-07) | OWED | Succession | Yes |
| [OWE-08 · Endogenous Sheet-Flip Holonomy Forcing and Ten-Stick Carrier Selection Beyond Minimal n = 3 (N19-N20)](atlas_claim_ledger.md#owe-08) | OWED | Identity of presentations | Yes |
| [OWE-09 · Cross-Orbit Positive Cochain Weight Ratio Selection on Non-Transitive Quotients (OQ-07 / RT-11)](atlas_claim_ledger.md#owe-09) | OWED | Obstruction geometry | Yes |
| [OWE-10 · Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26)](atlas_claim_ledger.md#owe-10) | OWED | Presentation | Yes |
| [OWE-12 · Source-Level Bridge Between Prose WDP-CH01-D03 and Pinned Legacy Represented/Horizon (OQ-08)](atlas_claim_ledger.md#owe-12) | OWED | Replay, ledgers and syntheses | Yes |
| [OWE-13 · Endogenous Non-Supplied Multi-Round Rule Acquisition and Repair Persistence (N22)](atlas_claim_ledger.md#owe-13) | OWED | Succession | Yes |
| [IMG-01 · Higher k-Simplex WDP Cochain Complexes and Non-Abelian Presheaf Cohomology](atlas_claim_ledger.md#img-01) | IMAGINED | Obstruction geometry | Yes |
| [IMG-02 · Observer Functor, Causal Diamonds, and Local Clock Synchronization](atlas_claim_ledger.md#img-02) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-03 · L1-to-L2 Parseval Phase Bridge and Complex Hilbert Amplitude Emergence](atlas_claim_ledger.md#img-03) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-04 · Finite Quantum Mechanics: Born Rule, Finite Gleason Frame, and CPTP Channels](atlas_claim_ledger.md#img-04) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-05 · Mutually Unbiased Bases (MUB), Tensor Composite Systems, and Entanglement](atlas_claim_ledger.md#img-05) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-06 · Discrete Action Variational Principle, Noether Conservation, and Canonical Pairs](atlas_claim_ledger.md#img-06) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-07 · Finite Lattice Gauge Theory: U(1) QED, SU(2)xU(1) Electroweak, and SU(3) Color](atlas_claim_ledger.md#img-07) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-08 · Simplicial 3D/4D Regge-Barbero-Immirzi Curvature and Discrete Einstein-Hilbert Action](atlas_claim_ledger.md#img-08) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-09 · Finite Constructor Theory, Irreversibility, and Landauer Erasure Cost](atlas_claim_ledger.md#img-09) | IMAGINED | Physics and quantum comparisons | Yes |
| [IMG-10 · Self-Hosting Cosmos Internal Mathematics, Proof Checker, and Reflective Closure](atlas_claim_ledger.md#img-10) | IMAGINED | Own language | Yes |
| [DER-57 · Exact 5-Gate Guarded Schedule Topology, Validated One-Bit Retention Automaton, and Positive-Cost Commutation Limits](atlas_claim_ledger.md#der-57) | DERIVED | Identity of presentations | Yes |
| [DER-58 · Formal Substrate Admission Certificates, Strict Refinement Height Bounds, and Endogenous Orbit-Weight Forcing](atlas_claim_ledger.md#der-58) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-59 · Constructive Observer Adapter Completeness, Section-Backed Readout Factorization, and Kernel Inclusion](atlas_claim_ledger.md#der-59) | DERIVED | Presentation | Yes |
| [DER-60 · Cancellative Commutative Monoid Grothendieck Group Completion and Independent-Subsystem Tensor Costs](atlas_claim_ledger.md#der-60) | DERIVED | Succession | Yes |
| [DER-61 · Dagger Relational Observer Pairing, Contra-Involutive Composition, and Conjugate Bilinear Symmetry](atlas_claim_ledger.md#der-61) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-62 · Gaussian Integer Parseval Identity, 2-Adic Unnormalized Hadamard Obstruction, 3-Basis Qubit MUBs, Bell Schmidt Determinant, Discrete Noether Conservation, and Landauer Erasure](atlas_claim_ledger.md#der-62) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-63 · Bilinear Tensor Balancing Quotient and Fourth-Root Phase Action Equivalence](atlas_claim_ledger.md#der-63) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-64 · Marked Gauge Transport over Rooted Spanning Trees and Fundamental Cycle Holonomy Invariance](atlas_claim_ledger.md#der-64) | DERIVED | Identity of presentations | Yes |
| [DER-65 · Cleared-Denominator Meron Action and Thermodynamic Scaling Constants (Arithmetic Only)](atlas_claim_ledger.md#der-65) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-66 · Constructive Sum-Indexed Constraint Representation and Canonical Evaluation Embedding](atlas_claim_ledger.md#der-66) | DERIVED | Presentation | Yes |
| [DER-67 · Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains](atlas_claim_ledger.md#der-67) | DERIVED | Presentation | Yes |
| [DER-68 · Constructive Self-Reference Bridges, Partial Section Factorization, and Deferred Linked-Report Horizon](atlas_claim_ledger.md#der-68) | DERIVED | Own language | Yes |
| [DER-69 · Decidable Functional Observer Classification, Zero-Tolerance Faithfulness, and Blind-Spot Linkage](atlas_claim_ledger.md#der-69) | DERIVED | Information | Yes |
| [DER-70 · Exact Aggregate Admission Counting: Per-Step Potential Upper Bound, Mass Monotonicity, and Exact Change Minimum](atlas_claim_ledger.md#der-70) | DERIVED | Information | Yes |
| [DER-71 · Balance-Preserving Cochain Edits, Coboundary Perturbation Invariance, and Zero-Sum Cycle Conservation](atlas_claim_ledger.md#der-71) | DERIVED | Obstruction geometry | Yes |
| [DER-72 · WDP Batch 10 Synthesis: Complex-Field Dimension Selection, Stake-Declared Labels, First-Demand Index, and Rung Symmetry Step Law](atlas_claim_ledger.md#der-72) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-73 · WDP Batch 11 Synthesis: Succession Counts, Duration Readings, Element Count Across Component-Count Isomorphism, Two-Ness, and Exhaustion](atlas_claim_ledger.md#der-73) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-74 · WDP Batch 12 Synthesis: Engine Class Census, Scoped Bridge Slices, Uniform-Rule Separation Erasure, and Exact Born Numerator Readout](atlas_claim_ledger.md#der-74) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-75 · WDP Batch 13 Terminal Synthesis: End-to-End Witnessed Difference Programme Replay Closure](atlas_claim_ledger.md#der-75) | DERIVED | Replay, ledgers and syntheses | Yes |
| [DER-83 · Counting Cost Forced on a Declared Sector List, Two-Sector Counting Account Reaching 4, One-Way Independence, Signed-Permutation Bookkeeping, and the Dual Bound on a Sector List](atlas_claim_ledger.md#der-83) | DERIVED | Information | Yes |
| [DER-84 · Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity](atlas_claim_ledger.md#der-84) | DERIVED | Information | Yes |
| [DER-85 · Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries](atlas_claim_ledger.md#der-85) | DERIVED | Information | Yes |
| [OWE-17 · sqrt 2-Homogeneity of a Readout on Pair Scalars as a Priced Admission](atlas_claim_ledger.md#owe-17) | OWED | Information | Yes |
| [OWE-14 · Presentation-Observation Reciprocity Admission Bridge (Move 1)](atlas_claim_ledger.md#owe-14) | OWED | Information | Yes |
| [OWE-15 · Witness Capacity Conservation Admission Bridge (Move 2)](atlas_claim_ledger.md#owe-15) | OWED | Information | Yes |
| [OWE-16 · Quadratic-Surd Scalar Action and Fixed Real Embedding Admission Bridge](atlas_claim_ledger.md#owe-16) | OWED | Information | Yes |
| [DER-76 · Bare Counting with Disjoint Additivity Forces an l1 Cost on a Declared Window](atlas_claim_ledger.md#der-76) | DERIVED | Information | Yes |
| [DER-77 · Two-Setting Counting Readout Reaches Algebraic Ceiling 4 with +4 Capacity Defect](atlas_claim_ledger.md#der-77) | DERIVED | Information | Yes |
| [DER-78 · Asymmetry of Probe Independence Under Two-Sector Counting Cost](atlas_claim_ledger.md#der-78) | DERIVED | Information | Yes |
| [DER-79 · Witness Capacity Violation by Ceiling-4 Table and Integer Capacity Bound](atlas_claim_ledger.md#der-79) | DERIVED | Information | Yes |
| [DER-80 · Readout Non-Uniqueness: Quartic Conservation Failure and Z\[sqrt(2)\] Galois Conjugate Plurality](atlas_claim_ledger.md#der-80) | DERIVED | Information | Yes |
| [DER-81 · Self-Dual Nonnegative Cone Reducibility and Order-8 Counting Symmetry Obstruction](atlas_claim_ledger.md#der-81) | DERIVED | Information | Yes |
| [DER-82 · Conditional Closure Under the Two Moves: Polar Bi-Additivity, Integer Homogeneity, Capacity Bound, Reciprocity, and Readout Uniqueness](atlas_claim_ledger.md#der-82) | DERIVED | Information | Yes |
| [TFQ-0537 · Pointed Relation Independence and Local Apartness](atlas_claim_ledger.md#tfq-0537) | DERIVED | Floor | Yes |
| [TFQ-0538 · Root P Defect Parity and Minimal Separation](atlas_claim_ledger.md#tfq-0538) | DERIVED | Distinction | Yes |
| [TFQ-0539 · Seven Witness Roles and Retention Refusal Hierarchy](atlas_claim_ledger.md#tfq-0539) | DERIVED | Succession | Yes |
| [TFQ-0540 · Asymmetry Injection and Equivariant Selection Obstruction](atlas_claim_ledger.md#tfq-0540) | DERIVED | Identity of presentations | Yes |
| [TFQ-0541 · Retention Packet and Greatest Invariant Relation](atlas_claim_ledger.md#tfq-0541) | DERIVED | Succession | Yes |
| [TFQ-0542 · Graph Cochain Host and Well-Defined Boundary Defect](atlas_claim_ledger.md#tfq-0542) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0545 · Closure Requires Degree and Bounded Boundary Ratio](atlas_claim_ledger.md#tfq-0545) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0546 · Exact Sequence H1 to Q1 and Defect Factorization](atlas_claim_ledger.md#tfq-0546) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0548 · Filled Triangle K3 Primal-Dual Circulation Signature](atlas_claim_ledger.md#tfq-0548) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0550 · Succession Strict Order and Finite Path Associativity](atlas_claim_ledger.md#tfq-0550) | DERIVED | Succession | Yes |
| [TFQ-0551 · Duration Potential Exactness and Path Independence](atlas_claim_ledger.md#tfq-0551) | DERIVED | Succession | Yes |
| [TFQ-0552 · Legacy integer multiplicity quotients under the supplied finite-carrier class](atlas_claim_ledger.md#tfq-0552) | DERIVED | Information | Yes |
| [TFQ-0553 · Observer Quotient Preorder and Resolution Passivity](atlas_claim_ledger.md#tfq-0553) | DERIVED | Information | Yes |
| [TFQ-0588 · Intersubjective Presentation Descent and Parity Frustration](atlas_claim_ledger.md#tfq-0588) | DERIVED | Identity of presentations | Yes |
| [TFQ-0589 · Observation Ladder Receipts and Non-Authority Evaluator](atlas_claim_ledger.md#tfq-0589) | DERIVED | Authority and receipts | Yes |
| [TFQ-0590 · Measurement Packet Calibration Chain Traceability](atlas_claim_ledger.md#tfq-0590) | DERIVED | Authority and receipts | Yes |
| [TFQ-0591 · Self-Reference Presentation Blind Spot Invariance](atlas_claim_ledger.md#tfq-0591) | DERIVED | Own language | Yes |
| [TFQ-0592 · Authority Isolation Layer and Receipt Independence](atlas_claim_ledger.md#tfq-0592) | DERIVED | Authority and receipts | Yes |
| [TFQ-0593 · Spatial Curved Complex Fiber Constancy and Descent](atlas_claim_ledger.md#tfq-0593) | DERIVED | Identity of presentations | Yes |
| [TFQ-0594 · Finite Weighted Histories and Semiring Lumpability](atlas_claim_ledger.md#tfq-0594) | DERIVED | Succession | Yes |
| [TFQ-0595 · Quantum Reconstruction Audit and Classical Corner](atlas_claim_ledger.md#tfq-0595) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0596 · Unpaid Quantum Interfaces and Missing Global Section](atlas_claim_ledger.md#tfq-0596) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0597 · Relative Completeness and Sound Transport Invariance](atlas_claim_ledger.md#tfq-0597) | DERIVED | Presentation | Yes |
| [TFQ-0554 · Genesis Bridges Ledger and Zero Authority Receipts](atlas_claim_ledger.md#tfq-0554) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0557 · Synthesis Trunk Tiers and Master Replay Closure](atlas_claim_ledger.md#tfq-0557) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0536 · Wdp Failed Sameness](atlas_claim_ledger.md#tfq-0536) | DERIVED | Distinction | Yes |
| [TFQ-0547 · Wdp Trichotomy Bounds](atlas_claim_ledger.md#tfq-0547) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0549 · Wdp Degree K Torsion Balance](atlas_claim_ledger.md#tfq-0549) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0571 · Wdp Out 1 Sharp Observer Completion](atlas_claim_ledger.md#tfq-0571) | DERIVED | Presentation | Yes |
| [TFQ-0572 · Wdp Out 2 Guarded Swap Coherence](atlas_claim_ledger.md#tfq-0572) | DERIVED | Identity of presentations | Yes |
| [TFQ-0573 · Wdp Out 3 Realizable Future Observation](atlas_claim_ledger.md#tfq-0573) | DERIVED | Presentation | Yes |
| [TFQ-0574 · Wdp Out 4 Rejection Rule Reuse](atlas_claim_ledger.md#tfq-0574) | DERIVED | Succession | Yes |
| [TFQ-0575 · Wdp Out 5 Future Faithful Compression](atlas_claim_ledger.md#tfq-0575) | DERIVED | Presentation | Yes |
| [TFQ-0579 · Wdp Born Rule Nonselection](atlas_claim_ledger.md#tfq-0579) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0580 · Wdp Exact Scalar Hadamard Obstruction](atlas_claim_ledger.md#tfq-0580) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-1026 · Fq Impl Wdp Amplitude Bridge](atlas_claim_ledger.md#tfq-1026) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0391 · Sameness Refinement Ledgers](atlas_claim_ledger.md#tfq-0391) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0544 · Wdp Phi Well Defined L1 Duality](atlas_claim_ledger.md#tfq-0544) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0556 · Wdp Bridge Report Fiber Observer](atlas_claim_ledger.md#tfq-0556) | DERIVED | Presentation | Yes |
| [TFQ-0293 · Complex Field As A Declared Carrier](atlas_claim_ledger.md#tfq-0293) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0543 · Wdp Incidence Orientation Transport](atlas_claim_ledger.md#tfq-0543) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0555 · Wdp Bridge Ongoing To Window](atlas_claim_ledger.md#tfq-0555) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0558 · Wdp Handoff To L1](atlas_claim_ledger.md#tfq-0558) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0357 · Record Replica Extensivity As A Reason L1 Appears](atlas_claim_ledger.md#tfq-0357) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0581 · Wdp Affine Thickening Conjecture](atlas_claim_ledger.md#tfq-0581) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0585 · Wdp Meron M4 Native Adapters](atlas_claim_ledger.md#tfq-0585) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0586 · Wdp Meron M5 Toric Noise Repair](atlas_claim_ledger.md#tfq-0586) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0566 · Wdp Bridge O01 Carrier Cut Genesis](atlas_claim_ledger.md#tfq-0566) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0568 · Wdp Bridge O03 Guarded History Coherence](atlas_claim_ledger.md#tfq-0568) | DERIVED | Identity of presentations | Yes |
| [TFQ-0567 · Wdp Bridge O02 Observer Repair](atlas_claim_ledger.md#tfq-0567) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0570 · Wdp Bridge O05 Authorization Firewall](atlas_claim_ledger.md#tfq-0570) | DERIVED | Authority and receipts | Yes |
| [TFQ-0451 · No Endogenous Demand Generator](atlas_claim_ledger.md#tfq-0451) | DERIVED | Succession | Yes |
| [TFQ-0452 · Identity Is Index Not Profile](atlas_claim_ledger.md#tfq-0452) | DERIVED | Distinction | Yes |
| [TFQ-0453 · Minimal Or Initial Refused](atlas_claim_ledger.md#tfq-0453) | DERIVED | Floor | Yes |
| [TFQ-0454 · Sealed Terminal Statement](atlas_claim_ledger.md#tfq-0454) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0516 · Sn4 Policy Closure Cycle Space](atlas_claim_ledger.md#tfq-0516) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0520 · Sn Postnikov Refusal](atlas_claim_ledger.md#tfq-0520) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0381 · Cost Two First Separation](atlas_claim_ledger.md#tfq-0381) | DERIVED | Information | Yes |
| [TFQ-0353 · Edgewise Weighted L1](atlas_claim_ledger.md#tfq-0353) | DERIVED | Obstruction geometry | Yes |
| [TFQ-1027 · Fq Impl Realification Adapter](atlas_claim_ledger.md#tfq-1027) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0449 · Closed Baseline Terminates](atlas_claim_ledger.md#tfq-0449) | DERIVED | Succession | Yes |
| [TFQ-0003 · Finite Obstruction Calculus On A Declared Carrier](atlas_claim_ledger.md#tfq-0003) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0319 · Certified Term Map From Sealed Derivation Into Carrier](atlas_claim_ledger.md#tfq-0319) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0320 · Raw Distinction Without Treating Two Marks](atlas_claim_ledger.md#tfq-0320) | DERIVED | Floor | Yes |
| [TFQ-0321 · Declared Zero Laws Independent Of Raw Mark](atlas_claim_ledger.md#tfq-0321) | DERIVED | Distinction | Yes |
| [TFQ-0322 · Carrier Comparison Residual And Observer Gauge Extra Data](atlas_claim_ledger.md#tfq-0322) | DERIVED | Presentation | Yes |
| [TFQ-0323 · Declared Report Fibers And Section Separate Data](atlas_claim_ledger.md#tfq-0323) | DERIVED | Presentation | Yes |
| [TFQ-0324 · Fiber Preserving Descended Map Vs Selected Representative](atlas_claim_ledger.md#tfq-0324) | DERIVED | Presentation | Yes |
| [TFQ-0325 · Primitive Difference Walk Distinct From Paper 0](atlas_claim_ledger.md#tfq-0325) | DERIVED | Replay, ledgers and syntheses | Yes |
| [TFQ-0326 · Import Finite Obstruction Host Only After Cochain Quotient](atlas_claim_ledger.md#tfq-0326) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0600 · Po000 Projection Obstruction For Factorized States](atlas_claim_ledger.md#tfq-0600) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0601 · Po001 Covering Edge Descent To Functorial Presheaves](atlas_claim_ledger.md#tfq-0601) | DERIVED | Identity of presentations | Yes |
| [TFQ-0602 · Gs000 Coordinate Wise Additivity And Local L1 Gauge](atlas_claim_ledger.md#tfq-0602) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0603 · Gs001 M Compatible Gauge Classification](atlas_claim_ledger.md#tfq-0603) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0604 · Gs002 So K Invariant Gauge Rigidity](atlas_claim_ledger.md#tfq-0604) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0605 · Gs003 Vector And Quantum Observer Geometries](atlas_claim_ledger.md#tfq-0605) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0606 · Po033 Certified Adaptive Quantum Dynamics](atlas_claim_ledger.md#tfq-0606) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0607 · Po034 Higher Cell Cochain Projection And Retraction](atlas_claim_ledger.md#tfq-0607) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0608 · Po035 Zero Container Relational Spacetime And Witness Holonomy](atlas_claim_ledger.md#tfq-0608) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0609 · Po000 Short Time Two Site Defect Lower Bound](atlas_claim_ledger.md#tfq-0609) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0610 · Po000 Tdvp Duhamel Lieb Robinson Bound](atlas_claim_ledger.md#tfq-0610) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0611 · Po000 Graph State Minimax Visibility Gap](atlas_claim_ledger.md#tfq-0611) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0612 · Po000 Jordan Lie Algebra And Trace Geometry](atlas_claim_ledger.md#tfq-0612) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0613 · Po000 Connected Cumulants Steiner Tree Onset](atlas_claim_ledger.md#tfq-0613) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0614 · Po001 Coboundary Curvature Duality Prime Triad](atlas_claim_ledger.md#tfq-0614) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0615 · Wdp Qs01 Amplitude Bridge And Phase Holonomy](atlas_claim_ledger.md#tfq-0615) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0616 · Wdp Qs02 Car Response Witness State Discrimination](atlas_claim_ledger.md#tfq-0616) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0617 · Wdp Qs03 Finite Hermitianization Sesquilinear Pairing](atlas_claim_ledger.md#tfq-0617) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0618 · Wdp Qs04 Projective Frame Rigidity Spectral Resolution](atlas_claim_ledger.md#tfq-0618) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0619 · Wdp Qs05 Finite State Effect Readout Trace Bounds](atlas_claim_ledger.md#tfq-0619) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0620 · Wdp Qs06 Higher Order Interference Born Rule Difference](atlas_claim_ledger.md#tfq-0620) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0621 · Wdp Qs07 Rational Phase Boundary Measurement Bounds](atlas_claim_ledger.md#tfq-0621) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0622 · Wdp Qs08 Toric Syndrome Uncertainty Correspondence](atlas_claim_ledger.md#tfq-0622) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0623 · Wdp Qs09 Rational Unitary Reachability Two Squares](atlas_claim_ledger.md#tfq-0623) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0624 · Wdp Qs10 Trotter Observable Filtering Entanglement Witness](atlas_claim_ledger.md#tfq-0624) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0625 · Wdp Qs11 Trotter Characteristic Polynomial Capacity Bounds](atlas_claim_ledger.md#tfq-0625) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0626 · Wdp Gb01 Proposal Admission Fiber Constancy](atlas_claim_ledger.md#tfq-0626) | DERIVED | Authority and receipts | Yes |
| [TFQ-0627 · Wdp Gb02 Foundational Bridges Inscription Apartness](atlas_claim_ledger.md#tfq-0627) | DERIVED | Distinction | Yes |
| [TFQ-0628 · Wdp Gb03 Source25 Pair Transport And Partial Execution](atlas_claim_ledger.md#tfq-0628) | DERIVED | Presentation | Yes |
| [TFQ-0629 · Wdp Gb04 Admission Count Aggregate Monotonicity](atlas_claim_ledger.md#tfq-0629) | DERIVED | Information | Yes |
| [TFQ-0630 · Wdp Gb05 Primitive Admission Floor Subsingleton Refusal](atlas_claim_ledger.md#tfq-0630) | DERIVED | Floor | Yes |
| [TFQ-0631 · Wdp Gb06 Primitive Context Floor Mask Plugging](atlas_claim_ledger.md#tfq-0631) | DERIVED | Distinction | Yes |
| [TFQ-0632 · Wdp Gb07 Root Gauge Normalization Gradient Shift](atlas_claim_ledger.md#tfq-0632) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0633 · Wdp Gb08 Marked Gauge Transport Cyclic Diagnostic](atlas_claim_ledger.md#tfq-0633) | DERIVED | Identity of presentations | Yes |
| [TFQ-0634 · Wdp Gb09 Genesis Construction History Replay](atlas_claim_ledger.md#tfq-0634) | DERIVED | Succession | Yes |
| [TFQ-0635 · Wdp Gb10 Original Genesis Observer Faithful History Update](atlas_claim_ledger.md#tfq-0635) | DERIVED | Presentation | Yes |
| [TFQ-0636 · Wdp Gb11 Legacy Observer Adapters Repair Annihilation](atlas_claim_ledger.md#tfq-0636) | DERIVED | Presentation | Yes |
| [TFQ-0637 · Wdp Gb12 Policy Observer Adapter Infimum Reindexing](atlas_claim_ledger.md#tfq-0637) | DERIVED | Presentation | Yes |
| [TFQ-0638 · Wdp Gb13 Observer Adapter Completeness Unique Factorization](atlas_claim_ledger.md#tfq-0638) | DERIVED | Presentation | Yes |
| [TFQ-0639 · Wdp Gb14 Guarded Chain Transport Additive Vector Cancellation](atlas_claim_ledger.md#tfq-0639) | DERIVED | Identity of presentations | Yes |
| [TFQ-0640 · Wdp Gb15 Guarded History Coherence Swap Invariance](atlas_claim_ledger.md#tfq-0640) | DERIVED | Identity of presentations | Yes |
| [TFQ-0641 · Wdp Gb16 Guarded Schedule Topology Prefix Safety](atlas_claim_ledger.md#tfq-0641) | DERIVED | Identity of presentations | Yes |
| [TFQ-0642 · Wdp Gb17 Presentation Completion Relative Control](atlas_claim_ledger.md#tfq-0642) | DERIVED | Presentation | Yes |
| [TFQ-0643 · Wdp Gb18 Presentation Duality Character Lipschitz Extension](atlas_claim_ledger.md#tfq-0643) | DERIVED | Presentation | Yes |
| [TFQ-0644 · Wdp Gb19 Protected Character Quotient Annihilator Closure](atlas_claim_ledger.md#tfq-0644) | DERIVED | Presentation | Yes |
| [TFQ-0645 · Wdp Gb20 Refinement Factorization Kernel Condition](atlas_claim_ledger.md#tfq-0645) | DERIVED | Presentation | Yes |
| [TFQ-0646 · Wdp Gb21 Local Observation Completion Blind Collision](atlas_claim_ledger.md#tfq-0646) | DERIVED | Information | Yes |
| [TFQ-0647 · Wdp Gb22 Self Reference Bridges Linked Report Availability](atlas_claim_ledger.md#tfq-0647) | DERIVED | Own language | Yes |
| [TFQ-0648 · Wdp Sc01 Additive Tensor Completion Grothendieck](atlas_claim_ledger.md#tfq-0648) | DERIVED | Succession | Yes |
| [TFQ-0649 · Wdp Sc02 Dagger Observer Pairing Gram Radical](atlas_claim_ledger.md#tfq-0649) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0650 · Wdp Sc03 Finite Process Composition Unitary Reversal](atlas_claim_ledger.md#tfq-0650) | DERIVED | Succession | Yes |
| [TFQ-0651 · Wdp Sc04 Certified Preservers Unit Norm Phase](atlas_claim_ledger.md#tfq-0651) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0652 · Wdp Sc05 Certified Progress Ranked Termination](atlas_claim_ledger.md#tfq-0652) | DERIVED | Succession | Yes |
| [TFQ-0653 · Wdp Sc06 Belief Game Quotient Budget Transport](atlas_claim_ledger.md#tfq-0653) | DERIVED | Authority and receipts | Yes |
| [TFQ-0654 · Wdp Sc07 Exact Progress Quotient Fiber Laws](atlas_claim_ledger.md#tfq-0654) | DERIVED | Succession | Yes |
| [TFQ-0655 · Wdp Sc08 Faithful Representation Sound Transport](atlas_claim_ledger.md#tfq-0655) | DERIVED | Presentation | Yes |
| [TFQ-0656 · Wdp Sc09 Finite Constraint Representation Gluing](atlas_claim_ledger.md#tfq-0656) | DERIVED | Presentation | Yes |
| [TFQ-0657 · Wdp Sc10 Generative History Compression Path Composition](atlas_claim_ledger.md#tfq-0657) | DERIVED | Presentation | Yes |
| [TFQ-0658 · Wdp Sc11 Component Completion Rational Bisection](atlas_claim_ledger.md#tfq-0658) | DERIVED | Presentation | Yes |
| [TFQ-0659 · Wdp Sc12 Component Repair Raw Quotient Weak Duality](atlas_claim_ledger.md#tfq-0659) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0660 · Wdp Sc13 Component Reports Decoder Presheaf Gluing](atlas_claim_ledger.md#tfq-0660) | DERIVED | Identity of presentations | Yes |
| [TFQ-0661 · Wdp Sc14 Component Quantum Pauli Sos Choi Transpose](atlas_claim_ledger.md#tfq-0661) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0662 · Wdp Sc15 Dyadic Presentation Inclusion Injectivity](atlas_claim_ledger.md#tfq-0662) | DERIVED | Presentation | Yes |
| [TFQ-0663 · Wdp Sc16 Dyadic Compact Open Circle Tendsto](atlas_claim_ledger.md#tfq-0663) | DERIVED | Presentation | Yes |
| [TFQ-0664 · Wdp Sc17 Native Future Compression Automata Quotient](atlas_claim_ledger.md#tfq-0664) | DERIVED | Presentation | Yes |
| [TFQ-0665 · Wdp Sc18 Sparse Chain Transport Geometric Balance](atlas_claim_ledger.md#tfq-0665) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0666 · Wdp Sc19 Distinct Image Completion Kernel Defect](atlas_claim_ledger.md#tfq-0666) | DERIVED | Presentation | Yes |
| [TFQ-0667 · Wdp Sc20 Empirical Repair Integer Primal Dual Duality](atlas_claim_ledger.md#tfq-0667) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0668 · Wdp Sc21 Relational Retention Strong Bisimulation](atlas_claim_ledger.md#tfq-0668) | DERIVED | Succession | Yes |
| [TFQ-0669 · Wdp Sc22 Retention Choices Word Forward Compatibility](atlas_claim_ledger.md#tfq-0669) | DERIVED | Succession | Yes |
| [TFQ-0670 · Wdp Sc23 Complex Tensor Balancing Integer Coefficient Laws](atlas_claim_ledger.md#tfq-0670) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0671 · Wdp Sc24 Complex Growth Subdivision Residual Invariance](atlas_claim_ledger.md#tfq-0671) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0672 · Wdp Sc25 Balance Preserving Edits Gradient Cycle Laws](atlas_claim_ledger.md#tfq-0672) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0673 · Wdp Sc26 Cochain Transport Repair Retraction Square](atlas_claim_ledger.md#tfq-0673) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0674 · Wdp Sc27 Finite Routing Stationary Fixed Points](atlas_claim_ledger.md#tfq-0674) | DERIVED | Outside models and analysis | Yes |
| [TFQ-0675 · Wdp Sc28 Instrument Repeatability Matrix Numerator](atlas_claim_ledger.md#tfq-0675) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0676 · Wdp Sc29 Meron Thermo Limit Rational Constants (Arithmetic Only)](atlas_claim_ledger.md#tfq-0676) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0677 · Wdp Sc30 Context Reflection Coarsening Completion](atlas_claim_ledger.md#tfq-0677) | DERIVED | Presentation | Yes |
| [TFQ-0678 · Wdp Sc31 Observer Descent Sheaf Separated Gluing](atlas_claim_ledger.md#tfq-0678) | DERIVED | Identity of presentations | Yes |
| [TFQ-0679 · Caqd Certified Tolerance And Refinement Monotonicity](atlas_claim_ledger.md#tfq-0679) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0680 · Caqd Trajectory Residual Edge Sum Decomposition](atlas_claim_ledger.md#tfq-0680) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0681 · Caqd Single Step And Leading Linear Short Time Rate](atlas_claim_ledger.md#tfq-0681) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0682 · Discrete Regge Bianchi Identity And Flat System](atlas_claim_ledger.md#tfq-0682) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0683 · Discrete Su2 Quaternion Holonomy And Plaquette Curvature](atlas_claim_ledger.md#tfq-0683) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0684 · Evaluator Authorization Boundary Factorization Obstruction](atlas_claim_ledger.md#tfq-0684) | DERIVED | Authority and receipts | Yes |
| [TFQ-0685 · Higher Cell Tangent Isolation And Local Projector Support](atlas_claim_ledger.md#tfq-0685) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0686 · Classical Corner Stochastic Preservation And Signed Witness](atlas_claim_ledger.md#tfq-0686) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0687 · Classical Package Markov Composition And Lumpability](atlas_claim_ledger.md#tfq-0687) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0688 · Composition Local Recoverability And Witness Non Transitivity](atlas_claim_ledger.md#tfq-0688) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0689 · Wdp Core Finite Carrier Swap And Summation Primitives](atlas_claim_ledger.md#tfq-0689) | DERIVED | Succession | Yes |
| [TFQ-0690 · Empirical Model Marginal Compatibility And Chsh Separation](atlas_claim_ledger.md#tfq-0690) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0691 · Executable Reasoning Boolean Horn Derivations And Soundness](atlas_claim_ledger.md#tfq-0691) | DERIVED | Distinction | Yes |
| [TFQ-0692 · Genesis Incidence Oriented Triangle Nilpotence And Cycle Span](atlas_claim_ledger.md#tfq-0692) | DERIVED | Obstruction geometry | Yes |
| [TFQ-0693 · History Prefix Suffix Decomposition And Weight Additivity](atlas_claim_ledger.md#tfq-0693) | DERIVED | Succession | Yes |
| [TFQ-0694 · Instrument Adapter Quadratic Variation And Calibration Bounds](atlas_claim_ledger.md#tfq-0694) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0695 · Quantum Imports Unforced Structural Assumptions And Isometries](atlas_claim_ledger.md#tfq-0695) | DERIVED | Physics and quantum comparisons | Yes |
| [TFQ-0696 · Rejection Reuse Retraction Chain And Pullback Soundness](atlas_claim_ledger.md#tfq-0696) | DERIVED | Succession | Yes |
| [TFQ-0697 · Relation Laws Coordinate Retention And Destructive Overwrite](atlas_claim_ledger.md#tfq-0697) | DERIVED | Succession | Yes |
| [TFQ-0698 · Routing Profile Compatibility And Refuted Route Separation](atlas_claim_ledger.md#tfq-0698) | DERIVED | Outside models and analysis | Yes |
| [TFQ-0699 · Semiring Transport Distributivity And Telescoping Holonomy](atlas_claim_ledger.md#tfq-0699) | DERIVED | Identity of presentations | Yes |
| [TFQ-0700 · Tolerance Adapter Pseudometric Laws And Non Transitivity](atlas_claim_ledger.md#tfq-0700) | DERIVED | Distinction | Yes |
| [TFQ-0701 · Transfer Laws Observer Lift Compatibility And Countermodels](atlas_claim_ledger.md#tfq-0701) | DERIVED | Presentation | Yes |
| [TFQ-0702 · Witnessed Reasoning Horn Closure Completeness And Soundness](atlas_claim_ledger.md#tfq-0702) | DERIVED | Distinction | Yes |
| [DER-86 · Occurrence Ladder: Asserted, Irreflexive, Readout-Separated, Occurred, and Retained Witnessing](atlas_claim_ledger.md#der-86) | DERIVED | Floor | Yes |
| [DER-87 · Identification Obstruction: Merged Ends, Surviving Loops, and Removal-Only Repair](atlas_claim_ledger.md#der-87) | DERIVED | Floor | Yes |
| [DER-88 · Seed-22 Pair-Level Exact Change Minimum n + Sum \|excess\| with Parity and Reachability Obstructions](atlas_claim_ledger.md#der-88) | DERIVED | Information | Yes |
| [DER-89 · Constructive Newman Lemma, Equivalence-Joinability Coincidence, and Normal-Form Quotient](atlas_claim_ledger.md#der-89) | DERIVED | Presentation | Yes |
| [DER-90 · Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM](atlas_claim_ledger.md#der-90) | DERIVED | Distinction | Yes |
| [DER-91 · Signed Boundary Cancellation on List Cells in Every Dimension, with Signless and Pseudo-Cell Countermodels](atlas_claim_ledger.md#der-91) | DERIVED | Obstruction geometry | Yes |
| [DER-92 · Requirement Channel: require Is the Unique Guarded Writer of World.reqs](atlas_claim_ledger.md#der-92) | DERIVED | Own language | Yes |
| [DER-93 · Regime4 Admission Acyclicity, Instance Retention, and No Encoded Two-Cycle](atlas_claim_ledger.md#der-93) | DERIVED | Succession | Yes |
| [DER-94 · Cabello 18-Ray Parity Obstruction on One Shared Table](atlas_claim_ledger.md#der-94) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-95 · Obstruction Readings on a Named One-Relation Change System: Local Cause vs Outcome, Refuse vs Perform, Injective Renaming, and Two Cost Measures](atlas_claim_ledger.md#der-95) | DERIVED | Succession | Yes |
| [DER-96 · Refusal Memory and Cross-Relation Guard: Two Obstruction Protocols and What Each Does Not Keep Out](atlas_claim_ledger.md#der-96) | DERIVED | Succession | Yes |
| [DER-97 · Seed-23 Exact Change Minimum n + Least Shift Sum over Ordered Pairs, Generated Gradient Sameness, Parity, Fewest-State Criteria, and Seed-22 Exchange and Rewriting](atlas_claim_ledger.md#der-97) | DERIVED | Information | Yes |
| [DER-98 · Triangle Blindness of Integer Tables and Cone Deciding Sets](atlas_claim_ledger.md#der-98) | DERIVED | Information | Yes |
| [DER-99 · Two-Relation Exact Change Minimum Equals Size, Parity Alternation, Cost Additivity over Parts and Part-Decided Reachability](atlas_claim_ledger.md#der-99) | DERIVED | Information | Yes |
| [DER-100 · Coloured Radius-d Window Capacity Bound, Finite-Alphabet Local Strategy Class Exclusion and 2^w Signature Capacity (N21-N22)](atlas_claim_ledger.md#der-100) | DERIVED | Information | Yes |
| [DER-101 · Family Knowledge: Exact Exceeding Condition, Minimal Counts, Correspondence, Aggregation Loss and Ballot Compression](atlas_claim_ledger.md#der-101) | DERIVED | Information | Yes |
| [DER-102 · Pointed Initiality: Unique Maps from the Oriented Two-Point Witness](atlas_claim_ledger.md#der-102) | DERIVED | Floor | Yes |
| [DER-103 · Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells](atlas_claim_ledger.md#der-103) | DERIVED | Distinction | Yes |
| [DER-104 · Rule Coverage Blindness on Regime4 and the Failed Converse of Rule-Separation Implies separable4](atlas_claim_ledger.md#der-104) | DERIVED | Distinction | Yes |
| [DER-105 · Regime4 Renaming, Iso4 Symmetry and Transitivity, and Collapse and Separability Transport](atlas_claim_ledger.md#der-105) | DERIVED | Identity of presentations | Yes |
| [DER-106 · RungRegime Isomorphism with Rules and Sorted Requirements: Component Counts on Clean Regimes, Separability, Demand and Exhaustion Transport, and Matched-History First Counts](atlas_claim_ledger.md#der-106) | DERIVED | Identity of presentations | Yes |
| [DER-107 · Discrete Noether Ladder over Int Dual Numbers (Finite Identity Only)](atlas_claim_ledger.md#der-107) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-108 · Generic Fixed-Point-Free Diagonal (diagFlip) with Bool and Fin c Non-Surjectivity](atlas_claim_ledger.md#der-108) | DERIVED | Own language | Yes |
| [DER-109 · Seat Redundancy Thresholds: Knowledge as a Separating-Seat Count, Replacement and Deletion Robustness at k+1, Removal, Extension and Relabel Witnesses](atlas_claim_ledger.md#der-109) | DERIVED | Information | Yes |
| [DER-110 · Observer Visibility: Passivity, Joint-Kernel Cover, and an Unbounded All-Green Mass Gap on the Three-Patch Family](atlas_claim_ledger.md#der-110) | DERIVED | Information | Yes |
| [DER-111 · Reversal-Invariant Readouts Separate At Most N/2+1 Values: An Involution Orbit Count](atlas_claim_ledger.md#der-111) | DERIVED | Information | Yes |
| [DER-112 · Horn-Clause Soundness Transfer: Falsum Criterion and Identity-Atom Countermodel](atlas_claim_ledger.md#der-112) | DERIVED | Distinction | Yes |
| [DER-113 · Finite Commutator Trace Obstruction for All Dimensions over Int](atlas_claim_ledger.md#der-113) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-114 · Weighted L1 Minimum w_min*\|h\| on a k-Cycle, Uniqueness on a Strictly Lightest Edge, Tie Countermodel and C4 Fixture](atlas_claim_ledger.md#der-114) | DERIVED | Obstruction geometry | Yes |
| [DER-115 · General Box-Cocycle Certificate Derives Weak Duality Field](atlas_claim_ledger.md#der-115) | DERIVED | Obstruction geometry | Yes |
| [DER-116 · Parity Certificates for Contextuality on Context Lists, with Mermin-Peres, GHZ and Specker Tables](atlas_claim_ledger.md#der-116) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-117 · Choice-Free Action Sufficiency on Listed Carriers, Helly-2 Failure, and Acting Cost 1 versus Identification Cost 11 on One Fixture](atlas_claim_ledger.md#der-117) | DERIVED | Information | Yes |
| [DER-118 · Forall-Along-q Image of a Predicate: Adjunction with Pullback, Exact Descent and Composition](atlas_claim_ledger.md#der-118) | DERIVED | Presentation | Yes |
| [DER-119 · Representative Calibration: Completeness, Sharpness and Minimum Probe Count](atlas_claim_ledger.md#der-119) | DERIVED | Information | Yes |
| [DER-120 · Coboundary Curvature d1 d0 = K And Delta2 Delta1 = Commutator From Additivity](atlas_claim_ledger.md#der-120) | DERIVED | Obstruction geometry | Yes |
| [DER-121 · Tolerance-Sum Holonomy Bound, Its Sharpness, and a Locally Green, Globally Red Witness](atlas_claim_ledger.md#der-121) | DERIVED | Identity of presentations | Yes |
| [DER-122 · Probe Acquisition: Exact n(n-1)/2 Worst-Case Cost, Lower Bound and Complete-Table Sufficiency](atlas_claim_ledger.md#der-122) | DERIVED | Information | Yes |
| [DER-123 · Assert Or Demur Policy, Scoped Authorization, Determination Not Truth and Pair Claim Outcomes](atlas_claim_ledger.md#der-123) | DERIVED | Authority and receipts | Yes |
| [DER-124 · Regime4 Uncollapse by Mention, Re-collapse Against Requirements, Family Criterion and Genesis Two-Item Floor](atlas_claim_ledger.md#der-124) | DERIVED | Distinction | Yes |
| [DER-125 · Additive Versus Exact Costs, Commit-Span Countermodel, and a Minimal Closed-Not-Exact Passage Machine](atlas_claim_ledger.md#der-125) | DERIVED | Information | Yes |
| [DER-126 · Prefix Threads, Even Subsystem, Twin Quotient and Orbit Eventual Periodicity](atlas_claim_ledger.md#der-126) | DERIVED | Succession | Yes |
| [DER-127 · Simulation Into a Monotone Host: Cycle Core Collapse, Register Counter-Encoding and Observation Constancy](atlas_claim_ledger.md#der-127) | DERIVED | Succession | Yes |
| [DER-128 · Footprint-Derived Commuting Squares, Their Failure on the Tape, and the Adapter to Guarded Swap](atlas_claim_ledger.md#der-128) | DERIVED | Identity of presentations | Yes |
| [DER-129 · Cancellation Certificate on Integer Lists Exists Exactly When Per-Magnitude Domination Holds](atlas_claim_ledger.md#der-129) | DERIVED | Succession | Yes |
| [DER-130 · Family Closure Leaves the Natural-Section Obligation Unchanged, With the Presentation-Family Base](atlas_claim_ledger.md#der-130) | DERIVED | Identity of presentations | Yes |
| [DER-131 · Flat Family Embeds Into Heterogeneous Family With Natural-Section Existence Preserved Both Ways](atlas_claim_ledger.md#der-131) | DERIVED | Identity of presentations | Yes |
| [DER-132 · Many-Object Natural Sections: Walk Transport, Forest Generator Criterion and Holonomy Criterion with Hop Fixtures](atlas_claim_ledger.md#der-132) | DERIVED | Identity of presentations | Yes |
| [DER-133 · Chord Square Natural Section Iff Both Faces Flat, Outer-Blind Countermodel, and the Support-Mass Repair Price 0 / 1 / 2](atlas_claim_ledger.md#der-133) | DERIVED | Identity of presentations | Yes |
| [DER-134 · RungRegime History Round Counts: Growth and Rest Split, No Return and Recurrence on a Clean Base, Naming Bounds](atlas_claim_ledger.md#der-134) | DERIVED | Succession | Yes |
| [DER-135 · Orbit and Requirement Readings Carried Along the Regime Isomorphism: E1, E3, E4, E8 Invariance and the Genesis Pair of Reading L](atlas_claim_ledger.md#der-135) | DERIVED | Identity of presentations | Yes |
| [DER-136 · Stake Demand Locality and Inertia of Supply, Impose and Form Admission over Well-Formed Contexts, with Inert-Run First-Demand Index](atlas_claim_ledger.md#der-136) | DERIVED | Succession | Yes |
| [DER-137 · Two-Ness Floor of Four Events Over All Accepted Histories, Step Keep and Loss, and Representative Lists](atlas_claim_ledger.md#der-137) | DERIVED | Succession | Yes |
| [DER-138 · Separation Needs a Mentioning Instance: Collapsed Pairs Stay Collapsed Under Non-Instance Events on Well-Formed RungRegimes](atlas_claim_ledger.md#der-138) | DERIVED | Distinction | Yes |
| [DER-139 · Changing-Count Succession on RungRegime: Element Difference, Path-Freeness, Order, Non-Definability and Regime No-Return](atlas_claim_ledger.md#der-139) | DERIVED | Succession | Yes |
| [DER-140 · Binary RungRegime: Well-Formed Contexts, Separability as Row and Column Visibility, and Two-Point Exhibits](atlas_claim_ledger.md#der-140) | DERIVED | Distinction | Yes |
| [DER-141 · Which Automorphisms of a Rung Regime Survive an Adding Event: Fixer Meet for Instances, Rules and Requirements, Datum and Form Lifts, and Six Loss and Gain Witnesses](atlas_claim_ledger.md#der-141) | DERIVED | Identity of presentations | Yes |
| [DER-142 · Support-Lawful Diagonal and Lawful Escape Criterion over the InternalMetatheory World](atlas_claim_ledger.md#der-142) | DERIVED | Own language | Yes |
| [DER-143 · Verdict-Level Interpreter Boundary, Derived Apartness, and Well-Formed Reachable Separation Witness](atlas_claim_ledger.md#der-143) | DERIVED | Own language | Yes |
| [DER-144 · Pair-Level Feedback Cost with a Record of Leftovers: Potential Parity, Exact Change Minimum, No Fall on Shortest Runs and Exchange Symmetry](atlas_claim_ledger.md#der-144) | DERIVED | Information | Yes |
| [DER-145 · Feedback Record Reachability: One-Way Fixtures, Two-Change Cycles with Unbounded Runs, and Results Free of the Record](atlas_claim_ledger.md#der-145) | DERIVED | Succession | Yes |
| [DER-146 · Identification Is Undone by One Change Up to Renaming Exactly When a Term Is Bare](atlas_claim_ledger.md#der-146) | DERIVED | Succession | Yes |
| [DER-147 · Carrying Maps Along Changes Without Removal, Persisting Obstructions, and the Split Number](atlas_claim_ledger.md#der-147) | DERIVED | Succession | Yes |
| [DER-148 · Filled Marks: Additive Seed-23 Cost Plus Fills, Parity Failure, Told Classification and Identify-Dependent Reachability (Seeds 24 and 25)](atlas_claim_ledger.md#der-148) | DERIVED | Information | Yes |
| [DER-149 · Additions-Only Reachability Is Containment, With Unique Length and No Return](atlas_claim_ledger.md#der-149) | DERIVED | Succession | Yes |
| [DER-150 · Countermodels to Weakened Dual-Witness Certificate Checks, Integrality Gap and Two Positive Certificates](atlas_claim_ledger.md#der-150) | DERIVED | Obstruction geometry | Yes |
| [DER-151 · Observer-Bundle Coverage Bound, Blind-Mode Countermodels and Quotient-Versus-Raw Fixture](atlas_claim_ledger.md#der-151) | DERIVED | Information | Yes |
| [DER-152 · Adaptive Query Budget: Exact Plan Depth, Leaf Soundness, and Depth 2 versus Fixed Panel 3 on One Fixture](atlas_claim_ledger.md#der-152) | DERIVED | Information | Yes |
| [DER-153 · Greatest Sound Report-Only Acceptor, Verdict Ceiling and k-Pair Error Floor](atlas_claim_ledger.md#der-153) | DERIVED | Information | Yes |
| [DER-154 · Report-Grounded Strict Improvement: Collision, Finite-Carrier Bound and Charged Horizon](atlas_claim_ledger.md#der-154) | DERIVED | Information | Yes |
| [DER-155 · Signed-Graph Balance, n-Cycle Parity and the F2 Triangle Minimum](atlas_claim_ledger.md#der-155) | DERIVED | Obstruction geometry | Yes |
| [DER-156 · Sign-Reversing Involution Cancellation of a Signed Sum, with Survivors and Countermodels](atlas_claim_ledger.md#der-156) | DERIVED | Succession | Yes |
| [DER-157 · Detector Admission Lemmas: Panel Screening, Two-Signal Tables and the Cleared-Denominator Hill Gate](atlas_claim_ledger.md#der-157) | DERIVED | Information | Yes |
| [DER-158 · Kernel Join of Two Observers, Common Invariants, Fin 3 Countermodel, and Alignment](atlas_claim_ledger.md#der-158) | DERIVED | Presentation | Yes |
| [DER-159 · Annulus: closed but not exact, minimum L1 repair 9](atlas_claim_ledger.md#der-159) | DERIVED | Obstruction geometry | Yes |
| [DER-160 · Record-Relative Determination Operator: Factivity, Introspection, Refinement and Sound Gates](atlas_claim_ledger.md#der-160) | DERIVED | Information | Yes |
| [DER-161 · Tseitin Handshake Parity on Edge Lists: Odd Total Charge Is Infeasible](atlas_claim_ledger.md#der-161) | DERIVED | Obstruction geometry | Yes |
| [DER-162 · Evaluator Gluing Defect: Trichotomy, Count and Moment Identities, Dashboard Countermodels, Key Minimum, Carrier Mixing](atlas_claim_ledger.md#der-162) | DERIVED | Identity of presentations | Yes |
| [DER-163 · Completion-Relative 2-Adic Obstruction and the Stagewise Moving-Witness Equivalence](atlas_claim_ledger.md#der-163) | DERIVED | Presentation | Yes |
| [DER-164 · Contextual Fraction Against Minimal Negative Mass on the Mermin p* and Q_{5/8} Tables, Decided on an Int Scale](atlas_claim_ledger.md#der-164) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-165 · Bounded census (at most 3 terms): M1/M2 obstruction readings, refuse/perform closures, written vs class](atlas_claim_ledger.md#der-165) | DERIVED | Succession | Yes |
| [DER-166 · Bounded census: two-occupant exchange rephasing on all 1,098 labelled graphs with 2 to 5 sites](atlas_claim_ledger.md#der-166) | DERIVED | Distinction | Yes |
| [DER-167 · Bounded census: sharp observers, family knowledge on 3-4 points, window-distinct colourings for k<=4, d<=2](atlas_claim_ledger.md#der-167) | DERIVED | Information | Yes |
| [DER-168 · Bounded census: orbit preperiod and period on a 3-datum setting (192 runs) and all maps on n <= 5 points](atlas_claim_ledger.md#der-168) | DERIVED | Succession | Yes |
| [DER-169 · Bounded census: natural sections, holonomy criterion vs section search, hop-fixture group orders](atlas_claim_ledger.md#der-169) | DERIVED | Identity of presentations | Yes |
| [DER-170 · Bounded census: chord-square sections, outer-blind cases, gauge classes and repair price over Z_N, N <= 4](atlas_claim_ledger.md#der-170) | DERIVED | Identity of presentations | Yes |
| [DER-171 · Bounded census (n <= 6): exact equality-probe game values for all, exactly-N and at-most-N class families](atlas_claim_ledger.md#der-171) | DERIVED | Information | Yes |
| [DER-172 · Bounded census: identification undone by one change vs bare criterion, states n<=4, <=3 assertions](atlas_claim_ledger.md#der-172) | DERIVED | Succession | Yes |
| [OWE-18 · Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor](atlas_claim_ledger.md#owe-18) | OWED | Information | Yes |
| [OWE-19 · Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N](atlas_claim_ledger.md#owe-19) | OWED | Information | Yes |
| [OWE-20 · Two-occupant exchange matrix is diagonally sign-rephasable iff every component is a path or isolated vertex](atlas_claim_ledger.md#owe-20) | OWED | Distinction | Yes |
| [OWE-21 · Decision procedure for a stake demand at a rung regime over its finitely many well-formed contexts](atlas_claim_ledger.md#owe-21) | OWED | Own language | Yes |
| [OWE-22 · Converse of the unary Boolean separation check for rung regimes whose forms all have arity one](atlas_claim_ledger.md#owe-22) | OWED | Own language | Yes |
| [OWE-23 · Readings of the stake rules E2, E5, E6, E7 and E9 and their invariance under regime isomorphism](atlas_claim_ledger.md#owe-23) | OWED | Identity of presentations | Yes |
| [OWE-24 · Behavioural simulation between engine declarations and whether the 144-member class has an initial member](atlas_claim_ledger.md#owe-24) | OWED | Own language | Yes |
| [OWE-25 · Label-map capability separating stake rules that read one observable (finer capability count)](atlas_claim_ledger.md#owe-25) | OWED | Own language | Yes |
| [OWE-26 · Sufficiency of the carrying criterion for reachability between feedback record states](atlas_claim_ledger.md#owe-26) | OWED | Succession | Yes |
| [OWE-27 · Class count of a rung regime as a number: equal length of any two representative lists](atlas_claim_ledger.md#owe-27) | OWED | Own language | Yes |
| [OWE-28 · Holonomy Criterion for Natural Sections Without the Constant-Roots Hypothesis (Choice-Priced)](atlas_claim_ledger.md#owe-28) | OWED | Identity of presentations | Yes |
| [OWE-29 · Natural Sections Across Arrows Between Objects of Different Carrier Types (Heterogeneous Crossing)](atlas_claim_ledger.md#owe-29) | OWED | Identity of presentations | Yes |
| [OWE-30 · Record-level laws on presentation isomorphisms: equality of PresIso records for refl, symm and trans](atlas_claim_ledger.md#owe-30) | OWED | Identity of presentations | Yes |
| [OWE-31 · Closure and naturality for a declared family with relations among its arrows](atlas_claim_ledger.md#owe-31) | OWED | Identity of presentations | Yes |
| [OWE-32 · Closure of a heterogeneous family and its naturality equivalence](atlas_claim_ledger.md#owe-32) | OWED | Identity of presentations | Yes |
| [OWE-33 · Invariance of the fixed-point obstruction witness data under closing a family](atlas_claim_ledger.md#owe-33) | OWED | Identity of presentations | Yes |
| [OWE-34 · Selection Rule or Canonicity for the Target Event Lists of a Commuting Translation Between Step Systems](atlas_claim_ledger.md#owe-34) | OWED | Succession | Yes |
| [OWE-35 · Map From the Leftover-Record State to Aggregate Totals Compatible With the Change Steps and Potential](atlas_claim_ledger.md#owe-35) | OWED | Succession | Yes |
| [OWE-36 · Totality of the Three-Outcome Leftover Classification After an Identification or Removal](atlas_claim_ledger.md#owe-36) | OWED | Succession | Yes |
| [OWE-37 · Carrier Translation Between the Least Shift Sum Over Ordered Pairs and Phi_1 on Edge Cochains](atlas_claim_ledger.md#owe-37) | OWED | Obstruction geometry | Yes |
| [OWE-38 · Clique-Size Lower Bound on the Split Number of a State of the Carrying-Map Change System](atlas_claim_ledger.md#owe-38) | OWED | Succession | Yes |
| [OWE-39 · Whether two-way demand transport along every rung isomorphism forces a uniform stake](atlas_claim_ledger.md#owe-39) | OWED | Identity of presentations | Yes |
| [OWE-40 · Exhaustion and distinguishing kept by supply, requirement, form and rule events on rung regimes](atlas_claim_ledger.md#owe-40) | OWED | Succession | Yes |
| [OWE-41 · Attainment of the unobstructed change-count bound for every loop-free well-formed target](atlas_claim_ledger.md#owe-41) | OWED | Succession | Yes |
| [OWE-42 · Additivity of change cost per relation on states with two given names, and reachability by the r part](atlas_claim_ledger.md#owe-42) | OWED | Succession | Yes |
| [OWE-43 · Matching construction one below the colour-window capacity threshold at every alphabet size and radius](atlas_claim_ledger.md#owe-43) | OWED | Information | Yes |
| [OWE-44 · The four implications into the located reading Bl of the nine readings, in core logic](atlas_claim_ledger.md#owe-44) | OWED | Distinction | Yes |
| [OWE-45 · Converse of the above-point identification for Horn clause sets without decidable equality](atlas_claim_ledger.md#owe-45) | OWED | Distinction | Yes |
| [OWE-46 · Smooth tier of the Noether ladder: invariance and stationarity over real configurations](atlas_claim_ledger.md#owe-46) | OWED | Physics and quantum comparisons | Yes |
| [DER-174 · Finite Cyclic Duality: Additive Characters of Z/N and of Z/N1 x Z/N2 Correspond to Index Pairings, and Characters Separate Points](atlas_claim_ledger.md#der-174) | DERIVED | Presentation | Yes |
| [DER-175 · Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control](atlas_claim_ledger.md#der-175) | DERIVED | Presentation | Yes |
| [DER-176 · Normalized Character Sums Equal \[k = 0\] at Every Level Above the Frequency, Given Primitive Roots of Unity](atlas_claim_ledger.md#der-176) | DERIVED | Presentation | Yes |
| [DER-177 · Compatible Character Threads of the Dyadic Tower Include the Inverse-of-Three Thread, Which Is the Thread of No Integer](atlas_claim_ledger.md#der-177) | DERIVED | Presentation | Yes |
| [DER-178 · Maps Commuting with Both Coboundaries Fix the Top Zero and Preserve Cocycles and Coboundaries](atlas_claim_ledger.md#der-178) | DERIVED | Obstruction geometry | Yes |
| [DER-179 · Certified Rational Interval Enclosures of pi, exp, ln and sqrt, with Two Legacy Logarithm Defects Fixed](atlas_claim_ledger.md#der-179) | DERIVED | Outside models and analysis | Yes |
| [DER-180 · Discretization Defect Carriers Enclose the Exact Value Whenever the Declared Constant Is a True Bound; the Trapezoid Error on x^2 Is Exactly h^2/6](atlas_claim_ledger.md#der-180) | DERIVED | Outside models and analysis | Yes |
| [DER-181 · Neville Extrapolation in L^-p Is Exact on Polynomial Data and Encloses the Corner Extrapolants of Interval Data; Its Output Is an Uncertified Proxy](atlas_claim_ledger.md#der-181) | DERIVED | Outside models and analysis | Yes |
| [OWE-47 · Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction](atlas_claim_ledger.md#owe-47) | OWED | Presentation | Yes |
| [OWE-48 · Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to \[k = 0\]](atlas_claim_ledger.md#owe-48) | OWED | Presentation | Yes |
| [OWE-49 · A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n](atlas_claim_ledger.md#owe-49) | OWED | Presentation | Yes |
| [OWE-50 · Declared Regularity Constants: a Bound on the Defect or Remainder of an Observable](atlas_claim_ledger.md#owe-50) | OWED | Outside models and analysis | Yes |
| [DER-182 · Word Rewriting over Admitted Marks: One Step, Reach, Contexts](atlas_claim_ledger.md#der-182) | DERIVED | Own language | Yes |
| [DER-183 · Boole from the Primitive Difference: Two-Slot Carrier as Bool, Shannon Expansion, NAND Completeness and the Reversible Embedding](atlas_claim_ledger.md#der-183) | DERIVED | Distinction | Yes |
| [DER-184 · Binary Coding of Marks: Injective Word Codes and the Exact Fixed Width N <= 2^w](atlas_claim_ledger.md#der-184) | DERIVED | Information | Yes |
| [DER-185 · Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed](atlas_claim_ledger.md#der-185) | DERIVED | Information | Yes |
| [DER-186 · Words and Rewriting over Admitted Marks: Separated Alphabets, Renaming, One-Hole Contexts, Decided Bounded Reach with a Sound Verdict, and Supply Growth](atlas_claim_ledger.md#der-186) | DERIVED | Own language | Yes |
| [DER-187 · Turing Machines by Word Rewriting: TM0 Step Simulation Both Ways, Halting as Irreducible Reach, Finite Rule List and the Right-Runner](atlas_claim_ledger.md#der-187) | DERIVED | Own language | Yes |
| [DER-188 · Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge](atlas_claim_ledger.md#der-188) | DERIVED | Own language | Yes |
| [DER-189 · Authorization Boundary: Report Factorization, Closed Two-Sided Verdicts and Finite Extensions](atlas_claim_ledger.md#der-189) | DERIVED | Authority and receipts | Yes |
| [DER-190 · Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding](atlas_claim_ledger.md#der-190) | DERIVED | Authority and receipts | Yes |
| [DER-191 · Polynomial Budgets, P and NP over a Declared Cost Model, Choice Replay for an Abstract Step System and Step-Bounded Rewriting Certificates](atlas_claim_ledger.md#der-191) | DERIVED | Own language | Yes |
| [DER-192 · Tags Are 2^b-Colourings, the Apex Step, One-Bit Tags by Gauge Check, and Frustration Equals \|E\| Minus Max Cut](atlas_claim_ledger.md#der-192) | DERIVED | Own language | Yes |
| [DER-193 · Signed Sums of F2 Polynomials Are Model Counts of a Parsimonious CNF](atlas_claim_ledger.md#der-193) | DERIVED | Own language | Yes |
| [DER-194 · Fault-Tolerance Recurrences: Net-Rate Backlog Dichotomy, Concatenation Threshold Trichotomy, Overhead Growth Criterion and Viability Conjunction over Cleared Denominators](atlas_claim_ledger.md#der-194) | DERIVED | Outside models and analysis | Yes |
| [OWE-51 · P versus NP relative to a Turing cost model: open](atlas_claim_ledger.md#owe-51) | OWED | Own language | Yes |
| [OWE-52 · Cook-Levin: SAT is NP-complete under the Turing cost model (imported)](atlas_claim_ledger.md#owe-52) | OWED | Own language | Yes |
| [OWE-53 · q-colouring (q at least 3) and MAX-CUT are NP-complete (imported)](atlas_claim_ledger.md#owe-53) | OWED | Own language | Yes |
| [OWE-54 · Turing step counts satisfy the declared cost-model laws with polynomial overhead](atlas_claim_ledger.md#owe-54) | OWED | Own language | Yes |
| [OWE-55 · A fixed interpreter machine in the rewriting model (host import)](atlas_claim_ledger.md#owe-55) | OWED | Own language | Yes |
| [OWE-56 · Unbounded fresh-mark supply for unbounded computation (host admission)](atlas_claim_ledger.md#owe-56) | OWED | Own language | Yes |
| [OWE-57 · Output decoding of the fixed interpreter at the TM0 level: open](atlas_claim_ledger.md#owe-57) | OWED | Own language | Yes |
| [OWE-58 · Phi1 coefficient dichotomy: linear programme over Q, conjectured NP-hard over Z/p on 2-complexes](atlas_claim_ledger.md#owe-58) | OWED | Obstruction geometry | Yes |
| [OWE-59 · Shannon entropy and the coding theorems need a real-number host](atlas_claim_ledger.md#owe-59) | OWED | Information | Yes |
| [OWE-60 · Uniform quantum circuits and BQP as a conditional branch](atlas_claim_ledger.md#owe-60) | OWED | Physics and quantum comparisons | Yes |
| [OWE-61 · Noisy-history trace-distance contraction and qubit Bloch decay need complex matrices](atlas_claim_ledger.md#owe-61) | OWED | Physics and quantum comparisons | Yes |
| [OWE-62 · InP and NP over the Turing cost model coincide with the standard classes P and NP](atlas_claim_ledger.md#owe-62) | OWED | Own language | Yes |
| [OWE-63 · Halting obstruction for computable deciders: the allowed class is the class of computable predicates](atlas_claim_ledger.md#owe-63) | OWED | Own language | Yes |
| [DER-173 · Three Integer Readouts Decode Relative Phase Data; the Two-Edge L1 Repair Cost Is \|x1-x2\| and Equal Three-Edge Costs Carry Different Intensities](atlas_claim_ledger.md#der-173) | DERIVED | Identity of presentations | Yes |
| [DER-195 · Relative Holonomy of Three Parallel Edges: Minimum L1 Repair Cost and Intensity Both Factor Through It; the Cost Does Not Carry the Intensity](atlas_claim_ledger.md#der-195) | DERIVED | Identity of presentations | Yes |
| [DER-330 · Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint](atlas_claim_ledger.md#der-330) | DERIVED | Distinction | Yes |
| [DER-197 · Plaquette Holonomy over a Group Record: Reversal, Basepoint Shift, Gauge Conjugation, and the Torus Seam Flat Exactly When the Seam Links Commute](atlas_claim_ledger.md#der-197) | DERIVED | Identity of presentations | Yes |
| [DER-198 · Walk Transport Covariance under a Change of Labels at Every Object, with a One-End Change Refused on a Three-Label Triangle](atlas_claim_ledger.md#der-198) | DERIVED | Identity of presentations | Yes |
| [DER-199 · Discrete Hodge Split on Finite 2-Complexes over Int: Adjointness, Pairwise Orthogonality and Uniqueness of d0 p, h, d1^T q; Filled-Triangle Laplacian 3 id; Two-Hole Split with a Rank Certificate for b1 = 2](atlas_claim_ledger.md#der-199) | DERIVED | Obstruction geometry | Yes |
| [DER-200 · CHSH Repair Floor over the Sixteen Local Assignments: \|S\|-2 <= 8 TV, Uncertainty Exclusion and the Matched Isotropic Minimum, on an Int Scale](atlas_claim_ledger.md#der-200) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-201 · Contextual Fraction in Certificate Form: Signed Extensions Pack to Weight 1-(m-1)N, CF <= 7 N_min Tables and Contextual L1 Defect Certificates](atlas_claim_ledger.md#der-201) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-202 · Inequality-Form Linear Certificates over Int: Weak Duality, Zero-Gap Optimality, Farkas Infeasibility, Left-Null Refutation and Ray Unboundedness](atlas_claim_ledger.md#der-202) | DERIVED | Obstruction geometry | Yes |
| [DER-203 · Combinatorial Dual Certificates over Int: Flow Value at Most Every s-t Cut, Zero-Gap Assignment Potentials, Hall Violator](atlas_claim_ledger.md#der-203) | DERIVED | Obstruction geometry | Yes |
| [DER-204 · Mod-m Torsion Pairing Certificates on Integer Incidence Tables, with the RP^2 Cokernel Z/2](atlas_claim_ledger.md#der-204) | DERIVED | Obstruction geometry | Yes |
| [DER-205 · Z2 Toric Code on Small Cell Surfaces (k = 0, 2, 1, 1, 2) and Gauss-Law Sector Counts on Small Connected Graphs](atlas_claim_ledger.md#der-205) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-206 · Coherent Non-Trivial Associator over Z/2: the Table xyz Satisfies the Five-Term Coherence and Is No Coboundary](atlas_claim_ledger.md#der-206) | DERIVED | Identity of presentations | Yes |
| [DER-207 · Forward-Difference Certificates over the Rational Q: One Check at n0 Bounds Every n >= n0, the Halving Bound at Every Depth, and the Rate (n+2)/(3n) -> 1/3 with C = 2/3 for Every n >= 1](atlas_claim_ledger.md#der-207) | DERIVED | Outside models and analysis | Yes |
| [DER-208 · Prefix versus Endpoint Admissibility of Int Histories: Breach Persistence, Step and Unsigned-Report Collisions, Checkpoint and Chord-Drop Masking](atlas_claim_ledger.md#der-208) | DERIVED | Succession | Yes |
| [DER-209 · Side-Record Minimum: b Side Bits Recover the Profile iff Every Fibre Holds at Most 2^b Profiles; Task-Sufficient Code-Count Minimum (Codebook Cost Excluded)](atlas_claim_ledger.md#der-209) | DERIVED | Information | Yes |
| [DER-210 · Pairwise Separated Access Words Force a DFA State Lower Bound; (a\|b)*abb Needs Exactly 4 States and Third-from-End Needs Exactly 8](atlas_claim_ledger.md#der-210) | DERIVED | Own language | Yes |
| [DER-211 · Sorting-Network Obstructions: Every Oriented 0-1 Sorter Contains Each Adjacent Comparator, Mirror Closure, Five Comparators Are the Minimum on Four Channels, and the Zero-One Principle](atlas_claim_ledger.md#der-211) | DERIVED | Own language | Yes |
| [DER-212 · Minkowski Repair on the Diagonal and Skew Lines: Exact l1, Squared l2 and linf Minima with Attainment Sets, and the (1, -1) Repair Mass 2 (Rational Data, Cleared Denominators)](atlas_claim_ledger.md#der-212) | DERIVED | Obstruction geometry | Yes |
| [DER-213 · Exact Adjoint Probing on Integer Matrices: Gram Kernel Equals Observation Kernel, Centred Directional Probe, and Full Sign-Cube Recovery from at Most 2^c Distinct Energy Queries (2^(c+1) Listed)](atlas_claim_ledger.md#der-213) | DERIVED | Information | Yes |
| [DER-214 · Detector Carrier Collapse: Peeling-Order (Forest) Cochains Are Exact, Sink In-Stars Are Coboundaries, Triangle and Digon Countermodels, and Basis-Dependent Holonomy Sums on K4](atlas_claim_ledger.md#der-214) | DERIVED | Obstruction geometry | Yes |
| [DER-215 · Zero Obstruction Without Proposal Fidelity on a Triangle: Phi1 Is the Minimum l1 Residual, Admission Reads Only Completeness and Phi1, an Admitted Zero Repair Can Break Declared Shared Edges, a Faithful Zero Repair Exists, an Incomplete Proposal Is Refused](atlas_claim_ledger.md#der-215) | DERIVED | Obstruction geometry | Yes |
| [DER-216 · Complementary Slackness for L1 Dual Witnesses: Termwise Zero Slack, Forced Sign phi = sgn h on the Support, Mass at Least One, Integer Cauchy Gap and Equal-Norm Trace Gap Identity](atlas_claim_ledger.md#der-216) | DERIVED | Obstruction geometry | Yes |
| [DER-217 · Hollow-Sphere L1 Dualities One and Two Degrees Up: Phi3 = \|<H, W>\| on the Boundary of Delta^4, the Degree-4 Chain Law and Phi4 = \|<G, v*>\| on the Boundary of Delta^5, and the Two-Cavity Cancelling-Flux Obstruction](atlas_claim_ledger.md#der-217) | DERIVED | Obstruction geometry | Yes |
| [DER-218 · Rational Forms of the Annulus and Dual-Witness Repair Minima by Scaling: Equal Minima, and the Integrality Minimum Dropping from 1 to 0](atlas_claim_ledger.md#der-218) | DERIVED | Obstruction geometry | Yes |
| [DER-219 · Decoder Minimax on a Finite History Set: Half the Maximal Fibre Width, Attained by the Midpoint Decoder](atlas_claim_ledger.md#der-219) | DERIVED | Information | Yes |
| [DER-250 · Primitive Passage: Four Independent Obstruction Gates, Reachable Gate Dependence, and the Guarded Passage Step](atlas_claim_ledger.md#der-250) | DERIVED | Succession | Yes |
| [DER-251 · Sink-Totalised Partial Dynamics, State-Relative Swaps, Trace Components and the Depth-r Bounded Counter](atlas_claim_ledger.md#der-251) | DERIVED | Succession | Yes |
| [DER-252 · Retention and Functional Signature Census: 19 of 64 and 20 of 32 Realisable, with Witnesses and Necessity](atlas_claim_ledger.md#der-252) | DERIVED | Information | Yes |
| [DER-253 · Smith Certificates With Supplied Inverses: Cokernel Criterion, Torsion Witnesses, Bockstein and Rank Split Identity](atlas_claim_ledger.md#der-253) | DERIVED | Obstruction geometry | Yes |
| [DER-254 · F2 Witness Trichotomy with Separator and F2 Duality; Weight-One Repair Cost in Lean, Degree-Tower Values by Rust Check](atlas_claim_ledger.md#der-254) | DERIVED | Obstruction geometry | Yes |
| [DER-255 · Gamma Reconciliation by Sign-Vertex Tables, Residual-Splitting Sandwich, the 4/3 Contractive-Complement Floor, the 4/3 Closure Premium and the Zeno Repair-Policy Countermodel](atlas_claim_ledger.md#der-255) | DERIVED | Obstruction geometry | Yes |
| [DER-256 · Finite Groupoid Coordinates: Hom(x, y) in Bijection with Aut(root), Compatible with Identity, Composition and Inverse](atlas_claim_ledger.md#der-256) | DERIVED | Identity of presentations | Yes |
| [OWE-110 · Operational bridge for the exchange sign: an observation that does not contain the character determines which character it realises](atlas_claim_ledger.md#owe-110) | OWED | Distinction | Yes |
| [DER-331 · The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends](atlas_claim_ledger.md#der-331) | DERIVED | Floor | Yes |
| [DER-332 · Marked Neighbourhoods of a Finite Graph: in a Connected Graph Every Two Vertices Are Told Apart iff the Only Symmetry Is the Identity; With Every Pair Told Apart the Absolute Indifferences Exist and the Sum of 1/R_i Is at Most n](atlas_claim_ledger.md#der-332) | DERIVED | Identity of presentations | Yes |
| [OWE-111 · Marked-neighbourhood graph model: the definitions of DER-332 against the text of arXiv:hep-th/9203041 v1](atlas_claim_ledger.md#owe-111) | OWED | Identity of presentations | Yes |
| [OWE-112 · Marked-neighbourhood graph model: the bound n - 1 on the first telling-apart step and a decision procedure better than a search of all maps](atlas_claim_ledger.md#owe-112) | OWED | Identity of presentations | Yes |
| [OWE-113 · Marked-neighbourhood graph model: told apart iff no symmetry, for graphs that are not connected](atlas_claim_ledger.md#owe-113) | OWED | Identity of presentations | Yes |
| [OWE-114 · Marked-neighbourhood graph model: 'told apart' against the behavioural quotient of DER-39](atlas_claim_ledger.md#owe-114) | OWED | Identity of presentations | Yes |
| [OWE-115 · Marked-neighbourhood graph model: the variety for large n, maximising graphs, and an action built from it](atlas_claim_ledger.md#owe-115) | OWED | Identity of presentations | Yes |
| [DER-335 · Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object](atlas_claim_ledger.md#der-335) | DERIVED | Floor | Yes |
| [DER-333 · The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open](atlas_claim_ledger.md#der-333) | DERIVED | Floor | Yes |
| [DER-257 · Tsirelson by an Operator Sum of Hermitian Squares: Landau Identity and 8 - S^2 as Squares in Any Ring with a Star Map, the State Bound for Integer Positive Functionals, the Z\[zeta_8\] Certificate and the Parallelogram Form](atlas_claim_ledger.md#der-257) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-258 · No-Cloning Gram Obstruction over Z\[i\], Additive and Six-State No-Cloning, and the Sharp 3/4 Bound for Classical Storage of a Qubit](atlas_claim_ledger.md#der-258) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-259 · Local-Tomography Dimension Identity for All n, m, the Real Y (x) Y Witness, Pauli Y Needs i, Bell Witness and Entangling Phase over Z\[i\], No Signalling, Tensor-Premise Countermodels, and the Kronecker Interface on Bool x Bool](atlas_claim_ledger.md#der-259) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-260 · Pauli Strings over Bool with Phases in Fin 4: Faithful Signed-Monomial Action, Symplectic Commutation Sign and Group Laws for Every Length](atlas_claim_ledger.md#der-260) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-261 · CAR and Jordan-Wigner Parity for Every Number of Modes on Pauli Strings, with Stringless and Superselection Countermodels and the Star-Graph Exchange Sign](atlas_claim_ledger.md#der-261) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-262 · Drop-One Witnesses for the Dynamics and Field Imports: Four Gaussian Half Steps of the Toggle and None over Q, a Transition-Preserving F3 Induced by No Unitary, a Conditional-Conjugation Ray Countermodel, Four Collapse Dilations, Inner Derivations at d = 2, the Complex Carrier and Realification](atlas_claim_ledger.md#der-262) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-263 · Classical Shadow and Phase-Blind Descent: Row-Sparse Descent over Int and Z\[i\], Population-Kernel Composition Defect, Phase Averages as Dephasing, l1 Contraction, Decoherence Residual, Instrument Forgetting and Lumpability](atlas_claim_ledger.md#der-263) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-336 · A Finite Fisher Form on a Chain of Integers: the Exact Change When One Entry Moves Is Minus Twice the Second Difference Times the Move plus Twice Its Square; Three Ways to Write One Term from the Squares, One Exact and Two with Stated Remainders](atlas_claim_ledger.md#der-336) | DERIVED | Information | Yes |
| [DER-337 · The External Witness as a Side Branch: Given an Asserted Licence, SelD, Irreflexivity and the No-Both-Orientations Law Need Three Places; Two-Point Carriers Are Excluded from That Licensed Class While d2 Stays Initial in Its Own; Inside the Licensed Class the Triad Is Initial Once the Licensor Is Pointed](atlas_claim_ledger.md#der-337) | DERIVED | Roads tried and not needed | Yes |
| [OWE-116 · Finite Fisher form: source text, the closed ring in Lean, the quotient by the square root, the particle form of the variety, the choice among the three ways of writing a term, and every limit](atlas_claim_ledger.md#owe-116) | OWED | Information | Yes |
| [OWE-117 · The External Witness (SelD) as an Admission of the Side Branch Only, and the Open Question It Raises: Whether Witness Depends on Contrast or Only Its Articulation Does](atlas_claim_ledger.md#owe-117) | OWED | Roads tried and not needed | Yes |
| [DER-500 · Naturals Recovered from Succession: Three Priced Clauses, the Forced Composition Law, and Counting as the Count of Occurrences](atlas_claim_ledger.md#der-500) | DERIVED | Succession | Yes |
| [DER-501 · Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding](atlas_claim_ledger.md#der-501) | DERIVED | Information | Yes |
| [DER-502 · Single-Shot Source Coding over Integer Counts: n^n <= 2^(sum n_i l_i) * prod n_i^n_i for Prefix Codes, Met within One Bit per Symbol by Shannon Lengths](atlas_claim_ledger.md#der-502) | DERIVED | Information | Yes |
| [OWE-250 · Naturals Recovered without the Host's Nat as Iteration Index or the Host's List as Histories](atlas_claim_ledger.md#owe-250) | OWED | Succession | Yes |
| [OWE-251 · Recursion and the Sum on an Abstract Succession Structure as Functions rather than Relations](atlas_claim_ledger.md#owe-251) | OWED | Succession | Yes |
| [DER-503 · OWE-41 as Worded on Listings Is Refuted: the Fixture clearedRev Meets Every Hypothesis and Misses the Cost Bound](atlas_claim_ledger.md#der-503) | DERIVED | Succession | Yes |
| [DER-600 · One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced](atlas_claim_ledger.md#der-600) | DERIVED | Presentation | Yes |
| [DER-400 · Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool](atlas_claim_ledger.md#der-400) | DERIVED | Distinction | Yes |
| [DER-401 · Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers](atlas_claim_ledger.md#der-401) | DERIVED | Floor | Yes |
| [DER-12100 · Former closure: one grammar of carriers built from a sort with at most one point has at most one point](atlas_claim_ledger.md#der-12100) | DERIVED | Floor | Yes |
| [DER-402 · Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table](atlas_claim_ledger.md#der-402) | DERIVED | Floor | Yes |
| [DER-403 · Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality](atlas_claim_ledger.md#der-403) | DERIVED | Distinction | Yes |
| [OWE-200 · Host status of the pricing principles: whether excluded middle, Boolean comprehension, unique choice and unique choice into Bool are provable, refutable or independent in Lean core without choice](atlas_claim_ledger.md#owe-200) | OWED | Distinction | Yes |
| [OWE-201 · Two-ness outside the three comparison classes of DER-401: a host-wide statement that no construction from a one-point supply yields two distinct points](atlas_claim_ledger.md#owe-201) | OWED | Floor | Yes |
| [OWE-202 · Pointing Extraction for an Unordered Single Pair](atlas_claim_ledger.md#owe-202) | OWED | Floor | Yes |
| [DER-700 · Presentation Isomorphisms Are Fixed by Their Two Forward Maps; Associativity, Units and Inverses as Equalities of Records; the Pair Map Does Not Fix the Record](atlas_claim_ledger.md#der-700) | DERIVED | Identity of presentations | Yes |
| [DER-701 · Univalence for Presentations Relative to the Host: Isomorphic Presentations Are Identified in the Quotient; with Lean's Equality the Untruncated Form Holds Exactly at Presentations with No Automorphism but the Identity](atlas_claim_ledger.md#der-701) | DERIVED | Identity of presentations | Yes |
| [OWE-350 · Untruncated Univalence for Finite Presentations in a Host with Univalent Identity Types, and Whether It Arises from the Codex Itself](atlas_claim_ledger.md#owe-350) | OWED | Identity of presentations | Yes |
| [DER-702 · A Checker of the Codex's Own for Reach: Certificates of Moves, a Boolean Checker, Sound and Complete for Word Rewriting over Admitted Marks](atlas_claim_ledger.md#der-702) | DERIVED | Own language | Yes |
| [DER-703 · The Checker's Inputs Are Words over Marks: Rule Systems, Certificates and Whole Inputs Encoded with One Separator, Decoded Back, and Checked from One Word](atlas_claim_ledger.md#der-703) | DERIVED | Own language | Yes |
| [DER-338 · Equal Repair Cost and Observation Sufficiency on the Hidden Chord-Square](atlas_claim_ledger.md#der-338) | DERIVED | Unassigned | Yes |
| [DER-339 · Least Worst-Case Observation Cost for Hidden-Chord Repair](atlas_claim_ledger.md#der-339) | DERIVED | Unassigned | Yes |
| [DER-340 · Finite Priced Observation](atlas_claim_ledger.md#der-340) | DERIVED | Unassigned | Yes |
| [DER-341 · Adapter Gate for the Seven Rust Witness Tags](atlas_claim_ledger.md#der-341) | DERIVED | Unassigned | Yes |
| [DER-342 · Exact Repair with Editable Edges on the Binary Chord-Square](atlas_claim_ledger.md#der-342) | DERIVED | Unassigned | Yes |
| [DER-343 · Action on Finite Paths: Relabelling Preserves Pairing, Additive Values Sum Step Costs, and Integer Phases of Positive Period Give Constant or Parity Readouts](atlas_claim_ledger.md#der-343) | DERIVED | Succession | Yes |
| [DER-344 · Finite Path Sums: Composition over a Supplied List of Middle Configurations and a Noncancelling Two-Configuration Sign Fixture](atlas_claim_ledger.md#der-344) | DERIVED | Succession | Yes |
| [OWE-118 · Amplitude addition for finite path sums over a supplied carrier](atlas_claim_ledger.md#owe-118) | OWED | Succession | Yes |
| [DER-347 · The Middle Sum for the Quadratic Cost: When the Number of Units to the Turn Divides 2a(2v - 1) for Some Integer v, the Sum over One Middle Configuration Is a Phase of the Ends Times a Factor That Does Not Depend on the Ends; This Covers Every Odd Number of Units and Two Units, and Fails at Four](atlas_claim_ledger.md#der-347) | DERIVED | Succession | Yes |
| [DER-345 · Reindexing, gauge covariance, and quadratic composition of finite path sums](atlas_claim_ledger.md#der-345) | DERIVED | Succession | Yes |
| [DER-346 · Occupant budgets, quotient colouring, and parity for locally distinct incidences](atlas_claim_ledger.md#der-346) | DERIVED | Identity of presentations | Yes |
| [DER-360 · Heterogeneous presentation families, compatible arrow equations, and loop actions](atlas_claim_ledger.md#der-360) | DERIVED | Identity of presentations | Yes |
| [DER-361 · Unique componentwise gluing and a weak excluded middle lower bound](atlas_claim_ledger.md#der-361) | DERIVED | Identity of presentations | Yes |
| [DER-362 · Graph colouring reduces to incidence budgets, with exact clique budgets](atlas_claim_ledger.md#der-362) | DERIVED | Identity of presentations | Yes |
| [DER-348 · A Finite Noether Statement for One Relabelling: When a Relabelling with an Inverse Keeps Every Step Cost, a Middle Configuration Is Stationary for It Exactly When the Charge of the Step In Equals the Charge of the Step Out, so the Charge Is the Same on Every Step of a Path with Stationary Interior; for the Quadratic Cost and the Shift the Charge Is 4a Times the Step](atlas_claim_ledger.md#der-348) | DERIVED | Succession | Yes |
| [OWE-120 · The Continuum of the Finite Action Chain: A Phase for a Real Action, the Path Sum as an Integral, Stationary Phase beyond the Quadratic Cost, and Stationarity under Every Variation](atlas_claim_ledger.md#owe-120) | OWED | Succession | Yes |
| [DER-363 · Fixed-Basis Fit, Exact Fixture: the Model Is Linear in G = w w^T on Two Rational Instances, the True G Has Zero Residual, and the Zero-Residual Set Need Not Be a Single Point](atlas_claim_ledger.md#der-363) | DERIVED | Own language | Yes |
| [OWE-119 · Hardness of the search over an admitted family of presentations against the unpresented problem: open](atlas_claim_ledger.md#owe-119) | OWED | Own language | Yes |
| [DER-364 · LGGR I B2: exact five-trace fixture with reused source proofs and rational rates](atlas_claim_ledger.md#der-364) | DERIVED | Information | Yes |
| [DER-365 · LGGR I source leaf: retained Boolean witness and exact five-trace count proofs](atlas_claim_ledger.md#der-365) | DERIVED | Information | Yes |
| [DER-366 · Finite observer readouts and the external authorization gate](atlas_claim_ledger.md#der-366) | DERIVED | Authority and receipts | Yes |
| [DER-349 · Accountability Instances of the Fibre Criterion: Three Kinds of Local Green and Global Red, the Justified No-Change as the One Correct Response, Context Change, and Closing an Obligation without Establishing It](atlas_claim_ledger.md#der-349) | DERIVED | Authority and receipts | Yes |
| [OWE-121 · The Operational and Institutional Layer of Accountability: a No-Change Variant in a Running Proposal Type, Authority beyond Supplied Labels, Time and Stale Evidence, Dependent Sensors, and Whether the Admitted Model Contains the Actual Situation](atlas_claim_ledger.md#owe-121) | OWED | Authority and receipts | Yes |
| [DER-367 · Woland final-candidate verdict refinement](atlas_claim_ledger.md#der-367) | DERIVED | Authority and receipts | Yes |
| [DER-368 · Woland acceptance-successor verdict refinement](atlas_claim_ledger.md#der-368) | DERIVED | Authority and receipts | Yes |
| [DER-369 · Woland successor recheck verdict](atlas_claim_ledger.md#der-369) | DERIVED | Authority and receipts | Yes |
| [DER-9101 · LGGR I C1: evaluated kernel composition on independent complete finite corpora](atlas_claim_ledger.md#der-9101) | DERIVED | Information | Yes |
| [DER-9102 · LGGR I D2: defect-corrected kernel identity on independent finite corpora](atlas_claim_ledger.md#der-9102) | DERIVED | Information | Yes |
| [DER-9103 · LGGR I D3: four-term correction for evaluator and weight gluing failures](atlas_claim_ledger.md#der-9103) | DERIVED | Information | Yes |
| [DER-9104 · LGGR I D4: cancellation retains nonzero pointwise defects](atlas_claim_ledger.md#der-9104) | DERIVED | Information | Yes |
| [DER-9105 · LGGR I E1: exact sample rates and kernel-error normalization](atlas_claim_ledger.md#der-9105) | DERIVED | Information | Yes |
| [DER-9106 · LGGR I E2: pass-count gap equals the signed defect sum](atlas_claim_ledger.md#der-9106) | DERIVED | Information | Yes |
| [DER-9107 · LGGR I E3: local-pass count does not determine global, NGD or signed counts](atlas_claim_ledger.md#der-9107) | DERIVED | Information | Yes |
| [DER-9108 · LGGR I E4: the local-only quotient cannot carry global verdict or signed defect](atlas_claim_ledger.md#der-9108) | DERIVED | Information | Yes |
| [DER-9109 · LGGR I E5: exact arithmetic and Boolean defect normal forms](atlas_claim_ledger.md#der-9109) | DERIVED | Information | Yes |
| [DER-9110 · LGGR I E6: exact arbitrary-list EGD zero gate](atlas_claim_ledger.md#der-9110) | DERIVED | Information | Yes |
| [DER-9111 · LGGR I E7: exact arbitrary-list EGD decomposition](atlas_claim_ledger.md#der-9111) | DERIVED | Information | Yes |
| [DER-9112 · LGGR I E8: exact arbitrary-list signed defect balance](atlas_claim_ledger.md#der-9112) | DERIVED | Information | Yes |
| [DER-9113 · LGGR I E9: exact two-rate dashboard counterexample](atlas_claim_ledger.md#der-9113) | DERIVED | Information | Yes |
| [DER-9114 · LGGR I E10: exact defect moment reconstruction](atlas_claim_ledger.md#der-9114) | DERIVED | Information | Yes |
| [DER-9115 · LGGR I E11: NGD exposure decomposition and local-pass bound](atlas_claim_ledger.md#der-9115) | DERIVED | Information | Yes |
| [DER-9116 · LGGR I E12: full defect packet through the diagnostic quotient](atlas_claim_ledger.md#der-9116) | DERIVED | Information | Yes |
| [DER-9117 · LGGR I E13: full defect packet does not determine either verdict](atlas_claim_ledger.md#der-9117) | DERIVED | Information | Yes |
| [DER-9118 · LGGR I E14: full packet plus either verdict reconstructs the dashboard](atlas_claim_ledger.md#der-9118) | DERIVED | Information | Yes |
| [DER-9119 · LGGR I E15: exact defect-kind normal form and verdict reconstruction](atlas_claim_ledger.md#der-9119) | DERIVED | Information | Yes |
| [DER-9120 · LGGR I E16: no Boolean key and the exact four-class diagnostic quotient](atlas_claim_ledger.md#der-9120) | DERIVED | Information | Yes |
| [DER-9121 · LGGR I E17: exact carrier-kernel quotient and induced readout transport](atlas_claim_ledger.md#der-9121) | DERIVED | Distinction | Yes |
| [DER-9122 · LGGR I E18: global-failure partition and exact source count transport](atlas_claim_ledger.md#der-9122) | DERIVED | Information | Yes |
| [DER-370 · Woland newest replay pair across successors](atlas_claim_ledger.md#der-370) | DERIVED | Authority and receipts | Yes |
| [DER-371 · Woland verdict from the selected recheck](atlas_claim_ledger.md#der-371) | DERIVED | Authority and receipts | Yes |
| [DER-9123 · Constructive ordered-field support: explicit comparison and exact product differences](atlas_claim_ledger.md#der-9123) | DERIVED | Outside models and analysis | Yes |
| [DER-9124 · Constructive rational host: existing quotient with checked field and order instances](atlas_claim_ledger.md#der-9124) | DERIVED | Outside models and analysis | Yes |
| [DER-372 · Woland first mismatched binding field](atlas_claim_ledger.md#der-372) | DERIVED | Authority and receipts | Yes |
| [DER-800 · A Free Single Orbit and the Price of Unordered Pointing](atlas_claim_ledger.md#der-800) | DERIVED | Floor | Yes |
| [DER-801 · Presentations of U0 and Equivariant Map Classes](atlas_claim_ledger.md#der-801) | DERIVED | Floor | Yes |
| [DER-802 · The Oriented Floor from a Selected End of U0](atlas_claim_ledger.md#der-802) | DERIVED | Floor | Yes |
| [DER-803 · The Price of Per-Object Orientation in Prop](atlas_claim_ledger.md#der-803) | DERIVED | Floor | Yes |
| [DER-804 · The Oriented Atom Test in the Declared Build Grammar](atlas_claim_ledger.md#der-804) | DERIVED | Roads tried and not needed | Yes |
| [DER-805 · Apartness-First Orbit, Tightness and Restricted Forcing](atlas_claim_ledger.md#der-805) | DERIVED | Roads tried and not needed | Yes |
| [DER-806 · A Cotransitive Apartness Pair Can Fail Tightness](atlas_claim_ledger.md#der-806) | DERIVED | Roads tried and not needed | Yes |
| [DER-807 · Half-Exchange and Coherence in Declared Carrier Models](atlas_claim_ledger.md#der-807) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-808 · Four Places Attain Half-Exchange and Diagonal Retractions Lose Coherence](atlas_claim_ledger.md#der-808) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-809 · Local Difference, Specker Obstruction and Two-Table Gluing](atlas_claim_ledger.md#der-809) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-810 · PR Support and Uniform Matching Marginals](atlas_claim_ledger.md#der-810) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-811 · Host Presentations of U0 and the Reach Verdict Pair](atlas_claim_ledger.md#der-811) | DERIVED | Roads tried and not needed | Yes |
| [DER-812 · The Proposition Readout Price and the Actual Reach Image](atlas_claim_ledger.md#der-812) | DERIVED | Roads tried and not needed | Yes |
| [OWE-203 · Supplied U0 Carrier and Free Single Orbit](atlas_claim_ledger.md#owe-203) | OWED | Floor | Yes |
| [DER-9125 · Local epsilon-delta calculus over an ordered field](atlas_claim_ledger.md#der-9125) | DERIVED | Outside models and analysis | Yes |
| [DER-9126 · LGGR F2: derivative and necessary interior condition](atlas_claim_ledger.md#der-9126) | DERIVED | Outside models and analysis | Yes |
| [DER-373 · External journal pins reject shorter histories](atlas_claim_ledger.md#der-373) | DERIVED | Authority and receipts | Yes |
| [DER-374 · Single-segment journal recovery separates an unacknowledged tail](atlas_claim_ledger.md#der-374) | DERIVED | Authority and receipts | Yes |
| [DER-375 · Accepted dispatch reservations preserve three resource limits](atlas_claim_ledger.md#der-375) | DERIVED | Authority and receipts | Yes |
| [DER-376 · Pending charges and settlement without overrun](atlas_claim_ledger.md#der-376) | DERIVED | Authority and receipts | Yes |
| [DER-377 · Learned guard activation requires scoped host evidence](atlas_claim_ledger.md#der-377) | DERIVED | Authority and receipts | Yes |
| [DER-378 · Acknowledged requests replay the stored outcome](atlas_claim_ledger.md#der-378) | DERIVED | Authority and receipts | Yes |
| [DER-379 · Child receipts require every bound parent](atlas_claim_ledger.md#der-379) | DERIVED | Authority and receipts | Yes |
| [DER-380 · Expired attestations remain expired as time advances](atlas_claim_ledger.md#der-380) | DERIVED | Authority and receipts | Yes |
| [DER-381 · False-positive rates require true-negative counts](atlas_claim_ledger.md#der-381) | DERIVED | Authority and receipts | Yes |
| [DER-382 · Pooling preserves a shared false-discovery bound](atlas_claim_ledger.md#der-382) | DERIVED | Authority and receipts | Yes |
| [DER-9127 · LGGR F2: interval curves and extension-independent interior derivatives](atlas_claim_ledger.md#der-9127) | DERIVED | Outside models and analysis | Yes |
| [DER-383 · Equal crash evidence blocks exactly-once retry](atlas_claim_ledger.md#der-383) | DERIVED | Authority and receipts | Yes |
| [DER-9132 · LGGR F3: strict reversal with an explicit mean-value premise](atlas_claim_ledger.md#der-9132) | DERIVED | Outside models and analysis | Yes |
| [OWE-204 · LGGR F3: real-host and mean-value existence obligation](atlas_claim_ledger.md#owe-204) | OWED | Outside models and analysis | Yes |
| [DER-384 · Finite clock synchronization and its cycle obstruction](atlas_claim_ledger.md#der-384) | DERIVED | Succession | Yes |
| [DER-9128 · LGGR F4: common support, hard veto and conditional Gibbs normalization](atlas_claim_ledger.md#der-9128) | DERIVED | Outside models and analysis | Yes |
| [OWE-205 · LGGR F4: real exponential realization of the Gibbs weight](atlas_claim_ledger.md#owe-205) | OWED | Outside models and analysis | Yes |
| [DER-9129 · LGGR F5 companion: hard conjunction and weighted-vote error tradeoff](atlas_claim_ledger.md#der-9129) | DERIVED | Outside models and analysis | Yes |
| [DER-9130 · LGGR I P2: synthetic figure and notebook reproduction with preserved originals](atlas_claim_ledger.md#der-9130) | DERIVED | Outside models and analysis | Yes |
| [DER-9131 · LGGR I P3: source-bound reference engine API with explicit Rust adaptations](atlas_claim_ledger.md#der-9131) | DERIVED | Outside models and analysis | Yes |
| [DER-9133 · LGGR F2: local minima and Horner derivatives](atlas_claim_ledger.md#der-9133) | DERIVED | Outside models and analysis | Yes |
| [DER-9134 · Actor report, priced inspection, and permission](atlas_claim_ledger.md#der-9134) | DERIVED | Authority and receipts | Yes |
| [DER-9135 · Common-action Bellman certificate and Rust replay](atlas_claim_ledger.md#der-9135) | DERIVED | Information | Yes |
| [DER-9140 · Local distinction and cross-incidence identity](atlas_claim_ledger.md#der-9140) | DERIVED | Distinction | Yes |
| [DER-707 · Satisfiability is invariant under exchange of end labels](atlas_claim_ledger.md#der-707) | DERIVED | Distinction | Yes |
| [DER-708 · Link census on incidence poles](atlas_claim_ledger.md#der-708) | DERIVED | Count | Yes |
| [DER-709 · Two tagged carriers share a frame and a readout map](atlas_claim_ledger.md#der-709) | DERIVED | Distinction | Yes |
| [DER-9141 · Energy compression and momentum-slope recovery](atlas_claim_ledger.md#der-9141) | DERIVED | Outside models and analysis | Yes |
| [DER-9142 · Rational list normalization with a nonzero total](atlas_claim_ledger.md#der-9142) | DERIVED | Information | Yes |
| [DER-9143 · The inscription and the supplied two-ended floor](atlas_claim_ledger.md#der-9143) | DERIVED | Floor | Yes |
| [DER-9136 · Exact square-mass blocks for supplied finite weights](atlas_claim_ledger.md#der-9136) | DERIVED | Outside models and analysis | Yes |
| [DER-9137 · A shared-root potential realizes cycle repair weights as rational blocks](atlas_claim_ledger.md#der-9137) | DERIVED | Obstruction geometry | Yes |
| [DER-9138 · Exact overlap test for joint attainment of weighted cycle repair minima](atlas_claim_ledger.md#der-9138) | DERIVED | Obstruction geometry | Yes |
| [DER-9139 · Signed rational repair blocks and a finite mixing comparison](atlas_claim_ledger.md#der-9139) | DERIVED | Obstruction geometry | Yes |
| [DER-9200 · Exact Gaussian-rational width for two normalized weights](atlas_claim_ledger.md#der-9200) | DERIVED | Outside models and analysis | Yes |
| [DER-9201 · Separate sector readouts and relative quarter turns in a two-coordinate pairing](atlas_claim_ledger.md#der-9201) | DERIVED | Outside models and analysis | Yes |
| [DER-9202 · Finite sector calibration and the squared repair-cost obstruction](atlas_claim_ledger.md#der-9202) | DERIVED | Outside models and analysis | Yes |
| [DER-9203 · Real pairing from separate repair minima and collapse through their total](atlas_claim_ledger.md#der-9203) | DERIVED | Outside models and analysis | Yes |
| [DER-9144 · Real polarization from paired-cycle repair minima](atlas_claim_ledger.md#der-9144) | DERIVED | Outside models and analysis | Yes |
| [DER-9145 · Four-position Parseval identity and the Gaussian pairing from repair minima](atlas_claim_ledger.md#der-9145) | DERIVED | Outside models and analysis | Yes |
| [DER-9146 · Binary return lifts and the distinct half-turn criterion](atlas_claim_ledger.md#der-9146) | DERIVED | Outside models and analysis | Yes |
| [DER-9147 · Exact four-step orbit from a surviving half turn and two even arrivals](atlas_claim_ledger.md#der-9147) | DERIVED | Outside models and analysis | Yes |
| [DER-9148 · Exact boundary receipt and replay preservation](atlas_claim_ledger.md#der-9148) | DERIVED | Floor | Yes |
| [DER-9149 · Scoped receipt and a two-ended occurrence](atlas_claim_ledger.md#der-9149) | DERIVED | Floor | Yes |
| [DER-9150 · Receipt-certified partners and incidence links](atlas_claim_ledger.md#der-9150) | DERIVED | Floor | Yes |
| [DER-9151 · Exact four-step return from two supplied partners](atlas_claim_ledger.md#der-9151) | DERIVED | Outside models and analysis | Yes |
| [DER-9152 · Cycle overlap and rational repair mass](atlas_claim_ledger.md#der-9152) | DERIVED | Obstruction geometry | Yes |
| [DER-9153 · Ordered return, shared staging and exact norm descent](atlas_claim_ledger.md#der-9153) | DERIVED | Outside models and analysis | Yes |
| [DER-9154 · Conditional finite lift of attained repair weights](atlas_claim_ledger.md#der-9154) | DERIVED | Outside models and analysis | Yes |
| [DER-9155 · Pairwise overlap for supplied repair charts](atlas_claim_ledger.md#der-9155) | DERIVED | Obstruction geometry | Yes |
| [DER-9156 · Common repair on a carrier with two shared vertices](atlas_claim_ledger.md#der-9156) | DERIVED | Obstruction geometry | Yes |
| [DER-9157 · Coordinate masses from jointly attained carrier costs](atlas_claim_ledger.md#der-9157) | DERIVED | Obstruction geometry | Yes |
| [DER-9158 · Formal replay of the interval candidate search](atlas_claim_ledger.md#der-9158) | DERIVED | Obstruction geometry | Yes |
| [DER-9159 · Signed reconstruction and positive joint feasibility](atlas_claim_ledger.md#der-9159) | DERIVED | Obstruction geometry | Yes |
| [DER-9160 · Positive joint feasibility for noisy triangle marginals](atlas_claim_ledger.md#der-9160) | DERIVED | Obstruction geometry | Yes |
| [DER-9161 · Shared-boundary feasibility for isotropic Bell fragments](atlas_claim_ledger.md#der-9161) | DERIVED | Obstruction geometry | Yes |
| [DER-9162 · Generator freedom and calibrated transport identifiability](atlas_claim_ledger.md#der-9162) | DERIVED | Obstruction geometry | Yes |
| [DER-9163 · Finite reconstruction certificate soundness](atlas_claim_ledger.md#der-9163) | DERIVED | Obstruction geometry | Yes |
| [DER-9164 · Rational form transport and the coordinate square criterion](atlas_claim_ledger.md#der-9164) | DERIVED | Obstruction geometry | Yes |
| [DER-9165 · Boundary-preserving gluing of the Bell fragments](atlas_claim_ledger.md#der-9165) | DERIVED | Obstruction geometry | Yes |
| [DER-9166 · Exact negative mass of a triangle](atlas_claim_ledger.md#der-9166) | DERIVED | Obstruction geometry | Yes |
| [DER-11100 · Tally ladder: exact gluing of two- and three-run tallies of the isotropic Bell report, and the cap 2p^2 < d^2 at every number of runs N >= 1](atlas_claim_ledger.md#der-11100) | DERIVED | Obstruction geometry | Yes |
| [DER-11300 · Least shift sum and Phi_1: twice Phi_1 on the complete graph for antisymmetric tables, with the loop and two-way residue no shift moves](atlas_claim_ledger.md#der-11300) | DERIVED | Obstruction geometry | Yes |
| [DER-11301 · Curvature as a frame that comes back turned: cube-corner holonomy, trivial fold holonomy, and non-commuting hinges](atlas_claim_ledger.md#der-11301) | DERIVED | Obstruction geometry | Yes |
| [OWE-9300 · Fold transport rule: crossing a fold turns a frame by the quarter turn about the fold line](atlas_claim_ledger.md#owe-9300) | OWED | Obstruction geometry | Yes |
| [OWE-9301 · Least shift sum against Phi_1 for tables that are not antisymmetric](atlas_claim_ledger.md#owe-9301) | OWED | Obstruction geometry | Yes |
| [DER-12600 · Rational boosts form a commutative group, labelled faithfully by the Doppler factor k = a + b](atlas_claim_ledger.md#der-12600) | DERIVED | Physics and quantum comparisons | Yes |
| [OWE-10600 · Terms of the rational boost group: the interval t^2 - x^2 with c = 1, the linear boost form, and a^2 - b^2 = 1 are supplied](atlas_claim_ledger.md#owe-10600) | OWED | Physics and quantum comparisons | Yes |
| [DER-12601 · Scale is not kept: positive dilation keeps the future cone exactly and multiplies the interval by L^2](atlas_claim_ledger.md#der-12601) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-12602 · A one-component nearest-neighbour walk on Z/p, p >= 5, cannot mix: finite propagation for any taps, and unitarity leaves a phase times shift, stay or shift back](atlas_claim_ledger.md#der-12602) | DERIVED | Physics and quantum comparisons | Yes |
| [OWE-10601 · Terms of the scalar walk: one Gaussian-rational amplitude per site of Z/p, a translation-invariant nearest-neighbour update, the norm re^2 + im^2 and graph distance |j| are declared](atlas_claim_ledger.md#owe-10601) | OWED | Physics and quantum comparisons | Yes |
| [DER-12200 · Maps test, first run: which readouts descend along which reductions in the Z/n family](atlas_claim_ledger.md#der-12200) | DERIVED | Presentation | Yes |
| [OWE-10200 · Maps test on the other number families: Z\[zeta_N\], Z\[sqrt2\], Q and the dyadic tower](atlas_claim_ledger.md#owe-10200) | OWED | Presentation | Yes |
| [OWE-10201 · Existence of a compression of the cyclic presentation without the divisibility terms](atlas_claim_ledger.md#owe-10201) | OWED | Presentation | Yes |
| [DER-12201 · Maps test, run 003: the Flat readout of a phase histogram descends to Z\[x\]/(Phi_p) and not to F_11](atlas_claim_ledger.md#der-12201) | DERIVED | Presentation | Yes |
| [DER-12202 · A compression of (Z/N, step, mod d) onto (Z/m, step, mod d) exists iff m divides N and (d divides m or m = N)](atlas_claim_ledger.md#der-12202) | DERIVED | Presentation | Yes |
| [DER-12700 · A Regge action on box cells and its exact finite Euler-Lagrange step: one equation per zone, flat complexes fix no length, the four-cube boundary has no stationary geometry](atlas_claim_ledger.md#der-12700) | DERIVED | Obstruction geometry | Yes |
| [OWE-10700 · Box-angle term: each box cell contributes one quarter turn at each of its edges, whatever its side lengths](atlas_claim_ledger.md#owe-10700) | OWED | Obstruction geometry | Yes |
| [OWE-10701 · Simplicial Regge step with length-dependent angles, and a boundary term](atlas_claim_ledger.md#owe-10701) | OWED | Obstruction geometry | Yes |
| [DER-12701 · Area spectrum as a finite fixture: one Casimir n(n+2) on every weight of a spin ladder, smallest nonzero level 3 at spin one half, never a perfect square](atlas_claim_ledger.md#der-12701) | DERIVED | Obstruction geometry | Yes |
| [DER-12702 · Exact SU(2) 6j symbols as finite fixtures: closed form at a zero entry, all 24 tetrahedral symmetries and orthogonality, checked exactly as a rational times a square root](atlas_claim_ledger.md#der-12702) | DERIVED | Obstruction geometry | Yes |
| [OWE-10702 · Spin ladder terms: weights -j..j with squared raising coefficient (j - m)(j + m + 1), and the area reading of the Casimir](atlas_claim_ledger.md#owe-10702) | OWED | Obstruction geometry | Yes |
| [OWE-10703 · Racah formula for 6j symbols: supplied, not derived from recoupling](atlas_claim_ledger.md#owe-10703) | OWED | Obstruction geometry | Yes |
| [OWE-10704 · Units: Newton's constant, the Planck length and the Barbero-Immirzi parameter are not in the Codex](atlas_claim_ledger.md#owe-10704) | OWED | Obstruction geometry | Yes |
| [OWE-10705 · Coupling to matter: no stress-energy source enters any finite gravity node](atlas_claim_ledger.md#owe-10705) | OWED | Obstruction geometry | Yes |
| [OWE-10706 · Any limit: refinement of box or simplicial complexes toward a smooth geometry](atlas_claim_ledger.md#owe-10706) | OWED | Obstruction geometry | Yes |
| [DER-12703 · A ruler that varies, or only a coordinate change: the transport class of a step cost, read from its plaquettes, separates the two; every p = 5 self-composer is only a coordinate change](atlas_claim_ledger.md#der-12703) | DERIVED | Obstruction geometry | Yes |
| [OWE-10707 · Ruler presentation terms: one site relabelling on both ends of a step, onsite terms and a constant are the only changes that keep the dynamics the same](atlas_claim_ledger.md#owe-10707) | OWED | Obstruction geometry | Yes |
| [OWE-10708 · Loop readout over several steps: transport composed round a closed path of steps](atlas_claim_ledger.md#owe-10708) | OWED | Obstruction geometry | Yes |
| [DER-12101 · Elaborated-Expression Floor Dependency Census and Ten-Rule Closed-Former At-Most-One Closure](atlas_claim_ledger.md#der-12101) | DERIVED | Pre-seal mark and torsor | Yes |
| [DER-12102 · Odd-Carrier Partner vs Free-Involution Obstruction on Fin 3 and Proof-Lift Collapse](atlas_claim_ledger.md#der-12102) | DERIVED | Pre-seal mark and torsor | Yes |
| [DER-12310 · Sylvester Hadamard Weight-Keeping Classifies Rational PSD Binary Quadratic Forms on Z\[i\]; Quarter-Turn Invariance Selects the Square](atlas_claim_ledger.md#der-12310) | DERIVED | Obstruction geometry | Yes |
| [DER-12311 · Four-Sector Cyclic DFT Mixing Forces Multiplier 4 and Isotropic Norm Readout Without Extra Quarter-Turn Terms](atlas_claim_ledger.md#der-12311) | DERIVED | Obstruction geometry | Yes |
| [DER-12312 · Non-Separable H_2 Weight-Keepers Peel by Seed Orbits, Realize Every Nonnegative Multiplier, and Separate from Axis Sums](atlas_claim_ledger.md#der-12312) | DERIVED | Obstruction geometry | Yes |
| [DER-12410 · Born Quadratic Readout on Z\[i\], Phase-Erasure One-Step Ambiguity, and Mermin-Peres Contextuality Obstruction on Z\[i\]^4](atlas_claim_ledger.md#der-12410) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-11101 · Four-Run Tally Ladder Contraction Cap c = 2/3, Gluing Joint Factorization, Rational Non-Attainment of 1/sqrt(2), and Retention Attenuation](atlas_claim_ledger.md#der-11101) | DERIVED | Obstruction geometry | Yes |
| [DER-11510 · Phase-Kernel Root-Order Divisibility and Subgroup Reduction Across All Moduli M >= 1 at N = 2 and Odd Prime N, with N = 4 Even-Modulus Rival](atlas_claim_ledger.md#der-11510) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-11511 · Place-Indexed Degree-Two Phase Exponents on Z/p Keep Mass Iff Leading Coefficient Is Uniform and Coupling-Plus-Drift Is Bijective](atlas_claim_ledger.md#der-11511) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-11512 · Destination-Indexed Quadratic Step Cost on Z/p Keeps Mass Iff Alpha Is Constant and Nonzero Modulo p at Every Odd Prime](atlas_claim_ledger.md#der-11512) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-11513 · Exact n x n Gaussian-Rational Matrix Star-Algebra, Self-Adjoint Resolvent Invertibility, and Unitary Cayley Step](atlas_claim_ledger.md#der-11513) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-11514 · Differential Q(i)-Algebra Madelung Identity, Bohmian Curvature Obstruction to Single-Branch Classicality, and Formal Gaussian Series Residual](atlas_claim_ledger.md#der-11514) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-12610 · Milestone 6.2: Finite Acyclic Walk Posets, Orthochronous Rational Boost Invariance of the Forward Cone, and Spacelike Non-Transitivity](atlas_claim_ledger.md#der-12610) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-12611 · Milestone 6.3: Exact Bipartite Marginal No-Signalling, Local Product CHSH Bound, PR-Box Separation, and Signalling Control](atlas_claim_ledger.md#der-12611) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-12612 · Milestone 6.5: Exact 2D Causal-Diamond Myrheim-Meyer Ordering Fraction, Tie-Reporting Dimension Classifier, Hasse Cover, and Mobius Inversion](atlas_claim_ledger.md#der-12612) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-12710 · Milestone 7.5: 4D Box Fold Transport, Open-Block GHY Boundary Counterterm, Scale-Invariance Unit Negative, Sourced Metric-Stiffness Dichotomy, and Multi-Step Loop Readout](atlas_claim_ledger.md#der-12710) | DERIVED | Obstruction geometry | Yes |
| [DER-12802 · Milestone 8: Report-Fibre Cardinality, Collision-Pair, and Max-Multiplicity Invariance Across Reversible Steps on Every Finite Carrier](atlas_claim_ledger.md#der-12802) | DERIVED | Separation and retention | Yes |
| [DER-12910 · Milestone 9: Linear-Size Zero-Gap L1 Coboundary Certificate Verification vs Potential Search, Graphic K_4 Unimodularity, and Folded Half-Integral Gap](atlas_claim_ledger.md#der-12910) | DERIVED | Computation and complexity | Yes |
| [DER-13010 · Milestone 10.3: Summary Sufficiency Criterion, Quotient Query Evaluation, and Lossy-Summary Refusal](atlas_claim_ledger.md#der-13010) | DERIVED | Internal metatheory | Yes |
| [DER-13011 · Milestone 10.4: Local and Pairwise Consistency vs Global Inconsistency in Multi-Context Claim Books](atlas_claim_ledger.md#der-13011) | DERIVED | Internal metatheory | Yes |
| [DER-13012 · Statistical Error Independence over Q, Shared-Upstream Positive Covariance Control, and Append-Only Custody Lineage Check](atlas_claim_ledger.md#der-13012) | DERIVED | Internal metatheory | Yes |
| [DER-13013 · Zero-Float Claim/Terms/Receipt, Sufficiency, Context, and Custody Gate Ported to Omega Solvers and Benchmarked Locally](atlas_claim_ledger.md#der-13013) | DERIVED | Internal metatheory | Yes |
| [DER-15100 · Connected small graphs and marked-neighbourhood symmetry](atlas_claim_ledger.md#der-15100) | DERIVED | Identity of presentations | Yes |
| [DER-15101 · Finite classical-action wave branch sums](atlas_claim_ledger.md#der-15101) | DERIVED | Physics and quantum comparisons | Yes |
| [DER-15102 · Rational matrix tree dressing on a rooted triangle](atlas_claim_ledger.md#der-15102) | DERIVED | Physics and quantum comparisons | Yes |
<!-- end atlas index -->

## Source inventory

The [paper and DOI inventory](atlas_change_log.md#papers-and-doi-inventory) links to the sources and publication metadata present in this checkout.

LGGR I C1 now has [independent-corpus composition](../dag/derivations/09_information/der_9101_lggr_i_c1_kernel_composition.md) at [DER-9101](atlas_claim_ledger.md#der-9101). The source G1 equivalence and existing Omega sum proofs are reused. A complete duplicate-free independent path corpus is reindexed by the dependent boundary decomposition before separate G2/G3 factorization. Exact integer/rational Rust comparisons and explicit refusals accompany the conditional theorem; the real-exponential instance and publication-package migration remain separate.

LGGR I D2 now has [defect-corrected composition](../dag/derivations/09_information/der_9102_lggr_i_d2_evaluator_residual.md) at [DER-9102](atlas_claim_ledger.md#der-9102). The original grouped-list proof is retained, and C1 supplies the independent-corpus bridge. G1/G2 imply global = local products + signed weighted evaluator residual without G3. The proofs and exact Rust/Lean comparisons retain cancelling and zero-weight defects. Real-exponential realization, empirical completeness and full publication migration remain separate.

LGGR I D3 adds [four-term correction](../dag/derivations/09_information/der_9103_lggr_i_d3_full_residual.md) at [DER-9103](atlas_claim_ledger.md#der-9103): local products plus evaluator, weight and interaction residuals. Neither G2 nor G3 is assumed. The source expansion is retained, C1 reindexes independent corpora, and exact Rust/Lean execution distinguishes all terms even under cancellation. Analytic realization and empirical corpus adequacy remain separate.

### LGGR I D4: signed cancellation retains defects

The two published traces have defects -1 and +1. Their signed total is zero, yet both defects remain nonzero. The exact D4 conclusion is projected from Omega's existing cancellation countermodel [DER-162, DER-9104], using the byte-preserved source arithmetic [DER-365]. Rust retains the pointwise defects separately from the signed and weighted totals; 1600 actual Lean comparisons cover ordered Boolean pairs and five rational weights. The result refutes an implication about supplied verdicts, without asserting semantic adequacy. Both editions of the published root source remain preserved, and no LGGR deletion is eligible.

### LGGR I E1: exact rates and kernel-error denominators

The [E1 derivation](../dag/derivations/09_information/der_9105_lggr_i_e1_metric_definitions.md) connects all named sample rates, conditional NGD and kernel-error definitions [DER-9105]. It reuses the evaluator partition and count identities [DER-162], the preserved source arithmetic [DER-365] and existing constructive rational quotient [TFQ-0617]. Undefined conditional rates and zero normalization denominators remain explicit. The deprecated pass-rate-gap alias is distinguished from weighted kernel RKE. Actual Lean/Rust comparisons cover 4681 samples, 245 scalar cases and 2205 mode decisions; exponential realization, supplied-tag authenticity and empirical adequacy remain separate. The paper remains unchanged.

### LGGR I E2: pass-count gap and signed defect sum

The [E2 derivation](../dag/derivations/09_information/der_9106_lggr_i_e2_count_gap.md) carries the full published integer count identity [DER-9106]. Source counters and map-sums are matched to the existing Omega count-gap proof [DER-162] using the existing source bridge [DER-9105]. Empty samples remain valid, duplicate occurrences count separately and negative gaps are retained. Independent Rust and actual Lean agree on 37449 lists, with seven corrupted-table challenges and eight rejected Lean mutations. Supplied verdicts do not establish evaluator adequacy. The published paper is unchanged.

### LGGR I E3: the complete local-dashboard counterexample

The [E3 derivation](../dag/derivations/09_information/der_9107_lggr_i_e3_local_dashboard.md) preserves the exact published singleton pair and all five conclusions [DER-9107]. Equal local counts and lengths coexist with different global counts, NGD counts and signed sums. The current Omega common-prefix witness [DER-162] is explicitly related, while source proofs and existing E1/E2 bridges [DER-9105, DER-9106] retain the full claim. Actual Lean/Rust checks cover 5329 pairs, including partial collisions where some outputs agree. This does not establish evaluator adequacy. The paper remains unchanged.

## LGGR Volume I E4 quotient import

[DER-9108](atlas_claim_ledger.md#der-9108) retains the exact local-dashboard kernel and its complete source proofs. Explicit inverse quotient maps connect it to current Omega; both global and signed readouts fail to descend while the local readout descends. See the [derivation](../dag/derivations/09_information/der_9108_lggr_i_e4_local_quotient.md), [claim ledger](atlas_claim_ledger.md) and [evidence](../dag/derivations/09_information/der_9108/evidence/validation.json). The published paper is unchanged and no LGGR deletion is eligible.

## LGGR Volume I E5 normal forms

[DER-9109](atlas_claim_ledger.md#der-9109) retains the complete source proof and derives all three arithmetic iff statements through current Omega Boolean predicates. It also reuses the existing signed partition and zero-defect proofs. See the [derivation](../dag/derivations/09_information/der_9109_lggr_i_e5_normal_forms.md), [claim ledger](atlas_claim_ledger.md) and [evidence](../dag/derivations/09_information/der_9109/evidence/validation.json). The published paper is unchanged; no LGGR deletion is eligible.

## LGGR I E6: arbitrary-list zero gate

[DER-9110](atlas_claim_ledger.md#der-9110) derives the exact source zero-count iff all-ZDR condition through current Omega for every finite list, including empty and repeated inputs. The source classical proof is preserved and separately audited; its active statement is derived constructively, with four other source proofs and the root delegation reused. Actual Lean/Rust agreement on 37,449 lists and mutation checks remain distinct from the arbitrary-list theorem. [Derivation and limits](../dag/derivations/09_information/der_9110_lggr_i_e6_zero_gate.md).

## LGGR I E7: arbitrary-list decomposition

[DER-9111](atlas_claim_ledger.md#der-9111) derives both exact source additive count identities through current Omega for every finite list, including empty and repeated inputs. All original proofs remain preserved and audited; two active proof terms reuse the constructive Omega identities. Checked Rust arithmetic and actual Lean comparison reuse the E6 fixture of 37,449 lists. The guarded complement and count bounds are distinct from a truncated-subtraction check on arbitrary supplied counts. [Derivation and limits](../dag/derivations/09_information/der_9111_lggr_i_e7_decomposition.md).

## LGGR I E8: arbitrary-list signed balance

[DER-9112](atlas_claim_ledger.md#der-9112) derives the exact source signed PGD-minus-NGD identity through current Omega for every finite list. All ten original proofs remain preserved; eight proof terms are reused unchanged and two unchanged statements reuse constructive Omega/E2 proofs. Boolean Rust class counts are checked independently of signed sums; actual paired Lean replay reuses E2/E6 fixtures across 37,449 lists. Cancellation, negative values, duplicate occurrences and the count-balance iff are retained. [Derivation and limits](../dag/derivations/09_information/der_9112_lggr_i_e8_signed_balance.md).

## LGGR I E9: exact two-rate dashboard counterexample

[DER-9113](atlas_claim_ledger.md#der-9113) retains the exact ordered clean/cancelling lists and all eight published conclusions. Nine axiom-free declarations reuse the full source proofs and Omega's identical witness in reversed order. Actual Lean/Rust checks compare eight numerical fields for 73 lists before all eight conclusions on 5,329 pairs. Equal normalized rates are asserted at the common positive length-two source witness; empty-list checks concern counts. [Derivation and limits](../dag/derivations/09_information/der_9113_lggr_i_e9_two_rate_dashboard.md).

## LGGR Volume I E10: defect moment reconstruction

[DER-9114](atlas_claim_ledger.md#der-9114) retains the two signed moment identities and both source uniqueness statements for arbitrary finite lists. All four leaf proof terms and the complete root delegation are reused unchanged with constructive E7/E8 dependencies; current Omega moment identities are also explicitly transported. Nine active declarations use only propext and Quot.sound. Guarded Rust recovery is checked against 822 independent partition packets and actual Lean source/Omega execution on 37,449 lists, using the preserved E6 occurrence table. Sample length is required for ZDR; parity and signed bounds are explicit. [Derivation and evidence](../dag/derivations/09_information/der_9114_lggr_i_e10_defect_moments.md).

## LGGR Volume I E11: NGD exposure bound

[DER-9115](atlas_claim_ledger.md#der-9115) retains the complete source local = LGG + NGD decomposition, NGD bound and zero/positive exposure implications. Four leaf proofs and the root delegation are reused unchanged; one exact-statement induction is made constructive while its original remains preserved. The existing Omega bound and exact LGG maps are reused. Nine active declarations and actual Lean/Rust replay on 37,449 lists are connected to the [derivation and evidence](../dag/derivations/09_information/der_9115_lggr_i_e11_ngd_exposure.md). Zero local exposure leaves the conditional rate undefined; arithmetic admission alone does not identify the actual traces.

## LGGR Volume I E12: full packet through the diagnostic quotient

[DER-9116](atlas_claim_ledger.md#der-9116) carries all five source claims and the full root through explicit source/Omega packet and quotient correspondence. The existing Omega classifier and generic descent/uniqueness proofs support actual full-packet factors and inverse quotient maps. All source definitions, the existential proof and root delegation are retained; four finite proofs keep their exact statements with constructive replacements, while the full original leaf is replayed historically. Twenty-one active declarations and actual Lean/Rust checks of eight packets, 64 pairs and 256 Boolean readouts are connected in the [derivation and evidence](../dag/derivations/09_information/der_9116_lggr_i_e12_diagnostic_quotient.md). Factorability alone is distinct from truth on the traces, and packet equality is coarser than the four-class diagnostic dashboard.

## LGGR Volume I E13: packet non-sufficiency

[DER-9117](atlas_claim_ledger.md#der-9117) retains the exact 111/000 witness: all five packet fields agree while both absolute verdicts differ. Four source leaf proofs and the root are reused unchanged; one proof keeps its statement with a constructive replacement and historical replay. Full-packet bridges reuse current Omega delta witnesses and kind equivalence. Sixteen active declarations, exhaustive finite Rust checks and actual Lean execution support the [derivation and evidence](../dag/derivations/09_information/der_9117_lggr_i_e13_packet_insufficiency.md). The source local_pass_count name denotes a Boolean verdict here; no general list-count or empirical sufficiency claim is imported.

## LGGR Volume I E14: one-bit reconstruction

[DER-9118](atlas_claim_ledger.md#der-9118) retains both full packet/bit equivalences, both reconstruction implications and both quotient factors, plus the published root. Four leaf proof terms and the root are unchanged; two finite equivalence proofs keep their statements with constructive replacements and historical replay. Existing Omega reconstruction and diagnostic equivalence proofs are connected through explicit packet/bit adapters and actual quotient factors. Twenty-three active declarations and independent Rust/Lean checks of 8,192 packet/bit inputs in both directions support the [derivation and evidence](../dag/derivations/09_information/der_9118_lggr_i_e14_one_bit_reconstruction.md). Malformed packets and incompatible bits are refused; the result assumes supplied Boolean verdicts.

## LGGR Volume I E15: defect-kind normal form

[DER-9119](atlas_claim_ledger.md#der-9119) retains the full packet/kind equivalence, both kind/verdict diagnostic equivalences, both reconstruction directions and both quotient factors, plus the root. Four leaf proofs and the root are unchanged; three finite proofs are adapted constructively with original replay. Explicit inverse enum maps, existing Omega proofs and actual quotient factors connect all source claims. Twenty-nine active declarations and independent Rust/Lean checks support the [derivation and evidence](../dag/derivations/09_information/der_9119_lggr_i_e15_defect_kind.md). The three packet classes remain distinct from four absolute diagnostic classes.

## LGGR Volume I E16: Boolean key obstruction

[DER-9120](atlas_claim_ledger.md#der-9120) retains all three source statements and the root, reuses existing Omega key impossibility and exactness proofs, and gives inverse functions between the actual diagnostic quotient and Fin 4. Nineteen active declarations, exhaustive Rust key checks and actual Lean quotient execution support the [derivation and evidence](../dag/derivations/09_information/der_9120_lggr_i_e16_bool_key.md). The unchanged published ledger’s “three-class” wording is explicitly corrected: three distinct witnesses suffice to rule out Bool, while the diagnostic quotient has four classes.

## LGGR Volume I E17: carrier-kernel quotient

[DER-9121](atlas_claim_ledger.md#der-9121) belongs on rung R2: generic carrier equality, quotient class equality and induced readout transport follow through existing Omega zero-equivalence machinery. Exact source definitions, two source proof texts and both published E17 declarations are retained. Actual inverse quotient maps, faithful realized keys and unique readout factors are checked, including empty/singleton carriers and unused codomain values. Twenty-six declarations and exhaustive Rust/Lean comparison of 499 projections support the [derivation and evidence](../dag/derivations/09_information/der_9121_lggr_i_e17_carrier_kernel.md). The legacy alias is a collision-relation statement; verdict impossibility remains I1.

## LGGR Volume I E18: global-failure partition

[DER-9122](atlas_claim_ledger.md#der-9122) connects the unchanged source count partition to existing Omega proofs through exact predicate/count adapters. Fourteen declarations and actual Rust/Lean checks on 37,449 ordered lists support the [derivation and evidence](../dag/derivations/09_information/der_9122_lggr_i_e18_global_failure.md). The empty-list theorem and the stricter historical report/helper API are recorded separately.

## LGGR Volume I F1: open empirical assessment

F1 remains **EMPIRICAL_OPEN**. Its published prospective protocol includes no benchmark run, and the assessed current remote Omega results do not establish held-out predictive improvement. The [source assessment](../dag/derivations/archive_review/lggr_volume_i_f1/assessment.md) preserves all eight protocol requirements, related finite results, missing evidence and the same-trace target-leakage boundary. The [DAG review checkpoint](../dag/derivation_dag.json) records this assessment without adding a DERIVED node. No Lean proof or Rust experiment result is claimed; LGGR deletion remains disabled.

The ordered-field support for LGGR Volume I F2 is a generic analysis prerequisite [DER-9123]. Its 22 lemmas and six instances use explicitly supplied field/order laws and decidable comparison, without classical choice. Exact rational Rust checks and source-bound proof receipts accompany it. It belongs to Outside models and analysis; the derivative and interior-optimum condition are treated in DER-9125 and DER-9126 below. See [the derivation](../dag/derivations/09_information/der_9123_constructive_ordered_field.md).

Omega's existing rational quotient now carries the standard constructive field and lawful order instances [DER-9124]. Its unchanged Q proofs supply the algebra; 11 new supporting proofs and six instances connect them to Lean's interfaces. Actual Lean and independent Rust agree on 805 records, including scaled representatives, zero inverse and signed powers. This supplies an inhabited rational host for the F2 calculus below without identifying rationals with reals. See [the derivation](../dag/derivations/09_information/der_9124_constructive_rational_host.md).

## LGGR Volume I F2: local calculus

[DER-9125](atlas_claim_ledger.md#der-9125) proves epsilon–delta limit laws, the product rule and the necessary interior-maximum condition over a supplied decidably ordered field. [DER-9126](atlas_claim_ledger.md#der-9126) applies them to C(1-D), retains the integer algebraic baseline, and supplies rational examples and hypothesis counterexamples. The [derivation](../dag/derivations/09_information/f2_local_calculus.md) distinguishes this analytic progress from the still-open literal real-valued specialization. Compiler and hardware work remains parked.


## LGGR Volume I F3: conditional single-crossing reversal

[DER-9132](atlas_claim_ledger.md#der-9132) carries the conditional result; [OWE-204](atlas_claim_ledger.md#owe-204) records the missing analytic premise.

The [derivation](../dag/derivations/09_information/der_9127_lggr_i_f3_single_crossing.md) proves strict rise, strict fall and a unique maximum under an explicit mean-value premise, reusing current Omega derivative proofs and three archived integer proofs. Twenty checked declarations include constructed rational quadratic witnesses and an endpoint counterexample. Independent Rust and actual Lean compare 606 records with 33 corrupted-table controls and sixteen false proof variants. The paper and source fixtures are preserved.

A source-compatible real host and mean-value existence theorem remain open (OWE-204). The original fractional-power/clipped curve and 1001-point grid optimizer Rust checks also remain pending. The conditional rational proof does not complete real-valued F3; no LGGR deletion is eligible.

### 2026-11-14 — DER-9132 published numerical helper port

[The F3 numerical supplement](../dag/derivations/09_information/f3_activation_numerics.md) preserves the source curve, clipping, default five-point fixture, 1001-point grid, first-tie/NaN selection and endpoint example. A source-bound capture checks 16,336 original NumPy rows and sixteen optimizer choices. Actual Lean software arithmetic checks 3003 grid rows; the existing twenty Lean theorems and proof receipt remain unchanged. The graph links implementation, tests and evidence. DER-9132 remains conditional and OWE-204 remains open; published papers and LGGR deletion eligibility are unchanged.
The interval-domain F2 bridge is now registered [DER-9127]. For curves defined
only on [0,1], interior derivatives agree with any total extension, and a relative
interior maximum of C(1-D) satisfies the necessary balance equation. The
[registration report](../dag/derivations/09_information/f2_interval_registration/README.md)
binds the 24 unchanged theorems and their scoped replay. A real host and native
analysis compatibility remain open.

### 2026-11-14 — F2 correspondence at the original merge

[The F2 reconciliation record](../dag/derivations/09_information/f2_reconciliation/README.md) binds the DER-9125 and DER-9126 receipts and five passing Rust/Lean tests to e544387c. It pins the alternative calculus and activation branches and dates the outstanding gaps to the replay.

### 2026-11-14 — DER-9126 original helper port

[The F2 helper supplement](../dag/derivations/09_information/f2_activation_helper.md) preserves the original two-case scalar binary64 fixture and strict tolerance behavior. The unconditional Rust/Lean software-model check covers 729 declared cases, with three exact rational values from the existing ActivationScore definitions. The DAG links the Rust implementation, checks, custody and execution evidence. The real-valued host gap remains open; no published source or prior receipt is changed, and no LGGR deletion is eligible.

### 2026-11-14 — F4 product of experts

[DER-9128](../dag/derivations/09_information/der_9128_lggr_i_f4_product_of_experts.md) adds finite common-support normalization, exact hard veto and Gibbs normalization conditional on an explicit weight law. Thirty-two Lean theorems and the source log-domain Rust port are linked with 21,297 exact comparisons, twelve rejected Lean variants and sixteen rejected table corruptions. [OWE-205](atlas_claim_ledger.md#owe-205) retains the missing real exponential realization. The published paper is unchanged; full F4 import and LGGR deletion eligibility remain false.

### F5: a companion to engineering positioning

[DER-9129](atlas_claim_ledger.md#der-9129) derives the conditional false-accept/false-reject relation between the paper's binary hard and weighted decision helpers. The same disagreeing reports with opposite truth labels exclude uniform accuracy dominance. F5 stays positioning, and normalized-distribution ranking and empirical superiority are not asserted. The [derivation and evidence](../dag/derivations/09_information/der_9129_lggr_i_f5_expert_aggregation.md) preserve exact source/API boundaries and keep LGGR deletion disabled.

## LGGR Volume I P1 instrumentation assessment

P1 remains **EMPIRICAL_OPEN**. [The assessment](../dag/derivations/archive_review/lggr_volume_i_p1/assessment.md) reuses the existing F1 protocol and current finite count proofs, records all eight missing evidence/Rust-check pairs, and distinguishes supplied Boolean verdicts from a justified benchmark evaluator split. No named P1 Lean theorem, benchmark adapter or performed experiment is imported. Published papers and deletion eligibility remain unchanged.

## LGGR Volume I P2 synthetic figures

[DER-9130](atlas_claim_ledger.md#der-9130) reproduces all four publication panels and eight notebook producers, with 37 code-cell mappings, exact source comparison, 15 reused Lean proofs and nine Rust SVG exports. It remains finite synthetic computation; the original paper, notebooks and figures are preserved. [Derivation and boundaries](../dag/derivations/09_information/der_9130_lggr_i_p2_synthetic_figures.md).

## LGGR Volume I P3 reference engine

[DER-9131](atlas_claim_ledger.md#der-9131) maps the complete declared reference API to typed Rust, reuses 21 existing Lean proofs and compares 4,680 ordered samples with actual Lean. The 139-item inventory and 130-test classification preserve source defaults, aliases, metadata semantics and warning limits. [Evidence and host adaptations](../dag/derivations/09_information/der_9131_lggr_i_p3_reference_engine.md) keep finite implementation checks separate from general formal equivalence. Published papers remain unchanged and deletion remains disabled.

## LGGR F2 local minima and Horner derivatives

[DER-9133] extends the canonical F2 calculus with stationarity at local minima and the derivative of arbitrary finite coefficient lists. The interval statement requires a strict interior point. The rational endpoint example and the finite 2,169-row Rust/Lean replay document the checked boundary. [Derivation](../dag/derivations/09_information/f2_minimum_polynomial/README.md)


## LGGR semantic recovery: existing DER-162

[Source-to-canonical recovery](../dag/derivations/09_information/lggr_semantic_recovery/README.md) verifies Volume I B1 and D1 by actual Lean applications of DER-162, using the unchanged published source definitions and an explicit representation bridge. No new derivation node is introduced. The Rust test executes Lean, compares all eight Boolean rows and rejects three false controls. Remaining LGGR claims retain their unresolved correspondence obligations.

## LGGR carrier-family semantic recovery

[Exact source recovery](../dag/derivations/09_information/lggr_carrier_recovery/README.md) checks I1, I2, I3, I4, I5, I6, I7a and I7b as applications of existing DER-153, DER-162, DER-05 and admitted equality congruence. Actual Lean compiles the unchanged archived source and recovered statements; Rust compares 82,176 ordered observations, including constructed quotient factors, and rejects nine false controls. No derivation node is added. The finite pass-gap result does not close the real weighted-mass or empirical obligations.

## LGGR detector-family recovery through DER-162

[Exact source recovery](../dag/derivations/09_information/lggr_detector_recovery/README.md) connects H1, H2a, H2b and H2c to existing alignment and count results. The full source structural guard is retained; its LRGR witness is the numerical premise needed for the strict count gap. The existing P3 warning implementation is reused. Actual Lean proof execution and source/canonical/Rust finite comparison are required by the linked test. No new derivation node or detector-adequacy conclusion is introduced.

## LGGR collision-family semantic recovery

[Source-typed recovery](../dag/derivations/09_information/lggr_collision_recovery/README.md) connects C01/C03/C04/C11 to existing DER-153 with seven axiom-free Lean bridges. Existing Omega decoder/collision functions are reused with explicit JSON, witness-order and state-label adapters. Actual Lean/Rust and preserved-source runtime comparisons are required. No new derivation node or deletion authorization is introduced.

## LGGR proposal composition recovered from existing sums

[Exact P5 recovery](../dag/derivations/09_information/lggr_proposal_recovery/README.md) transports the original integer row/list statement through DER-344 and obtains the independent finite-corpus Boolean form by applying DER-9101 with proposal times action weights. G1, action, evaluator and proposal assumptions remain explicit. Actual Lean and independent Rust compare 5,670 ordered cases and reject seven broken-premise/conclusion controls. No new derivation node is added; real exponential realization remains open.

## LGGR finite-table decoding through DER-11

[The C02 recovery](../dag/derivations/09_information/lggr_finite_decoder_recovery/README.md) applies Omega's existing constructive decoder to Option-valued answers, giving exact occupied-image support and an exclusive collision alternative without assuming an inhabited output type. Two axiom-free statements and 27,993 actual Lean/source-Rust/target-Rust table comparisons are recorded. No new derivation node is added; this evidence is scoped to C02, not every DER-11 obligation.

## LGGR history recovery through DER-208

[Claim-by-claim correspondence](../dag/derivations/08_succession/lggr_history_recovery/README.md) recovers C06-C10 with eleven Lean bridges using the existing history derivation. Native Lean and preserved-source Rust comparison covers the original three JSON fixtures, prefix persistence, signed/unsigned reports and the negative-budget baseline distinction. The guarded i64 adapter refuses overflow. No new DAG nodes or edges are introduced; full audit interfaces and LGGR retirement remain separate.

## LGGR transport recovery

The C19/C20 [recovery package](../dag/derivations/06_wdp/lggr_transport_recovery/README.md) links the exact source statements to DER-38 and DER-208 without new nodes. Generic collision rules out a left inverse; the chord-drop example additionally demonstrates loss of repairability information. A noninjective map can still reflect exactness when every cochain is exact. The original zero-projection JSON, faithful retraction, and chord-drop example are checked separately. [Executed evidence](../dag/derivations/06_wdp/lggr_transport_recovery/execution/summary.json).

### Rational realizations and finite geometry

- Exact square-mass blocks for supplied finite weights [DER-9136]
- A shared-root potential realizes cycle repair weights as rational blocks [DER-9137]
- Exact overlap test for joint attainment of weighted cycle repair minima [DER-9138]
- Signed rational repair blocks and a finite mixing comparison [DER-9139]

### Recent finite derivations

- Real polarization from paired-cycle repair minima [DER-9144]
- Four-position Parseval identity and the Gaussian pairing from repair minima [DER-9145]
- Binary return lifts and the distinct half-turn criterion [DER-9146]
- Exact four-step orbit from a surviving half turn and two even arrivals [DER-9147]

### Registered proof recoveries

- Exact Gaussian-rational width for two normalized weights [DER-9200]
- Separate sector readouts and relative quarter turns in a two-coordinate pairing [DER-9201]
- Finite sector calibration and the squared repair-cost obstruction [DER-9202]
- Real pairing from separate repair minima and collapse through their total [DER-9203]

<a id="projection-obstruction-v6-9-26-archive"></a>

## Projection Obstruction v6.9.26 archive

Current Rust reproduction instructions: [corrected source digest and library-path resolution](archive/060_projection_obstruction/REPRODUCTION.md). The archived release bytes and historical verification receipts are unchanged.

The archived paper package [projection_obstruction_paper](archive/060_projection_obstruction/010_projection_obstruction/README.md) (`release_version: 6.9.26`, `code_version: 6.9.7`) is reconstructed from `theory_of_finite_quantum_mechanics/main@8a8c0e14e` together with the unique unexecuted 117-circuit IBM Open Plan QPU pilot from the former `projection_obstruction_taylor_review` folder ([protocol](archive/060_projection_obstruction/010_projection_obstruction/docs/republication_evidence/qpu_protocol.md), [runner](archive/060_projection_obstruction/010_projection_obstruction/code/republication/qpu_experiment.py)), with Rust numerical sweeps organized under [code/rust/](archive/060_projection_obstruction/010_projection_obstruction/code/rust/README.md) (`entropy_taylor.rs`, `graph_state_timing.rs`) and republication/PRA Python scripts consolidated under `code/republication/`. The standalone archive passes `verify_deposit.py` (`1,157` passed, `11` native tests deselected, `20` Mathlib theorems compiled under Lean `4.35.0`), `SignedCutCycle.lean` compiles under Lean `4.35.0` with `[propext]`, exact rational evidence scripts pass in standard and `-O` modes, both TeX manuscripts (`Pandoc 3.7.0.2`) and PDFs (`projection_obstruction.pdf` 84 pages and `docs/physical_review_a/manuscript.pdf` 6 pages via local `Tectonic 0.17.0`, `--only-cached`) build with clean log audits (`cycle_comparison.pdf` retains the upstream `8a8c0e14e` ReportLab plot while `cycle_comparison.csv` is tested), exact NumPy and Qiskit `2.6.2` `prepare` replay check all `117` QPU plan circuits, and the Rust sweeps match the archived CSVs after offline compilation against `anomalon`. Within the Atlas taxonomy, these archive artifacts sit beside the core `Lean 4.33.0` DAG nodes [TFQ-0325, TFQ-0600, TFQ-0609, TFQ-0611, TFQ-0613] without altering the core node buckets or module bindings. See [PO000-V6.9.26-ARCHIVE-SYNC](atlas_claim_ledger.md#po000-v6926-archive-sync) and [the reconstruction change log](atlas_change_log.md#2026-11-15--projection-obstruction-paper-reconstruction-v6926).

## Simplex normal forms retirement

### Classical relational contracts

The classical contract family records eleven open obligations on the intake band [OWE-7000, OWE-7001, OWE-7002, OWE-7003, OWE-7004, OWE-7005, OWE-7006, OWE-7007, OWE-7008, OWE-7009, OWE-7010]. Each obligation is a contract declaration and stays open. The reading note is [the classical contract note](../dag/derivations/10_snf_retirement/m1_classical_contracts.md).

### Epistemic observation contracts

The epistemic contract family records one open obligation on the intake band [OWE-7050]. The other epistemic contracts do not pin an open obligation. Each recorded obligation is a contract declaration and stays open. The reading note is [the epistemic contract note](../dag/derivations/10_snf_retirement/m2_epistemic_contracts.md).

### Derivation contracts

The derivation contract family records twenty-three open obligations on the intake band [OWE-7100, OWE-7101, OWE-7102, OWE-7103, OWE-7104, OWE-7105, OWE-7106, OWE-7107, OWE-7108, OWE-7109, OWE-7110, OWE-7111, OWE-7112, OWE-7113, OWE-7114, OWE-7115, OWE-7116, OWE-7117, OWE-7118, OWE-7119, OWE-7120, OWE-7121, OWE-7122]. Isomorphism gauge, integer ray, and lawful skeletal filtration do not pin an open obligation. Each recorded obligation is a contract declaration and stays open. The reading note is [the derivation contract note](../dag/derivations/10_snf_retirement/m3_derivation_contracts.md).

### Physics substrate contracts

The physics contract family does not pin an open obligation. Each of the twenty-one yaml files has no proof_obligations key. Wording notes on the fermion-sign, Regge boundary-quotient, and Lorentzian causal triangulation files are not nodes. The reading note is [the physics contract note](../dag/derivations/10_snf_retirement/m4_physics_contracts.md).

### Remaining contract families

The remaining contract families record twenty-seven open obligations on the intake band [OWE-7300, OWE-7301, OWE-7302, OWE-7303, OWE-7304, OWE-7305, OWE-7306, OWE-7307, OWE-7308, OWE-7309, OWE-7310, OWE-7311, OWE-7312, OWE-7313, OWE-7314, OWE-7315, OWE-7316, OWE-7317, OWE-7318, OWE-7319, OWE-7320, OWE-7321, OWE-7322, OWE-7323, OWE-7324, OWE-7325, OWE-7326]. Rational-quotient files link to OWE-3540. Sign-switching files link to OWE-3541. This milestone leaves those two nodes as they stand. A contract with an empty proof_obligations list, and a contract whose yaml has no proof_obligations key, stays off the new id list. The AINF family token stays in the receipt path column. Each recorded obligation is a contract declaration and stays open. The cochain family contributes no obligation, and band B-GEO receives no assignment from this milestone. The reading note is [the remaining contract note](../dag/derivations/10_snf_retirement/m5_remaining_contracts.md).

### Normal-form package tooling

The package around the contract triples records nine open obligations on the intake band [OWE-7600, OWE-7601, OWE-7602, OWE-7603, OWE-7604, OWE-7605, OWE-7606, OWE-7607, OWE-7608]. The tower grammar states Obligation #2 and parsing laws 1, 5, and 6. The tower parser states Parsing Law 1. The wiring module states sequential associativity, severity-join commutativity, Merkle loss-chain accumulation, fail-closed short-circuit, and that certification is not authorization. A file outside those three modules does not pin an open obligation that m1 through m5 left unrecorded. It stays a schema, a diagram, a fixture, or an adapter. Python sources were not copied. The id block is OWE-7600 through OWE-7649. This milestone builds no Lean module. The reading note is [the package tooling note](../dag/derivations/10_snf_retirement/m6_package_tooling.md).

### Atlas reading record

The source atlas entry, the claim ledger, the change log, and the ten archive papers restate obligations already recorded in m1 through m6, or they are a reading index, a register, a census, or an empty file. This milestone adds no node. The id block is OWE-7650 through OWE-7699. Receipts that restate an owned obligation name that node. A file that does not pin an open obligation left unrecorded stays at none. The six headings in preexisting/atlas.md stay without a node. This milestone builds no Lean module. The reading note is [the atlas reading note](../dag/derivations/10_snf_retirement/m7_atlas_reading.md).

### Source derivation corpus and BQNF records

The source derivation index, the twelve corpus slices, and the BQNF fixtures, signatures, obligation map, and receipts restate obligations already recorded in m1 through m7, or they are wording notes, counts, deploy notes, fixtures, archived comparisons, or records owned by a later milestone. This milestone adds no node. The id block is OWE-7700 through OWE-7749. Receipts that restate an owned obligation name that node. A file that does not pin an open obligation left unrecorded stays at none. The two boundary-quotient index records stay at OWE-7325 and OWE-7326. Checked-slice Lean records stay with m9. The checker row stays with m10. The simulator replay and the frozen comparison are none because this repo does not rerun them and does not import Python. The bigquery wording note is not a node. Bands B-INTAKE, B-GEO, and B-PHYS receive no assignment from this milestone. This milestone builds no Lean module. The reading note is [the source corpus note](../dag/derivations/10_snf_retirement/m8_source_corpus.md).

### Lean BQNF slice

The boundary-quotient slice records thirteen checked statements on band B-GEO [DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, DER-10005, DER-10006, DER-10007, DER-10008, DER-10009, DER-10010, DER-10011, DER-10012] in two core Lean modules, SnfRetirement.BqnfSlice and SnfRetirement.ExternalBqnf, with the executable twin code/rust/checks/checks_g03/src/bqnf_slice.rs. They sit off rungs R1 through R7. Each takes the Lean-core host admission from OWE-01. They discharge six historical obligations: repair composition, identity and d1 preservation [OWE-4546] by DER-10007; circulation invariance and the repair obstruction [OWE-3387] by DER-10002 and DER-10008; the scalar-mean histories [OWE-3389] by DER-10009; the (SUM, COUNT) separation and sound updates [OWE-3388] by DER-10010; the balanced defect [OWE-4547] by DER-10011; and the obstruction routes [OWE-4548] by DER-10012. The witnessed-difference separation stays on DER-01. DER-102 states pointed initiality. The reading note is [the boundary-quotient slice note](../dag/derivations/10_snf_retirement/m9_bqnf_slice.md).

### Rust and Python checkers

The finite exactness checker is DER-10050 on band B-GEO, ported to code/rust/checks/checks_g03/src/bqnf_exactness.rs. It sits off rungs R1 through R7 and takes the Lean-core host admission from OWE-01. It derives from DER-10002 (nonzero_circulation_rules_out_potential in SnfRetirement.BqnfSlice). The checker refuses a nonzero circulation as exact on the shared fixtures: a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. It has no Lean module of its own. The Python replay adapter is not copied. This repo does not import Python. The reading note is [the checker note](../dag/derivations/10_snf_retirement/m10_rust_python_checkers.md).

### Source tests

Thirteen pinned tests witness claims already recorded, or they are smoke, import wiring, or a forum check. This milestone adds no node. This milestone builds no Lean module. Python tests were not copied. The reading note is [the test suite note](../dag/derivations/10_snf_retirement/m11_test_suite.md).

### Root files and scripts

Ten pinned paths are an entry document, a license, an ignore rule, CI wiring, package metadata, or a smoke script. This milestone adds no node and no ledger claim row. This milestone builds no Lean module. Python smoke scripts were not copied. The reading note is [the root files note](../dag/derivations/10_snf_retirement/m12_root_files.md).
