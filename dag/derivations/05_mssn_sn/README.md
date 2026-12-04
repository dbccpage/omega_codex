# Stage 05 · MSS-N and S(n) presentation records

Jeremy H. Carroll devised MSS-N as the whole Minimal Symbol System. Its S(n)
tower records the points at which an obstruction or a required construction
forces the glyph inventory to grow. Each stage asks how many glyphs the parties
now have and what forced them to need that many. This directory preserves 34
TFQM dossiers about particular presentations, costs, and proposed lifts.
[Original MSS introduction](https://github.com/dbccpage/omega_codex/blob/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f/education/003_mssn/README.md#L24) ·
[Atlas research account](../../../atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md)

Read the [S(n) wire grammar and guide](../../../education/002_sn/grammar/sn_guide.md)
and the [MSS-N grammar with named starts](../../../education/003_mssn/grammar/README.md)
first. Ground `<>` is one S(n) token in two bytes. Under MSS `raw_glyphs` its
two marks are ordinary characters. Under MSS `word` it fails. The appropriate
unit depends on the grammar and the task assigned to its reader.

## Witnesses and counts

Start at S(0) with the supplied inventory. A repair using the existing glyphs
and operations stays at that stage. For a forced enlargement, exhibit a working
extension and exclude **every allowed response using fewer new glyph types**.
One step can add several types. With earlier glyphs retained, the current count
is the starting stock plus all the witnessed increments.

| Question | Result in the records |
| --- | --- |
| How many new glyphs are necessary? | The one-glyph report for three outcomes starting from `a` costs two new glyphs in one enlargement. With complete words `a`, `aa`, `aaa` and a reader of length, it costs zero. [Worked example](../../../atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md#count-the-glyphs-in-a-run) |
| What did the archived S(3) challenge minimize? | **Two items**, a fresh unary form and one instance. Lower and upper bounds concern the four-item response grammar. To enter this in the glyph count, give its spelling in the inherited alphabet and test the cheaper alternatives. With endpoint-exchange symmetry the optimum becomes three items with new-form arity two. [TFQ-0514](tfq_0514_sn3_cost_two_unary_mark.md) · [Proofs and finite comparisons](../../../atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md#what-the-early-genesis-stages-establish) |
| When does the archived S(4) policy close? | Start with earlier stored pairs already separated. With fixed data and one fresh unary mark per collapsed pair selected, exactly $n-c$ rounds suffice from $n$ data in $c$ profile classes. An unrepaired stored pair can block the fresh-pair scheduler. [TFQ-0516](tfq_0516_sn4_policy_closure_cycle_space.md) · [Handover counterexample](../../../atlas/archive/000_genesis/paper/paper.md#closure) |
| What survives changing the representation? | Equivalence of answers within each realized report is the criterion for descent. Decoding old inputs after a lift requires a return map on the old image. Preserving the result of a later operation requires its own compatibility law. [TFQ-0338](tfq_0338_descend_a_question_to_the_realized_report_image_exactly_when_it_is.md) · [TFQ-0335](tfq_0335_from_typed_old_image_recovery_record_injectivity_of_the_lift_only_and_refuse.md) · [TFQ-0519](tfq_0519_sn_protected_answer_transport.md) |

The shared discussion found two uses beyond glyph counting. A single character
value decides descent in the mod-12 example. A single coordinate reads the
recorded verdict on all 16 leaves of MUB seed 2312. Checking the geometric
claim requires its enclosure and coverage evidence. The Atlas also traces the
analytic zero-detection step and the exact eight-ray Fourier hitting set.
[GRH and MUB evidence](../../../atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md#where-the-witness-travels)

## Reading the source dossiers

| Evidence | Where to read it |
| --- | --- |
| Genesis construction, recovery claims and their scope | [Genesis monograph](../../../atlas/archive/000_genesis/paper/paper.md#recovery) and [claim ledger](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md) |
| S(n) presentations and the typed old-image recovery terms | [S(n) correspondence](../../../education/002_sn/source_correspondence.md) and [archived checks](../../../atlas/archive/000_genesis/002_sn_mssn/README.md) |
| MSS-N syntax, finite examples and unlicensed lifts | [MSS-N specification atlas](../../../education/003_mssn/README.md) and [TFQ-0528](tfq_0528_mssn_atlas_not_derivation.md) |
| Source UUIDs, source-edition blobs and existing Omega counterparts | [Stage 05 source comparison](../integration/tfqm/stage_05_records.md) and [record map](../integration/tfqm/stage_05_record_map.json) |
| Later proofs for demand, binary separation and old-image recovery | [Paper 001 proof receipt](../integration/tfqm/stage_05_demand_and_recovery.md) |

The historical S(n) labels identify documented challenge presentations. Their
stage numbers have yet to be matched to a sequence of forced glyph costs.
The MSS capability catalogue lists 101 specifications, MSS-0 through MSS-100.
Its recorded licensed depth is zero. Its row number identifies a proposed
capability. A licensed lift requires its own preservation and replay receipt.
The demand register separately counts births, discharges and survivors.
[TFQ-0333](tfq_0333_account_finite_demand_by_s_next_s_d_b_only.md)

## Source records and current DAG evidence

The imported TFQM graph contains all 34 Stage 05 source records. Its source
statuses count 20 `SOURCE_RECORD`, six `DEFINITION`, five `PROVED_LEAN`, two
`OPEN_OBLIGATION` and one `GAP`. In that imported graph, 26 PGW nodes cite paths
in this directory. The native DAG v2 node locators use separate claim pages for
the two registered counterparts. Both hold on `S0_lean_core_host`. The Omega
proof scopes are the stated complete-graph and finite-stage results. The
correspondence and proof limits are given in the source comparison. [Imported
TFQM graph](../../v2/indexes/source_graphs_tfqm.json) ·
[TFQ-0516](../../v2/nodes/62/tfq-0516.json) ·
[TFQ-0520](../../v2/nodes/fd/tfq-0520.json)

The migration map's 34 destination Git blobs match the recorded migration
edition at `b233b08298f8b00b83180f12ef37bef91bbb5f41`. Index a current dossier
under its own Git revision and content hash. Retain the upstream repository,
source revision, TFQM ID and source UUID as provenance. Matching TFQM IDs across
the source mirror, this directory and the native DAG are links between records
with distinct roles. [Pinned migration edition](https://github.com/dbccpage/omega_codex/blob/b233b08298f8b00b83180f12ef37bef91bbb5f41/dag/derivations/integration/tfqm/stage_05_record_map.json)
