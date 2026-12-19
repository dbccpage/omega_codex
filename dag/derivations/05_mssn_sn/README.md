# Stage 05 · S(n) and MSS-N Presentation Records (Strictly Separated)

Jeremy H. Carroll devised `MSS-N` as the Minimal Symbol System specification atlas and `S(n)` as the stage-indexed presentation tower tracking where an unresolved obstruction or required construction forces the glyph inventory to grow. **These two tracks are strictly separated** in this directory:

1. **`S(n)` Tower Derivation ([`sn_tower_derivation.md`](sn_tower_derivation.md), `TFQ-0510`–`TFQ-0527`, [`ANA-666-ONE-AND-ALEPH`](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/sn.md)):** Two boxed laws, ground inertia (`S(0)`–`S(2)`), attained `S(3)` unary-mark minimum `(2, 1)`, `S(4)` closure policy, arithmetic extensions `Tally -> BalInt -> SnGauss -> SnGaussRat`, `SubsetSchedule` (`2^S - S` bounded strictly to its subset-naming family), `heron_step_residual` (`x = 1/10` non-contraction), and Postnikov refusal (`TFQ-0520`).
2. **`MSS-N` Atlas Separation ([`mssn_atlas_separation.md`](mssn_atlas_separation.md), `TFQ-0528`–`TFQ-0535`, [`ANA-666-ONE-AND-ALEPH`](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/mssn.md)):** The 101-row `MSS-0..MSS-100` specification catalog (`C(N)` coverage vs. licensed depth `D = 0`), Ascent Triad (`declared successor != candidate lift != licensed lift`), `MSS-2 != S(2)`, named grammar starts vs. decoding (`TFQ-0530`–`0532`), circulation obstruction (`TFQ-0534`), and exact `L^1` cut / rational `L^2` Hodge obligations (`TFQ-0535`).

[Original MSS introduction](https://github.com/dbccpage/omega_codex/blob/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f/education/003_mssn/README.md#L24) ·
[Atlas research account](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/worked_examples_appendix.md)

Read the [S(n) wire grammar and guide](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/education/grammar/sn_guide.md)
and the [MSS-N grammar with named starts](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/education/grammar/README.md)
first. Ground `<>` is one `S(n)` token in two bytes. Under MSS `raw_glyphs` its
two marks are ordinary characters. Under MSS `word` it fails. The appropriate
unit depends on the grammar and the task assigned to its reader.

## Witnesses and counts

Start at `S(0)` with the supplied inventory. A repair using the existing glyphs
and operations stays at that stage. For a forced enlargement, exhibit a working
extension and exclude **every allowed response using fewer new glyph types**
under the declared `(task, allowed reports, comparison class, cost measure)` quadruple
(see [`sn_tower_derivation.md`](sn_tower_derivation.md)). One step can add several types.
With earlier glyphs retained, the current count is the starting stock plus all the witnessed increments.

| Question | Result in the records |
| --- | --- |
| How many new glyphs are necessary? | The one-glyph report for three outcomes starting from `a` costs two new glyphs in one enlargement. With complete words `a`, `aa`, `aaa` and a reader of length, it costs zero. [Worked example](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/worked_examples_appendix.md) |
| What did the archived S(3) challenge minimize? | **Two items**, a fresh unary form and one instance. Lower and upper bounds concern the four-item response grammar (`mu2 = (items, new_form_arity_sum)`). To enter this in the glyph count, give its spelling in the inherited alphabet and test the cheaper alternatives. With endpoint-exchange symmetry the optimum becomes three items with new-form arity two. [TFQ-0514](tfq_0514_sn3_cost_two_unary_mark.md) · [Proofs and finite comparisons](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/worked_examples_appendix.md) |
| When does the archived S(4) policy close? | Start with earlier stored pairs already separated. With fixed data and one fresh unary mark per collapsed pair selected, at most `n(n-1)/2` rounds suffice from `n` data (`W_4 = {}` with `H_4` nonempty). An unrepaired stored pair can block the fresh-pair scheduler. [TFQ-0516](tfq_0516_sn4_policy_closure_cycle_space.md) · [Genesis monograph](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/gen.md) |
| What survives changing the representation? | Equivalence of answers within each realized report is the criterion for descent. Decoding old inputs after a lift requires a return map on the old image. Preserving the result of a later operation requires its own compatibility law. [TFQ-0338](tfq_0338_descend_a_question_to_the_realized_report_image_exactly_when_it_is.md) · [TFQ-0335](tfq_0335_from_typed_old_image_recovery_record_injectivity_of_the_lift_only_and_refuse.md) · [TFQ-0519](tfq_0519_sn_protected_answer_transport.md) |
| Why is `MSS-2 != S(2)`? | `MSS-N` is an external 101-row specification catalog (`C(101)`) with licensed depth `D = 0`, whereas `S(n)` is the stage-indexed reporting/counting tower; `MSS-2` is crosswalked post hoc to `S(3)` or `S(2)` in different notes. [MSS-N separation](mssn_atlas_separation.md) · [TFQ-0528](tfq_0528_mssn_atlas_not_derivation.md) · [TFQ-0533](tfq_0533_mssn_rows_1_to_6_specified.md) |

The shared discussion found two uses beyond glyph counting. A single character
value decides descent in the mod-12 example. A single coordinate reads the
recorded verdict on all 16 leaves of MUB seed 2312. Checking the geometric
claim requires its enclosure and coverage evidence. The Atlas also traces the
analytic zero-detection step and the exact eight-ray Fourier hitting set.
[GRH and MUB evidence](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/worked_examples_appendix.md)

## Reading the source dossiers

| Evidence | Where to read it |
| --- | --- |
| `S(n)` active derivation & bounds (`TFQ-0510`–`TFQ-0527`, `SubsetSchedule`, Heron `x=1/10`) | [`sn_tower_derivation.md`](sn_tower_derivation.md) and [`ANA-666-ONE-AND-ALEPH`](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/sn.md) |
| `MSS-N` separation & rows (`TFQ-0528`–`TFQ-0535`, `MSS-2 != S(2)`, circulation, `L^1`/`L^2` cuts) | [`mssn_atlas_separation.md`](mssn_atlas_separation.md) and [`ANA-666-ONE-AND-ALEPH`](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/mssn.md) |
| Genesis construction, recovery claims and their scope | [Genesis monograph](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/gen.md) and [claim ledger](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/papers/gen_claim_ledger.md) |
| `S(n)` presentations and the typed old-image recovery terms | [`S(n)` correspondence](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/education/source_correspondence.md) and [archived checks](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/provenance_crosswalk.md) |
| `MSS-N` syntax, finite examples and unlicensed lifts | [`MSS-N` specification atlas](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/education/README.md) and [TFQ-0528](tfq_0528_mssn_atlas_not_derivation.md) |
| Source UUIDs, source-edition blobs and existing Omega counterparts | [Stage 05 source comparison](../integration/tfqm/stage_05_records.md) and [record map](../integration/tfqm/stage_05_record_map.json) |
| Later proofs for demand, binary separation and old-image recovery | [Paper 001 proof receipt](../integration/tfqm/stage_05_demand_and_recovery.md) |

The historical `S(n)` labels identify documented challenge presentations. Their
stage numbers have yet to be matched to a sequence of forced glyph costs.
The MSS capability catalogue lists 101 specifications, `MSS-0` through `MSS-100`.
Its recorded licensed depth is zero. Its row number identifies a proposed
capability. A licensed lift requires its own preservation and replay receipt.
The demand register separately counts births, discharges and survivors.
[TFQ-0333](tfq_0333_account_finite_demand_by_s_next_s_d_b_only.md)

## Source records and current DAG evidence

The imported TFQM graph contains all 34 Stage 05 source records (`tfq_0333..0342`, `tfq_0510..0527` for `S(n)`, `tfq_0528..0535` for `MSS-N`). Its source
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
