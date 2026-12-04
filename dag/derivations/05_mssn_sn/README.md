# Stage 05 · MSS-N and S(n) presentation records

This directory preserves 34 TFQM source dossiers about S(n) presentations,
demand accounting, recovery and the MSS-N specification atlas. Start with finite
demand accounting and its terms. [TFQ-0333](tfq_0333_account_finite_demand_by_s_next_s_d_b_only.md)

| Evidence | Where to read it |
| --- | --- |
| Genesis construction, recovery claims and their scope | [Genesis monograph](../../../atlas/archive/000_genesis/paper/paper.md#recovery) and [claim ledger](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md) |
| S(n) presentations and the typed old-image recovery terms | [S(n) correspondence](../../../education/002_sn/source_correspondence.md) and [archived checks](../../../atlas/archive/000_genesis/002_sn_mssn/README.md) |
| MSS-N syntax, finite examples and unlicensed lifts | [MSS-N specification atlas](../../../education/003_mssn/README.md) and [TFQ-0528](tfq_0528_mssn_atlas_not_derivation.md) |
| Source UUIDs, source-edition blobs and existing Omega counterparts | [Stage 05 source comparison](../integration/tfqm/stage_05_records.md) and [record map](../integration/tfqm/stage_05_record_map.json) |
| Later proofs for demand, binary separation and old-image recovery | [Paper 001 proof receipt](../integration/tfqm/stage_05_demand_and_recovery.md) |

S(n) stages identify documented presentations. MSS-N specifies 101 capability
rows numbered MSS-0 through MSS-100. A row number states which specification is
being read. A licensed lift requires its own preservation and replay receipt.
The recorded licensed depth is zero.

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
