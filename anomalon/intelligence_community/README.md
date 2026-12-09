# Omega Engine Intelligence Community (`intelligence_community/`)

**AuthorityEffect:** None.  
**Canon Reference:** [`omega_engine_governance/anomalon_councils/documentation/intelligence_community.yaml`](../omega_engine_governance/anomalon_councils/documentation/intelligence_community.yaml) (v2.0.0)

The Intelligence Community directory (`intelligence_community/`) is the centralized repository clearinghouse for all durable intelligence, run receipts, event streams, and epistemic telemetry across the Omega Engine.

Its top-level directory structure is partitioned by the 23 canonical agencies defined in the Intelligence Community Canon. The registry below has 19 folders because `dod` consolidates five agencies (INSCOM/`army`, MCI/`marines`, AF/ISR/`af`, CGI/`cg`, ONI/`oni`). A folder is created when its agency first writes an artifact, so a registered folder can be absent; as of 2026-11-20 `fbi` and `inr` have none.

## Agency Registry

| Folder | Abbreviation | Tier | Designation | Clearance | Authoritative Produces |
|---|---|:---:|---|---|---|
| [`odni`](./odni/) | ODNI | 1 | `member` | `sealed` | `clearing_brief`, `narrative_stream`, `canon_revision` |
| [`cia`](./cia/) | CIA | 2 | `member` | `restricted` | `research_dossier`, `citation_graph` |
| [`nsa`](./nsa/) | NSA | 2 | `member` | `sealed` | `sigint_stream`, `turn_journal`, `hash_manifest` |
| [`dia`](./dia/) | DIA | 2 | `member` | `restricted` | `stress_report`, `evolution_sweep`, `red_team_finding` |
| [`nro`](./nro/) | NRO | 2 | `member` | `internal` | `code_audit`, `coverage_metric`, `pr_review` |
| [`nga`](./nga/) | NGA | 2 | `member` | `internal` | `morphism_dag`, `topology_map`, `dependency_chart` |
| [`fbi`](./fbi/) | FBI | 2 | `member` | `restricted` | `integrity_finding`, `compliance_receipt`, `inquest_record` |
| [`inr`](./inr/) | INR | 2 | `member` | `internal` | `peer_review`, `proof_gate_receipt` |
| [`nctc`](./nctc/) | NCTC | 2 | `member` | `restricted` | `threat_fusion`, `watchlist_delta` |
| [`ncsc`](./ncsc/) | NCSC | 2 | `member` | `sealed` | `insider_risk_score`, `exfil_alert` |
| [`ncpc`](./ncpc/) | NCPC | 2 | `member` | `sealed` | `containment_protocol`, `proliferation_alert` |
| [`dea`](./dea/) | DEA/ONSI | 3 | `member` | `restricted` | `supply_chain_trace`, `seizure_manifest` |
| [`dhs`](./dhs/) | DHS/I&A | 3 | `member` | `internal` | `ingress_finding`, `perimeter_filter` |
| [`treasury`](./treasury/) | TREAS/OIA | 3 | `member` | `restricted` | `financial_trace`, `cost_ledger` |
| [`doe`](./doe/) | DOE/OCI | 3 | `member` | `restricted` | `infrastructure_attestation`, `thermal_budget` |
| [`dod`](./dod/) | DoD (INSCOM, MCI, AF/ISR, CGI, ONI) | 3 | `member` | `internal` | `ground_truth_corpus`, `terrain_model`, `edge_deployment`, `expedition_pack`, `latency_profile`, `recon_sweep`, `boundary_patrol`, `interdiction_log`, `depth_sounding`, `long_context_chart` |
| [`cdc`](./cdc/) | CDC | 3 | `affiliate` | `internal` | `defect_antibody`, `quarantine_record` |
| [`darpa`](./darpa/) | DARPA | 3 | `affiliate` | `restricted` | `prototype_build`, `woland_bout_log` |
| [`nara`](./nara/) | NARA | 3 | `affiliate` | `sealed` | `cold_record`, `harvest_vault_seal` |

## Execution & Digestion Estate

- [`woland`](./woland/): Repo-wide Swarm Single Point of Entry (SPOE) execution runs, digestion artifacts, novellas, teamwork packets, and receipts authored by `/woland` and `/woland-digests`. Every `/woland` and `/woland-digests` run writes its output directly to `intelligence_community/woland/` and nowhere else.

## Directory Contract

1. **No Ad-Hoc Silos:** Creating directories at the root of `intelligence_community/` other than the canonical agencies and the authoritative `woland` execution estate is strictly prohibited (`RL_ARCH_IC_001`).
2. **Authoritative Producers:** Each agency folder houses only the artifact classes declared in its `produces` contract.
3. **No Duplicate Collection:** Cross-agency consumption references authoritative artifacts rather than duplicating raw telemetry.

