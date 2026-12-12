# Drug Enforcement Administration, Office of National Security Intelligence (DEA/ONSI)

**AuthorityEffect:** None.  
**Agency ID:** `dea`  
**Designation:** `member` | **Tier:** Tier 3 — Departmental / Service Element / Affiliate | **Clearance:** `restricted` | **Status:** `active`

## Mandate

Supply-chain interdiction. Traces poisoned dependencies, intercepts tampered packages, and files seizure manifests for quarantined artifacts.

## Capabilities

- dependency poisoning trace
- package interception
- tampered-artifact seizure
- supplier attribution

## Artifact Contracts

### Authoritative Produces
- `supply_chain_trace` (subfolder: [`supply_chain_trace/`](./supply_chain_trace/))
- `seizure_manifest` (subfolder: [`seizure_manifest/`](./seizure_manifest/))

### Consumes
`code_audit`, `citation_graph`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
