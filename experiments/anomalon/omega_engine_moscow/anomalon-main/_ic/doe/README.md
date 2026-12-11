# Department of Energy, Office of Intelligence and Counterintelligence (DOE/OCI)

**AuthorityEffect:** None.  
**Agency ID:** `doe`  
**Designation:** `member` | **Tier:** Tier 3 — Departmental / Service Element / Affiliate | **Clearance:** `restricted` | **Status:** `active`

## Mandate

Substrate custody. Attests compute clusters, tracks power and thermal budgets, and guards the infrastructure the community runs on.

## Capabilities

- infrastructure attestation
- cluster integrity checks
- power and thermal budgeting
- substrate capacity planning

## Artifact Contracts

### Authoritative Produces
- `infrastructure_attestation` (subfolder: [`infrastructure_attestation/`](./infrastructure_attestation/))
- `thermal_budget` (subfolder: [`thermal_budget/`](./thermal_budget/))

### Consumes
`hash_manifest`, `code_audit`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
