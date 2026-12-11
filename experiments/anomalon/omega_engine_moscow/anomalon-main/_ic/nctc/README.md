# National Counterterrorism Center (NCTC)

**AuthorityEffect:** None.  
**Agency ID:** `nctc`  
**Designation:** `member` | **Tier:** Tier 2 — National Agency | **Clearance:** `restricted` | **Status:** `active`

## Mandate

Threat correlation. Fuses adversarial patterns across streams and publishes watchlist deltas the rest of the community keys off.

## Capabilities

- threat correlation
- adversarial pattern fusion
- watchlist maintenance
- incident triage

## Artifact Contracts

### Authoritative Produces
- `threat_fusion` (subfolder: [`threat_fusion/`](./threat_fusion/))
- `watchlist_delta` (subfolder: [`watchlist_delta/`](./watchlist_delta/))

### Consumes
`sigint_stream`, `research_dossier`, `financial_trace`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
