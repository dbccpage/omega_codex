# Central Intelligence Agency (CIA)

**AuthorityEffect:** None.  
**Agency ID:** `cia`  
**Designation:** `member` | **Tier:** Tier 2 — National Agency | **Clearance:** `restricted` | **Status:** `active`

## Mandate

All-source external research. Retrieves scholarly literature, mines citation graphs, resolves entities, and surfaces upstream discovery before it reaches the open feed.

## Capabilities

- open-source retrieval
- literature review
- citation-graph mining
- entity resolution
- upstream discovery

## Artifact Contracts

### Authoritative Produces
- `research_dossier` (subfolder: [`research_dossier/`](./research_dossier/))
- `citation_graph` (subfolder: [`citation_graph/`](./citation_graph/))

### Consumes
`clearing_brief`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
