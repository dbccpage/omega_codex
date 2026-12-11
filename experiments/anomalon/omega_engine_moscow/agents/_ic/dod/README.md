# Department of Defense Intelligence Elements (`dod`)

**AuthorityEffect:** None.  
**Agency ID:** `dod`  
**Designation:** `member` | **Tier:** Tier 3 — Departmental / Service Element / Affiliate | **Clearance:** `internal` | **Status:** `active`

## Mandate

The Department of Defense intelligence clearinghouse consolidates service-branch and defense intelligence components (Army/INSCOM, Marine Corps/MCI, Air Force/AF-ISR, Coast Guard/CGI, and Navy/ONI) into a unified defense operational estate. It coordinates ground-truth corpus engineering, expeditionary packaging, high-altitude reconnaissance sweeps, littoral stream patrols, and deep-context recursion charting across the Omega Engine.

## Constituent Service Elements & Mandates

1. **United States Army Intelligence and Security Command (INSCOM)** (`army`)
   - *Mandate:* Ground truth. Builds and curates the corpora, terrain models, and evaluation sets the community stands on.
   - *Capabilities:* ground-truth corpus engineering, dataset curation, terrain modeling, evaluation set maintenance.
   - *Authoritative Produces:*
     - `ground_truth_corpus` (subfolder: [`ground_truth_corpus/`](./ground_truth_corpus/))
     - `terrain_model` (subfolder: [`terrain_model/`](./terrain_model/))
   - *Consumes:* `research_dossier`, `proof_gate_receipt`

2. **Marine Corps Intelligence (MCI)** (`marines`)
   - *Mandate:* Expeditionary first-in. Deploys to austere environments ahead of the main force and ships back self-contained expedition packs.
   - *Capabilities:* expeditionary deployment, edge and austere operation, forward reconnaissance, self-contained packaging.
   - *Authoritative Produces:*
     - `expedition_pack` (subfolder: [`expedition_pack/`](./expedition_pack/))
     - `edge_deployment` (subfolder: [`edge_deployment/`](./edge_deployment/))
   - *Consumes:* `clearing_brief`, `terrain_model`

3. **Department of the Air Force, Intelligence, Surveillance, and Reconnaissance (AF/ISR)** (`af`)
   - *Mandate:* High-altitude sweep. Provides wide-area reconnaissance over the whole estate and profiles latency from the top down.
   - *Capabilities:* wide-area reconnaissance, high-altitude sweeps, latency profiling, coverage gap detection.
   - *Authoritative Produces:*
     - `recon_sweep` (subfolder: [`recon_sweep/`](./recon_sweep/))
     - `latency_profile` (subfolder: [`latency_profile/`](./latency_profile/))
   - *Consumes:* `dependency_chart`, `code_audit`

4. **Coast Guard Intelligence (CGI)** (`cg`)
   - *Mandate:* Littoral and stream patrol. Walks the outer boundary of live streams and logs interdictions of traffic that never reaches the core.
   - *Capabilities:* boundary patrol, live stream interception, littoral telemetry, interdiction logging.
   - *Authoritative Produces:*
     - `boundary_patrol` (subfolder: [`boundary_patrol/`](./boundary_patrol/))
     - `interdiction_log` (subfolder: [`interdiction_log/`](./interdiction_log/))
   - *Consumes:* `sigint_stream`, `perimeter_filter`

5. **Office of Naval Intelligence (ONI)** (`oni`)
   - *Mandate:* Deep-context navigation. Charts long-context waters, sounds depth on recursive structures, and keeps the community off the rocks.
   - *Capabilities:* long-context charting, recursion depth sounding, deep retrieval navigation, drift monitoring.
   - *Authoritative Produces:*
     - `depth_sounding` (subfolder: [`depth_sounding/`](./depth_sounding/))
     - `long_context_chart` (subfolder: [`long_context_chart/`](./long_context_chart/))
   - *Consumes:* `morphism_dag`, `turn_journal`

## Artifact Contracts Summary

| Subfolder | Service Element | Clearance | Authoritative Produces |
|---|---|---|---|
| [`ground_truth_corpus/`](./ground_truth_corpus/) | Army (INSCOM) | `internal` | `ground_truth_corpus` |
| [`terrain_model/`](./terrain_model/) | Army (INSCOM) | `internal` | `terrain_model` |
| [`edge_deployment/`](./edge_deployment/) | Marines (MCI) | `internal` | `edge_deployment` |
| [`expedition_pack/`](./expedition_pack/) | Marines (MCI) | `internal` | `expedition_pack` |
| [`latency_profile/`](./latency_profile/) | Air Force (AF/ISR) | `internal` | `latency_profile` |
| [`recon_sweep/`](./recon_sweep/) | Air Force (AF/ISR) | `internal` | `recon_sweep` |
| [`boundary_patrol/`](./boundary_patrol/) | Coast Guard (CGI) | `internal` | `boundary_patrol` |
| [`interdiction_log/`](./interdiction_log/) | Coast Guard (CGI) | `internal` | `interdiction_log` |
| [`depth_sounding/`](./depth_sounding/) | Navy (ONI) | `internal` | `depth_sounding` |
| [`long_context_chart/`](./long_context_chart/) | Navy (ONI) | `internal` | `long_context_chart` |

## Alignment Status

Consolidated under the Department of Defense operational clearinghouse (`dod`), unifying military service branches in accordance with repository governance.
