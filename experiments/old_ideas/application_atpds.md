--- yaml
title: application_atpds
file_name: application_atpds.md
file_location: ~/anomalon_kernel/omega_core/.codex/governance/
status: Draft
invariance_level: Tier 3
logic_system: Category Theory + Sheaf Cohomology + Spectral Graph Theory
substrate: Markdown
version: 1
---

# Application Architecture: ATPDS — AutoPoietic Topological Data Store

**Status:** Phase 0 — Specification
**Owner:** SADC (Techne) + Episteme (ERC)
**Council Authority:** Logos (structure)
**Pipeline Integration:** Extends existing AutoPDB (Layer A + Layer B)

---

## Executive Summary

The ATPDS is a general-purpose topological database that stores data as graphs with
sections and computes topological invariants (l1 norm, H1 cohomology, spectral gap,
Fiedler vectors, RG coarse-graining) as native operations — the way PostgreSQL
stores rows and computes aggregates.

The key insight: **store the topology, not the data. The data is metadata on the
topology.**

A conventional database stores 200M company records as 200M rows. Computing the
ownership graph requires joins, graph construction, and eigendecomposition — all
expensive. The ATPDS stores the ownership graph as a FinitePoset with Sections.
The topological invariants are precomputed and indexed. The raw company records
are cold metadata attached to nodes. Querying "which networks are fragile?"
becomes an index lookup on Fiedler value, not a full graph reconstruction.

This is not a new database. It extends the existing AutoPDB (Layer A: PostgreSQL/
SQLite via sqlx, Layer B: CategoryGraph in-memory with 4 indexes) with topological
primitives.

---

## 1. The Cost Problem

### 1.1 Why Raw Storage Is Cheap

| Data Source | Raw Size | S3 Cold ($/month) |
|------------|----------|-------------------|
| ICIJ Offshore Leaks (all 4 datasets) | ~2 GB | $0.05 |
| OpenCorporates bulk (200M+ companies) | ~50 GB | $1.15 |
| UK Companies House (full) | ~5 GB | $0.12 |
| SEC EDGAR filings | ~20 GB | $0.46 |
| GLEIF LEI database | ~1 GB | $0.02 |
| Sanctions lists (OFAC + EU + UN) | ~200 MB | $0.01 |
| News article corpus (100K articles) | ~10 GB | $0.23 |
| **Total cold storage** | **~88 GB** | **~$2.04/month** |

Raw data is trivially cheap to store. The cost is in **computation**, not storage.

### 1.2 Why Computation Is Expensive (Without ATPDS)

To answer "which ownership networks are fragile?" on 200M companies:

```
1. Load all companies into memory          → 50 GB RAM
2. Build ownership graph (joins)           → O(n * m) where m = relationships
3. Identify connected components           → O(n + m)
4. For each component:
   a. Build graph Laplacian                → O(n_i^2)
   b. Eigendecompose                       → O(n_i^3)
   c. Compute Fiedler value               → included in eigendecomposition
   d. Compute H1                           → O(n_i + m_i) BFS
   e. Compute l1 rigidity                  → O(m_i)
5. Sort by fragility                       → O(k log k)
```

For 200M companies in ~10M connected components, this is **hours of compute** every
time you run the query. And most of it is wasted — 99.9% of networks are boring
(trees, l1 ≈ 0, H1 = 0, high Fiedler value).

### 1.3 Why ATPDS Makes It Cheap

**Store the topology, query the invariants.**

```
ATPDS Storage:
  Cold tier  (S3):          Raw company records         ~88 GB, ~$2/month
  Warm tier  (PostgreSQL):  Resolved entities + edges   ~5 GB,  ~$10/month (small RDS)
  Hot tier   (In-memory):   Topological invariants      ~100 MB

Hot tier contains per-network:
  - network_id:       u64           (8 bytes)
  - node_count:       u32           (4 bytes)
  - edge_count:       u32           (4 bytes)
  - l1_rigidity:      f64           (8 bytes)
  - l1_per_bond:      f64           (8 bytes)
  - h1_betti:         u32           (4 bytes)
  - fiedler_value:    f64           (8 bytes)
  - convergence_rate: f64           (8 bytes)
  - fragility:        u8            (1 byte)
  - min_cut_size:     u32           (4 bytes)
  = ~57 bytes per network

  For 10M networks: 57 * 10M = 570 MB
  For 1M networks:  57 * 1M  = 57 MB

  This fits in RAM on a laptop.
```

Query: "which networks are fragile?"
```sql
-- ATPDS query (index lookup, microseconds)
SELECT network_id FROM topology_index
WHERE fiedler_value < 0.1 AND h1_betti > 0
ORDER BY fiedler_value ASC
LIMIT 100;
```

No graph reconstruction. No eigendecomposition. The answer is precomputed and indexed.

### 1.4 When to Materialize Full Resolution

Full FinitePoset + Section is only loaded when you need it:
- Investigating a specific network flagged by the hot tier
- Computing the actual Fiedler vector (not just the value) for min-cut identification
- Running RG coarse-graining to identify beneficial owners
- Generating a topology report for a compliance team

This is **lazy materialization** — the same principle that makes virtual memory work.
Most pages are never touched. Most networks are never investigated. Only load what
you need, when you need it.

---

## 2. Architecture: Three-Tier Topological Store

### 2.1 Overview

```
┌─────────────────────────────────────────────────────────────────┐
│  HOT TIER: Topological Index (In-Memory)                        │
│                                                                 │
│  TopologyIndex                                                  │
│  ├── invariant_store: HashMap<NetworkId, InvariantRecord>       │
│  ├── fiedler_index: BTreeMap<OrderedF64, Vec<NetworkId>>       │
│  ├── h1_index: BTreeMap<u32, Vec<NetworkId>>                   │
│  ├── l1_index: BTreeMap<OrderedF64, Vec<NetworkId>>            │
│  ├── fragility_index: HashMap<Fragility, Vec<NetworkId>>       │
│  └── sanctions_proximity_index: BTreeMap<u32, Vec<NetworkId>>  │
│                                                                 │
│  Size: ~100 MB for 1M networks                                 │
│  Query time: microseconds (index lookup)                        │
│  Update: incremental (recompute single network on change)       │
├─────────────────────────────────────────────────────────────────┤
│  WARM TIER: Graph Store (PostgreSQL)                            │
│                                                                 │
│  Tables:                                                        │
│  ├── entities (id, name, type, jurisdiction, status, ...)      │
│  ├── relationships (source_id, target_id, rel_type, weight)    │
│  ├── networks (network_id, node_ids[], edge_ids[])             │
│  ├── sections (network_id, section_name, values JSONB)         │
│  └── topology_reports (network_id, report JSONB, computed_at)  │
│                                                                 │
│  Size: ~5 GB for 10M entities                                  │
│  Query time: milliseconds (SQL with indexes)                    │
│  Update: transactional (ACID)                                   │
├─────────────────────────────────────────────────────────────────┤
│  COLD TIER: Raw Data Archive (S3 / Local FS)                    │
│                                                                 │
│  Formats:                                                       │
│  ├── ICIJ CSVs (entities, relationships, addresses)            │
│  ├── OpenCorporates JSON bulk                                  │
│  ├── Companies House XML/JSON                                  │
│  ├── SEC EDGAR filings                                         │
│  ├── News article HTML                                         │
│  └── EpistemicTrace JSONL                                      │
│                                                                 │
│  Size: ~100 GB                                                  │
│  Cost: ~$2/month (S3 Glacier)                                   │
│  Access: rare (investigation-triggered)                         │
└─────────────────────────────────────────────────────────────────┘
```

### 2.2 Hot Tier: The Topological Index

This is the core innovation. It extends the existing CategoryGraph (Layer B in
AutoPDB) with topological invariant indexes.

```rust
/// Hot tier: in-memory topological index.
/// Stores precomputed invariants for every known network.
/// Supports range queries on any invariant in O(log n).
pub struct TopologyIndex {
    /// Per-network invariant records
    invariants: HashMap<NetworkId, InvariantRecord>,

    /// Secondary indexes (BTreeMap for range queries)
    by_fiedler: BTreeMap<OrderedFloat<f64>, Vec<NetworkId>>,
    by_h1: BTreeMap<u32, Vec<NetworkId>>,
    by_l1: BTreeMap<OrderedFloat<f64>, Vec<NetworkId>>,
    by_fragility: HashMap<Fragility, Vec<NetworkId>>,
    by_sanctions_proximity: BTreeMap<u32, Vec<NetworkId>>,
    by_convergence_rate: BTreeMap<OrderedFloat<f64>, Vec<NetworkId>>,

    /// Network membership (which network does entity X belong to?)
    entity_to_network: HashMap<EntityId, NetworkId>,

    /// Version counter for cache invalidation
    version: u64,
}

#[derive(Clone, Copy)]
pub struct InvariantRecord {
    pub network_id: NetworkId,
    pub node_count: u32,
    pub edge_count: u32,
    pub l1_rigidity: f64,
    pub l1_per_bond: f64,
    pub h1_betti: u32,
    pub fiedler_value: f64,
    pub convergence_rate: f64,       // gamma from power-law fit
    pub fragility: Fragility,        // HIGH / MEDIUM / LOW
    pub min_cut_size: u32,           // edges in minimum cut
    pub sanctions_proximity: u32,    // min hops to sanctioned entity
    pub computed_at: u64,            // unix timestamp
}

pub enum Fragility { High, Medium, Low }

impl TopologyIndex {
    /// Range query: all networks with Fiedler value in [lo, hi]
    pub fn query_fiedler_range(&self, lo: f64, hi: f64) -> Vec<NetworkId> { ... }

    /// All networks with non-trivial H1 (circular ownership)
    pub fn query_has_cycles(&self) -> Vec<NetworkId> { ... }

    /// All networks within N hops of a sanctioned entity
    pub fn query_sanctions_proximity(&self, max_hops: u32) -> Vec<NetworkId> { ... }

    /// Compound query: fragile AND cyclic AND near sanctions
    pub fn query_compound(&self, filter: TopologyFilter) -> Vec<NetworkId> { ... }

    /// Insert or update a network's invariants (after recomputation)
    pub fn upsert(&mut self, record: InvariantRecord) { ... }

    /// Incremental update: recompute one network after edge change
    pub fn recompute_network(&mut self, network_id: NetworkId, warm: &WarmTier) { ... }
}
```

### 2.3 Warm Tier: PostgreSQL Graph Store

Extends existing AutoPDB schema with graph tables:

```sql
-- New tables for ATPDS (extend existing autopdb schema)

CREATE TABLE atpds.entities (
    entity_id       TEXT PRIMARY KEY,
    entity_type     TEXT NOT NULL,       -- company, person, account, nominee, agent
    name            TEXT NOT NULL,
    jurisdiction    TEXT,                -- ISO 3166-1 alpha-2
    registration_no TEXT,
    status          TEXT,                -- active, dissolved, struck_off, unknown
    data_source     TEXT,                -- icij, companies_house, opencorporates, etc.
    raw_data        JSONB,              -- full original record (denormalized)
    created_at      TIMESTAMPTZ DEFAULT now()
);

CREATE TABLE atpds.relationships (
    rel_id          TEXT PRIMARY KEY,
    source_id       TEXT REFERENCES atpds.entities(entity_id),
    target_id       TEXT REFERENCES atpds.entities(entity_id),
    rel_type        TEXT NOT NULL,       -- ownership, directorship, banking, nominee, agent
    weight          DOUBLE PRECISION,   -- ownership %, flow amount, etc.
    start_date      DATE,
    end_date        DATE,
    data_source     TEXT,
    created_at      TIMESTAMPTZ DEFAULT now()
);

CREATE TABLE atpds.networks (
    network_id      BIGSERIAL PRIMARY KEY,
    entity_ids      TEXT[] NOT NULL,     -- all entities in this connected component
    edge_count      INTEGER NOT NULL,
    seed_entity     TEXT,               -- entity that triggered discovery
    discovered_at   TIMESTAMPTZ DEFAULT now()
);

CREATE TABLE atpds.sections (
    section_id      BIGSERIAL PRIMARY KEY,
    network_id      BIGINT REFERENCES atpds.networks(network_id),
    section_name    TEXT NOT NULL,       -- ownership, capital_flow, risk
    values          JSONB NOT NULL,      -- { "entity_id": float_value, ... }
    computed_at     TIMESTAMPTZ DEFAULT now(),
    UNIQUE (network_id, section_name)
);

CREATE TABLE atpds.topology_reports (
    report_id       BIGSERIAL PRIMARY KEY,
    network_id      BIGINT REFERENCES atpds.networks(network_id),
    l1_rigidity     DOUBLE PRECISION,
    l1_per_bond     DOUBLE PRECISION,
    h1_betti        INTEGER,
    fiedler_value   DOUBLE PRECISION,
    convergence_rate DOUBLE PRECISION,
    fragility       TEXT,               -- HIGH, MEDIUM, LOW
    min_cut_edges   JSONB,              -- [["entity_a", "entity_b"], ...]
    fiedler_vector  DOUBLE PRECISION[], -- for materialization on demand
    rg_trajectory   JSONB,              -- coarse-graining history
    computed_at     TIMESTAMPTZ DEFAULT now()
);

-- Indexes for the warm tier
CREATE INDEX idx_entities_type ON atpds.entities(entity_type);
CREATE INDEX idx_entities_jurisdiction ON atpds.entities(jurisdiction);
CREATE INDEX idx_entities_source ON atpds.entities(data_source);
CREATE INDEX idx_relationships_source ON atpds.relationships(source_id);
CREATE INDEX idx_relationships_target ON atpds.relationships(target_id);
CREATE INDEX idx_relationships_type ON atpds.relationships(rel_type);
CREATE INDEX idx_networks_seed ON atpds.networks(seed_entity);
CREATE INDEX idx_topology_fiedler ON atpds.topology_reports(fiedler_value);
CREATE INDEX idx_topology_h1 ON atpds.topology_reports(h1_betti);
CREATE INDEX idx_topology_fragility ON atpds.topology_reports(fragility);
```

### 2.4 Cold Tier: Raw Data Archive

The cold tier is just a filesystem or S3 bucket. No special database needed.

```
cold_storage/
├── icij/
│   ├── panama_papers/          # CSV: nodes, edges, addresses, intermediaries
│   ├── paradise_papers/
│   ├── pandora_papers/
│   └── offshore_leaks/
├── registries/
│   ├── companies_house/        # JSON bulk download
│   ├── opencorporates/         # JSON API cache
│   ├── sec_edgar/              # XML/JSON filings
│   └── gleif/                  # LEI records
├── sanctions/
│   ├── ofac_sdn.xml
│   ├── eu_consolidated.xml
│   └── un_sanctions.xml
├── articles/
│   ├── raw_html/               # Original articles
│   └── extracted_claims/       # JSONL claim extractions
└── traces/
    └── epistemic_traces/       # JSONL EpistemicTrace records
```

**Lifecycle:** Raw data ingested from cold -> entities resolved and stored in warm ->
topological invariants computed and stored in hot. Cold data is never deleted (audit
trail). Warm data is updated when new sources are ingested. Hot data is recomputed
when warm data changes.

---

## 3. The ATP Grammar as Schema Language

### 3.1 Current State

The AutoP system already has:
- An EBNF grammar with 25 declaration types (`atp_grammar.ebnf`)
- An AST with 6 core types (ManifoldDef, SheafDef, MorphismDef, TensorDef,
  AdjunctionDef, OrbitDef)
- A CategoryGraph (Layer B) with 4-index query model
- SQL schema (Layer A) for durable persistence
- A grammar extension proposal adding algebra, complex, proposition, invariant

The grammar is ~60-70% of the way to being a data definition language. The core
mathematical structures (category, morphism, sheaf, adjunction) already map to
database concepts (entity collection, relation, index/constraint, view equivalence).

### 3.2 ATP Schema for ATPDS

The ATPDS schema can be defined in ATP itself:

```atp
-- ATPDS core schema in ATP grammar

category EntityUniverse where
  object Company
  object Person
  object Account
  object Nominee
  object RegisteredAgent

category RelationTypes where
  object Ownership         -- weighted [0, 1]
  object Directorship      -- boolean
  object Banking           -- weighted (flow amount)
  object NomineeAgreement  -- boolean
  object AgentRelationship -- boolean

sheaf OwnershipSection over EntityUniverse where
  -- Section assigns ownership percentage to each entity
  dimension_bound: |EntityUniverse|
  operators {
    ownership_pct: Entity -> Real [0, 1]
  }
  proof gluing {
    -- Ownership percentages out of any entity sum to <= 1.0
    forall e: Entity,
      sum(ownership_pct(target) for (e, target) in Ownership) <= 1.0
  }

sheaf CapitalFlowSection over EntityUniverse where
  dimension_bound: |EntityUniverse|
  operators {
    flow_amount: Entity -> Real [0, infinity)
  }
  proof conservation {
    -- Capital flow conservation (approximately): inflows ≈ outflows
    forall e: Entity,
      |sum(inflows(e)) - sum(outflows(e))| < epsilon
  }

cohomology OwnershipCohomology over EntityUniverse where
  -- H0: connected components (independent corporate groups)
  -- H1: ownership cycles (circular ownership = diagnostic anomaly)
  boundary delta: Sections -> Cochains
  proof nilpotent: delta . delta = 0

invariant TopologicalHealth where
  l1_rigidity: Real >= 0
  h1_betti: Natural
  fiedler_value: Real >= 0
  convergence_rate: Real
  fragility: enum { HIGH, MEDIUM, LOW }
  proof fragility_classification {
    fiedler_value < 0.1 implies fragility = HIGH
    fiedler_value >= 0.5 implies fragility = LOW
  }

morphism MinCut : EntityUniverse -> EntityUniverse where
  -- The Fiedler vector identifies the optimal bi-partition
  min_cut(graph) = edges crossing sign boundary of fiedler_vector(graph)
  proof optimality {
    -- Spectral min-cut is optimal for the algebraic connectivity objective
    forall partition P of graph,
      |cut_edges(P)| >= |min_cut(graph)|
  }
```

### 3.3 What Needs Building

To make ATP a working schema language:

| Component | LOC Estimate | Depends On |
|-----------|-------------|------------|
| ATP parser (`.atp` -> AST) | ~500 | Existing lexer in `compiler/` |
| Type mapper (ATP types -> SQL types) | ~300 | Parser |
| Schema generator (ATP -> CREATE TABLE) | ~400 | Type mapper |
| Constraint validator (ATP proofs -> CHECK constraints) | ~300 | Parser |
| Index generator (ATP sheaves -> CREATE INDEX) | ~200 | Schema generator |
| **Total** | **~1700** | |

This is modest. The existing compiler infrastructure (lexer, parser framework in
`compiler/`) provides the foundation. The CategoryGraph already has the in-memory
representation. The gap is the ATP-to-SQL bridge.

---

## 4. General-Purpose Capability

### 4.1 Why This Is Not Just for Shell Companies

The ATPDS stores **any data that has graph structure with numeric labels**:

| Domain | Nodes | Edges | Section Values | Key Invariant |
|--------|-------|-------|----------------|---------------|
| **Corporate ownership** | Companies, people | Ownership, directorship | Ownership % | Fiedler value (fragility) |
| **News/epistemics** | Claims, sources | Supports, contradicts | Epistemic score | H1 (circular reasoning) |
| **Social networks** | People, orgs | Follows, mentions | Influence score | Spectral gap (polarization) |
| **Supply chains** | Factories, warehouses | Shipments, contracts | Flow volume | Min-cut (chokepoint) |
| **Code dependencies** | Modules, packages | Imports, calls | Complexity | l1 (coupling) |
| **Infrastructure** | Servers, switches | Connections | Bandwidth | Fiedler value (single point of failure) |
| **Knowledge graphs** | Concepts, entities | Relations | Confidence | H1 (circular definitions) |
| **Financial networks** | Accounts, banks | Transactions | Amount | RG flow (money laundering layers) |

In every case, the mathematical operations are identical:
- Build FinitePoset from nodes + edges
- Assign Section from numeric labels
- Compute l1, H1, spectral gap, Fiedler vector, RG trajectory
- Index the invariants for fast query

The ATPDS is domain-agnostic by construction because the mathematics is domain-agnostic.

### 4.2 Multi-Domain Correlation

The real power: run ATPDS over multiple domains simultaneously and correlate.

```
Corporate topology (shell companies)
    × News topology (propaganda about those companies)
    × Financial topology (transaction flows involving those companies)
    × Social topology (who knows whom in the network)
    = Cross-domain anomaly score

A company that is:
  - topologically suspicious (low Fiedler, H1 > 0)
  - AND whose public communications are epistemically polluted (low purity, traps)
  - AND whose transaction patterns show RG-resistant layering
  - AND whose directors share social connections to sanctioned entities
is MUCH more suspicious than any single signal alone.
```

This cross-domain correlation is why the ATPDS needs to be general-purpose. Each
domain is a separate graph with separate sections, but the invariants live in the
same index and can be joined by entity ID.

---

## 5. Integration with Existing AutoPDB

### 5.1 Extension, Not Replacement

The ATPDS extends AutoPDB, it does not replace it:

```
AutoPDB (existing)                    ATPDS (new)
├── Layer A: SQL (objects, morphisms)  ├── Warm: SQL (entities, relationships, networks)
├── Layer B: CategoryGraph (in-memory) ├── Hot: TopologyIndex (in-memory)
└── JSONL boot                         └── Cold: S3/filesystem

The CategoryGraph and TopologyIndex share the same process space.
CategoryGraph stores morphisms (arrows between types).
TopologyIndex stores invariants (topological properties of data graphs).
Both are in-memory with SQL durability behind them.
```

### 5.2 Shared Infrastructure

| Component | AutoPDB | ATPDS |
|-----------|---------|-------|
| SQL driver (`driver.rs`) | Objects + morphisms | Entities + relationships + topology |
| In-memory index | CategoryGraph (4 indexes) | TopologyIndex (6 indexes) |
| PyO3 bridge | `AutoPDB` class | `ATPDS` class (extends AutoPDB) |
| Boot path | JSONL -> CategoryGraph | Cold -> Warm -> Hot |
| Query model | BFS path finding, gap detection | Range queries on invariants |
| Version tracking | `version: u64` | Same |

### 5.3 New Rust Module

```
omega_core/src/
├── auto_p_db/              # existing
│   ├── mod.rs
│   ├── schema.rs           # existing DDL
│   ├── row_types.rs        # existing row types
│   ├── driver.rs           # existing sqlx driver
│   ├── autopdb.rs          # existing PyO3 facade
│   └── category_graph.rs   # existing Layer B
│
└── atpds/                  # NEW
    ├── mod.rs
    ├── schema.rs           # ATPDS DDL (entities, relationships, networks, etc.)
    ├── row_types.rs        # EntityRow, RelationshipRow, NetworkRow, etc.
    ├── driver.rs           # sqlx driver for ATPDS tables
    ├── topology_index.rs   # Hot tier: in-memory invariant index
    ├── invariant_compute.rs # Compute l1, H1, spectral gap from FinitePoset
    ├── cold_tier.rs        # Cold storage interface (filesystem / S3)
    ├── entity_resolver.rs  # Entity resolution (fuzzy match, address cluster)
    ├── graph_builder.rs    # Build FinitePoset from entities + relationships
    └── atpds.rs            # PyO3 facade
```

---

## 6. Cost Summary

### 6.1 Infrastructure Cost

| Component | Service | Monthly Cost |
|-----------|---------|-------------|
| Cold storage (100 GB) | S3 Glacier | $2 |
| Warm storage (PostgreSQL) | RDS db.t3.micro (free tier) or local | $0-15 |
| Hot storage (in-memory) | Runs in application process | $0 |
| Compute (invariant recomputation) | Local or small EC2 | $0-10 |
| **Total** | | **$2-27/month** |

For comparison, a Neo4j Aura instance for graph storage starts at $65/month.
A dedicated graph analytics platform (TigerGraph, etc.) starts at hundreds.

### 6.2 Why It's Cheap

1. **Cold tier is archival.** S3 Glacier is $0.004/GB/month. 100 GB = $0.40.
2. **Warm tier is small.** 10M resolved entities with relationships is ~5 GB.
   PostgreSQL on a $15/month RDS instance handles this easily. Or run locally
   on SQLite for $0.
3. **Hot tier fits in RAM.** 1M networks × 57 bytes = 57 MB. This runs on a
   Raspberry Pi.
4. **Computation is one-time.** Invariants are computed once per network and
   cached. Only recomputed when the network's edges change. Most networks
   never change after initial ingestion.
5. **No graph database needed.** The graph structure is stored as adjacency
   lists in PostgreSQL (source_id, target_id). The topology is computed and
   indexed in Rust. No Neo4j, no TigerGraph, no expensive graph platform.

### 6.3 Scaling Path

| Scale | Networks | Hot Tier RAM | Warm Tier Disk | Monthly Cost |
|-------|----------|-------------|---------------|-------------|
| Prototype | 10K | 600 KB | 50 MB | $2 (S3 only) |
| Small | 100K | 6 MB | 500 MB | $5 |
| Medium | 1M | 57 MB | 5 GB | $17 |
| Large | 10M | 570 MB | 50 GB | $50 |
| Full OpenCorporates | 50M+ | 2.8 GB | 250 GB | $150 |

Even at full OpenCorporates scale, the hot tier fits in 3 GB of RAM on a
modern laptop. The warm tier needs a modest PostgreSQL instance. The cold
tier is bulk object storage.

---

## 7. Implementation Plan

### Phase 1: Schema and Driver

1. Create `omega_core/src/atpds/` module
2. Define ATPDS PostgreSQL schema (`schema.rs`)
3. Implement row types (`row_types.rs`)
4. Implement sqlx driver for CRUD operations (`driver.rs`)
5. Write migration scripts for existing AutoPDB databases

### Phase 2: Invariant Computation

1. Implement `invariant_compute.rs`:
   - Wraps existing L028 functions (compute_l1_rigidity, z2_cohomology)
   - Wraps existing rg_fixed_point.rs (spectral_coarse_grain)
   - Adds graph Laplacian construction and eigendecomposition
   - Computes InvariantRecord from FinitePoset + Section
2. Test against known synthetic networks

### Phase 3: Topology Index

1. Implement `topology_index.rs`:
   - In-memory BTreeMap indexes on each invariant
   - Range query support
   - Compound query support (AND/OR across invariants)
   - Incremental upsert (recompute single network)
2. Boot path: warm tier -> compute invariants -> populate hot tier

### Phase 4: Graph Builder and Entity Resolution

1. Implement `graph_builder.rs`:
   - entities + relationships -> FinitePoset + Section
   - Connected component detection
   - Seed-and-crawl BFS
2. Implement `entity_resolver.rs`:
   - Fuzzy name matching
   - Address clustering
   - Director overlap
   - Union-Find with confidence weighting

### Phase 5: Cold Tier and Ingestion

1. Implement `cold_tier.rs`:
   - Filesystem interface for raw data storage
   - S3 interface (optional, via aws-sdk-s3)
   - Lifecycle management (cold -> warm promotion)
2. Implement data adapters (from shell company detection document)

### Phase 6: PyO3 Bridge

1. Implement `atpds.rs`:
   - Python-accessible TopologyIndex queries
   - Entity resolution from Python
   - Topology report generation
   - Integration with existing `solve.py` pipeline

---

## 8. Query Examples

```python
# Python via PyO3

from anomalon_core import ATPDS

db = ATPDS.connect("postgresql://localhost/anomalon")

# Find all fragile networks with circular ownership
fragile_cyclic = db.query(
    fiedler_value_max=0.1,
    h1_min=1,
)
# Returns: list of NetworkId in microseconds

# Find networks near sanctioned entities
near_sanctions = db.query(
    sanctions_proximity_max=3,
    fragility="HIGH",
)

# Get full topology report for investigation
report = db.materialize(network_id=12345)
# Loads FinitePoset + Section from warm tier
# Computes Fiedler vector, min-cut edges, RG trajectory
# Returns: TopologyReport with human-readable output

# Cross-domain query: corporate + epistemic
suspicious = db.cross_domain_query(
    corporate_filter={"fiedler_value_max": 0.1},
    epistemic_filter={"purity_max": 0.5, "trap_count_min": 3},
    join_key="entity_id",
)
# Returns: entities that appear in BOTH suspicious corporate networks
# AND suspicious news articles

# Ingest new data
db.ingest_icij("path/to/panama_papers/")
# Cold: stores raw CSVs
# Warm: resolves entities, builds relationships
# Hot: computes and indexes invariants for all new networks

# Seed investigation from single entity
network = db.discover("Mayfair Holdings Ltd", max_hops=5)
# BFS crawl through warm tier, expanding via shared directors/agents/addresses
# Returns: CorporateTopology with FinitePoset, Sections, and TopologyReport
```

---

## 9. Dependencies

| Dependency | Purpose | Status |
|------------|---------|--------|
| `auto_p_db/` | Base AutoPDB infrastructure | EXISTS — extend |
| `coboundary.rs` (L028) | l1 norm, FinitePoset, Section | EXISTS — no changes |
| `rg_fixed_point.rs` (L028) | Spectral coarse-graining | EXISTS — no changes |
| `sheaf_svd.rs` (L028) | Sheaf cohomology, Laplacian | EXISTS — no changes |
| `sqlx` | PostgreSQL/SQLite driver | EXISTS — feature-gated |
| `nalgebra` | Eigendecomposition | EXISTS |
| `petgraph` | Graph algorithms (BFS, connected components) | EXISTS (dep in Cargo.toml) |
| `blake3` | Content hashing for dedup | EXISTS |
| `rayon` | Parallel invariant computation | EXISTS |
| `atp_grammar.ebnf` | Schema language specification | EXISTS — needs parser |

**Core mathematical machinery requires zero modification.**

---

## 10. Relationship to Other Applications

```
                         ATPDS
                     (General-Purpose
                    Topological Data Store)
                    /         |         \
                   /          |          \
    Shell Company          Bullshit          [Future
     Detection            Detection         Applications]
         |                    |                   |
    Corporate graph      Claim graph         Any graph
    Ownership section    Epistemic section   Any section
    Fiedler = fragility  Purity = coherence  Domain-specific
    H1 = circular own.   H1 = circular args  H1 = cycles
    Min-cut = strike pt  Traps = bullshit    Domain-specific
         |                    |                   |
         └────────────────────┼───────────────────┘
                              |
                    Shared TopologyIndex
                    Shared Warm Tier (PostgreSQL)
                    Shared Cold Tier (S3)
                    Cross-domain correlation
```

The ATPDS is the foundation. Shell company detection and bullshit detection are
applications that run on top of it. Future applications (supply chain analysis,
code dependency analysis, social network analysis) require only new data adapters
and domain-specific section definitions. The topological invariants, indexes,
query model, and storage tiers are shared.

---

## 11. Multi-Backend Specification

### 11.1 The Stack

The ATPDS is not a single database. It is a **unified topological abstraction**
over multiple storage backends, each chosen for what it does best:

```
┌───────────────────────────────────────────────────────────────────────┐
│                        ATPDS Unified API                              │
│                   (Rust core + PyO3 + NodeJS SDK)                     │
├───────────────┬───────────────┬──────────────┬────────────┬──────────┤
│  PostgreSQL   │  SQL Server   │   MongoDB    │  VertexAI  │  NodeJS  │
│  (Relational) │  (Relational) │  (Document)  │  (ML/AI)   │  (API)   │
├───────────────┼───────────────┼──────────────┼────────────┼──────────┤
│ Warm tier     │ Warm tier     │ Cold+Warm    │ Compute    │ Service  │
│ Entities      │ Entities      │ Raw docs     │ Embeddings │ REST/WS  │
│ Relationships │ Relationships │ Traces       │ Similarity │ Ingest   │
│ Sections      │ Sections      │ Reports      │ Clustering │ Query    │
│ ACID txns     │ ACID txns     │ Flexible     │ Entity res │ Stream   │
│ Mature index  │ Page-level    │ schema       │ Claim ext  │ Alert    │
│               │ control       │              │            │          │
└───────────────┴───────────────┴──────────────┴────────────┴──────────┘
```

### 11.2 Backend Roles

**PostgreSQL** — Primary warm tier (existing sqlx support)
- Relational storage for entities, relationships, networks, sections
- ACID transactions for data integrity
- GIN indexes on JSONB for flexible section queries
- PostGIS for geographic correlation (jurisdiction mapping)
- Already supported via `sqlx` feature flag in omega_core

**SQL Server** — Enterprise warm tier (future)
- Enterprise deployments where SQL Server is the mandated platform
- Page-level storage control (see Section 12)
- Columnstore indexes for analytical queries over invariant tables
- In-memory OLTP for hot tier persistence
- Deep integration with Microsoft compliance/regulatory tooling

**MongoDB** — Document store for cold + semi-structured warm
- Raw document storage (HTML articles, PDF filings, ICIJ CSVs)
- EpistemicTrace records (naturally document-shaped)
- Topology reports (JSONB equivalent but with native nesting)
- Flexible schema for heterogeneous data sources
- Change streams for real-time ingestion pipelines
- GridFS for large file storage (replaces S3 for self-hosted)

**Google VertexAI** — Compute tier for ML-heavy operations
- Text embedding generation (for entity resolution and claim extraction)
- Semantic similarity search (entity dedup across jurisdictions)
- LLM-based claim extraction from news articles
- Clustering (group similar networks by topological signature)
- Anomaly detection models trained on confirmed cases
- Vector search for nearest-neighbor topology matching

**NodeJS** — API and service layer
- REST API for external consumers (compliance teams, regulators)
- WebSocket streams for real-time alert delivery
- Ingestion endpoints (RSS feeds, webhook receivers)
- Dashboard backend (topology visualization)
- Rate limiting, auth, API key management
- Serverless-friendly (Vercel, AWS Lambda, Cloud Functions)

### 11.3 Driver Architecture

```rust
// omega_core/src/atpds/backends/

/// Trait that all warm-tier backends implement
pub trait WarmBackend: Send + Sync {
    async fn insert_entity(&self, entity: &EntityRow) -> Result<()>;
    async fn insert_relationship(&self, rel: &RelationshipRow) -> Result<()>;
    async fn get_network(&self, id: NetworkId) -> Result<NetworkRow>;
    async fn get_entities(&self, ids: &[EntityId]) -> Result<Vec<EntityRow>>;
    async fn get_relationships(&self, network_id: NetworkId) -> Result<Vec<RelationshipRow>>;
    async fn get_section(&self, network_id: NetworkId, name: &str) -> Result<SectionRow>;
    async fn upsert_topology_report(&self, report: &TopologyReportRow) -> Result<()>;
}

/// Trait that all cold-tier backends implement
pub trait ColdBackend: Send + Sync {
    async fn store_raw(&self, key: &str, data: &[u8]) -> Result<()>;
    async fn fetch_raw(&self, key: &str) -> Result<Vec<u8>>;
    async fn list_keys(&self, prefix: &str) -> Result<Vec<String>>;
}

/// Trait for ML/AI compute backends
pub trait ComputeBackend: Send + Sync {
    async fn embed_text(&self, texts: &[&str]) -> Result<Vec<Vec<f32>>>;
    async fn similarity_search(&self, query: &[f32], top_k: usize) -> Result<Vec<(String, f32)>>;
    async fn extract_claims(&self, article_html: &str) -> Result<Vec<Claim>>;
}

// Implementations:
mod postgres;       // PostgreSQL via sqlx (EXISTS, extend)
mod sqlserver;      // SQL Server via tiberius or sqlx-mssql
mod mongodb;        // MongoDB via mongodb crate
mod vertex_ai;      // VertexAI via google-cloud-rust
mod filesystem;     // Local filesystem (for cold tier, no cloud needed)
```

### 11.4 NodeJS SDK

```
atpds-node/                  # NPM package
├── src/
│   ├── client.ts            # ATPDS client (connects to Rust backend via gRPC or REST)
│   ├── types.ts             # TypeScript types matching Rust row types
│   ├── query.ts             # Query builder (fluent API)
│   ├── stream.ts            # WebSocket stream for real-time alerts
│   └── ingest.ts            # Ingestion helpers (RSS, webhook, file upload)
├── examples/
│   ├── shell-company-scan.ts
│   ├── article-analysis.ts
│   └── real-time-monitor.ts
└── package.json
```

```typescript
// Usage example
import { ATPDS } from '@anomalon/atpds';

const db = new ATPDS({ backend: 'postgresql', connectionString: '...' });

// Find fragile networks
const fragile = await db.query()
  .where('fiedler_value', '<', 0.1)
  .where('h1_betti', '>', 0)
  .orderBy('fiedler_value', 'asc')
  .limit(100)
  .exec();

// Real-time monitoring
db.stream()
  .on('network_changed', async (event) => {
    if (event.new_fragility === 'HIGH' && event.old_fragility !== 'HIGH') {
      await alert.send(`Network ${event.network_id} became fragile`);
    }
  });

// Ingest RSS feed
db.ingest.rss('https://feeds.reuters.com/reuters/businessNews', {
  interval: '5m',
  claimExtraction: true,
  backend: 'vertex_ai',
});
```

### 11.5 Backend Selection Matrix

| Use Case | PostgreSQL | SQL Server | MongoDB | VertexAI |
|----------|-----------|------------|---------|----------|
| Entity storage | Primary | Enterprise alt | - | - |
| Relationship storage | Primary | Enterprise alt | - | - |
| Invariant storage | Yes | Yes (columnstore) | - | - |
| Raw document storage | - | - | Primary | - |
| EpistemicTrace storage | - | - | Primary | - |
| Text embedding | - | - | - | Primary |
| Entity resolution | - | - | - | Primary |
| Claim extraction | - | - | - | Primary |
| Real-time alerts | - | - | Change streams | - |
| Compliance reporting | Yes | Yes (SSRS) | - | - |
| Geographic analysis | PostGIS | Spatial | GeoJSON | - |

---

## 12. Future: Topological Storage Engine

### 12.1 Why Rethink the Storage Engine

SQL Server's storage engine was designed in the 1990s for **row-oriented relational
data**. Its primitives — 8KB pages, extents, GAM, SGAM, PFS — optimize for:
- Sequential row access
- B-tree index traversal
- Lock manager granularity (row, page, table)
- Buffer pool management

These primitives are **wrong for topological data**:

| SQL Server Primitive | What It Optimizes | What Topology Needs |
|---------------------|-------------------|---------------------|
| **8KB page** | Fixed-size row storage | Variable-size graph components |
| **B-tree index** | Range scans on scalar values | Spectral similarity, graph isomorphism |
| **GAM (1 bit/extent)** | "Is this extent allocated?" | "Does this extent contain a suspicious network?" |
| **SGAM** | "Is this extent shared?" | "Do these extents share entities across networks?" |
| **PFS (1 byte/page)** | "How full is this page?" | "What is the topological complexity on this page?" |
| **Query optimizer** | Estimate row counts for join selection | Estimate eigendecomposition cost for topology operations |
| **Lock manager** | Row/page/table granularity | Network-granularity (lock the connected component) |

### 12.2 Topological Page System (Rethinking 8KB Pages)

A topological storage engine replaces the row-oriented page with a
**graph-oriented page**:

```
┌──────────────────────────────────────────────────────────────────┐
│  TOPOLOGY PAGE (8KB, for compatibility with OS page management)  │
├──────────────────────────────────────────────────────────────────┤
│  Page Header (96 bytes)                                          │
│  ├── page_id: u64                                                │
│  ├── network_id: u64          ← which network lives here        │
│  ├── page_type: u8            ← NODE_PAGE | EDGE_PAGE | INV_PAGE│
│  ├── node_count: u16                                             │
│  ├── edge_count: u16                                             │
│  ├── free_space: u16                                             │
│  ├── lsn: u64                 ← log sequence number              │
│  └── checksum: u32                                               │
│                                                                  │
│  Invariant Summary (57 bytes) ← ALWAYS present in page header   │
│  ├── l1_rigidity: f64                                            │
│  ├── h1_betti: u32                                               │
│  ├── fiedler_value: f64                                          │
│  ├── convergence_rate: f64                                       │
│  ├── fragility: u8                                               │
│  ├── min_cut_size: u32                                           │
│  └── sanctions_proximity: u32                                    │
│                                                                  │
│  ── why? because you can scan invariants without reading the ──  │
│  ── node/edge data. the buffer pool can decide whether to ────   │
│  ── fetch the page body based on the header alone. ────────────  │
│                                                                  │
│  Page Body (~7900 bytes)                                         │
│  ├── Node slots: [entity_id: u64, section_value: f64, ...]     │
│  └── Edge slots: [source_idx: u16, target_idx: u16, weight: f64]│
│                                                                  │
│  ── nodes and edges for the SAME network live on the same ─────  │
│  ── page whenever possible. this is graph-aware locality. ─────  │
│  ── adjacent nodes in the graph = adjacent bytes on disk. ─────  │
└──────────────────────────────────────────────────────────────────┘
```

**Key differences from SQL Server's pages:**

1. **Invariant summary in the header.** SQL Server's page header has row count,
   free space, and slot offsets. The topology page header has l1, H1, Fiedler
   value. This means a scan over "all fragile networks" reads ONLY headers —
   never touches the page body. The buffer pool can make eviction decisions
   based on topological properties, not just recency.

2. **Graph-aware locality.** SQL Server stores rows in insertion order (heap)
   or clustered index order. The topology page stores nodes in **graph
   traversal order** — BFS from the seed entity. Adjacent nodes in the graph
   are adjacent bytes on the page. This means l1 computation (which walks
   edges) hits sequential memory, not random I/O.

3. **Network-scoped pages.** A SQL Server page can contain rows from any table.
   A topology page contains data from exactly ONE network. This means
   network-level operations (recompute invariants, RG coarse-graining)
   touch a contiguous set of pages — no scattered I/O.

### 12.3 Topological Allocation Maps (Rethinking GAM/SGAM/PFS)

```
NAM (Network Allocation Map) — replaces GAM
  1 bit per extent: "Does this extent contain network data?"
  But ALSO: 8 bytes per extent containing the network_id.
  Query: "Give me all extents for network 12345" → bitmap scan + network_id filter.

TAM (Topology Allocation Map) — replaces SGAM
  Per extent, stores summary topological invariants:
  ┌──────────────────────────────────────┐
  │  extent_id: u32                      │
  │  network_id: u64                     │
  │  max_l1_on_extent: f64              │  ← worst l1 across all pages in extent
  │  max_h1_on_extent: u32              │  ← worst H1
  │  min_fiedler_on_extent: f64         │  ← most fragile network on extent
  │  flags: u8                           │  ← HAS_SUSPICIOUS | HAS_SANCTIONED | etc.
  └──────────────────────────────────────┘
  Query: "Any suspicious networks on this extent?" → read 1 TAM entry (17 bytes).
  No page I/O needed. The TAM is the index.

TFS (Topology Free Space) — replaces PFS
  Per page, 1 byte encoding:
  Bits 0-2: free space class (same as SQL Server PFS: 0%, 1-50%, etc.)
  Bits 3-4: topological complexity class (TRIVIAL, MODERATE, COMPLEX, SUSPICIOUS)
  Bits 5-6: last-operation type (INSERT, UPDATE, RECOMPUTE, NONE)
  Bit 7:    dirty flag (invariants need recomputation)

  The complexity class lets the buffer pool prioritize:
  - SUSPICIOUS pages stay in memory longer (hot)
  - TRIVIAL pages are evicted first (cold)
  - DIRTY pages trigger background invariant recomputation
```

### 12.4 Topological Query Optimizer (Rethinking the Cost Model)

SQL Server's query optimizer estimates **cardinality** (row counts) to choose
between join strategies (nested loop, hash, merge). It uses statistics
(histograms, density vectors) to predict how many rows will match.

A topological query optimizer estimates **spectral cost**:

```
SQL Server cost model:
  Cost(nested_loop) = |outer| * |inner| * page_cost
  Cost(hash_join) = |build| + |probe| * hash_cost
  Cost(merge_join) = |left| + |right| * merge_cost
  Choose: min(costs)

Topological cost model:
  Cost(l1_computation) = |edges| * float_ops          → O(m)
  Cost(h1_computation) = |nodes| + |edges|            → O(n + m)  BFS
  Cost(eigendecomposition) = |nodes|^3 * lapack_cost  → O(n^3)
  Cost(rg_coarse_grain) = steps * Cost(eigendecomposition)
  Cost(fiedler_vector) = Cost(eigendecomposition)     → included

  For compound queries:
    "fragile AND cyclic AND near_sanctions"

    Plan A: filter by NAM (sanctions proximity) first, then compute H1, then Fiedler
      Cost = |sanctioned_networks| * O(n+m) + |cyclic_subset| * O(n^3)

    Plan B: scan TAM for SUSPICIOUS flag, then verify H1, then verify Fiedler
      Cost = |TAM_entries| * 17 bytes + |suspicious| * O(n+m)

    Plan C: use hot tier invariant index (BTreeMap lookup)
      Cost = O(log k) where k = matching networks

    Choose: Plan C if hot tier is populated, else Plan B, else Plan A.
```

The optimizer knows that:
- Eigendecomposition is cubic — avoid it on large graphs; use approximate methods
- l1 is linear — always cheap, do it first as a pre-filter
- H1 via BFS is linear — cheap, use as second filter
- Hot tier index lookup is logarithmic — always prefer if available
- RG coarse-graining is iterative eigendecomposition — expensive, do last

This is fundamentally different from SQL Server's optimizer, which has no concept
of spectral cost and would naively try to do a table scan or index seek.

### 12.5 Network-Level Locking (Rethinking the Lock Manager)

SQL Server locks at row, page, or table granularity. Escalation from row to
page to table happens automatically based on lock count thresholds.

The topological storage engine locks at **network granularity**:

```
Lock hierarchy:
  DATABASE                          ← same as SQL Server
    └── DOMAIN (corporate, news)    ← replaces TABLE
        └── NETWORK                 ← replaces PAGE (but semantically meaningful)
            └── ENTITY              ← replaces ROW

Network-level locking means:
  - Recomputing invariants for network 12345 takes an exclusive lock on that network
  - Other networks can be read/written concurrently
  - Entity resolution that merges two networks promotes both network locks
  - RG coarse-graining is a read-only operation (shared lock on network)
  - Min-cut identification is read-only (shared lock)
  - The only exclusive operations are: insert entity, insert edge, recompute invariants

This dramatically reduces lock contention compared to page-level locking,
because topological operations almost always operate on a single network.
```

### 12.6 Development Roadmap

This is a long-term project. The storage engine work happens AFTER the ATPDS
is proven on PostgreSQL/MongoDB:

```
Phase A (NOW):    ATPDS on PostgreSQL + MongoDB + VertexAI
                  Use existing storage engines. Prove the concept.
                  Hot tier in Rust (in-memory BTreeMap).
                  NodeJS API layer.

Phase B (NEXT):   Topological page format specification
                  Design the page layout, NAM/TAM/TFS structures.
                  Build a prototype storage engine in Rust.
                  Benchmark against PostgreSQL for topological queries.

Phase C (FUTURE): Topological query optimizer
                  Cost model for spectral operations.
                  Plan selection (hot tier vs TAM scan vs full recompute).
                  Integration with SQL Server's query processor (as a
                  custom storage engine / polybase external data source).

Phase D (VISION): Full topological RDBMS
                  Native SQL syntax for topological operations:
                    SELECT * FROM networks WHERE H1(ownership_graph) > 0
                    SELECT MIN_CUT(ownership_graph) FROM networks WHERE fragile
                    SELECT RG_COARSEN(ownership_graph, steps=4) FROM networks
                  Buffer pool management based on topological properties.
                  Network-level locking with deadlock detection.
                  WAL (Write-Ahead Log) with network-scoped recovery.
```

Phase D is where the SQL Server internals knowledge becomes essential. Designing
the buffer pool, the lock manager, the WAL, and the query optimizer requires
someone who understands these systems at the bit level — not the SQL level, the
**page** level. The 8KB page format, the allocation bitmaps, the free space
tracking, the checkpoint mechanism — all of these need to be rethought for
topological data, and all of them benefit from deep understanding of how SQL
Server does it today (and where it falls short).
