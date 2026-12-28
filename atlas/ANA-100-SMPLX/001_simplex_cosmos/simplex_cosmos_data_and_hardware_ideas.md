# Simplex Cosmos: Consolidated Data, Caching, Storage, and Hardware Ideas

**Status:** Consolidated Design Ideas — Non-Authoritative  
**Sources Consolidated:** `nf_q01_draft_v0002.md`, `sql_server_vs_smpl_cache.md` (from retired `smplx_000_simplex_cosmos/`).  
**Prior Audit Reference:** [`old_ideas_autop_and_simplex_cosmos.md`](../../../../../dag/derivations/integration/rust_source_review_2026-11-12/old_ideas_autop_and_simplex_cosmos.md) (read-only review dated 2026-11-12).

> **Scope Boundary:** In NF Q.01, terms borrowed from quantum mechanics ("quantum", "superposition", "measurement", "partial trace", "noncommutativity") are strictly **finite and metaphorical** labels for observer-relative finite state complexes; they do not describe quantum computation or infinite-dimensional Hilbert spaces. Unmeasured performance multipliers, revenue/pricing projections, and assistant-supplied web links from earlier chat drafts are omitted.

---

## 1. NF Q.01: Observer-Relative Finite Geometric Relational Model

### 1.1 Database Complex and Cochain Structure

Codd's classical relational model treats relations as observer-independent sets of determinate tuples and delegates concurrent conflict handling to external mechanisms (locks, MVCC). NF Q.01 models a database as a finite tuple:

$$
\mathcal{D}_Q = (K, C^\bullet, \mathcal{O}, \mathcal{A}, \Omega, \Gamma)
$$

where:
- $K$: finite simplicial/cellular complex ($C^0$ row versions, $C^1$ transactions/updates, $C^2$ conflict/commutation witnesses).
- $C^\bullet$: cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$.
- $\mathcal{O}$: finite family of observers / query contexts; relations arise as observer projections $R = O(K)$ ("no view from nowhere").
- $\mathcal{A}$: operator algebra of updates (`Create` attaches cells, `Read` observes through a basis/projection, `Update` applies an operator, `Delete` projects out, tombstones, or collapses).
- $\Omega$: measurement/projection structure.
- $\Gamma$: certificate regime (`exact`, `survivor`, `obstruction`, `lift`, `refusal`).

Classical RDBMS behavior is treated as the commuting, single-observer, fully measured limit.

### 1.2 Relational Algebra Dictionary and Proposed Correspondences

| Classical Relational Construct | NF Q.01 Finite Geometric Counterpart |
| --- | --- |
| Relation ($R$) | Observed subcomplex / projected state space $O(K)$ |
| Tuple ($t$) | Basis state / observed 0-cell event |
| Selection ($\sigma_p(R)$) | Subspace projection ($P_p R$) |
| Projection ($\pi_A(R)$) | Observer restriction |
| Join ($R \bowtie_k S$) | Pullback or constrained composition $P_{k_R = k_S}(R \otimes S)$ |
| Union ($R \cup S$) | Coproduct / finite union of alternative branches |
| Difference ($R - S$) | Complement projection where defined |
| `GROUP BY` | Quotient / coarse-graining |
| Aggregate (`SUM`, `COUNT`, etc.) | Cochain evaluation over quotient classes |
| Update / Transaction | Operator $U$ / path composition |
| Commit / Conflict | Branch collapse / noncommutation or $H^1$ obstruction witness |
| Schema migration | Licensed lift |

Three target correspondence statements appear in the draft (without proofs, restating the dictionary above):
1. **Classical recovery:** Under a fixed observer $O$ and basis $B$, measurement $M_{O,B}(K)$ yields a finite set of classical tuples.
2. **Selection as projection:** $\sigma_p(R)$ corresponds to applying $P_p$ to the observed space prior to readout.
3. **Join as constrained composition:** $R \bowtie_k S$ corresponds to $P_{k_R = k_S}(R \otimes S)$.

### 1.3 Observer-Indexed Calculus, Noncommuting Updates, and QNF-0..QNF-7

NF Q.01 generalizes tuple calculus $\{t \mid P(t)\}$ to observer-indexed contexts:

$$
\{ \langle O, \psi, c \rangle \mid M_O(\psi) \models c \}
$$

where $\psi$ is a finite state (possibly representing unresolved alternatives), $O$ is the query context, $M_O$ is its induced projection, and $c$ is the predicate constraint. Noncommuting operators ($AB \neq BA$, e.g., discount vs. fee) are represented directly in $\mathcal{A}$. At commit, a proposed path resolves into one of five certified outcomes: exact commuting square, mergeable 2-cell, $H^1$ conflict witness, open obstruction, or typed refusal.

**Normal Form Q.01 Conditions:**
- **QNF-0 (Classical recoverability):** Expose a classical relational shadow.
- **QNF-1 (Observer declaration):** Every relation is bound to an explicit observer.
- **QNF-2 (Measurement discipline):** Reads declare their mode (non-destructive, snapshot, collapsing, aggregate, or privacy quotient).
- **QNF-3 (Operator typing):** Updates declare algebraic class (commutative, idempotent, invertible, destructive, etc.).
- **QNF-4 (Boundary accountability):** Every commit emits an explicit boundary $\partial t = S_j - S_i$.
- **QNF-5 (Conflict certification):** Concurrent transformations emit one of the five certified outcomes.
- **QNF-6 (Classical determinacy at commit):** Committed OLTP state is classically readable under its declared observer.
- **QNF-7 (Finite replayability):** All states, boundaries, and checks remain finite and deterministically replayable.

**SimplexDB Reference Sketch & Worked Example:** The chain complex acts as the storage substrate ($C^0$ states, $C^1$ edge log replacing traditional WAL, $C^2$ conflict witnesses), boundary emissions serve as native CDC, and aggregates execute as cochain evaluations. For `SELECT customer_id, SUM(amount) FROM Orders WHERE status = 'paid' GROUP BY customer_id`, the steps are: (1) observe `Orders` under snapshot observer $O_t$, (2) apply projection $P_{\text{status}=\text{'paid'}}$, (3) quotient by `customer_id`, (4) evaluate the `amount` cochain on each class, and (5) return the classical relation.

---

## 2. Certified CDC Repair (`SmplCache`) and Native Masked CDC Engine

### 2.1 Why Traditional CDC Breaks Cache Maintenance

Conventional CDC emits table-level row changes without certifying whether the payload contains enough evidence to repair derived views or caches. If a partial CDC payload updates `orders.status` to `'paid'` without carrying `customer_id` and `amount`, an incremental cache updater must either guess, drop data, or fall back to a full view refresh.

`SmplCache` reframes view maintenance as a **boundary-evidence intersection** check:
1. **Shape decomposition:** Extract the view's predicate (`status = 'paid'`), group key (`customer_id`), and aggregate (`SUM(amount)`).
2. **Evidence intersection:** Compare `Available evidence` in the CDC event against `Required evidence` (`{customer_id, amount, status, status_old}`).
3. **Obstruction decision:**
   - **Event A (incomplete CDC payload `{order_id, status, status_old}`):** Projection onto the shape boundary is partial; emit a certified `invalidate` decision naming the missing fields (`missing_evidence_for_repair`).
   - **Event B (complete `OLD`/`NEW` payload `{order_id: 200, customer_id: 12, amount: 75, status: 'pending' -> 'paid'}`):** Evidence satisfies the view's repair dependencies; emit a certified `repair` decision and apply the delta (`+75` to the `'paid'` aggregate for `customer_id = 12`).

*(Corrections applied relative to the legacy `sql_server_vs_smpl_cache.md` draft: (1) `CREATE MATERIALIZED VIEW` is PostgreSQL syntax rather than T-SQL indexed-view syntax, so the Postgres demo and SQL Server comparison are kept distinct; (2) the earlier draft erroneously mentioned subtracting `75` from a `'pending'` group in `revenue_by_customer_paid`, whereas that view filters `WHERE status = 'paid'` and therefore contains no `'pending'` group—only the `'paid'` group for `customer_id = 12` increases by `75`.)*

### 2.2 Native Masked CDC Transition Kernel (`PgCache`-Adjacent Wedge)

Rather than caching SQL results behind an external PostgreSQL logical-replication stream (as in proxy caches such as PgCache), the proposed in-memory state kernel makes typed transitions the primary write path so CDC is emitted natively:

- **Core Components:**
  - `StateStore`: `(table_id, key) -> latest StateId -> immutable row blob`
  - `EdgeLog`: `EdgeId -> (source, target, op, timestamp)`
  - `BoundaryBus`: changed columns, before/after hashes, policy-masked payloads
  - `AggregateStore`: live `SUM`/`COUNT`/`MIN`/`MAX`/`GROUP BY` projections
  - `PolicyEngine`: row predicates, column masks, tenant filters, role-bound streams
- **Optimistic Write Path:** Read snapshot → compare `source StateId` → if current, append `Edge`, advance pointer, emit masked `BoundaryEvent`, and update dependent aggregates; otherwise emit a `ConflictWitness`.
- **Policy-Masked CDC Event Shape:** Events carry `lsn`, `table`, `key`, `op`, `source_hash`, `target_hash`, `changed`, masked `before`/`after` maps (e.g., `"amount": "[MASKED]"`), `tenant`, `policy`, and a `proof` block (`boundary`, `schema_version`). Coexistence with existing Postgres deployments is supported by ingesting Postgres logical replication as an adapter rather than requiring Postgres as the core substrate.

### 2.3 Six Hard Engineering Requirements

1. **Non-cosmetic masking:** Bind subscriber identity to policy, apply masks prior to serialization, and never leak unmasked fields into subscriber logs or replay streams.
2. **Explicit aggregate dependencies:** Track input table, filter predicate, group key, measure expression, and affected columns per aggregate so boundary deltas know when to add or subtract contributions.
3. **Versioned CDC schemas:** Stamp every event with `schema_version`, `policy_version`, and `decoder_version`.
4. **Day-one multi-tenant isolation:** Make `tenant_id` part of the state key or mandatory row metadata.
5. **Memory accounting:** Track bytes per state, edge, index, and aggregate alongside retention and GC policies.
6. **Deterministic replay:** Edge-log replay must reproduce identical states and aggregates.

---

## 3. DBA Structural Diagnostics (Plan Cache, Deadlocks, Spinlocks)

`sql_server_vs_smpl_cache.md` proposes a topological auditing CLI (`smpl-audit`) targeting SQL Server execution plans (`sys.dm_exec_query_plan`), deadlock XML graphs, and spinlock DMVs (`sys.dm_os_spinlock_stats`):

### 3.1 Six Plan-Cache Structural Defect Classes

| Class | Operator-Tree Signature | Common Causes | Remediation Direction |
| --- | --- | --- | --- |
| **A. Missing Predicate Boundary** | `Filter` above `Table Scan`/`Index Scan` without `Seek Keys` | Implicit type conversion, function on column, parameter mismatch, cross-column `OR`, nullable `NOT IN` | Align column/parameter types; computed/indexed columns; rewrite `OR` carefully as disjoint `UNION ALL` (e.g., `WHERE a = @x UNION ALL SELECT ... WHERE b = @y AND (a <> @x OR a IS NULL)` rather than the buggy `AND @x IS NULL` rewrite in the legacy draft) or `UNION` |
| **B. Late Filter Collapse** | Selective `Filter` above high-row `Hash Join`, `Merge Join`, or `Sort` | Views/CTEs joining before filtering; ORM outer wrappers | Push filter inside derived table/CTE or use filtered navigation |
| **C. Join Topology Inversion** | `Hash Join` build rows > probe rows, or large outer `Nested Loops` | Stale stats, parameter sniffing, table variables, multi-statement TVFs | `UPDATE STATISTICS ... WITH FULLSCAN`, `OPTION(RECOMPILE)` / `OPTIMIZE FOR UNKNOWN`, `#temp_table`, inline TVFs |
| **D. Group Key Over-Specificity** | `GROUP BY` / `PARTITION BY` includes an already-unique key | `SELECT *` with `GROUP BY`, ORM over-grouping | Aggregate on minimal key before joining dimension columns, or use `MAX(dim)` |
| **E. Memory Grant Mis-estimation** | `MemoryGrant` mismatched vs. actual row size; `SortSpill`/`MemoryGrantWarning` | Atypical first-run parameter sniffing, missing order index, parallelism skew | `OPTION(RECOMPILE)`, Resource Governor caps, covering index matching `ORDER BY`, `OPTION(MAXDOP 1)` for skewed small sets |
| **F. Spool / Worktable Proliferation** | `Table`/`Index`/`Row Count Spool` inside `Nested Loops` | Correlated `MAX`/`TOP 1` subqueries, self-updating tables, Halloween protection | Window functions (`OVER (PARTITION BY ...)`), pre-aggregated CTEs/derived tables |

### 3.2 Deadlock Wait Graphs and Spinlock DMV Snapshots

- **Deadlock XML Decomposition:** Parse process/resource/edge XML into a bipartite wait graph $G = (P, R, E)$ ($P \to R$ waiting, $R \to P$ holding) and report minimal cycles (classic lock-order inversion) paired with affected SQL buffers and fixes (standardized access order, `READ_COMMITTED_SNAPSHOT`, or pre-ordered app locks).
- **Spinlock Snapshot Audit:** Compute deltas over `sys.dm_os_spinlock_stats` (`LOCK_HASH`, `SOS_SCHEDULER`, etc.) against hardware baselines to surface hidden CPU contention (e.g., enabling RCSI, fixing partition lock escalation, connection pooling, or batching). *(Note: unlike the "no thresholds / no heuristics" rhetoric in the legacy draft, spinlock collision/backoff flags rely on baseline thresholds and plan classes encode standard structural heuristics.)*

---

## 4. Workload Intelligence and Security Drift Detection

`nf_q01_draft_v0002.md` §13 combines query-shape telemetry with masked CDC:

- **Normalized Shapes vs. Raw SQL:** Separate SQL strings and literals from normalized AST/operator DAGs (`QueryShape`, `PlanTrace`, `Recommendation`), capturing structural hashes, table/column tags, cardinalities, latency, CDC footprint, and security flags without storing customer row data.
- **Security-by-Shape Anomaly Detection:** Detect shape drift when a normal parameterized shape (`Filter(uid = Param)`) mutates into a tautology (`OR(Eq(uid, Literal), Eq(Literal, Literal))`), comment truncation, `UNION` exfiltration, unexpected cross-join, or sensitive-column projection.
- **Three-Layer Optimizer Architecture:**
  1. *Layer 1 (Deterministic Rules):* Unsafe-shape blocking, obvious rewrites, missing-index patterns.
  2. *Layer 2 (Adaptive Feedback):* Actual vs. estimated cardinality correction, hot-path selection.
  3. *Layer 3 (Optional LLM Advisor):* Explains deterministic recommendations, generates candidate rewrites/migrations, and summarizes workload patterns—**never** placed in the hot execution path, mask enforcement, or commit-correctness authority.
- **Privacy Modes:** Mode 0 (local-only, default), Mode 1 (opt-in anonymous shape hashes and bucketed metrics with no identifiers/literals/table names), and Mode 2 (federated summaries).
- **Security + CDC Synergy:** Identify over-privileged CDC subscribers (receiving unused sensitive fields), suggest aggregate-over-masked-bucket substitutions, and enforce tenant predicates on sensitive query shapes.

---

## 5. Shape-Native Storage and Local-First Topological Data Plane

### 5.1 Storage Organized Around Observer Shapes (`nf_q01_draft_v0002.md` §14)

*"State is canonical. Shape is physical. Policy is observer-bound. Boundary keeps it fresh."*

Rather than forcing one privileged clustered-index page order, canonical state lives in immutable $C^0$ records, $C^1$ edge logs, and $C^2$ conflict witnesses while physical storage maintains adaptive `ShapeSegment` projections chosen per `PhysicalEncoding` (`HashLookup`, `SortedVector`, `ArrowColumnar`, `RoaringBitmap`, `AggregateMap`, `InvertedIndex`, `JsonPathTrie`, `RawComplexScan`).

Six mechanisms are required for shape-native execution:
1. **Shape normalization** (parameterizing literals).
2. **Shape equivalence** (canonicalizing symmetric syntax like `a = 'x'` vs. `'x' = a`).
3. **Dependency extraction** (binding each segment to its triggering write columns).
4. **Maintenance cost model** (`saved_read_cost * read_freq` vs. `boundary_update_cost * write_freq + memory`).
5. **Pre-execution security check** (`AllowedShape`, `MaskedColumns`, `MaxCardinality`, `RequiredPredicate`, `ForbiddenOperators`).
6. **Deterministic fallback** (scanning the base complex when no fresh segment exists).

### 5.2 Local-First Topological Data Plane (`simplexd` / `topod.service`, §15)

To eliminate repeated serialization and network hops across separate Redis, Debezium, Kafka, materialized-view, and masking services on a single operational node, `nf_q01_draft_v0002.md` §15 proposes a local OS-adjacent service (`simplexd`) exposing embedded APIs, Unix domain sockets, shared-memory CDC rings (`BoundaryChannel`), and optional TCP/gRPC/Postgres-wire gateways for remote clients.

- **Physical & OS Integration:** Schedule hot hash/aggregate/masked-ring segments onto NUMA-local L3 memory (`io_uring` + NVMe for append-only edge segments and periodic `c0_states`/`shape_segments`/`aggregate_segments` snapshots, with deterministic replay recovery).
- **Four-Phase Rollout:** Phase 1 (single-binary Linux `systemd` service) → Phase 2 (sidecar / container / VM appliance image) → Phase 3 (`io_uring` / eBPF / huge pages / NUMA pinning / zero-copy IPC) → Phase 4 (optional minimal Data OS distro).

---

## 6. ATPU Accelerator Architecture and AutoPDB-to-Simplex Kernel Bridge

### 6.1 ATPU (Algebraic / AutoP Topological Processing Unit, §16)

Recognizing that general CPUs, memory buses, and fault arbitration remain physically necessary, the ATPU concept treats the general CPU as the **control-plane coordinator** (DDL, compiler, rare fallback SQL, admin UI, optional LLM advisor, network protocols) while offloading hot boundary propagation, shape routing, masking, cochain folds, and conflict checks to a domain-specific dataflow accelerator.

- **Reconciled Instruction Sketches:** Two instruction lists appear in the legacy drafts:
  - *14-op conceptual ATPU set / 11-variant Rust `AtpuOp` enum (`nf_q01_draft_v0002.md`):* `AttachCell`/`AttachState`, `AttachEdge`, `EmitBoundary`, `ProjectObserver`, `ApplyMask`, `FoldCochain`/`UpdateAggregate`, `RouteShape`/`MatchShape`/`LoadShape`, `CheckConflict`, `CheckCommutation`, `ComputeBoundary`, `ComputeCoboundary`, `ComputeBetti`, `UpdateShapeSegment`, `StreamCDC`/`EmitCdc`, `Snapshot`.
  - *9-op certificate-returning VM set (`simplex_systems_v000.md`):* `AttachState`, `AttachEdge`, `ComputeBoundary -> BoundaryCert`, `RouteBoundary -> RouteCert`, `ApplyMask`, `UpdateAggregate -> ExactRepair | Obstruction`, `CheckCommutation -> Commutes | Noncommutes(witness)`, `EmitCdc -> DurableBoundaryEvent`, `Snapshot`.
- **Scoped Role of Betti / Homology Checks:** Homology and Betti computations are reserved for structural diagnostics (wait cycles, conflict classes, unfilled merge squares, dependency holes), not routine row lookups.
- **Five-Phase Engineering Path:** (1) Software kernel → (2) Topological OS service → (3) Shape/AutoP compiler → (4) FPGA/GPU simulation backend → (5) PCIe/CXL chiplet. First deliverable: `simplex-vm`, a software ATPU VM.
- **Qualitative Cost-Collapse Hypothesis:** Potential latency reductions come from removing serialized cross-process hops ($T_{\text{db}} + T_{\text{wal}} + T_{\text{cdc}} + T_{\text{broker}} + T_{\text{cache}} + T_{\text{olap}} + T_{\text{security}} + T_{\text{network}}$) in favor of a single local boundary pass ($T_\partial + T_{\text{shape}} + T_{\text{mask}} + T_{\text{cochain}} + T_{\text{persist}}$) on live operational workloads rather than cold petabyte batch analytics. Quantitative speedups remain unmeasured.

### 6.2 Bridge from Historical `AutoPDB` to `simplex_core` (§17)

Reviewing the earlier Rust prototype (`autopdb.rs` over `CategoryGraph` with Postgres/SQLite durability, 4 covering indexes, a composition cache, and `CategoricalOptimizer`), `nf_q01_draft_v0002.md` §17 identifies the clean separation of persistence adapters as its durable strength, and its reliance on SQL as the source of truth as its main limitation.

The recommended refactoring splits into four crates:
1. **`catcore`:** Pure dependency-free `CategoryGraph`, `ObjectId`, `MorphismId`, `CompositionEdge`, `PathSearch`, `GapReport` (no PyO3 or SQL).
2. **`simplex_core`:** In-memory transition kernel (`StateStore`, `EdgeStore`, `LatestIndex`, `BoundaryBus`, `AggregateCatalog`, `PolicyCatalog`) across 10 focused modules (`state.rs`, `edge.rs`, `boundary.rs`, `kernel.rs`, `policy.rs`, `cdc.rs`, `aggregate.rs`, `replay.rs`, `conflict.rs`, `tests.rs`) plus an `examples/inventory_cdc.rs` demo (insert → reserve → masked CDC → live count aggregate → conflicting reservation witness → restart and replay).
3. **`shape_core`:** `QueryShape`, `OperatorDag`, `BoundaryDependencySet`, `ShapeSegment`, `BoundaryClock`.
4. **`simplex_vm`:** Software ATPU instruction executor.

---

## Artifact Summary

- **What it supports:** An integrated set of engineering and algebraic design proposals unifying observer-relative finite database complexes (`NF Q.01` / `QNF-0..7`), evidence-certified cache repair vs. invalidation (`SmplCache`), native policy-masked CDC, DBA query-plan/deadlock/spinlock diagnostics, shape-native storage, a local-first topological data service (`simplexd`), and a modular Rust migration path from `AutoPDB` to `simplex_core` and `simplex-vm`.
- **What it does not support:** Actual quantum computing or Hilbert-space physics, unproved algebraic equivalences presented as established theorems, empirical performance or cost-savings claims (no benchmarks exist here), or claims that SQL plan/spinlock heuristics operate without thresholds or baseline rules.
- **Narrowest defensible claim:** Modeling database rows as 0-cells, writes as boundary-emitting 1-cells, and conflicts as 2-cells provides a coherent design schema for deciding whether a CDC event carries sufficient evidence to repair a maintained projection in place or must emit a typed invalidation/conflict witness.
- **Next test needed:** Implement the minimal `simplex_core` in-memory kernel (`state`, `edge`, `boundary`, `aggregate`, `policy`, `replay`, and `conflict` witness detection) with the `inventory_cdc` demo and verify deterministic edge-log replay and masked CDC emission against a reference SQLite/Postgres baseline.
