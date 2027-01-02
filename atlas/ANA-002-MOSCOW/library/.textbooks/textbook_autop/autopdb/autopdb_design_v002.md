--- yaml
title: autopdb_design_v002
file_name: autopdb_design_v002.md
file_location: ~/anomalon_kernel/docs/autop/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 53cc032c191ffb0e602bf7a10f332e8c28b0ed96b8674bd5489e31469b22463a
version: 2
---

# AutoPDB v2: Enterprise Categorical Object Store

The v001 AutoPDB was a RAM-only toy: no persistence, no concurrency, no
tenancy, no failover. "Process death = data death" is acceptable for a
prototype. It is unacceptable for production infrastructure.

This document specifies the enterprise architecture. The existing PyO3 API
is preserved. The internal implementation is replaced in 7 phases.

---

## 1. What v001 Got Right

| Capability | Status | Keep? |
|-----------|--------|-------|
| Categorical type universe (CatObject, ObjectKind) | Working | Yes |
| 4-index query model (adj_out, adj_in, domain, name) | Working | Yes |
| Composable pairs with quality bound | Working | Yes |
| BFS path-finding | Working | Yes |
| Gap detection with priority scoring | Working | Yes |
| PyO3 bridge (11 methods) | Working | Yes |
| YAML + JSONL export | Working | Yes |

Source: `omega_core/src/catkit/autopdb.rs` (930 LOC, 6 tests)

---

## 2. What v001 Got Wrong (10-Point Baseline Failures)

| # | Requirement | v001 Status | v2 Phase |
|---|------------|-------------|----------|
| 1 | **Persistence** | None. RAM only. | P1: WAL + snapshots |
| 2 | **Multi-tenancy** | None. Single global store. | P3: per-tenant isolation |
| 3 | **Pessimistic concurrency** | None. Single-threaded. | P2: single-writer MVCC |
| 4 | **Command logging** | None. No audit trail. | P1: WAL with CRC32 |
| 5 | **Horizontal scaling** | None. Single process. | P4: domain-based sharding |
| 6 | **Failover** | None. Crash = total loss. | P5: watchdog + recovery |
| 7 | **PQ crypto readiness** | None. No encryption. | P6: crypto-agile core |
| 8 | **Backpressure** | None. Unbounded growth. | P5: adaptive rate limiting |
| 9 | **Cross-shard composition** | N/A (no shards). | P4: read-only scatter-gather |
| 10 | **Infrastructure mandate** | "Process death = data death" | P5: defined RTO/RPO |

---

## 3. Architecture Overview

```
autopdb.rs (PyO3 facade — preserved)
    |
    v
catkit/store/mod.rs
    |
    +-- category_store.rs     [P0] Pure Rust core (no PyO3)
    +-- store_types.rs        [P0] TenantId, ShardId, StoreVersion newtypes
    |
    +-- wal.rs                [P1] Write-ahead log (length-prefixed, CRC32)
    +-- wal_entry.rs          [P1] Command log entries
    +-- snapshot.rs           [P1] Binary snapshots via bincode
    +-- recovery.rs           [P1] Snapshot + WAL replay
    +-- fsync_policy.rs       [P1] EveryWrite | Batched(n) | Periodic | None
    |
    +-- mvcc.rs               [P2] VersionedStore: Arc<Snapshot> atomic publish
    +-- snapshot_store.rs     [P2] Immutable snapshot (frozen indexes)
    +-- writer.rs             [P2] Single-writer event loop (bounded channel)
    +-- reader.rs             [P2] Lock-free Arc<Snapshot> reads
    +-- command.rs            [P2] StoreCommand enum + CommandResult
    |
    +-- tenant.rs             [P3] TenantConfig, per-tenant VersionedStore
    +-- tenant_router.rs      [P3] Routes ops to correct tenant
    +-- quota.rs              [P3] Hard memory caps, OOM-before-overcommit
    +-- tenant_registry.rs    [P3] CRUD for tenants
    |
    +-- shard.rs              [P4] Wraps VersionedStore with shard metadata
    +-- shard_router.rs       [P4] Domain-based or consistent-hash routing
    +-- shard_topology.rs     [P4] Shard map, rebalance metadata
    +-- cross_shard.rs        [P4] Read-only scatter-gather queries
    |
    +-- health.rs             [P5] Heartbeat, liveness/readiness probes
    +-- watchdog.rs           [P5] Writer crash detection + recovery trigger
    +-- recovery_manager.rs   [P5] Snapshot + WAL replay orchestration
    +-- metrics.rs            [P5] Op counts, latencies, memory, WAL size
    +-- backpressure.rs       [P5] Adaptive rate limiting per shard
    |
    +-- crypto.rs             [P6] CryptoProvider trait, AES-GCM provider
    +-- key_manager.rs        [P6] Per-tenant key derivation via HKDF
    +-- encrypted_wal.rs      [P6] Per-entry WAL encryption
    |
    +-- tests.rs              [P0] Migrated + new unit tests
```

**Key decision:** `CategoryStore` is NOT `#[pyclass]`. Only `AutoPDB` carries
PyO3 bindings. This separation is permanent.

---

## 4. Phase 0: Foundation Extraction

**Goal:** Extract categorical content into a standalone `CategoryStore` struct.
Zero behavior change.

### New Files

- `catkit/store/mod.rs` — submodule root
- `catkit/store/category_store.rs` (~500 LOC) — pure Rust struct, no PyO3;
  owns objects, morphisms, 4 indexes, composition cache
- `catkit/store/store_types.rs` (~80 LOC) — `TenantId`, `ShardId`,
  `StoreVersion` newtypes
- `catkit/store/tests.rs` (~300 LOC) — migrated + new unit tests

### Modified Files

- `catkit/autopdb.rs` — becomes thin PyO3 facade delegating to `CategoryStore`
- `catkit/mod.rs` — add `pub mod store;`

### Verification

All 6 existing tests pass through the facade. `cargo test --lib catkit`

---

## 5. Phase 1: WAL and Durability

**Goal:** Non-negotiable command logging.

### New Files

- `catkit/store/wal.rs` (~600 LOC) — WAL writer/reader, length-prefixed
  CRC32-checksummed bincode records
- `catkit/store/wal_entry.rs` (~200 LOC) — `RegisterObject`,
  `RegisterMorphism`, `InvalidateCompositions`, `Snapshot`
- `catkit/store/snapshot.rs` (~400 LOC) — binary snapshot via bincode
- `catkit/store/recovery.rs` (~250 LOC) — load snapshot + replay WAL
- `catkit/store/fsync_policy.rs` (~50 LOC) — policy enum

### FsyncPolicy Decision Matrix

| Policy | Data Loss Window | Use Case |
|--------|-----------------|----------|
| `EveryWrite` | 0 ops | "Bank mode" — no best-effort durability |
| `Batched(32)` | up to 32 ops | Default |
| `Periodic(1s)` | up to 1s | High throughput |
| `None` | everything since snapshot | Dev/testing |

### WAL Record Format

```
+----------+----------+------------------+---------+
| len: u32 | crc: u32 | payload: [u8]    | pad     |
+----------+----------+------------------+---------+
```

Each record is length-prefixed and CRC32-checksummed. Truncated writes are
detected by CRC mismatch and discarded during recovery. Bit flips are
detected the same way.

### Modified Files

- `category_store.rs` — mutations take optional `&mut WalWriter`
- `autopdb.rs` — new: `py_enable_wal`, `py_snapshot`, `py_boot_from_wal`
- `Cargo.toml` — add `bincode`, `crc32fast`

### Verification

proptest fuzzing for WAL corruption (truncated writes, bit flips).
Crash-replay-compare property test.

### New Dependencies

| Crate | Version | Purpose |
|-------|---------|---------|
| `bincode` | 1.x | Binary serialization for WAL/snapshots |
| `crc32fast` | 1.x | CRC32 checksums for WAL records |

---

## 6. Phase 2: Concurrency — Single-Writer MVCC

**Goal:** Pessimistic single-writer, lock-free snapshot readers.

### Architecture

```
Writer Thread                    Reader Threads (N)
  |                                |
  +-- &mut CategoryStore           +-- Arc<CategoryStoreSnapshot>
  |   (exclusive mutation)         |   (immutable, lock-free)
  |                                |
  +-- bounded channel <---------+  +-- arc_swap::ArcSwap<Snapshot>
      (StoreCommand)            |       (atomic load on read)
                                |
                publish --------+
```

### New Files

- `catkit/store/mvcc.rs` (~400 LOC) — `VersionedStore`:
  `Arc<CategoryStoreSnapshot>` with atomic publish
- `catkit/store/snapshot_store.rs` (~200 LOC) — immutable snapshot
  (frozen indexes + Arc'd morphism vec)
- `catkit/store/writer.rs` (~500 LOC) — single-writer event loop via
  bounded channel
- `catkit/store/reader.rs` (~150 LOC) — acquires `Arc<Snapshot>` for
  lock-free reads
- `catkit/store/command.rs` (~100 LOC) — `StoreCommand` enum +
  `CommandResult`

### Modified Files

- `autopdb.rs` — internal field: `CategoryStore` -> `VersionedStore`;
  reads use snapshot, writes send commands

### New Dependencies

| Crate | Version | Purpose |
|-------|---------|---------|
| `arc-swap` | 1.x | Atomic `Arc<Snapshot>` publish/load |
| `crossbeam-channel` | 0.5 | Bounded command channel |

### Never List Compliance

- No global locks: single writer owns `&mut`, readers get immutable `Arc<Snapshot>`
- No shared mutable caches: composition cache frozen per snapshot
- Backpressure via bounded channel capacity

### Risk: HIGH

Most architecturally impactful phase. MVCC correctness is critical.

---

## 7. Phase 3: Multi-Tenancy

**Goal:** Hard tenant isolation.

### Architecture

```
TenantRouter
  |
  +-- tenant_a: VersionedStore
  +-- tenant_b: VersionedStore
  +-- tenant_c: VersionedStore
  ...
```

Each tenant gets its own `VersionedStore` with independent:
- Object store
- Morphism store
- Indexes
- Composition cache
- WAL (if enabled)
- Memory quota

### New Files

- `catkit/store/tenant.rs` (~300 LOC) — `TenantConfig`, `TenantState`,
  per-tenant `VersionedStore`
- `catkit/store/tenant_router.rs` (~250 LOC) — routes ops to correct tenant
- `catkit/store/quota.rs` (~200 LOC) — hard memory caps,
  OOM-before-overcommit
- `catkit/store/tenant_registry.rs` (~200 LOC) — CRUD for tenants

### Modified Files

- `writer.rs` — quota check before mutation, reject with `QuotaExceeded`
- `autopdb.rs` — new: `py_boot_multi_tenant`, `py_create_tenant`,
  `py_use_tenant`, `py_list_tenants`

### Backward Compatibility

Single-tenant API creates an implicit "default" tenant. Multi-tenant is
additive. All existing PyO3 methods work without modification.

### Never List

No silent memory overcommit. Every `register()` checks
`allocated_bytes + entry_size <= quota`. Violation returns `QuotaExceeded`,
never silently drops data.

---

## 8. Phase 4: Sharding

**Goal:** Horizontal scale.

### Sharding Strategies

| Strategy | Routing | Composition Locality | Use Case |
|----------|---------|---------------------|----------|
| Domain-based (default) | `domain` field | High (same-domain morphisms colocated) | Most workloads |
| Consistent-hash | hash(source_type) | Medium | Uniform distribution |

### Composition Constraint

| Scope | Algorithm | Complexity |
|-------|-----------|------------|
| Intra-shard | Unchanged (adj_out lookup) | O(N_shard * fan_out_shard) |
| Cross-shard | Read-only scatter-gather over boundary types | O(B^2) |

**Never List:** No cross-shard synchronous mutation. Scatter-gather is
read-only. Writes are always shard-local.

### New Files

- `catkit/store/shard.rs` (~200 LOC) — wraps `VersionedStore` with shard metadata
- `catkit/store/shard_router.rs` (~300 LOC) — domain-based or consistent-hash routing
- `catkit/store/shard_topology.rs` (~200 LOC) — shard map, rebalance metadata
- `catkit/store/cross_shard.rs` (~400 LOC) — read-only scatter-gather

---

## 9. Phase 5: Resilience and Failover

**Goal:** Answer the Infrastructure Mandate.

### Failover Matrix

| Scenario | Failover Time | Data Loss |
|----------|--------------|-----------|
| Shard crash, `EveryWrite` fsync | 0ms readers + 50-500ms writer recovery | 0 ops |
| Shard crash, `Batched(32)` | 0ms readers + 50-500ms writer | up to 32 ops |
| Full process crash | 500ms-5s (parallel snapshot+WAL per shard) | per fsync policy |

**Key insight:** Readers hold `Arc<Snapshot>` -- completely unaffected by
writer crash. Recovery only needs to restore the writer.

### New Files

- `catkit/store/health.rs` (~150 LOC) — heartbeat, liveness/readiness probes
- `catkit/store/watchdog.rs` (~200 LOC) — writer crash detection + recovery
- `catkit/store/recovery_manager.rs` (~300 LOC) — snapshot + WAL replay
  orchestration
- `catkit/store/metrics.rs` (~200 LOC) — op counts, latencies, memory,
  WAL size
- `catkit/store/backpressure.rs` (~150 LOC) — adaptive rate limiting per shard

---

## 10. Phase 6: Post-Quantum Crypto Roadmap

**Goal:** Crypto-agile core, PQ at boundaries.

### Architecture

```
CryptoProvider (trait)
  |
  +-- AesGcmProvider (current: AES-256-GCM)
  +-- PqProvider (future: ML-KEM / ML-DSA when replication added)

KeyManager
  |
  +-- per-tenant HKDF key derivation
  +-- key rotation (re-encrypt on rotate)

EncryptedWal
  |
  +-- wraps WalWriter with per-entry encryption
```

### New Files

- `catkit/store/crypto.rs` (~300 LOC) — `CryptoProvider` trait, `AesGcmProvider`
- `catkit/store/key_manager.rs` (~250 LOC) — per-tenant key derivation via HKDF
- `catkit/store/encrypted_wal.rs` (~200 LOC) — per-entry WAL encryption

### New Dependencies

| Crate | Version | Purpose |
|-------|---------|---------|
| `aes-gcm` | 0.10 | Authenticated encryption |
| `hkdf` | 0.12 | Key derivation |
| `sha2` | 0.10 | Hash function for HKDF |

### PQ KEX Deferred

AutoPDB is currently single-process (no network protocol). mTLS slot
reserved for when replication protocol is added.

---

## 11. Phase 7: Polish and Benchmarks

### Performance Targets

| Metric | Target | Measurement |
|--------|--------|-------------|
| Read throughput | >500K reads/sec/shard | Criterion benchmark |
| Write throughput | >50K writes/sec/shard | Criterion benchmark |
| Recovery time | <5s for 1M morphisms | snapshot + WAL replay |
| Memory overhead | <2x raw data size | per-shard measurement |

### Deliverables

- Criterion benchmarks for all performance targets
- PyO3 API stabilization, deprecation markers for v1 methods
- Migration guide: single-tenant to multi-tenant
- Target: ~150+ tests across all phases

---

## 12. Never List Compliance Matrix

| Never List Item | Phase | Mechanism |
|-----------------|-------|-----------|
| No global locks | P2 | Single-writer + Arc<Snapshot> readers |
| No cross-shard sync composition | P4 | Read-only scatter-gather only |
| No shared mutable caches | P2 | Composition cache frozen per snapshot |
| No silent memory overcommit | P3 | Hard quota with QuotaExceeded error |
| No best-effort durability in bank mode | P1 | FsyncPolicy::EveryWrite + CRC |

---

## 13. Backward Compatibility

### Preserved PyO3 API (v1 methods)

| Method | Behavior Change |
|--------|----------------|
| `py_boot(path)` | Unchanged — boots into default tenant |
| `py_report()` | Unchanged |
| `py_type_universe()` | Unchanged |
| `py_composable_pairs()` | Unchanged |
| `py_find_gaps()` | Unchanged |
| `py_export_yaml(dir)` | Unchanged |
| `py_export_jsonl(path)` | Unchanged |
| `py_object_count()` | Unchanged |
| `py_morphism_count()` | Unchanged |
| `py_find_path(s,t,N)` | Unchanged |
| `py_vaporize()` | Unchanged (clears default tenant) |

### New PyO3 API (v2 methods)

| Method | Phase | Purpose |
|--------|-------|---------|
| `py_enable_wal(path, policy)` | P1 | Enable WAL with fsync policy |
| `py_snapshot(path)` | P1 | Write binary snapshot |
| `py_boot_from_wal(wal_path, snap_path)` | P1 | Recovery boot |
| `py_boot_multi_tenant(config)` | P3 | Multi-tenant boot |
| `py_create_tenant(id, quota_mb)` | P3 | Create tenant |
| `py_use_tenant(id)` | P3 | Switch active tenant |
| `py_list_tenants()` | P3 | List all tenants |

---

## 14. Build and Test

All Rust builds on pot server (35.209.222.168):

```bash
ssh 35.209.222.168
cd anomalon_kernel/omega_core
cargo test --lib catkit::store   # AutoPDB enterprise tests
cargo test --lib catkit::autopdb # Existing AutoPDB tests (backward compat)
cargo test                       # Full suite
```

---

## 15. Module Summary

| Phase | Files | Est. LOC | Risk |
|-------|-------|----------|------|
| P0: Foundation | 4 | ~880 | Low |
| P1: WAL | 5 | ~1,500 | Medium |
| P2: MVCC | 5 | ~1,350 | **High** |
| P3: Tenancy | 4 | ~950 | Medium |
| P4: Sharding | 4 | ~1,100 | Medium |
| P5: Resilience | 5 | ~1,000 | Medium |
| P6: Crypto | 3 | ~750 | Low |
| P7: Polish | 2 | ~400 | Low |
| **Total** | **32** | **~7,930** | |

---

## 16. Gap Analysis

### What v001 Built (Preserved)

- Categorical type universe with 10-variant ObjectKind
- 4-index O(1) query model
- Composable pairs with multiplicative quality bound
- BFS path-finding with cycle avoidance
- Gap detection with geometric mean priority
- PyO3 bridge (11 methods)
- YAML + JSONL export
- Explicit vaporize

### What v2 Adds

- Write-ahead log with CRC32 integrity
- Binary snapshots via bincode
- Crash recovery (snapshot + WAL replay)
- Configurable fsync policy (EveryWrite through None)
- Single-writer MVCC with lock-free readers
- Hard tenant isolation with memory quotas
- Domain-based sharding with cross-shard scatter-gather
- Watchdog, health probes, metrics
- Adaptive backpressure per shard
- Crypto-agile encryption (AES-GCM, PQ-ready)
- Per-tenant key derivation via HKDF

### What v2 Does NOT Add

| Excluded | Reason |
|----------|--------|
| SQL query language | Categorical queries are direct method calls. SQL would add complexity without value. |
| Replication protocol | Single-process for now. Sharding provides scale within the process. |
| ML-KEM / ML-DSA | No network protocol yet. Slot reserved for when replication is added. |
| Auto-enrichment pipeline | Separate concern. JSONL enrichment belongs in the Python pipeline. |

---

## 17. Changelog from v001

| Area | v001 | v2 |
|------|------|-----|
| Persistence | None ("Thanatos-compliant") | WAL + snapshots (Phase 1) |
| Concurrency | Single-threaded | Single-writer MVCC (Phase 2) |
| Tenancy | Global store | Per-tenant isolation (Phase 3) |
| Scale | Single HashMap | Domain-based sharding (Phase 4) |
| Failover | "Process death = data death" | Defined RTO/RPO (Phase 5) |
| Crypto | None | AES-GCM + PQ-ready (Phase 6) |
| Storage model | RAM only | RAM + WAL + snapshots |
| Architecture | Monolithic pyclass | PyO3 facade + pure Rust core |
