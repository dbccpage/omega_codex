--- yaml
title: index
file_name: index.md
file_location: ~/anomalon_kernel/docs/autop/autopdb/textbook/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: c9cbbe6f15d2e51a8ef0e070b6c8dc59db5347b8904bbb4b47e5c631211fd34b
version: 1
---
# AutoPDB Textbook -- Categorical Object Store in AutoP

This directory contains four `.atp` chapters that formally specify the AutoPDB
categorical object store using AutoP syntax. Each chapter builds on the previous,
progressing from foundational type registration through enterprise concurrency.

## Prerequisites

- Familiarity with AutoP syntax (see `anomalon_kernel/docs/autop/textbook/`)
- Understanding of the parser ordering constraints (`parser_constraints.md`)
- Reading the AutoPDB design document (`autopdb_design_v002.md`)

## Chapter Index

| Chapter | File | Topic | Primitives Used | Prerequisites |
|---------|------|-------|-----------------|---------------|
| Ch 1 | `ch01_foundations.atp` | Categorical Object Store Foundations | manifold, category, sheaf, morphism, proof | None |
| Ch 2 | `ch02_composition.atp` | Composition and Path-Finding | manifold, category, morphism, functor, proof | Ch 1 |
| Ch 3 | `ch03_persistence.atp` | WAL and Durability | manifold, sheaf, category, morphism, proof | Ch 1, Ch 2 |
| Ch 4 | `ch04_concurrency.atp` | MVCC and Multi-Tenancy | manifold, sheaf, category, morphism, functor, proof | Ch 1, Ch 2, Ch 3 |

## Chapter Summaries

### Chapter 1: Categorical Object Store Foundations

Introduces the core data model. CatObject registration with ObjectKind variants
forms the type universe. Morphisms between objects carry quality bounds.
The 4-index query model (adj_out, adj_in, domain, name) is specified as
morphisms over the index sheaf.

### Chapter 2: Composition and Path-Finding

Formalizes composable pairs with multiplicative quality propagation. BFS
path-finding with cycle avoidance is modeled as a functor from the object
graph to path sequences. Gap detection with geometric-mean priority scoring
identifies missing morphisms.

### Chapter 3: WAL and Durability

Specifies the write-ahead log as a sheaf of command entries. Snapshot and
recovery are modeled as morphisms between store states. The FsyncPolicy
decision matrix is encoded as a category with four policy objects.

### Chapter 4: MVCC and Multi-Tenancy

Formalizes single-writer MVCC as a manifold where the writer holds exclusive
mutation rights and readers acquire lock-free snapshots. Tenant isolation
is modeled as a sheaf of per-tenant stores with quota enforcement.

## Design Reference

The AutoPDB architecture is specified in:
- `autopdb_design_v002.md` -- 7-phase enterprise architecture
- `autopdb_language_specification.md` -- Auto-PDB query language outline
- `operations.md` -- operation catalogue

## Notation

These chapters use `--` style comments (consistent with the Tier 1-4 textbook)
and `//` style comments (consistent with the L021+ textbook). Both are valid
AutoP comment syntax.
