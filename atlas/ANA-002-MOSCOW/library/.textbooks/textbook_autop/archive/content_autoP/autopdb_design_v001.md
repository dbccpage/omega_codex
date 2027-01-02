--- yaml
title: autopdb_design_v001
file_name: autopdb_design_v001.md
file_location: ~/anomalon_kernel/docs/autop/content_autoP/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 8ff8e4bfc955309d9f71fffe4b56e76a93d1bd9c54d12a292f71323de9f6ba30
version: 2
---

# AutoPDB: In-Memory Categorical Object Store

Data is a Topos, not tables. AutoPDB is not a database. It is an in-memory
categorical object store that boots from enriched JSONL, operates entirely in
RAM, and vaporizes on process death. There is no SQL parser. There is no
heuristic query optimizer. There are no B-trees, no WAL, no transaction log.
Queries are direct Rust method calls exposed to Python via PyO3. Structure is
preserved, not flattened.

---

## 1. The Fallacy of the Relational Model

The relational model forces all data into flat tables. This destroys the
structural information that makes data meaningful. A SQL query optimizer needs
500K+ lines of code because it must reconstruct -- through heuristic search --
the very structure that was destroyed by flattening.

AutoPDB does not flatten. Objects are typed (Product, Coproduct, Exponential,
Functor). Morphisms are indexed arrows with source, target, kind, and quality
score. Query planning is not a search problem because the category structure
carries the plan:

- **Functor = structure-preserving map.** A functor from the data category to
  the output category carries its own query plan for free.
- **Pairing adjunction Delta dashv (x).** The diagonal functor Delta : C -> CxC
  has as its right adjoint the product functor. This collapses the dynamic
  programming of join ordering into a single catamorphism.
- **Composition = pipeline.** If f: A -> B and g: B -> C exist, then g . f: A -> C
  is a composable pipeline with quality Q(g.f) = SBE(f) x SBE(g).

---

## 2. Architecture

AutoPDB is Thanatos-compliant: RAM only, process death = data death.

```
Cold Storage (disk)                    Hot Store (RAM only)
---------------------                  ----------------------
lambda_registry.jsonl  --boot-->  AutoPDB {
.registry/types.yml    <--dump--    objects: HashMap<String, CatObject>,
.registry/arrows.yml   <--dump--    morphisms: Vec<RegistryEntry>,
                                    adj_out: HashMap<String, Vec<usize>>,
                                    adj_in: HashMap<String, Vec<usize>>,
                                    domain_index: HashMap<String, Vec<usize>>,
                                    name_index: HashMap<String, usize>,
                                    compositions: Option<Vec<CompositionEdge>>,
                                    version: u64,
                                  }

                                  Process killed -> RAM freed
```

| Property          | Value                                      |
|-------------------|--------------------------------------------|
| Implementation    | Rust, 930 LOC, 6 tests                     |
| Storage           | RAM only (no persistence, no mmap, no WAL) |
| Query interface   | Direct PyO3 method calls, NOT SQL          |
| Boot source       | Enriched JSONL (`lambda_registry.jsonl`)   |
| Export            | YAML (types.yml, arrows.yml, compositions.yml) + JSONL |
| Destruction       | `vaporize()` -- explicit RAM release       |

Source: `omega_core/src/catkit/autopdb.rs` (930 LOC)

---

## 3. Type Universe

Every object in AutoPDB is a `CatObject` with a name, kind, and optional
components. The `ObjectKind` enum classifies objects into 10 categorical
concepts:

```rust
pub enum ObjectKind {
    Unit,         // Terminal object / void return
    Primitive,    // Base types: int, float, str
    Product,      // A x B x C -- tuple, dataclass fields
    Coproduct,    // A + B -- enum variants, union types
    Exponential,  // B^A -- Callable[[A], B], closures
    Maybe,        // Maybe a -- Optional[T], T | None
    Result,       // Result<T, E> -- Ok(T) | Err(E)
    Subobject,    // Omega -- bool return = characteristic function
    Functor,      // F(a) -- List[T], Set[T], generic containers
    FunctorVar,   // Type variable in a generic -- T in Generic[T]
}
```

The mapping from Python patterns to categorical objects:

| Python Pattern        | ObjectKind     | Categorical Meaning    |
|-----------------------|----------------|------------------------|
| Function def          | (morphism)     | Morphism               |
| Return type           | target         | Codomain               |
| Parameter types       | source         | Domain (product)       |
| Tuple                 | Product        | Product                |
| Enum                  | Coproduct      | Coproduct              |
| Generic type param    | FunctorVar     | Functor variable       |
| Closure / lambda      | Exponential    | Exponential object     |
| bool return           | Subobject      | Subobject classifier   |
| Result<T,E>           | Result         | Coproduct with error   |
| Optional[T]           | Maybe          | Maybe monad            |

Source: `omega_core/src/catkit/python_bridge.rs:40-72` (CatObject, ObjectKind)

---

## 4. Morphism Storage

Morphisms are the arrows of the category. Each is stored as a `RegistryEntry`
wrapping a `MorphismMeta`:

### MorphismMeta

```rust
pub struct MorphismMeta {
    pub id: String,           // unique identifier
    pub name: String,         // human-readable name
    pub source: String,       // domain (source type)
    pub target: String,       // codomain (target type)
    pub kind: MorphismKind,   // Prompt | Agent | Skill | MetaSkill | Pipeline | Identity | Iso
    pub depth: u32,           // 0 = atomic, N = composed from N atomics
    pub content_hash: Option<String>,  // SHA-256 of content
}
```

Source: `omega_core/src/catkit/morphism.rs:73-89`

### RegistryEntry

```rust
pub struct RegistryEntry {
    pub meta: MorphismMeta,
    pub sbe_score: f64,       // SBE quality score (0.0-1.0)
    pub domain: String,       // domain tag ("quantum_mechanics", "education", ...)
    pub imports: Vec<String>, // detected Python imports
    pub file_path: String,    // source file path
    pub code_len: usize,      // code length in characters
    pub created_at: String,   // ISO-8601 timestamp
    pub iteration_count: u32, // Diamond Press iterations
    pub tags: Vec<String>,    // cross-cutting tags
    pub invariant_profile: Vec<PhysicalInvariant>,  // physics invariants
}
```

Source: `omega_core/src/catkit/registry.rs:68-103`

### Four Indexes

AutoPDB maintains 4 indexes for O(1) lookup:

| Index          | Key              | Value             | Complexity |
|----------------|------------------|-------------------|------------|
| `adj_out`      | source type      | morphism indices  | O(1)       |
| `adj_in`       | target type      | morphism indices  | O(1)       |
| `domain_index` | domain tag       | morphism indices  | O(1)       |
| `name_index`   | morphism name    | single index      | O(1)       |

All indexes are updated on every `register()` call.

Source: `omega_core/src/catkit/autopdb.rs:48-66`

---

## 5. Query Model

Queries are direct PyO3 method calls. There is no query language, no parser,
no optimizer. The category structure IS the query plan.

### Core Queries (O(1) via indexes)

| Method                | Signature                          | What it returns                   |
|-----------------------|------------------------------------|-----------------------------------|
| `by_source(s)`        | `&str -> &[usize]`                | All outgoing morphisms from type s |
| `by_target(t)`        | `&str -> &[usize]`                | All incoming morphisms to type t   |
| `by_domain(d)`        | `&str -> &[usize]`                | All morphisms in domain d          |
| `by_name(n)`          | `&str -> Option<&RegistryEntry>`  | Single morphism by name            |

### Composition Queries

| Method                          | Complexity | What it returns                          |
|---------------------------------|------------|------------------------------------------|
| `composable_pairs()`           | O(M*fan_out), cached | All (f,g) where cod(f) == dom(g) |
| `find_path(source, target, N)` | O(BFS)     | All simple paths up to depth N           |

The composition cache (`compositions: Option<Vec<CompositionEdge>>`) is
lazily computed on first access and invalidated on any `register()` call.

### Gap Detection

| Method         | Complexity    | What it returns                              |
|----------------|---------------|----------------------------------------------|
| `find_gaps()`  | O(\|objects\|^2) | All (s,t) pairs with no direct arrow      |

Each gap includes:
- `composable_via`: intermediate types where s->mid and mid->t exist
- `priority`: `sqrt((|adj_out[s]| + 1) * (|adj_in[t]| + 1))`

Source: `omega_core/src/catkit/autopdb.rs:275-458`

### PyO3 Methods (11 total)

| Python method         | Rust method        | Purpose                        |
|-----------------------|--------------------|--------------------------------|
| `py_boot(path)`       | `AutoPDB::boot`    | Boot from enriched JSONL       |
| `py_report()`         | `report()`         | Human-readable summary         |
| `py_type_universe()`  | `type_universe()`  | All type names                 |
| `py_composable_pairs()` | `composable_pairs()` | All composable (s,t,Q) tuples |
| `py_find_gaps()`      | `find_gaps()`      | All gaps as (s,t,priority)     |
| `py_export_yaml(dir)` | `export_yaml()`    | Dump to types/arrows/comps YAML |
| `py_export_jsonl(path)` | `export_jsonl()` | Dump to enriched JSONL         |
| `py_object_count()`   | `object_count()`   | Number of objects              |
| `py_morphism_count()` | `morphism_count()`  | Number of morphisms            |
| `py_find_path(s,t,N)` | `find_path()`      | BFS path-finding               |
| `py_vaporize()`       | clears all fields  | Explicit RAM destruction       |

Source: `omega_core/src/catkit/autopdb.rs:683-759`

---

## 6. Composition Algorithm

When two morphisms f: A -> B and g: B -> C exist, they can compose to
g . f: A -> C. The composition quality is multiplicative:

```
Q(g . f) = SBE(f) * SBE(g)
```

The `composable_pairs()` method iterates all morphisms f, looks up
`adj_out[f.target]` to find all g where dom(g) == cod(f), and emits a
`CompositionEdge`:

```rust
pub struct CompositionEdge {
    pub f_idx: usize,           // index of first morphism
    pub g_idx: usize,           // index of second morphism
    pub source: String,         // dom(f)
    pub target: String,         // cod(g)
    pub estimated_quality: f64, // SBE(f) * SBE(g)
}
```

Edges are sorted by descending quality. The result is cached in
`compositions: Option<Vec<CompositionEdge>>` and invalidated on any
`register()` call (setting it to `None`).

Source: `omega_core/src/catkit/autopdb.rs:322-349`,
`omega_core/src/catkit/registry.rs:162-175`

---

## 7. Gap Detection

Gap detection answers: "What arrows are missing in this category?"

For every pair (s, t) in the type universe where s != t:
1. If a direct arrow s -> t already exists, skip
2. Otherwise, check if any intermediate type `mid` exists such that
   both s -> mid and mid -> t have arrows
3. Compute priority = `sqrt((|adj_out[s]| + 1) * (|adj_in[t]| + 1))`
4. Report the gap with its `composable_via` intermediates and priority

```rust
pub struct GapReport {
    pub source: String,
    pub target: String,
    pub composable_via: Vec<String>,  // intermediate types
    pub priority: f64,                // geometric mean of connectivity
}
```

Gaps are sorted by descending priority. The highest-priority gaps represent
the most structurally impactful missing arrows: types that are well-connected
(many outgoing/incoming morphisms) but have no direct link.

Source: `omega_core/src/catkit/autopdb.rs:408-458`,
`omega_core/src/catkit/registry.rs:183-193`

---

## 8. Boot Sequence

AutoPDB boots from a single JSONL file. Each line is a JSON object
representing one lambda registry entry.

### Path A: Enriched Format

Entries with a `morphisms` array are parsed per-morphism:

```json
{
  "id": "lambda_042",
  "name": "bayesian_update",
  "domain": "inference",
  "source_file": "engines/bayesian.py",
  "sbe_score": 0.95,
  "code_lines": 150,
  "tags": ["bayesian", "probability"],
  "morphisms": [
    {"fn_name": "update_prior", "dom": "Prior", "cod": "Posterior", "dom_kind": "primitive", "cod_kind": "primitive"},
    {"fn_name": "evidence_weight", "dom": "Evidence", "cod": "LogOdds", "dom_kind": "primitive", "cod_kind": "primitive"}
  ],
  "objects": [
    {"name": "Prior", "kind": "Primitive"},
    {"name": "Posterior", "kind": "Primitive"}
  ]
}
```

Each morphism in the array is registered separately with its own typed
source and target. Objects are registered in the type universe.

### Path B: Legacy Flat Format

Entries without a `morphisms` array fall back to a single Problem -> Solution
arrow:

```json
{"id": "lambda_001", "name": "solve_ode", "domain": "physics", ...}
```

This creates: `ensure_object("Problem")`, `ensure_object("Solution")`,
`register(MorphismMeta { source: "Problem", target: "Solution", ... })`.

### Boot Data

Source: `.intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl`

Source: `omega_core/src/catkit/autopdb.rs:130-224`

---

## 9. Relational Topos: How SQL Operations Become Categorical

The following table maps standard SQL operations to their categorical
equivalents. Each mapping eliminates heuristic optimization by making the
structure explicit.

| SQL Operation         | Categorical Equivalent                     | Why it's better                                      |
|-----------------------|--------------------------------------------|------------------------------------------------------|
| SELECT/WHERE          | Pullback via subobject classifier Omega     | The characteristic morphism chi: X -> Omega IS the filter |
| JOIN                  | Fiber product (categorical pullback)       | Join ordering = diagram shape, not DP search         |
| GROUP BY              | Left Kan extension along partition functor | Aggregation = extending local data to global summary |
| UNION/INTERSECT/EXCEPT| Boolean algebra of subobjects              | Set operations = lattice operations on Omega         |
| DIVISION              | Right adjoint to Cartesian product functor | "For all" quantification = right adjoint              |
| 6NF                   | Terminal object in decomposition lattice   | Lossless decomposition = universal property          |

### SELECT/WHERE as Pullback

In a topos, every subset A of X is classified by a characteristic morphism
chi_A : X -> Omega. SELECT WHERE condition = computing chi and pulling back
along `true : 1 -> Omega`. The subobject classifier makes filtering a
single morphism composition, not a scan.

### JOIN as Fiber Product

A JOIN of tables R and S over a shared key K is the categorical pullback:

```
R x_K S ---> S
  |          |
  v          v
  R -------> K
```

The pullback IS the join. No hash tables, no sort-merge. The categorical
structure dictates the only correct result.

### GROUP BY as Left Kan Extension

Given a partitioning functor p: C -> D (mapping rows to groups) and a data
functor F: C -> Set, the aggregation is the left Kan extension Lan_p(F): D -> Set.
The colimit formula computes the aggregate for each group.

Bounty references: 604 (Cartesian product/division), 606 (pullback = fiber product),
607 (Omega = subobject classifier), 613 (division as right adjoint),
618 (6NF as terminal object), 650 (Kan extension GROUP BY)

Source: `anomalon_kernel/docs/research/bounties/results/BOUNTY_604_RESULT.md`,
`BOUNTY_606_RESULT.md`, `BOUNTY_607_RESULT.md`, `BOUNTY_613_RESULT.md`,
`BOUNTY_618_RESULT.md`, `BOUNTY_650_RESULT.md`

---

## 10. The catkit Foundation

AutoPDB is backed by the `catkit` crate: 56 public modules implementing
category theory primitives in Rust.

### Core Modules

| Module                     | Purpose                                          |
|----------------------------|--------------------------------------------------|
| `adjunction`               | Adjunction trait, AdjunctionMonad, FreeForgetAdj  |
| `anomalon`                 | OmegaVerdict (6-valued Heyting), IAnomalon trait  |
| `autopdb`                  | In-memory categorical object store (this document)|
| `category`                 | Category trait and composition laws               |
| `category_laws`            | Category law verification (identity, associativity)|
| `codensity`                | Codensity monad (Ran_K K)                         |
| `functor`                  | Functor trait and laws                            |
| `heyting`                  | Heyting algebra (lattice without excluded middle) |
| `monad`                    | Monad trait and laws                              |
| `monoid`                   | Monoid trait and free monoid                      |
| `morphism`                 | MorphismMeta, MorphismKind, Grade trait           |
| `morphism_dsl`             | DSL for constructing morphism pipelines           |
| `morphism_registry`        | Concurrent registry with Arc<Mutex>               |
| `presheaf`                 | Presheaf, Sieve, SubobjectClassifier              |
| `profunctor`               | Profunctor trait (contravariant + covariant)      |
| `python_bridge`            | CatObject, ObjectKind, Python <-> Rust bridge     |
| `registry`                 | LambdaRegistry, RegistryEntry, CompositionEdge    |
| `topos`                    | Topos trait (category + Omega + pullbacks)        |
| `yoneda`                   | Yoneda embedding and lemma                        |

### Homological Modules

| Module                     | Purpose                                          |
|----------------------------|--------------------------------------------------|
| `a_infinity`               | A-infinity algebra operations                    |
| `infinity_groupoid`        | Infinity-groupoid construction                   |
| `sheafification`           | Grothendieck plus-construction (PSh -> Sh)       |
| `stalks`                   | Etale topology and stalks                        |
| `comparison`               | Comparison lemma (site independence)             |

### Graded / Fermionic Modules

| Module                     | Purpose                                          |
|----------------------------|--------------------------------------------------|
| `grassmann`                | Grassmann algebra (theta^2 = 0)                  |
| `fermionic`                | Fermionic operations                             |
| `fermionic_complex`        | Z_2-graded fermionic chain complex               |
| `sign_tracker`             | Sign tracking for fermionic composition          |
| `weighted_complex`         | Weighted fermionic complex (chi_weighted = Z_free)|

### Gauge / BV-BRST Modules

| Module                     | Purpose                                          |
|----------------------------|--------------------------------------------------|
| `bv_algebra`               | BV algebra for Yang-Mills descent                |
| `descent`                  | Descent data and conditions                      |
| `gauge_operad`             | Gauge-colored operads                            |
| `descent_bridge`           | Operadic topos -> OmegaVerdict functor           |

### Infrastructure Modules

| Module                     | Purpose                                          |
|----------------------------|--------------------------------------------------|
| `agent_functor`            | Agent as Functor architecture                    |
| `agent_parser`             | Agent definition parser                          |
| `causal_set`               | Quantum causal graph / base space                |
| `dsl_gen`                  | DSL generation via free functors                 |
| `grothendieck`             | Grothendieck construction                        |
| `hilbert_space`            | Hilbert space operations                         |
| `internal_logic`           | Topos forcing and independence                   |
| `lean4_bridge`             | Lean 4 bridge integration                        |
| `manifest`                 | Module manifest for self-introspection           |
| `semantic_sheaf`           | Semantic sheaf for sovereign sign problem         |
| `single_obstruction`       | Single obstruction theory implementation         |
| `substrate`                | Substrate architecture for self-transcendence    |
| `zx`                       | ZW-calculus diagrammatic reasoning               |

Source: `omega_core/src/catkit/mod.rs` (56 `pub mod` declarations)

---

## 11. OmegaVerdict Integration

AutoPDB does not currently use OmegaVerdict for stored morphisms. The verdict
system exists in the compiler pipeline (AutoP Phase 3) and in the IAnomalon
trait, but AutoPDB stores morphisms as RegistryEntry values without computing
a topological verdict on the stored category.

However, the composition quality bound `Q(g.f) = SBE(f) * SBE(g)` acts as
an approximate quality gate: composed pipelines degrade multiplicatively,
ensuring that low-quality morphisms produce low-quality compositions.

The OmegaVerdict enum and its Heyting algebra operations are documented in
the AutoP design document. Key reference:

Source: `omega_core/src/catkit/anomalon.rs:221-349`

---

## 12. Gap Analysis

### Not Built

| Gap                                         | Impact                                              |
|---------------------------------------------|-----------------------------------------------------|
| No H^1/H^2 boundary checking on stored data | AutoPDB stores morphisms without topological audit  |
| No persistence layer                        | Intentional (Thanatos compliance), but limits scale |
| No distributed mode                         | Single-process RAM only                             |
| No schema evolution tracking                | Type universe is append-only; no migration history  |
| No composition verification                 | Q = SBE(f)*SBE(g) is heuristic, not proven         |
| No auto-enrichment pipeline                 | Legacy JSONL entries become Problem->Solution stubs |
| Bounty 598/599 results exist but are theory | Schema evolution + adaptive Kan theorems, not code  |

### What IS Built

| Capability                | Status  | Evidence                                          |
|---------------------------|---------|---------------------------------------------------|
| Boot from enriched JSONL  | Working | `autopdb.rs:130-224`, 6 passing tests             |
| O(1) queries by source/target/domain/name | Working | 4 index structures, tested                |
| Composable pairs (cached) | Working | `autopdb.rs:322-349`, invalidated on mutation     |
| BFS path-finding          | Working | `autopdb.rs:353-383`, tested with 3-hop chains    |
| Gap detection             | Working | `autopdb.rs:408-458`, priority-sorted             |
| YAML + JSONL export       | Working | `autopdb.rs:465-563`                              |
| PyO3 bridge (11 methods)  | Working | `autopdb.rs:683-759`                              |
| Explicit vaporize         | Working | `autopdb.rs:570-572` (consumes self)              |
| 10-variant type universe  | Working | `python_bridge.rs:51-72`                          |
| Categorical SQL mappings  | Theory  | 6 bounty results (604, 606, 607, 613, 618, 650)  |
