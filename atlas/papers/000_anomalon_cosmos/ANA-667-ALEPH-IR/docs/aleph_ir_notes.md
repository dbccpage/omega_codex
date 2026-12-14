# Aleph IR notes

AuthorityEffect: None.

This file is the one successor of [ir_0.md](#source-ir-0), [ir_1.md](#source-ir-1), [ir_2.md](#source-ir-2), [ideas.md](#source-ideas), and [MUSE-IR-005.md](#source-muse-ir-005). Each source is a labeled section below. The wording is kept, except the ir_2 execution-prompt link, which points at the MUSE-IR-005 section of this file. `ideas_v001.md`, `ideas_prompts.md`, `ideas_review_plan.md`, and `MUSE_IR_005_oracle.py` stay separate.

A filename inside a labeled section is the preserved wording of that source. It is not a separate file.

## Current contract

Source of these overrides: `_ow/new 11.md`, the review of PR #1294 and of the ideas_v001 proposal. The overrides govern the checks in `fm/aleph_ir/aleph_ir/distinction_contract.py`. They do not rewrite the labeled sections.

- A conflicting successor or a conflicting report is kept as an obstruction. It is not chosen by the smaller digest or the larger report id. Digest-order selection is rejected.
- Syntax, occurrence, and judgment stay distinct. `bvar 0` under a `Nat` binder and `bvar 0` under a `Bool` binder share one syntax identity and are two judgments.
- A constant gold label in one class is not a rediscovery score. That list is degenerate and unscored.
- The ~180,000-file harvest, the custom JSON parser, and MDL as a governor stay deferred.
- The pasted crate in the ideas section records that `cargo test` was not executed. That notice stays. This consolidation does not compile that crate.

## Experiments A–D

The four experiments are stated in the MUSE-IR-005 section. These headings name them.

### Experiment A

Known results. Recover the LLR append obstruction and the marked-partition theorem.

### Experiment B

A guided transfer into arithmetic, including `hadamard_not_descends`.

### Experiment C

Unscripted discovery on a frozen selection procedure.

### Experiment D

Try to break the one rule, starting from a constant readout and only total endomaps.

## Construction rule

The rule under test, from the ir_2 note and from MUSE-IR-005:

> Keep exactly the distinctions that some permitted continuation can expose.

## Disposition of `_ow/one.md`

Source: `_ow/one.md`, read as a research note. This section records which of its ideas fit the Aleph IR program. Each claim below has one status word. A finite check is FINITELY CHECKED.

### Governing sentence

The note's governing sentence is kept:

> Lift when compelled. Forget when permitted.

A forget is permitted only when every admitted continuation still agrees. No lift is performed when no witness compels one. The checks live in `fm/aleph_ir/aleph_ir/lift_forget.py`. Status: FINITELY CHECKED.

### Five fiber outcomes

For one report, the preimage under a forget-map is exactly one of these five outcomes.

| Fiber | Consequence | Status |
| --- | --- | --- |
| Empty | Lift obstructed | FINITELY CHECKED |
| Singleton | Unique lift | FINITELY CHECKED |
| Multiple elements | Selection required. The elements and the obstruction both remain, and no winner is selected | FINITELY CHECKED |
| Multiple equivalent elements | Unique modulo an admitted equivalence. The elements are retained | FINITELY CHECKED |
| Unknown | Insufficient evidence. This is not an empty fiber, and it does not select an element | FINITELY CHECKED |

### Fixed carrier

Partition refinement on a fixed carrier splits or merges classes already in that carrier. It does not create an object that was not in the carrier.

- One demand whose witness separates two elements of the carrier is discharged by refinement. The old report remains a coarser reading of the new classes. Status: FINITELY CHECKED.
- One demand whose required value is absent from the carrier needs a new carrier or a new operation. The old partition is not split in order to invent that value. Status: FINITELY CHECKED.

### Five-candidate ranking

The note ranks lift and forget, then obstruction and descent, composition and coherence, context and transport, and witness and distinction. That order is a research conjecture. Status: CONJECTURED.

### Not established here

- The suspicion that lift and forget, governed by witnessed obstruction, generate obstruction and descent, composition and coherence, and context and transport. Status: OPEN.
- The construction analogies (quotient, group, vector space, covering space, fiber bundle, homology, cohomology, type theory, probability, quantum mechanics, abstract interpretation, and compiler IR) are analogies. They are not equivalences. Status: OPEN.
- The \(S^0\)–\(S^6\) table. The note calls that table not a derivation. Status: OPEN.
- A reconstruction of algebra, types, categories, topology, or logic from lift and forget. Status: OPEN.
- The five names WITNESS, FORGET, LIFT, COMPOSE, and COMPARE. They are not implemented as a language, and none is claimed eliminated. Status: OPEN.

Literature pointers in the note are not fetched and are not vendored.

<a id="source-ir-0"></a>

## Source: ir_0

The text in this section is the note formerly stored under `docs/` as its own file. Wording below is unchanged.

**Yes. I would build a detector that discovers mathematical structure through the laws that characterize it.**

I inspected [aleph_llr](https://github.com/dbccpage/omega_codex/tree/main/experiments/anomalon/aleph_llr), the Aleph Discovery modules, and the Math collection. I also built and tested a working prototype.

## 1. Pilot results

Using the repository's pinned Lean 4.33.0 compiler:

| Measurement | Result |
|---|---:|
| Aleph files compiled | 32 |
| Math files compiled | 7 |
| Declarations inspected | 2,415 |
| Candidate normal-form laws | 42 |
| Cross-corpus definition pairs | 29 |
| Definitionally equal pairs proved by Lean | 12 |
| Additional logical equivalence proved | 1 |
| Separating counterexample proved | 1 |
| Unresolved | 15 |

**Seven of the twelve definitionally equal pairs had different expression trees.** A detector relying exclusively on structural fingerprints would have missed them.

## 2. An actual discovery

Consider the Math declaration `ReportFiberDescent.ConstantOnFibers`.

The detector found four interesting Aleph counterparts.

| Aleph declaration | Verified relationship |
|---|---|
| `InstitutionalReasoning.FiberConstant` | Definitionally equal |
| `Anomalon.Reports.FibreConstant` | Definitionally equal |
| `InstitutionalReasoning.Recoverable` | Logically equivalent |
| `Anomalon.Reports.Factors` | Separated by counterexample |

All four relationships were checked in Lean.

This is precisely the distinction we have been investigating through Woland. Identical types can conceal different mathematical commitments.

## 3. The proposed detector

I would organize it into six layers.

| Layer | Responsibility |
|---|---|
| IR-0 | Source identity, ownership, imports and provenance |
| IR-1 | Elaborated Lean expressions with normalized binder names |
| IR-2 | Operations, dependencies and parameter relationships |
| IR-3 | Discovery of characteristic mathematical laws |
| IR-4 | Equivalence, obstruction and transformation testing |
| IR-5 | Lean-certified relationships and counterexamples |

The detector should recognize at least these mathematical signatures.

| Structure | Characteristic law |
|---|---|
| Classification | \(N(x)=N(y)\iff E(x,y)\) |
| Idempotence | \(N(N(x))=N(x)\) |
| Reconstruction | \(D(N(x))=x\) |
| Readout preservation | \(p(N(x))=p(x)\) |
| Transformation adequacy | \(N(x)=N(y)\Rightarrow N(Tx)=N(Ty)\) |
| Composition | \(N(x\star y)=N(x)\odot N(y)\) |

Each signature generates a search for existing implementations, proofs, countermodels and missing obligations.

## 4. The deeper connection to Aleph

Your repository already contains much of the mathematical foundation.

- [TransformationDescent.lean](https://github.com/dbccpage/omega_codex/blob/main/fm/lean/Aleph/Discovery/TransformationDescent.lean)
- [ObservationalAdequacy.lean](https://github.com/dbccpage/omega_codex/blob/main/fm/lean/Aleph/Discovery/ObservationalAdequacy.lean)
- [PartitionAppendObstruction.lean](https://github.com/dbccpage/omega_codex/blob/main/fm/lean/Aleph/Discovery/PartitionAppendObstruction.lean)

The detector itself can operate according to your two rules.

1. Remove an obstruction using existing mathematical structure.
2. When the current representation is demonstrably insufficient, construct a refinement that preserves the required distinctions.

The central question becomes:

> **What is the smallest representation of a mathematical construction that remains adequate under every permitted subsequent operation?**

That gives us a mathematically meaningful criterion for compression, discovery and reuse across the entire corpus.

## Deliverables

- Aleph_IR_NF.md[Aleph_IR_NF.md](sandbox:/workspace/scratch/1ba3334a6991/pilot/Aleph_IR_NF.md) — architecture, mathematical specification, findings and scaling plan.
- AlephPilot.zip[AlephPilot.zip](sandbox:/workspace/scratch/1ba3334a6991/pilot/AlephPilot.zip) — working Lean extractor, detector, proof generator, counterexamples and verification receipts.

The pilot is reproducible. The full approximately 190,000-file census remains unperformed. No repository changes were made.

**My recommendation is to retain LLR as a verified component and build the broader mathematical discovery engine around it.**

<a id="source-ir-1"></a>

## Source: ir_1

The text in this section is the note formerly stored under `docs/` as its own file. Wording below is unchanged.

# IR 1

I do not disagree. In fact, I think you have identified a substantially more interesting objective than building a better mathematical intermediate representation.

You are proposing that **the mathematics passing through the IR should determine how the IR itself develops.**

There is an important distinction between three levels of technology:

| Level | Capability |
|---|---|
| 1 | Recognize previously defined normal forms. |
| 2 | Discover previously unrecognized normal forms in existing mathematics. |
| 3 | Determine which normal forms need to exist because the current representation cannot support a required mathematical operation. |

I think the third is computationally achievable within explicitly defined mathematical domains. More importantly, Aleph already contains some of the machinery necessary to attempt it.

## 1. Let obstruction determine representation

Consider a mathematical presentation \(X\) and a proposed compressed representation:

\[
F:X\to R.
\]

Suppose the corpus contains an operation \(T:X\to X\).

We want to perform that operation directly within the compressed representation:

\[
\widehat T:R\to R.
\]

The required relationship is:

\[
F\circ T=\widehat T\circ F.
\]

But suppose Aleph discovers:

\[
F(a)=F(b)
\]

while:

\[
F(T(a))\ne F(T(b)).
\]

The representation is inadequate for that operation.

**The mathematics has just told the engine that it needs a more expressive representation.**

We did not have to anticipate the missing distinction when designing the IR. The obstruction exposed it.

The next question becomes whether the engine can construct the smallest refinement that removes this obstruction while preserving the compression already achieved.

That is very nearly your original construction discipline.

## 2. The mathematics can determine the equivalence

Suppose \(\mathcal T\) is a declared collection of available operations, closed under composition and containing the identity.

Define:

\[
a\sim_{\mathcal T}b
\iff
\forall T\in\mathcal T,\quad
F(T(a))=F(T(b)).
\]

Two objects are equivalent when no admitted sequence of operations can expose a difference between their reports.

This gives us:

\[
R_{\mathcal T}=X/{\sim_{\mathcal T}}.
\]

Under these conditions, this is the coarsest refinement of the original report equivalence that remains stable under the admitted operations.

In a finite, effectively presented system, this can be computed through successive partition refinement.

Now consider what happens when the engine encounters another operation:

\[
\mathcal T\longmapsto
\langle\mathcal T\cup\{T_{\mathrm{new}}\}\rangle.
\]

The existing normal form may survive.

Alternatively, the new operation may expose a distinction that was previously unnecessary.

The IR must then develop.

This does not automatically construct a canonical representative of every equivalence class. But it does something arguably more fundamental: **it determines what the equivalence classes must distinguish.**

## 3. You already possess a small example

Recall the partition representation of words:

\[
[7]\longmapsto[0],
\]

\[
[8]\longmapsto[0].
\]

The representation forgets literal identity and retains occurrence structure.

That works until we admit appending the literal \(7\):

\[
[7,7]\longmapsto[0,0],
\]

\[
[8,7]\longmapsto[0,1].
\]

Suddenly, information that was previously redundant becomes mathematically necessary.

The append operation exposes the inadequacy of the representation.

This is exactly the mechanism I would want operating across your 200,000-plus Lean files.

Not merely searching for similar definitions, but discovering **which distinctions become necessary when mathematics is composed with other mathematics.**

## 4. Where this could become considerably more powerful

Suppose the engine encounters thousands of declarations involving apparently unrelated mathematical objects.

It begins discovering that several of them share:

- The same laws of composition.
- The same reconstruction conditions.
- The same obstruction to descent.
- The same invariant under transformation.
- The same minimum requirements for lawful extension.

It proposes a common representation.

Subsequent mathematics either validates that representation or breaks it.

The failures provide evidence about what the next representation must contain.

The process becomes:

\[
\boxed{
\text{Represent}
\longrightarrow
\text{Test}
\longrightarrow
\text{Obstruction}
\longrightarrow
\text{Refinement}
\longrightarrow
\text{Compress}
}
\]

This is no longer merely a compiler optimization problem. It is a form of automated mathematical abstraction discovery.

And the IR becomes both the product and the instrument of that discovery.

## 5. Can you physically do this with your available resources?

I believe a meaningful implementation is feasible.

Two hundred thousand Lean files are not an inherently prohibitive corpus for programmatic indexing, dependency analysis, expression interning, structural comparison and incremental verification.

They are, however, prohibitive for indiscriminate semantic comparison.

Two hundred thousand files already yield approximately 20 billion unordered file pairs, before considering the individual mathematical declarations within them.

The architecture therefore matters more than the intelligence of any particular LLM.

| Component | Responsibility |
|---|---|
| Lean | Verify mathematical relationships |
| Persistent IR | Retain discovered mathematical structures |
| Deterministic algorithms | Index, compare, normalize and refine |
| Counterexample machinery | Expose inadequate representations |
| LLMs | Propose abstractions, mathematical bridges and candidate laws |
| Aleph construction calculus | Govern what can be retained, forgotten or introduced |

Grok's full reasoning capacity is particularly useful for discovering abstractions that deterministic algorithms have not yet learned to recognize.

But the discoveries should accumulate as reusable mathematics. You should not have to purchase the same reasoning twice.

## 6. Where I would disagree with a stronger claim

I would not claim that the system can automatically discover the globally optimal representation of all mathematics.

There are fundamental limitations:

- General mathematical equivalence is undecidable.
- Minimal representations are not necessarily unique.
- Finding optimal representations can be computationally intractable.
- Different mathematical tasks can require incompatible representations.
- A mathematical demand is not necessarily derivable from the structure currently admitted.

That last problem remains one of our earliest Woland questions.

Your corpus, however, supplies something valuable: **actual mathematical demands**.

Every theorem requiring an operation, preservation property, reconstruction or compatibility condition provides evidence about what a representation must support.

You need not solve the origin of the first demand to build a powerful system that learns from existing mathematical demands.

## 7. The deeper possibility

What interests me most is that your two research programmes may eventually converge.

You have been investigating the genesis of mathematical structure through obstruction removal and structural extension.

Simultaneously, you are building an IR intended to compress existing mathematics.

What happens if the IR develops through precisely the same construction rules?

\[
\begin{aligned}
&\text{An admitted representation exists.}\\
&\text{Mathematics exposes an obstruction.}\\
&\text{Existing structure cannot resolve it.}\\
&\text{The engine introduces additional structure.}\\
&\text{The new representation admits further mathematics.}
\end{aligned}
\]

Then the IR engine becomes an experimental implementation of the mathematical philosophy you have been developing.

Your borrowed mathematics becomes a test environment in which Aleph encounters requirements it did not explicitly anticipate.

**The significant achievement would not be compressing 200,000 Lean files into 20,000 files. It would be discovering that Aleph can determine, through mathematical obstruction, which abstractions it needs to construct next.**

I think that is a credible research objective. Whether those successive abstractions converge toward a substantially smaller mathematical foundation remains open.

But you now have a way to investigate that question experimentally, rather than merely argue for it philosophically.

<a id="source-ir-2"></a>

## Source: ir_2

The text in this section is the note formerly stored under `docs/` as its own file. Wording below is unchanged, except the execution-prompt link, which now points at the MUSE-IR-005 section of this file.

Jeremy, I would make this the next major Aleph campaign.

**[MUSE-IR-005.md](#source-muse-ir-005)** — the complete execution prompt for Grok.

I built it around one conjectured rule.

> **Keep exactly the distinctions that some permitted continuation can expose.**

Grok is instructed to attack that rule, simplify it, and investigate whether both obstruction removal and structure creation can be derived from it.

## The assignment

| Stage | Objective |
|---|---|
| 1 | Adversarially review and refactor Aleph IR. |
| 2 | Repair scalability, verification and evidence defects. |
| 3 | Inventory and progressively absorb the 180,000-plus Lean corpus. |
| 4 | Discover mathematical demands directly from declarations. |
| 5 | Generate new representations when existing ones fail. |
| 6 | Accumulate reusable, independently verified mathematical constructions. |
| 7 | Test the frozen engine against your next 20,000 files. |
| 8 | Determine what remains irreducible in the construction rule itself. |

## Something particularly interesting

While preparing this prompt, I found an example **inside Aleph's own implementation**.

Its inventory currently conflates these module names.

```lean
A.«B.C»
A.B.C
```

Both become `A.B.C`. Yet taking their parent produces different results.

I tested this as a five-state mathematical system using Aleph's existing quotient checker. It went from four equivalence classes to five when the parent operation was introduced.

**Aleph's mathematics can already explain why Aleph's own representation needs to change.**

I also reproduced a dependency-invalidation defect at 100,001 dependencies and incorporated its repair into the assignment.

## An independent experiment for Grok

I developed a further challenge using the integer Hadamard mixing mathematics already present in your repository. I independently checked all eleven modular systems from \(n=2\) through \(12\) against Aleph's quotient checker.

**MUSE_IR_005_oracle.py[MUSE_IR_005_oracle.py](sandbox:/mnt/data/MUSE_IR_005_oracle.py)** — keep this answer key separate until Grok commits its predictions. The finite checks passed. The general Lean proof remains part of Grok's assignment.

## The ultimate question

Your ambition belongs in the research programme. I have explicitly included it.

There is one particularly important obstruction to investigate. Given a constant observation and exclusively total operations, the proposed rule cannot generate the first observable distinction. Something must supply it, or a deeper rule must explain its emergence.

That takes us directly back to Woland, primitive difference, and the origin of demand.

**Can the same rule that determines which distinctions must survive also explain why there was a distinction in the first place?**

That is the question I would keep at the top of the entire programme.

<a id="source-ideas"></a>

## Source: ideas

The text in this section is the note formerly stored under `docs/` as its own file. Wording below is unchanged.

A CEGAR + Myhill–Nerode abstraction-discovery IR at 180,000-file scale succeeds only if **kernel ground truth**, **deterministic partition refinement**, and **untrusted escalation synthesis** sit behind hard trust boundaries. Below is the complete system architecture, Rust core data layout, exact integer MDL objective, and ablated Mathlib benchmark.

---

## 1. System Architecture (180,000-File Scale)

At ~180,000 Lean 4 source files (~15M–30M top-level constants; ~200M–400M subterms before deduplication), parsing raw `.lean` text fails immediately because surface syntax conceals universe levels, implicit coercions, and typeclass instances. The pipeline operates exclusively on elaborated kernel `Expr` DAGs across five isolated tiers:

| Tier | Component | Runtime / Storage | Role & Trust Boundary |
| --- | --- | --- | --- |
| **Tier 0** | **Kernel Harvester** | Compiled Lean 4 binary (`lake env lean --run`) sharded over the `import` DAG | Extracts elaborated kernel `Expr`, `ConstantInfo`, definitional unfolding edges, and tactic state transitions `(goal_before, op_id, goal_after)` into binary/JSONL shards. **Source of truth.** |
| **Tier 1** | **Merkle Structural Store** | Rust + `mmap` arenas + RocksDB (or Postgres `BYTEA` + GIN for commitment signatures) | Globally hash-conses de Bruijn–normalized `Expr` nodes via SHA-256. Collapses 300M raw subterms by ~10x–30x into ~15M–30M unique `NodeId`s. **Immutable.** |
| **Tier 2** | **Probe & Refiner Engine** | Rust (Rayon work-stealing, Valmari/Paige–Tarjan partition refiner) | Evaluates admitted operations $\mathcal{T}$ on quotient classes $Q_t$, executes $O(\vert{}E\vert{} \log \vert{}V\vert{})$ block splitting, and emits typed `ObstructionWitness` packets. **Deterministic authority.** |
| **Tier 3** | **Escalation Sandbox** | Isolated heuristic / symbolic / model proposer | Invoked *only* when Tier 2 emits an unsplitable obstruction (selection, $H^2$ composition, $K_3$ gluing). Proposes candidate E1–E4 escalations. **Zero authority** (`Certificate != Authority`). |
| **Tier 4** | **MDL Arbiter & Ledger** | Rust exact-integer scorer + append-only Merkle epoch log | Verifies Tier 3 candidates against Tier 2, evaluates exact bit-length delta $\Delta L$, enforces tie-break rules, and commits signed `EpochReceipt` snapshots. |

### The Core CEGAR + Myhill–Nerode Refinement Loop

1. **Harvest elaborated kernel graphs:** Topological import-DAG order; never parse raw surface syntax.
Run the Lean 4 harvester over `.olean` environments in dependency order. Canonicalize every `Expr` via de Bruijn indices and universe normalization, interning each unique node into Tier 1 with a 64-bit `NodeId` and 32-byte `Digest`. Emit operational probe traces `(src_node, op_id, dst_node)` and report labels `F(node) -> ReportId`.


2. **Initialize coarsest report partition:** Epoch 0 baseline: Q₀ = X / ker(F).
Group all interned `NodeId`s solely by their observable report `F(x)`. Every distinction invisible to `F` is initially forgotten. Build the compressed reverse-adjacency index `rev_edges[op_id][dst_node]` required for linearithmic splitting.


3. **Run deterministic Myhill–Nerode splitting:** O(|E| log |V|) Hopcroft / Valmari inner-law closure.
Maintain a worklist of splitter pairs `(ClassId, OpId)`. For each splitter `(C, T)`, pull `T⁻¹(C)` via the reverse index and split every existing class `B` where `0 < |B ∩ T⁻¹(C)| < |B|`. Each split corresponds to a witnessed collision pair `(a, b)` where `F(a) = F(b)` yet `T(a)` and `T(b)` land in different classes. Repeat until the worklist empties or a fixed step budget hits.


4. **Probe higher-order commitments and harvest obstructions:** Detects failures beyond single-step collisions.
Evaluate structural commitments over the stabilized quotient `Q_t`: surjectivity (`MissingImage`), homomorphic splitting (`CompositionDefect`), equivariance (`SelectionSymmetry`), and multi-constraint gluing (`JointGluingFailure`). Emit every failed diagram as a content-addressed `ObstructionWitness` packet.


5. **Synthesize and verify typed escalations:** Untrusted sandbox proposals verified deterministically by Tier 2.
For each unsplitable obstruction, Tier 3 proposes minimal candidate repairs across E1 (`BaseCover`), E2 (`FiberEnrich`), E3 (`CocycleWeaken`), or E4 (`CommitmentDrop`). Tier 2 replays the exact witness against each candidate in a copy-on-write partition overlay; any candidate failing deterministic verification is rejected immediately.


6. **Score via exact MDL arbiter and commit epoch:** Refuses non-compressing lifts and logs symmetry breaks explicitly.
Tier 4 computes exact integer bit-length $\Delta L$ across all verified candidates, picks the unique minimum under the deterministic lexicographic order, or emits `HardRefusal` if no authorized repair exists. Commit the new partition snapshot and append a SHA-256 `EpochReceipt` linking every newly minted normal form to its forcing witnesses.


---

## 2. Concrete Data Structures (Rust Core)

To process 180,000 Lean files on a single workstation (32–64 GB RAM, or sharded on 16 GB via `mmap`), the core uses dense integer indices, cache-aligned refinable partitions, immutable value objects, and zero floating-point arithmetic.

```rust
#![forbid(unsafe_code)]

use std::num::NonZeroU32;

/// Content-addressed handles (zero string allocation in hot loops).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct NodeId(pub u32);      // Supports up to 4.29B unique hash-consed subterms
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ClassId(pub u32);     // Quotient equivalence class ID
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct OpId(pub u32);        // Admitted transformation T ∈ 𝒯
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ReportId(pub u32);    // Observable output in R
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct Digest(pub [u8; 32]); // SHA-256 Merkle hash

/// Canonical de Bruijn kernel term stored in Tier 1 mmap arena.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum ExprNode {
    BVar(u32),
    Sort { univ_hash: Digest },
    Const { name_hash: Digest, univ_levels_hash: Digest },
    App { fn_node: NodeId, arg_node: NodeId },
    Lam { binder_type: NodeId, body: NodeId },
    ForallE { binder_type: NodeId, body: NodeId },
    LetE { ty: NodeId, value: NodeId, body: NodeId },
    LitInt(i128),
}

/// Valmari / Paige-Tarjan refinable partition (~16 bytes/node).
/// Splitting a subset of size k takes O(k) time independent of |X|.
pub struct PartitionTable {
    pub elems: Vec<NodeId>,          // Permutation of all nodes grouped contiguously by class
    pub loc: Vec<u32>,               // Inverse map: elems[loc[node.0]] == node
    pub class_of: Vec<ClassId>,      // Current ClassId for each NodeId
    pub first: Vec<u32>,             // Start offset in `elems` for ClassId
    pub past: Vec<u32>,              // Exclusive end offset in `elems` for ClassId
    pub mark_count: Vec<u32>,        // Scratch counter of marked elements per ClassId
    pub touched_classes: Vec<ClassId>, // Classes touched during current inverse-image sweep
}

/// Compressed Sparse Row (CSR) reverse transition graph for Hopcroft splitting.
/// Lookup of T⁻¹(node) is a single contiguous slice read.
pub struct ReverseOpIndex {
    pub op: OpId,
    pub row_ptr: Vec<u64>,           // Length = num_nodes + 1
    pub col_src: Vec<NodeId>,        // All source nodes `a` with T(a) == dst
}

/// Exact typed obstruction certificates emitted by Tier 2.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ObstructionWitness {
    Collision {
        a: NodeId,
        b: NodeId,
        shared_class: ClassId,
        op: OpId,
        img_a_class: ClassId,
        img_b_class: ClassId,
    },
    MissingImage {
        op: OpId,
        unreached_target: ReportId,
    },
    CompositionDefect {
        op_left: OpId,
        op_right: OpId,
        a: ClassId,
        b: ClassId,
        lhs_witness: NodeId,
        rhs_witness: NodeId,
    },
    SelectionSymmetry {
        base_class: ClassId,
        symmetry_op: OpId,
        fiber_size: NonZeroU32,
    },
    JointGluingFailure {
        conflict_cycle: Vec<(ClassId, OpId)>, // Minimal unsatisfiable core (e.g., K₃)
    },
    DiagonalWitness {
        representation_class: ClassId,
        fixed_point_free_op: OpId,
    },
}

/// Typed escalation proposals ranked strictly by structural invasiveness.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum EscalationAction {
    PartitionSplit { splitter_class: ClassId, op: OpId },       // Rank 0 (Inner Law)
    BaseCover { unrolled_cycle: Vec<ClassId> },                 // Rank 1 (E1)
    FiberEnrich { target_class: ClassId, schema_id: u32 },      // Rank 2 (E2)
    CocycleWeaken { op_a: OpId, op_b: OpId, cocycle_table: Digest }, // Rank 3 (E3)
    CommitmentDrop { dropped_op: OpId },                        // Rank 4 (E4 - Non-canonical)
    HardRefusal { reason: Digest },                             // Rank 5 (E5 - Terminal)
}

/// Exact rational / fixed-precision bit score (scaled by 2¹⁶ to eliminate float drift).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct ScaledBits(pub u128);

/// Immutable cryptographic audit trail for every discovered normal form.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct EpochReceipt {
    pub epoch: u64,
    pub prev_receipt: Digest,
    pub partition_merkle_root: Digest,
    pub forcing_witnesses: Vec<Digest>,
    pub action: EscalationAction,
    pub mdl_before: ScaledBits,
    pub mdl_after: ScaledBits,
    pub non_canonical_tie: bool, // Explicitly true if tie-breaker broke symmetry
}

```

### Memory Budget Estimate (30M Deduplicated `NodeId`s, 128 Core Ops)

| Structure | Per-Entry Footprint | Total Footprint (30M Nodes) | Backing Store |
| --- | --- | --- | --- |
| `PartitionTable` (`elems`, `loc`, `class_of`) | 12 B/node | 360 MB | In-RAM contiguous `Vec` |
| Class bounds (`first`, `past`, `mark_count`) | 12 B/class (≤ 1.5M classes) | 18 MB | In-RAM contiguous `Vec` |
| `ExprNode` Arena (Tier 1) | ~24 B/node | 720 MB | Read-only `mmap` |
| `ReverseOpIndex` (avg. out-degree 4) | 4 B/edge (~120M edges) | 480 MB | `mmap` / hot shards in RAM |
| Merkle Digests + Metadata (RocksDB) | 48 B/node | 1.44 GB | Disk-backed KV + LRU cache |
| **Total Active Working Set** | — | **~1.6 GB RAM** | Fits on a single laptop/workstation |

---

## 3. Exact MDL Forgetting Metric

Without a forgetting penalty, CEGAR trivially solves every collision by refining $Q \to X$ (pure memorization: $F = \mathrm{id}$). Conversely, an arbitrary heuristic loss function hides smuggling. We define an **exact two-part Minimum Description Length objective** computed in deterministic fixed-point integer bits (`ScaledBits`, precision $2^{-16}$ bit via precomputed integer $\log_2$ lookup tables):

$$L(Q, \mathcal{T}) \;=\; L_{\text{model}}(Q, \mathcal{T}) \;+\; L_{\text{data}}(X \mid Q) \;+\; L_{\text{obstruction}}(Q, \mathcal{T})$$

### Term 1: Model Complexity $L_{\text{model}}(Q, \mathcal{T})$ (The Forgetting Force)

Exact bit cost to transmit the quotient presentation $\widehat{X} = Q$, the factored report table $\bar{F}: Q \to R$, the factored transition tables $\widehat{T}: Q \to Q$, and any active escalation metadata (cocycle tables, cover indices):

$$L_{\text{model}}(Q, \mathcal{T}) \;=\; \operatorname{elias}_{\delta}(\vert{}Q\vert{}) \;+\; \vert{}Q\vert{} \cdot \log_2 \vert{}R_{\text{act}}\vert{} \;+\; \sum_{T \in \mathcal{T}} \big( \vert{}D_T\vert{} \cdot \log_2 \vert{}Q\vert{} \big) \;+\; L_{\text{esc}}(\Sigma)$$

where $\vert{}D_T\vert{} \le \vert{}Q\vert{}$ is the number of classes on which $T$ is defined, and $L_{\text{esc}}(\Sigma)$ charges the exact bit-size of any E1–E3 auxiliary table (e.g., $\vert{}Q\vert{}^2 \log_2 \vert{}K\vert{}$ for a 2-cocycle table taking values in $K$).

* **Why this kills memorization:** Refining from $\vert{}Q\vert{}$ classes to $\vert{}X\vert{}$ classes inflates $L_{\text{model}}$ by $\Omega\big((\vert{}X\vert{} - \vert{}Q\vert{}) \cdot \vert{}\mathcal{T}\vert{} \log_2 \vert{}X\vert{}\big)$ bits. A split is penalized heavily unless it eliminates a hard obstruction or collapses downstream data bits.

### Term 2: Data & Fiber Residual Cost $L_{\text{data}}(X \mid Q)$

Exact bit cost to encode the corpus items $X$ given the quotient $Q$:

$$L_{\text{data}}(X \mid Q) \;=\; \underbrace{\sum_{c \in Q} \vert{}c\vert{} \cdot \log_2\!\left(\frac{\vert{}X\vert{}}{\vert{}c\vert{}}\right)}_{\text{Class assignment code (Shannon bound)}} \;+\; \lambda_{\text{fiber}} \cdot \underbrace{\sum_{c \in Q} \vert{}c\vert{} \cdot \log_2 \vert{}c\vert{}}_{\text{Forgotten fiber information}}$$

Two clean operational regimes emerge directly from $\lambda_{\text{fiber}} \in \{0, 1\}$:

1. **Pure Operational Discovery ($\lambda_{\text{fiber}} = 0$):** Individual identity inside an equivalence class is **free to forget**. Merging two operationally indistinguishable classes strictly decreases *both* $L_{\text{model}}$ (smaller transition table) and $L_{\text{data}}$ (fewer bits to name the class). Under $\lambda_{\text{fiber}} = 0$, the exact global minimum of $L(Q, \mathcal{T})$ subject to zero hard collisions is **provably the Myhill–Nerode quotient $X/\!\sim_{\mathcal{T}}$**.
2. **Lossless IR Compression ($\lambda_{\text{fiber}} = 1$):** Notice that $\sum_c \vert{}c\vert{} \log_2(\vert{}X\vert{}/\vert{}c\vert{}) + \sum_c \vert{}c\vert{} \log_2 \vert{}c\vert{} = \vert{}X\vert{} \log_2 \vert{}X\vert{}$ is constant for flat fibers, so lossless mode pairs $Q$ with **structural factorization** (replacing repeated sub-DAG patterns by quotient macro calls, paying $\log_2 \vert{}c\vert{}$ only for non-redundant arguments).

### Term 3: Obstruction Barrier $L_{\text{obstruction}}(Q, \mathcal{T})$

* **Hard Commitments ($\mathcal{T}_{\text{hard}}$, e.g., definitional equality, kernel soundness):** Any witnessed obstruction sets $L_{\text{obstruction}} = +\infty$ (`u128::MAX`). Unsound quotients are mathematically inadmissible regardless of compression.
* **Soft / Exploratory Commitments ($\mathcal{T}_{\text{soft}}$, e.g., heuristic tactic-prediction probes):** Each unresolved collision witness $(a, b, T)$ is charged as an explicit exception patch:

$$L_{\text{obstruction}}^{\text{soft}} \;=\; \vert{}\mathcal{W}_{\text{soft}}\vert{} \cdot \big(\log_2 \vert{}X\vert{} + \log_2 \vert{}R_{\text{act}}\vert{}\big)$$



A split on a soft probe is accepted **if and only if** the exception bits saved strictly exceed the new class-table bits added in $L_{\text{model}}$ ($\Delta L < 0$).

### Deterministic Tie-Breaking Order (Handling Bifurcations Honestly)

When multiple minimal repairs exist (such as the three incomparable repairs of $K_3$ or bundled vs. unbundled typeclasses), Tier 4 ranks verified candidates by the strict lexicographic tuple:

1. **Hard Feasibility:** $0$ hard-commitment obstructions.
2. **Minimal Total Bit-Length:** Minimum $L(Q', \mathcal{T})$.
3. **Minimal Escalation Rank:** `PartitionSplit (0) < BaseCover (1) < FiberEnrich (2) < CocycleWeaken (3) < CommitmentDrop (4)`.
4. **Minimal Class Growth:** Minimum $\vert{}Q'\vert{} - \vert{}Q\vert{}$.
5. **Canonical Merkle Hash:** Lowest `partition_merkle_root` — **and sets `non_canonical_tie = true**` in the `EpochReceipt` so every symmetry-breaking choice is permanently audited rather than disguised as mathematical necessity.

---

## 4. Ablated Mathlib Benchmark & Falsification Protocol

To prove the IR discovers genuine mathematical abstractions rather than overfitting syntax, construct a strictly isolated benchmark across the 180,000-file Lean corpus plus targeted Mathlib ablations.

### 4.1 Zero-Leakage Corpus Split

Enforce **import-cone isolation**: no module in the Discovery split may transitively import any module in the Held-Out or OOD splits.

| Split | Share | Domains | Purpose |
| --- | --- | --- | --- |
| **Train / Discovery** | 70% (~126k files) | Core Algebra, Order Theory, Set Theory, Combinatorics, Elementary Topology | Runs the active CEGAR + Myhill–Nerode loop to discover normal-form schemas $Q_{\text{train}}$. |
| **In-Domain Held-Out** | 15% (~27k files) | Unseen Algebra, Ring Theory, Category Theory, Point-Set Topology | Freezes $Q_{\text{train}}$; tests whether discovered classes generalize without re-splitting. |
| **OOD Transfer** | 15% (~27k files) | Measure Theory, Functional Analysis, Differential Geometry, Mathematical Physics | Tests whether algebra/order-induced normal forms transfer across mathematical subfields. |

### 4.2 Four Ablated Mathlib Torture Suites

Write a Lean 4 metaprogram (`ablate_env`) that delta-unfolds targeted Mathlib structures and typeclasses into raw `Sort`, `Pi`, `Eq`, and unbundled function/set operations, strips all names/docstrings (replacing identifiers with anonymous hashes), and retains only the theorem-proving operational probes $\mathcal{T}$:

1. **Suite A — Galois & Closure Rediscovery:** Unfold `GaloisConnection`, `ClosureOperator`, and `CompleteLattice` into raw monotone predicates.
* *Test:* Does the loop collapse dual adjunction patterns across Order, Algebra, and Topology into a single quotient schema?


2. **Suite B — Algebraic Hierarchy Rediscovery:** Unfold `Semigroup`, `Monoid`, `Group`, `Ring`, and `Module` into raw carrier + binary operation tuples.
* *Test:* Starting from associative composition probes, does Epoch 1 recover `Monoid` (grouping `ℕ`, `List α`, `End X`), and does activating the inversion probe cleanly refine out `Group` (`ℤ`, `Equiv.Perm`) without shattering `Monoid`?


3. **Suite C — Flagship Unification (`Filter` Ablation):** Unfold Mathlib's `Filter` abstraction across both Topology (`nhds`, `Continuous`) and Analysis (`atTop`, `Tendsto`, `MeasureTheory.ae`) into raw set-family / $\varepsilon$-$\delta$ predicates.
* *Test:* This is the decisive non-trivial benchmark — can CEGAR + MDL rediscover a single unified normal form bridging Topological limits and Measure-theoretic almost-everywhere convergence?


4. **Suite D — Obstruction & Refusal Negative Control:** Inject finite and infinite unsplitable obstructions: $\mathbb{Z}_2$ symmetry selection, $\mathbb{Z}_4 \twoheadrightarrow \mathbb{Z}_2$ non-splitting, $K_3$ local-global contextuality, and finitely presented group word-problem slices.
* *Test:* The engine must emit exact typed `ObstructionWitness` receipts, trigger E1–E3 escalations or `HardRefusal`, and **never** loop infinitely or accept an unsound merge.



### 4.3 Competing Baselines & Pass/Fail Falsification Criteria

Evaluate the CEGAR + Myhill–Nerode IR against three baselines on the exact same harvested `Expr` shards:

* **Baseline 1 (No Forgetting / Memorization):** Raw hash-consed kernel terms ($Q = X$).
* **Baseline 2 (Pure Syntactic Hashing):** Alpha-equivalence / structural tree-shape bucketing ignoring operational probes $\mathcal{T}$.
* **Baseline 3 (Compression-Only / No Obstruction Feedback):** Subterm BPE / e-graph frequency compression minimizing size without CEGAR collision witnesses.

| Metric | Definition | Pass Threshold | Falsification Condition (Theory Refuted) |
| --- | --- | --- | --- |
| **Anti-Memorization Ratio ($\rho$)** | $\Vert{}Q_{\text{train}}\Vert{} / \Vert{}X_{\text{train}}\Vert{}$ | $\rho \le 0.05$ | $\rho > 0.25$ (collapses toward raw memorization) |
| **Net Operational MDL Savings** | $(L_{\text{raw}} - L_{\text{IR}}) / L_{\text{raw}}$ | $\ge 25\%$ savings over Baseline 1 & 3 | Fails to beat Baseline 3 (BPE) on total bit-length |
| **OOD Collision Rate** | Witnessed hard collisions per 1,000 unseen OOD proof steps (frozen $Q_{\text{train}}$) | $\le 5.0$ per 1,000 steps; strictly beats Baseline 2 & 3 | Equal to or worse than syntactic hashing (Baseline 2) |
| **Ablation Rediscovery (NMI)** | Normalized Mutual Information between discovered $Q_{\text{disc}}$ and unablated Mathlib classes $Q_{\text{gold}}$ | $\ge 0.80$ (Suites A–B), $\ge 0.65$ (Suite C `Filter`) | $\text{NMI} < 0.40$ on Suite A–B or fails to unify `Filter` across domains |
| **Kernel Soundness & Refusal** | Unsound merges accepted / Suite D obstructions caught | **0.00%** unsound merges; **100%** Suite D receipts | Any single unsound merge or silent infinite loop on Suite D |
| **Pareto Dominance** | Curve of $(\rho,\; \text{OOD Collision Rate})$ across soft-probe thresholds | Strictly Pareto-dominates Baselines 1, 2, and 3 | Dominated at any operating point by Baseline 2 or 3 |

```python
def log2_scaled(n: int) -> int:
    if n <= 1:
        return 0
    k = n.bit_length() - 1
    if k <= 60:
        val = n << (60 - k)
    else:
        val = n >> (k - 60)
    frac = 0
    two = 1 << 61
    for _ in range(17):
        val = (val * val) >> 60
        frac <<= 1
        if val >= two:
            val >>= 1
            frac |= 1
    rounded = (frac + 1) >> 1
    return (k << 16) + rounded

for x in [1, 2, 3, 4, 8, 16]:
    print(f"n={x}: scaled={log2_scaled(x)}, float={log2_scaled(x)/65536:.6f}")

# Check monotonicity for 1..=1024
prev = 0
for x in range(1, 1025):
    cur = log2_scaled(x)
    assert cur >= prev, f"Monotonicity failed at {x}"
    prev = cur
print("Monotonicity 1..1024 OK")


```

```text
n=1: scaled=0, float=0.000000
n=2: scaled=65536, float=1.000000
n=3: scaled=103872, float=1.584961
n=4: scaled=131072, float=2.000000
n=8: scaled=196608, float=3.000000
n=16: scaled=262144, float=4.000000
Monotonicity 1..1024 OK


```

Below is a zero-dependency, `#![forbid(unsafe_code)]` Rust crate (`aleph_ir`) implementing the Valmari $O(\vert{}E\vert{} \log \vert{}V\vert{})$ refinable partition, CSR `ReverseOpIndex`, Myhill–Nerode splitting loop, deterministic Q16 integer `ScaledBits` MDL arbiter, SHA-256 `EpochLedger`, and unit tests covering $\mathbb{Z}_4 \twoheadrightarrow \mathbb{Z}_2$, $K_3$ contextuality, $\mathbb{Z}_2$ selection symmetry, and DFA minimization.

> **Verification notice:** No Rust toolchain (`rustc`/`cargo`) is available in this environment, so `cargo test` has not been executed; the fixed-point $\log_2$ algorithm and test constants were verified arithmetically.

---

## Crate Layout

```text
aleph_ir/
├── Cargo.toml
└── src/
    ├── lib.rs
    ├── sha256.rs      # Pure-Rust FIPS 180-4 SHA-256 (zero external crates)
    ├── types.rs       # Typed handles, ObstructionWitness, EscalationAction, EpochReceipt
    ├── partition.rs   # Valmari PartitionTable, CSR ReverseOpIndex, refine_myhill_nerode
    ├── mdl.rs         # Q16 ScaledBits, Elias-delta, MdlArbiter, EpochLedger
    └── tests.rs       # Unit tests on Z4, K3, Z2 selection, ScaledBits, and Valmari stress

```

---

## `Cargo.toml`

```toml
[package]
name = "aleph_ir"
version = "0.1.0"
edition = "2021"
description = "Deterministic Valmari Myhill-Nerode partition refiner and exact integer MDL arbiter."

[dependencies]

```

---

## `src/lib.rs`

```rust
#![forbid(unsafe_code)]

pub mod mdl;
pub mod partition;
pub mod sha256;
pub mod types;

#[cfg(test)]
mod tests;

```

---

## `src/sha256.rs`

```rust
use crate::types::Digest;

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Streaming FIPS 180-4 SHA-256 hasher (zero external dependencies).
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    buffer: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: H0,
            buffer: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        let mut offset = 0;

        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buffer[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            offset += take;
            if self.buf_len == 64 {
                let block = self.buffer;
                Self::compress(&mut self.state, &block);
                self.buf_len = 0;
            }
        }

        while offset + 64 <= data.len() {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[offset..offset + 64]);
            Self::compress(&mut self.state, &block);
            offset += 64;
        }

        let rem = data.len() - offset;
        if rem > 0 {
            self.buffer[..rem].copy_from_slice(&data[offset..]);
            self.buf_len = rem;
        }
    }

    pub fn update_u32(&mut self, v: u32) {
        self.update(&v.to_le_bytes());
    }

    pub fn update_u64(&mut self, v: u64) {
        self.update(&v.to_le_bytes());
    }

    pub fn update_u128(&mut self, v: u128) {
        self.update(&v.to_le_bytes());
    }

    pub fn finalize(mut self) -> Digest {
        let bit_len = self.total_len.wrapping_mul(8);
        self.buffer[self.buf_len] = 0x80;
        self.buf_len += 1;

        if self.buf_len > 56 {
            self.buffer[self.buf_len..64].fill(0);
            let block = self.buffer;
            Self::compress(&mut self.state, &block);
            self.buf_len = 0;
        }

        self.buffer[self.buf_len..56].fill(0);
        self.buffer[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buffer;
        Self::compress(&mut self.state, &block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
        }
        Digest(out)
    }

    pub fn digest(data: &[u8]) -> Digest {
        let mut h = Self::new();
        h.update(data);
        h.finalize()
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }
}

```

---

## `src/types.rs`

```rust
use std::num::NonZeroU32;

use crate::sha256::Sha256;

/// Content-addressed integer handles (zero heap allocation in hot refinement loops).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct NodeId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ClassId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct OpId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ReportId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    pub const ZERO: Self = Self([0u8; 32]);

    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for b in self.0 {
            use std::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }
}

/// Exact fixed-point bit cost scaled by 2^16 (1.0 bit = 65536). Zero floating point.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Debug)]
pub struct ScaledBits(pub u128);

impl ScaledBits {
    pub const SCALE_SHIFT: u32 = 16;
    pub const ONE_BIT: Self = Self(1u128 << Self::SCALE_SHIFT);
    pub const ZERO: Self = Self(0);
    pub const INF: Self = Self(u128::MAX);

    pub const fn from_whole_bits(bits: u64) -> Self {
        Self((bits as u128) << Self::SCALE_SHIFT)
    }

    pub const fn is_inf(self) -> bool {
        self.0 == u128::MAX
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }

    pub const fn saturating_mul_u64(self, rhs: u64) -> Self {
        Self(self.0.saturating_mul(rhs as u128))
    }
}

/// Exact typed obstruction certificates emitted by Tier 2 deterministic verifiers.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ObstructionWitness {
    Collision {
        a: NodeId,
        b: NodeId,
        shared_class: ClassId,
        op: OpId,
        img_a_class: Option<ClassId>,
        img_b_class: Option<ClassId>,
    },
    MissingImage {
        op: OpId,
        unreached_target: ReportId,
    },
    CompositionDefect {
        op: OpId,
        a: ClassId,
        b: ClassId,
        lhs_witness: NodeId,
        rhs_witness: NodeId,
    },
    SelectionSymmetry {
        base_class: ClassId,
        symmetry_op: OpId,
        fiber_size: NonZeroU32,
    },
    JointGluingFailure {
        conflict_cycle: Vec<(ClassId, OpId)>,
    },
    DiagonalWitness {
        representation_class: ClassId,
        fixed_point_free_op: OpId,
    },
}

impl ObstructionWitness {
    pub fn digest(&self) -> Digest {
        let mut h = Sha256::new();
        match self {
            Self::Collision {
                a,
                b,
                shared_class,
                op,
                img_a_class,
                img_b_class,
            } => {
                h.update(b"witness:collision");
                h.update_u32(a.0);
                h.update_u32(b.0);
                h.update_u32(shared_class.0);
                h.update_u32(op.0);
                h.update_u32(img_a_class.map_or(u32::MAX, |c| c.0));
                h.update_u32(img_b_class.map_or(u32::MAX, |c| c.0));
            }
            Self::MissingImage {
                op,
                unreached_target,
            } => {
                h.update(b"witness:missing_image");
                h.update_u32(op.0);
                h.update_u32(unreached_target.0);
            }
            Self::CompositionDefect {
                op,
                a,
                b,
                lhs_witness,
                rhs_witness,
            } => {
                h.update(b"witness:composition_defect");
                h.update_u32(op.0);
                h.update_u32(a.0);
                h.update_u32(b.0);
                h.update_u32(lhs_witness.0);
                h.update_u32(rhs_witness.0);
            }
            Self::SelectionSymmetry {
                base_class,
                symmetry_op,
                fiber_size,
            } => {
                h.update(b"witness:selection_symmetry");
                h.update_u32(base_class.0);
                h.update_u32(symmetry_op.0);
                h.update_u32(fiber_size.get());
            }
            Self::JointGluingFailure { conflict_cycle } => {
                h.update(b"witness:joint_gluing_failure");
                h.update_u64(conflict_cycle.len() as u64);
                for (c, op) in conflict_cycle {
                    h.update_u32(c.0);
                    h.update_u32(op.0);
                }
            }
            Self::DiagonalWitness {
                representation_class,
                fixed_point_free_op,
            } => {
                h.update(b"witness:diagonal");
                h.update_u32(representation_class.0);
                h.update_u32(fixed_point_free_op.0);
            }
        }
        h.finalize()
    }
}

/// Typed escalation actions ordered strictly by structural invasiveness.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum EscalationAction {
    PartitionSplit { splitter_class: ClassId, op: OpId },
    BaseCover { unrolled_cycle: Vec<ClassId> },
    FiberEnrich { target_class: ClassId, fiber_cardinality: u32 },
    CocycleWeaken { op: OpId, cocycle_table: Digest },
    CommitmentDrop { dropped_op: OpId },
    HardRefusal { reason: Digest },
}

impl EscalationAction {
    pub const fn rank(&self) -> u8 {
        match self {
            Self::PartitionSplit { .. } => 0,
            Self::BaseCover { .. } => 1,
            Self::FiberEnrich { .. } => 2,
            Self::CocycleWeaken { .. } => 3,
            Self::CommitmentDrop { .. } => 4,
            Self::HardRefusal { .. } => 5,
        }
    }

    pub fn digest(&self) -> Digest {
        let mut h = Sha256::new();
        h.update(&[self.rank()]);
        match self {
            Self::PartitionSplit { splitter_class, op } => {
                h.update_u32(splitter_class.0);
                h.update_u32(op.0);
            }
            Self::BaseCover { unrolled_cycle } => {
                h.update_u64(unrolled_cycle.len() as u64);
                for c in unrolled_cycle {
                    h.update_u32(c.0);
                }
            }
            Self::FiberEnrich {
                target_class,
                fiber_cardinality,
            } => {
                h.update_u32(target_class.0);
                h.update_u32(*fiber_cardinality);
            }
            Self::CocycleWeaken { op, cocycle_table } => {
                h.update_u32(op.0);
                h.update(&cocycle_table.0);
            }
            Self::CommitmentDrop { dropped_op } => {
                h.update_u32(dropped_op.0);
            }
            Self::HardRefusal { reason } => {
                h.update(&reason.0);
            }
        }
        h.finalize()
    }
}

/// Immutable cryptographic audit receipt chained in the Tier 4 EpochLedger.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct EpochReceipt {
    pub epoch: u64,
    pub prev_receipt: Digest,
    pub partition_merkle_root: Digest,
    pub forcing_witnesses: Vec<Digest>,
    pub action: EscalationAction,
    pub mdl_before: ScaledBits,
    pub mdl_after: ScaledBits,
    pub non_canonical_tie: bool,
    pub receipt_hash: Digest,
}

impl EpochReceipt {
    pub fn compute_hash(
        epoch: u64,
        prev_receipt: Digest,
        partition_merkle_root: Digest,
        forcing_witnesses: &[Digest],
        action: &EscalationAction,
        mdl_before: ScaledBits,
        mdl_after: ScaledBits,
        non_canonical_tie: bool,
    ) -> Digest {
        let mut h = Sha256::new();
        h.update(b"aleph:epoch_receipt:v1");
        h.update_u64(epoch);
        h.update(&prev_receipt.0);
        h.update(&partition_merkle_root.0);
        h.update_u64(forcing_witnesses.len() as u64);
        for w in forcing_witnesses {
            h.update(&w.0);
        }
        h.update(&action.digest().0);
        h.update_u128(mdl_before.0);
        h.update_u128(mdl_after.0);
        h.update(&[u8::from(non_canonical_tie)]);
        h.finalize()
    }
}

```

---

## `src/partition.rs`

```rust
use std::collections::{BTreeMap, VecDeque};

use crate::sha256::Sha256;
use crate::types::{ClassId, Digest, NodeId, ObstructionWitness, OpId, ReportId};

/// Forward transition table for a single admitted (possibly partial) operation T: X -> X.
#[derive(Clone, Debug)]
pub struct ForwardOpTable {
    pub op: OpId,
    targets: Vec<Option<NodeId>>,
}

impl ForwardOpTable {
    pub fn new(op: OpId, targets: Vec<Option<NodeId>>) -> Self {
        let n = targets.len();
        for dst in targets.iter().flatten() {
            assert!(
                (dst.0 as usize) < n,
                "target NodeId({}) out of bounds for carrier size {}",
                dst.0,
                n
            );
        }
        Self { op, targets }
    }

    pub fn from_total(op: OpId, targets: Vec<NodeId>) -> Self {
        let opt = targets.into_iter().map(Some).collect();
        Self::new(op, opt)
    }

    pub fn len(&self) -> usize {
        self.targets.len()
    }

    pub fn is_empty(&self) -> bool {
        self.targets.is_empty()
    }

    pub fn apply(&self, node: NodeId) -> Option<NodeId> {
        self.targets[node.0 as usize]
    }
}

/// Compressed Sparse Row (CSR) reverse transition index for O(|T⁻¹(dst)|) lookup.
#[derive(Clone, Debug)]
pub struct ReverseOpIndex {
    pub op: OpId,
    pub row_ptr: Vec<u64>,
    pub col_src: Vec<NodeId>,
}

impl ReverseOpIndex {
    /// Builds the CSR reverse graph in O(|V| + |E|) time using counting sort.
    pub fn from_forward(forward: &ForwardOpTable) -> Self {
        let n = forward.targets.len();
        let mut counts = vec![0u64; n];
        let mut total_edges = 0u64;

        for dst in forward.targets.iter().flatten() {
            counts[dst.0 as usize] += 1;
            total_edges += 1;
        }

        let mut row_ptr = Vec::with_capacity(n + 1);
        let mut acc = 0u64;
        row_ptr.push(0);
        for &c in &counts {
            acc += c;
            row_ptr.push(acc);
        }

        let mut cursor = row_ptr[..n].to_vec();
        let mut col_src = vec![NodeId(0); total_edges as usize];

        for (src_idx, dst_opt) in forward.targets.iter().enumerate() {
            if let Some(dst) = dst_opt {
                let pos = cursor[dst.0 as usize] as usize;
                col_src[pos] = NodeId(src_idx as u32);
                cursor[dst.0 as usize] += 1;
            }
        }

        Self {
            op: forward.op,
            row_ptr,
            col_src,
        }
    }

    /// Returns all `src` nodes with `T(src) == dst` as a contiguous slice.
    pub fn predecessors(&self, dst: NodeId) -> &[NodeId] {
        let idx = dst.0 as usize;
        let start = self.row_ptr[idx] as usize;
        let end = self.row_ptr[idx + 1] as usize;
        &self.col_src[start..end]
    }
}

/// Valmari / Paige-Tarjan refinable partition supporting O(|E| log |V|) Hopcroft splitting.
#[derive(Clone, Debug)]
pub struct PartitionTable {
    pub elems: Vec<NodeId>,
    pub loc: Vec<u32>,
    pub class_of: Vec<ClassId>,
    pub first: Vec<u32>,
    pub past: Vec<u32>,
    pub mark_count: Vec<u32>,
    pub touched_classes: Vec<ClassId>,
}

impl PartitionTable {
    /// Initializes Epoch 0 coarsest partition Q₀ = X / ker(F) deterministically.
    pub fn from_reports(reports: &[ReportId]) -> Self {
        let n = reports.len();
        let mut groups: BTreeMap<ReportId, Vec<NodeId>> = BTreeMap::new();
        for (idx, &rep) in reports.iter().enumerate() {
            groups.entry(rep).or_default().push(NodeId(idx as u32));
        }

        let num_classes = groups.len();
        let mut elems = Vec::with_capacity(n);
        let mut loc = vec![0u32; n];
        let mut class_of = vec![ClassId(0); n];
        let mut first = Vec::with_capacity(num_classes);
        let mut past = Vec::with_capacity(num_classes);

        for (cid_usize, (_, nodes)) in groups.into_iter().enumerate() {
            let cid = ClassId(cid_usize as u32);
            let start = elems.len() as u32;
            first.push(start);
            for node in nodes {
                let pos = elems.len() as u32;
                elems.push(node);
                loc[node.0 as usize] = pos;
                class_of[node.0 as usize] = cid;
            }
            past.push(elems.len() as u32);
        }

        Self {
            elems,
            loc,
            class_of,
            first,
            past,
            mark_count: vec![0u32; num_classes],
            touched_classes: Vec::new(),
        }
    }

    pub fn num_nodes(&self) -> usize {
        self.elems.len()
    }

    pub fn num_classes(&self) -> usize {
        self.first.len()
    }

    pub fn class_of(&self, node: NodeId) -> ClassId {
        self.class_of[node.0 as usize]
    }

    pub fn block_slice(&self, cid: ClassId) -> &[NodeId] {
        let c = cid.0 as usize;
        let f = self.first[c] as usize;
        let p = self.past[c] as usize;
        &self.elems[f..p]
    }

    pub fn block_size(&self, cid: ClassId) -> u32 {
        let c = cid.0 as usize;
        self.past[c] - self.first[c]
    }

    pub fn class_sizes(&self) -> Vec<u32> {
        (0..self.num_classes())
            .map(|c| self.past[c] - self.first[c])
            .collect()
    }

    /// Idempotent O(1) mark: moves `node` into the marked prefix of its block.
    pub fn mark(&mut self, node: NodeId) {
        let c = self.class_of[node.0 as usize].0 as usize;
        let l = self.loc[node.0 as usize];
        let m = self.first[c] + self.mark_count[c];

        // Guard makes repeated marking idempotent.
        if l < m {
            return;
        }

        let swap_node = self.elems[m as usize];
        self.elems[m as usize] = node;
        self.elems[l as usize] = swap_node;
        self.loc[node.0 as usize] = m;
        self.loc[swap_node.0 as usize] = l;

        if self.mark_count[c] == 0 {
            self.touched_classes.push(ClassId(c as u32));
        }
        self.mark_count[c] += 1;
    }

    /// Splits every touched block that is partially marked.
    ///
    /// Guarantees Hopcroft's smaller-half invariant: every newly created `ClassId`
    /// has size `<= old_size / 2`, so each element updates `class_of` at most `floor(log2 |V|)`
    /// times across the entire refinement.
    pub fn split_touched(
        &mut self,
        op: OpId,
        forward: &ForwardOpTable,
        witnesses: &mut Vec<ObstructionWitness>,
    ) -> Vec<ClassId> {
        let mut newly_created = Vec::new();
        let touched: Vec<ClassId> = self.touched_classes.drain(..).collect();

        // Snapshot collision witnesses BEFORE mutating class_of so image classes reflect
        // the exact pre-split quotient where `a` and `b` collided.
        for &cid in &touched {
            let c = cid.0 as usize;
            let f = self.first[c];
            let p = self.past[c];
            let m_cnt = self.mark_count[c];
            let size = p - f;
            if m_cnt > 0 && m_cnt < size {
                let a = self.elems[f as usize];
                let b = self.elems[(f + m_cnt) as usize];
                let img_a_class = forward.apply(a).map(|dst| self.class_of(dst));
                let img_b_class = forward.apply(b).map(|dst| self.class_of(dst));
                witnesses.push(ObstructionWitness::Collision {
                    a,
                    b,
                    shared_class: cid,
                    op,
                    img_a_class,
                    img_b_class,
                });
            }
        }

        for cid in touched {
            let c = cid.0 as usize;
            let f = self.first[c];
            let p = self.past[c];
            let m_cnt = self.mark_count[c];
            self.mark_count[c] = 0;

            let size = p - f;
            if m_cnt == 0 || m_cnt == size {
                continue;
            }

            let split_idx = f + m_cnt;
            let new_cid = ClassId(self.first.len() as u32);
            let unmarked_cnt = size - m_cnt;

            if m_cnt <= unmarked_cnt {
                // Marked half [f..split_idx) is smaller -> assign to new_cid.
                self.first.push(f);
                self.past.push(split_idx);
                self.mark_count.push(0);
                self.first[c] = split_idx;

                for pos in f..split_idx {
                    let node = self.elems[pos as usize];
                    self.class_of[node.0 as usize] = new_cid;
                }
            } else {
                // Unmarked half [split_idx..p) is strictly smaller -> assign to new_cid.
                self.first.push(split_idx);
                self.past.push(p);
                self.mark_count.push(0);
                self.past[c] = split_idx;

                for pos in split_idx..p {
                    let node = self.elems[pos as usize];
                    self.class_of[node.0 as usize] = new_cid;
                }
            }

            newly_created.push(new_cid);
        }

        newly_created
    }

    /// Canonical Merkle root invariant under block-ID permutation.
    pub fn merkle_root(&self) -> Digest {
        let mut block_digests = Vec::with_capacity(self.num_classes());
        let mut scratch = Vec::new();

        for c in 0..self.num_classes() {
            scratch.clear();
            scratch.extend_from_slice(self.block_slice(ClassId(c as u32)));
            scratch.sort_unstable();

            let mut bh = Sha256::new();
            bh.update(b"aleph:block");
            bh.update_u64(scratch.len() as u64);
            for node in &scratch {
                bh.update_u32(node.0);
            }
            block_digests.push(bh.finalize());
        }

        block_digests.sort_unstable();
        let mut root = Sha256::new();
        root.update(b"aleph:partition_root");
        root.update_u64(block_digests.len() as u64);
        for d in &block_digests {
            root.update(&d.0);
        }
        root.finalize()
    }

    /// Counts distinct classes on which `forward` is defined (for exact MDL transition table cost).
    /// Also checks congruence: returns `Err(witness)` if any class still has a collision.
    pub fn verify_congruence(
        &self,
        forward: &ForwardOpTable,
    ) -> Result<u64, ObstructionWitness> {
        let mut defined_classes = 0u64;
        for c in 0..self.num_classes() {
            let cid = ClassId(c as u32);
            let slice = self.block_slice(cid);
            if slice.is_empty() {
                continue;
            }
            let first_node = slice[0];
            let expected = forward.apply(first_node).map(|dst| self.class_of(dst));
            if expected.is_some() {
                defined_classes += 1;
            }
            for &node in &slice[1..] {
                let actual = forward.apply(node).map(|dst| self.class_of(dst));
                if actual != expected {
                    return Err(ObstructionWitness::Collision {
                        a: first_node,
                        b: node,
                        shared_class: cid,
                        op: forward.op,
                        img_a_class: expected,
                        img_b_class: actual,
                    });
                }
            }
        }
        Ok(defined_classes)
    }
}

/// Result of running the Tier 2 Myhill-Nerode closure engine.
#[derive(Clone, Debug)]
pub struct RefinementOutcome {
    pub initial_classes: usize,
    pub final_classes: usize,
    pub splits_performed: usize,
    pub witnesses: Vec<ObstructionWitness>,
}

/// Runs deterministic O(|E| log |V|) Hopcroft / Valmari Myhill-Nerode partition refinement.
///
/// Reaches the unique coarsest congruence refining the initial partition under all `forward_ops`.
pub fn refine_myhill_nerode(
    partition: &mut PartitionTable,
    forward_ops: &[ForwardOpTable],
    reverse_ops: &[ReverseOpIndex],
) -> RefinementOutcome {
    assert_eq!(forward_ops.len(), reverse_ops.len());
    let initial_classes = partition.num_classes();
    let num_ops = forward_ops.len();

    if partition.num_nodes() == 0 || num_ops == 0 {
        return RefinementOutcome {
            initial_classes,
            final_classes: initial_classes,
            splits_performed: 0,
            witnesses: Vec::new(),
        };
    }

    let mut worklist: VecDeque<(ClassId, usize)> =
        VecDeque::with_capacity(initial_classes * num_ops);
    for c in 0..initial_classes {
        for op_idx in 0..num_ops {
            worklist.push_back((ClassId(c as u32), op_idx));
        }
    }

    let mut splitter_buf: Vec<NodeId> = Vec::new();
    let mut witnesses: Vec<ObstructionWitness> = Vec::new();
    let mut splits_performed = 0usize;

    while let Some((splitter_class, op_idx)) = worklist.pop_front() {
        // Snapshot the splitter slice so intra-block swaps inside `mark` never alias iteration.
        splitter_buf.clear();
        splitter_buf.extend_from_slice(partition.block_slice(splitter_class));

        let rev = &reverse_ops[op_idx];
        for &dst in &splitter_buf {
            for &src in rev.predecessors(dst) {
                partition.mark(src);
            }
        }

        let new_classes =
            partition.split_touched(forward_ops[op_idx].op, &forward_ops[op_idx], &mut witnesses);
        splits_performed += new_classes.len();

        // Because every `new_c` is guaranteed to be the smaller half, pushing `(new_c, k)`
        // handles both worklist cases (old block already queued vs. already processed) while
        // preserving the O(|E| log |V|) Hopcroft bound.
        for new_c in new_classes {
            for k in 0..num_ops {
                worklist.push_back((new_c, k));
            }
        }
    }

    RefinementOutcome {
        initial_classes,
        final_classes: partition.num_classes(),
        splits_performed,
        witnesses,
    }
}

```

---

## `src/mdl.rs`

```rust
use crate::sha256::Sha256;
use crate::types::{Digest, EpochReceipt, EscalationAction, ScaledBits};

/// Exact deterministic Q16 fixed-point log2(n) for n >= 1 via Q60 binary squaring.
/// Zero floating point; guaranteed monotone for all u64.
pub fn log2_scaled(n: u64) -> ScaledBits {
    if n <= 1 {
        return ScaledBits::ZERO;
    }

    let k = 63 - n.leading_zeros(); // floor(log2(n))
    let mut val: u128 = if k <= 60 {
        (n as u128) << (60 - k)
    } else {
        (n as u128) >> (k - 60)
    };

    let two: u128 = 1u128 << 61;
    let mut frac: u128 = 0;

    // 17 iterations: 16 fractional bits + 1 rounding bit.
    // Invariant: val < 2^61 => val * val < 2^122 < u128::MAX (overflow-free).
    for _ in 0..17 {
        val = (val * val) >> 60;
        frac <<= 1;
        if val >= two {
            val >>= 1;
            frac |= 1;
        }
    }

    let rounded_frac = (frac + 1) >> 1;
    ScaledBits(((k as u128) << ScaledBits::SCALE_SHIFT) + rounded_frac)
}

/// Exact Elias-delta code length in bits for positive integer n >= 1.
/// len_delta(n) = (2 * floor(log2(floor(log2(n)) + 1)) + 1) + floor(log2(n)).
pub fn elias_delta_bits(n: u64) -> ScaledBits {
    if n <= 1 {
        return ScaledBits::from_whole_bits(1);
    }
    let n_log = (63 - n.leading_zeros()) as u64;
    let len_plus_one = n_log + 1;
    let l_log = (63 - len_plus_one.leading_zeros()) as u64;
    let bits = (2 * l_log + 1) + n_log;
    ScaledBits::from_whole_bits(bits)
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum FiberMode {
    /// λ_fiber = 0: forgetting indistinguishable identities inside an equivalence class is free.
    PureOperational,
    /// λ_fiber = 1: charges full fiber entropy sum |c| log2(|c|) for lossless reconstruction.
    Lossless,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct MdlBreakdown {
    pub model_bits: ScaledBits,
    pub data_bits: ScaledBits,
    pub obstruction_bits: ScaledBits,
    pub total_bits: ScaledBits,
}

/// Exact two-part MDL objective for a quotient presentation.
pub fn score_presentation(
    class_sizes: &[u32],
    active_reports: u64,
    defined_classes_per_op: &[u64],
    escalation_bits: ScaledBits,
    hard_obstructions: u64,
    soft_obstructions: u64,
    fiber_mode: FiberMode,
) -> MdlBreakdown {
    if hard_obstructions > 0 {
        return MdlBreakdown {
            model_bits: ScaledBits::ZERO,
            data_bits: ScaledBits::ZERO,
            obstruction_bits: ScaledBits::INF,
            total_bits: ScaledBits::INF,
        };
    }

    let q = (class_sizes.len() as u64).max(1);
    let n: u64 = class_sizes.iter().map(|&s| s as u64).sum::<u64>().max(1);
    let r_act = active_reports.max(1);

    let log_q = log2_scaled(q);
    let log_n = log2_scaled(n);
    let log_r = log2_scaled(r_act);

    // Term 1: Model Complexity L_model(Q, T)
    let mut model_bits = elias_delta_bits(q)
        .saturating_add(log_r.saturating_mul_u64(q))
        .saturating_add(escalation_bits);

    for &dom_size in defined_classes_per_op {
        model_bits = model_bits.saturating_add(log_q.saturating_mul_u64(dom_size));
    }

    // Term 2: Data & Fiber Residual Cost L_data(X | Q)
    let mut data_bits = ScaledBits::ZERO;
    for &sz_u32 in class_sizes {
        let sz = sz_u32 as u64;
        if sz == 0 {
            continue;
        }
        let log_sz = log2_scaled(sz);
        let shannon = log_n.saturating_sub(log_sz).saturating_mul_u64(sz);
        data_bits = data_bits.saturating_add(shannon);

        if fiber_mode == FiberMode::Lossless {
            let fiber = log_sz.saturating_mul_u64(sz);
            data_bits = data_bits.saturating_add(fiber);
        }
    }

    // Term 3: Soft Obstruction Exception Patch Cost
    let per_soft = log_n.saturating_add(log_r);
    let obstruction_bits = per_soft.saturating_mul_u64(soft_obstructions);

    let total_bits = model_bits
        .saturating_add(data_bits)
        .saturating_add(obstruction_bits);

    MdlBreakdown {
        model_bits,
        data_bits,
        obstruction_bits,
        total_bits,
    }
}

/// Verified candidate proposal submitted to the Tier 4 MDL Arbiter.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct MdlCandidate {
    pub label: String,
    pub action: EscalationAction,
    pub hard_obstructions: u64,
    pub mdl: MdlBreakdown,
    pub class_growth: u32,
    pub partition_merkle_root: Digest,
    pub forcing_witnesses: Vec<Digest>,
}

impl MdlCandidate {
    /// Semantic ranking key excluding the final Merkle tie-breaker.
    fn semantic_key(&self) -> (bool, ScaledBits, u8, u32) {
        (
            self.hard_obstructions > 0,
            self.mdl.total_bits,
            self.action.rank(),
            self.class_growth,
        )
    }

    /// Complete deterministic lexicographic ordering key.
    fn full_key(&self) -> (bool, ScaledBits, u8, u32, Digest) {
        let (infeasible, bits, rank, growth) = self.semantic_key();
        (infeasible, bits, rank, growth, self.partition_merkle_root)
    }
}

/// Deterministic Tier 4 Arbiter + append-only SHA-256 EpochLedger.
#[derive(Clone, Debug)]
pub struct MdlArbiter {
    ledger: Vec<EpochReceipt>,
}

impl Default for MdlArbiter {
    fn default() -> Self {
        Self::new()
    }
}

impl MdlArbiter {
    pub fn new() -> Self {
        Self { ledger: Vec::new() }
    }

    pub fn ledger(&self) -> &[EpochReceipt] {
        &self.ledger
    }

    pub fn tip_hash(&self) -> Digest {
        self.ledger
            .last()
            .map_or(Digest::ZERO, |r| r.receipt_hash)
    }

    /// Selects the unique winning candidate under exact lexicographic MDL rules,
    /// flags `non_canonical_tie` whenever symmetry had to be broken by Merkle hash,
    /// or emits `HardRefusal` when no feasible candidate exists.
    pub fn select_and_commit(
        &mut self,
        mdl_before: ScaledBits,
        current_root: Digest,
        candidates: &[MdlCandidate],
    ) -> EpochReceipt {
        let epoch = self.ledger.len() as u64 + 1;
        let prev_receipt = self.tip_hash();

        let best = candidates.iter().min_by_key(|c| c.full_key());

        let receipt = match best {
            Some(winner) if winner.hard_obstructions == 0 => {
                let win_sem = winner.semantic_key();
                let tied_count = candidates
                    .iter()
                    .filter(|c| c.semantic_key() == win_sem)
                    .count();
                let non_canonical_tie = tied_count > 1;

                let receipt_hash = EpochReceipt::compute_hash(
                    epoch,
                    prev_receipt,
                    winner.partition_merkle_root,
                    &winner.forcing_witnesses,
                    &winner.action,
                    mdl_before,
                    winner.mdl.total_bits,
                    non_canonical_tie,
                );

                EpochReceipt {
                    epoch,
                    prev_receipt,
                    partition_merkle_root: winner.partition_merkle_root,
                    forcing_witnesses: winner.forcing_witnesses.clone(),
                    action: winner.action.clone(),
                    mdl_before,
                    mdl_after: winner.mdl.total_bits,
                    non_canonical_tie,
                    receipt_hash,
                }
            }
            _ => {
                let reason = Sha256::digest(b"refusal:no_feasible_candidate");
                let action = EscalationAction::HardRefusal { reason };
                let forcing_witnesses: Vec<Digest> = candidates
                    .iter()
                    .flat_map(|c| c.forcing_witnesses.iter().copied())
                    .collect();

                let receipt_hash = EpochReceipt::compute_hash(
                    epoch,
                    prev_receipt,
                    current_root,
                    &forcing_witnesses,
                    &action,
                    mdl_before,
                    ScaledBits::INF,
                    false,
                );

                EpochReceipt {
                    epoch,
                    prev_receipt,
                    partition_merkle_root: current_root,
                    forcing_witnesses,
                    action,
                    mdl_before,
                    mdl_after: ScaledBits::INF,
                    non_canonical_tie: false,
                    receipt_hash,
                }
            }
        };

        self.ledger.push(receipt.clone());
        receipt
    }
}

```

---

## `src/tests.rs`

```rust
use std::num::NonZeroU32;

use crate::mdl::{
    elias_delta_bits, log2_scaled, score_presentation, FiberMode, MdlArbiter, MdlCandidate,
};
use crate::partition::{
    refine_myhill_nerode, ForwardOpTable, PartitionTable, ReverseOpIndex,
};
use crate::sha256::Sha256;
use crate::types::{
    ClassId, Digest, EscalationAction, NodeId, ObstructionWitness, OpId, ReportId, ScaledBits,
};

#[test]
fn test_sha256_fips_vectors() {
    assert_eq!(
        Sha256::digest(b"").to_hex(),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        Sha256::digest(b"abc").to_hex(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn test_scaled_bits_exact_integer_log2_and_elias_delta() {
    assert_eq!(log2_scaled(1), ScaledBits::ZERO);
    assert_eq!(log2_scaled(2), ScaledBits::from_whole_bits(1));
    assert_eq!(log2_scaled(3), ScaledBits(103_872)); // 1.584961 * 65536
    assert_eq!(log2_scaled(4), ScaledBits::from_whole_bits(2));
    assert_eq!(log2_scaled(8), ScaledBits::from_whole_bits(3));
    assert_eq!(log2_scaled(16), ScaledBits::from_whole_bits(4));

    // Monotonicity over 1..=1024
    let mut prev = ScaledBits::ZERO;
    for n in 1..=1024u64 {
        let cur = log2_scaled(n);
        assert!(cur >= prev, "log2_scaled violated monotonicity at {}", n);
        prev = cur;
    }

    // Exact Elias-delta bit counts
    assert_eq!(elias_delta_bits(1), ScaledBits::from_whole_bits(1));
    assert_eq!(elias_delta_bits(2), ScaledBits::from_whole_bits(4));
    assert_eq!(elias_delta_bits(3), ScaledBits::from_whole_bits(4));
    assert_eq!(elias_delta_bits(4), ScaledBits::from_whole_bits(5));
    assert_eq!(elias_delta_bits(8), ScaledBits::from_whole_bits(8));
}

#[test]
fn test_valmari_myhill_nerode_z4_congruence_collision_and_idempotence() {
    // Carrier X = Z4 = {0, 1, 2, 3}, Report F(x) = x mod 2.
    let reports = vec![ReportId(0), ReportId(1), ReportId(0), ReportId(1)];
    let op_inc = ForwardOpTable::from_total(
        OpId(0),
        vec![NodeId(1), NodeId(2), NodeId(3), NodeId(0)],
    );
    let rev_inc = ReverseOpIndex::from_forward(&op_inc);

    // Phase 1: Under T = (+1 mod 4), mod2 is already an exact congruence -> 2 classes, 0 splits.
    let mut part = PartitionTable::from_reports(&reports);
    assert_eq!(part.num_classes(), 2);

    let out1 = refine_myhill_nerode(&mut part, &[op_inc.clone()], &[rev_inc.clone()]);
    assert_eq!(out1.final_classes, 2);
    assert_eq!(out1.splits_performed, 0);
    assert!(out1.witnesses.is_empty());
    assert_eq!(part.class_of(NodeId(0)), part.class_of(NodeId(2)));
    assert_eq!(part.class_of(NodeId(1)), part.class_of(NodeId(3)));
    assert_eq!(part.verify_congruence(&op_inc), Ok(2));

    // Under PureOperational (λ_fiber = 0), 2-class quotient strictly beats 4-class memorization.
    let mdl_quot = score_presentation(&[2, 2], 2, &[2], ScaledBits::ZERO, 0, 0, FiberMode::PureOperational);
    let mdl_raw = score_presentation(&[1, 1, 1, 1], 2, &[4], ScaledBits::ZERO, 0, 0, FiberMode::PureOperational);
    assert!(mdl_quot.total_bits < mdl_raw.total_bits);

    // Phase 2: Adjoin high-bit shift T_half: 0->0, 1->0, 2->1, 3->1.
    // F(0) = F(2) = 0, but F(T_half(0)) = 0 != 1 = F(T_half(2)) -> witnessed collision!
    let op_half = ForwardOpTable::from_total(
        OpId(1),
        vec![NodeId(0), NodeId(0), NodeId(1), NodeId(1)],
    );
    let rev_half = ReverseOpIndex::from_forward(&op_half);

    let ops = [op_inc, op_half];
    let revs = [rev_inc, rev_half];
    let out2 = refine_myhill_nerode(&mut part, &ops, &revs);

    assert_eq!(out2.final_classes, 4);
    assert_eq!(out2.splits_performed, 2);
    assert_eq!(out2.witnesses.len(), 2);
    for w in &out2.witnesses {
        match w {
            ObstructionWitness::Collision {
                img_a_class,
                img_b_class,
                ..
            } => assert_ne!(img_a_class, img_b_class),
            other => panic!("expected Collision witness, got {:?}", other),
        }
    }

    // Phase 3: Idempotence (one-step stabilization) — second pass performs 0 splits.
    let root_before = part.merkle_root();
    let out3 = refine_myhill_nerode(&mut part, &ops, &revs);
    assert_eq!(out3.splits_performed, 0);
    assert!(out3.witnesses.is_empty());
    assert_eq!(part.merkle_root(), root_before);
}

#[test]
fn test_z4_to_z2_composition_obstruction_and_cocycle_repair() {
    // Counterexample 2: mod2: (Z4, +) ->> (Z2, xor) has 4 set sections but 0 homomorphic sections.
    let mod2 = |x: u8| x & 1;
    let add4 = |x: u8, y: u8| (x + y) & 3;
    let xor2 = |a: u8, b: u8| a ^ b;

    let mut set_sections = 0usize;
    let mut hom_sections = 0usize;
    let mut canonical_defect: Option<ObstructionWitness> = None;

    for l0 in 0..4u8 {
        for l1 in 0..4u8 {
            let lift = [l0, l1];
            if mod2(lift[0]) == 0 && mod2(lift[1]) == 1 {
                set_sections += 1;
                let mut is_hom = true;
                for a in 0..2u8 {
                    for b in 0..2u8 {
                        let lhs = lift[xor2(a, b) as usize];
                        let rhs = add4(lift[a as usize], lift[b as usize]);
                        if lhs != rhs {
                            is_hom = false;
                            if l0 == 0 && l1 == 1 && canonical_defect.is_none() {
                                canonical_defect = Some(ObstructionWitness::CompositionDefect {
                                    op: OpId(10),
                                    a: ClassId(a as u32),
                                    b: ClassId(b as u32),
                                    lhs_witness: NodeId(lhs as u32),
                                    rhs_witness: NodeId(rhs as u32),
                                });
                            }
                        }
                    }
                }
                if is_hom {
                    hom_sections += 1;
                }
            }
        }
    }

    assert_eq!(set_sections, 4);
    assert_eq!(hom_sections, 0);

    let defect = canonical_defect.expect("canonical section L(0)=0, L(1)=1 must fail at (1,1)");
    assert_eq!(
        defect,
        ObstructionWitness::CompositionDefect {
            op: OpId(10),
            a: ClassId(1),
            b: ClassId(1),
            lhs_witness: NodeId(0),
            rhs_witness: NodeId(2),
        }
    );

    // Tier 2 verification of E3 CocycleWeaken repair:
    // L(0)=0, L(1)=1 with 2-cocycle ω(1,1)=2 (else 0) in kernel 2Z4 = {0, 2}.
    let lift = [0u8, 1u8];
    let omega = [[0u8, 0u8], [0u8, 2u8]];

    // Verify twisted law: L(a) +4 L(b) == L(a xor b) +4 ω(a, b)
    for a in 0..2usize {
        for b in 0..2usize {
            assert_eq!(
                add4(lift[a], lift[b]),
                add4(lift[a ^ b], omega[a][b])
            );
        }
    }
    // Verify 2-cocycle identity: ω(a,b) + ω(a^b, c) == ω(b,c) + ω(a, b^c) in 2Z4
    for a in 0..2usize {
        for b in 0..2usize {
            for c in 0..2usize {
                assert_eq!(
                    add4(omega[a][b], omega[a ^ b][c]),
                    add4(omega[b][c], omega[a][b ^ c])
                );
            }
        }
    }

    // Submit candidates to Tier 4 MDL Arbiter.
    let cocycle_bytes = [omega[0][0], omega[0][1], omega[1][0], omega[1][1]];
    let cocycle_digest = Sha256::digest(&cocycle_bytes);
    let cocycle_bits = ScaledBits::from_whole_bits(4); // 2x2 table over 2-element kernel (1 bit/entry)

    let cand_strict = MdlCandidate {
        label: "strict_section".into(),
        action: EscalationAction::PartitionSplit {
            splitter_class: ClassId(1),
            op: OpId(10),
        },
        hard_obstructions: 1,
        mdl: score_presentation(&[2, 2], 2, &[2], ScaledBits::ZERO, 1, 0, FiberMode::PureOperational),
        class_growth: 0,
        partition_merkle_root: Sha256::digest(b"z4:strict"),
        forcing_witnesses: vec![defect.digest()],
    };

    let cand_cocycle = MdlCandidate {
        label: "e3_cocycle_weaken".into(),
        action: EscalationAction::CocycleWeaken {
            op: OpId(10),
            cocycle_table: cocycle_digest,
        },
        hard_obstructions: 0,
        mdl: score_presentation(&[2, 2], 2, &[2], cocycle_bits, 0, 0, FiberMode::PureOperational),
        class_growth: 0,
        partition_merkle_root: Sha256::digest(b"z4:cocycle_z2"),
        forcing_witnesses: vec![defect.digest()],
    };

    let mut arbiter = MdlArbiter::new();
    let receipt = arbiter.select_and_commit(
        ScaledBits::INF,
        Sha256::digest(b"z4:initial"),
        &[cand_strict, cand_cocycle.clone()],
    );

    assert_eq!(receipt.action, cand_cocycle.action);
    assert_eq!(receipt.mdl_after, cand_cocycle.mdl.total_bits);
    assert!(!receipt.mdl_after.is_inf());
    assert!(!receipt.non_canonical_tie);
    assert_ne!(receipt.receipt_hash, Digest::ZERO);
}

#[test]
fn test_k3_joint_gluing_obstruction_and_arbiter_bifurcation() {
    // Counterexample 3: K3 over Bool = {false, true} with pairwise inequality commitments.
    let c01 = |s: (bool, bool, bool)| s.0 != s.1;
    let c12 = |s: (bool, bool, bool)| s.1 != s.2;
    let c20 = |s: (bool, bool, bool)| s.2 != s.0;

    let mut all_states = Vec::with_capacity(8);
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                all_states.push((a, b, c));
            }
        }
    }

    // Locally satisfiable: every pair of commitments has solutions.
    assert!(all_states.iter().any(|&s| c01(s) && c12(s)));
    assert!(all_states.iter().any(|&s| c12(s) && c20(s)));
    assert!(all_states.iter().any(|&s| c20(s) && c01(s)));

    // Globally obstructed: intersection of all 3 is empty.
    assert!(!all_states.iter().any(|&s| c01(s) && c12(s) && c20(s)));

    let gluing_witness = ObstructionWitness::JointGluingFailure {
        conflict_cycle: vec![
            (ClassId(0), OpId(1)),
            (ClassId(1), OpId(2)),
            (ClassId(2), OpId(3)),
        ],
    };

    // Verify E2 (FiberEnrich: lift Bool -> 3-element fiber) resolves K3 globally.
    let mut k3_over_3_solutions = 0usize;
    for a in 0..3u8 {
        for b in 0..3u8 {
            for c in 0..3u8 {
                if a != b && b != c && c != a {
                    k3_over_3_solutions += 1;
                }
            }
        }
    }
    assert_eq!(k3_over_3_solutions, 6);

    // Verify E1 (BaseCover: unroll 3-cycle into 4-node path P4 over Bool) resolves globally.
    let mut p4_over_2_solutions = 0usize;
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                for d in [false, true] {
                    if a != b && b != c && c != d {
                        p4_over_2_solutions += 1;
                    }
                }
            }
        }
    }
    assert_eq!(p4_over_2_solutions, 2);

    // Scenario 1: Full menu — E1 BaseCover (4 nodes, fiber 2) vs E2 FiberEnrich (3 nodes, fiber 3).
    let cand_e1_cover = MdlCandidate {
        label: "e1_base_cover_p4".into(),
        action: EscalationAction::BaseCover {
            unrolled_cycle: vec![ClassId(0), ClassId(1), ClassId(2), ClassId(3)],
        },
        hard_obstructions: 0,
        mdl: score_presentation(
            &[1, 1, 1, 1],
            2,
            &[3], // 3 path edges
            ScaledBits::from_whole_bits(2),
            0,
            0,
            FiberMode::PureOperational,
        ),
        class_growth: 1,
        partition_merkle_root: Sha256::digest(b"k3:e1_cover"),
        forcing_witnesses: vec![gluing_witness.digest()],
    };

    let cand_e2_fiber = MdlCandidate {
        label: "e2_fiber_enrich_3".into(),
        action: EscalationAction::FiberEnrich {
            target_class: ClassId(0),
            fiber_cardinality: 3,
        },
        hard_obstructions: 0,
        mdl: score_presentation(
            &[1, 1, 1],
            3,
            &[3], // 3 cycle edges
            log2_scaled(3),
            0,
            0,
            FiberMode::PureOperational,
        ),
        class_growth: 0,
        partition_merkle_root: Sha256::digest(b"k3:e2_fiber3"),
        forcing_witnesses: vec![gluing_witness.digest()],
    };

    let mut arbiter = MdlArbiter::new();
    let r1 = arbiter.select_and_commit(
        ScaledBits::INF,
        Sha256::digest(b"k3:initial"),
        &[cand_e1_cover.clone(), cand_e2_fiber.clone()],
    );
    // FiberEnrich (3 classes, log2(3) fiber bits) is strictly shorter than 4-node unrolling.
    assert!(cand_e2_fiber.mdl.total_bits < cand_e1_cover.mdl.total_bits);
    assert_eq!(r1.action, cand_e2_fiber.action);
    assert!(!r1.non_canonical_tie);

    // Scenario 2: Symmetric tie-breaking audit — restrict to the 3 symmetric E4 edge drops.
    let drop_mdl = score_presentation(
        &[1, 1, 1],
        2,
        &[2], // 2 remaining edges
        ScaledBits::ZERO,
        0,
        0,
        FiberMode::PureOperational,
    );
    let drop_cands: Vec<MdlCandidate> = [OpId(1), OpId(2), OpId(3)]
        .into_iter()
        .map(|op| MdlCandidate {
            label: format!("drop_op_{}", op.0),
            action: EscalationAction::CommitmentDrop { dropped_op: op },
            hard_obstructions: 0,
            mdl: drop_mdl,
            class_growth: 0,
            partition_merkle_root: Sha256::digest(format!("k3:drop:{}", op.0).as_bytes()),
            forcing_witnesses: vec![gluing_witness.digest()],
        })
        .collect();

    let r2 = arbiter.select_and_commit(r1.mdl_after, r1.partition_merkle_root, &drop_cands);
    assert_eq!(r2.prev_receipt, r1.receipt_hash);
    // All 3 edge drops tie on feasibility, MDL bits, rank, and growth -> MUST flag symmetry break.
    assert!(r2.non_canonical_tie);
    assert_eq!(arbiter.ledger().len(), 2);
}

#[test]
fn test_z2_selection_symmetry_obstruction_and_hard_refusal() {
    // Counterexample 1: Z2 free action sigma(x) = !x on Bool over Unit.
    let equivariant_exists = [false, true].into_iter().any(|x| x == !x);
    assert!(!equivariant_exists);

    let sym_witness = ObstructionWitness::SelectionSymmetry {
        base_class: ClassId(0),
        symmetry_op: OpId(99),
        fiber_size: NonZeroU32::new(2).unwrap(),
    };

    // When no escalation is authorized and all strict sections fail equivariance -> HardRefusal.
    let infeasible_section = MdlCandidate {
        label: "broken_section".into(),
        action: EscalationAction::PartitionSplit {
            splitter_class: ClassId(0),
            op: OpId(99),
        },
        hard_obstructions: 1,
        mdl: score_presentation(&[2], 1, &[1], ScaledBits::ZERO, 1, 0, FiberMode::PureOperational),
        class_growth: 0,
        partition_merkle_root: Sha256::digest(b"z2:infeasible"),
        forcing_witnesses: vec![sym_witness.digest()],
    };

    let mut arbiter = MdlArbiter::new();
    let receipt = arbiter.select_and_commit(
        ScaledBits::from_whole_bits(1),
        Sha256::digest(b"z2:root"),
        &[infeasible_section],
    );

    assert!(matches!(receipt.action, EscalationAction::HardRefusal { .. }));
    assert!(receipt.mdl_after.is_inf());
    assert_eq!(receipt.forcing_witnesses, vec![sym_witness.digest()]);
}

#[test]
fn test_valmari_dfa_minimization_stress_64_to_4() {
    // 64 states encoding x mod 4 with redundant high bits:
    // Report F(x) = 1 iff x % 4 == 3; Ops: T0(x) = (x + 1) % 64, T1(x) = (x + 2) % 64.
    // Exact Myhill-Nerode quotient must collapse 64 states -> 4 classes (residues mod 4).
    let n = 64u32;
    let reports: Vec<ReportId> = (0..n)
        .map(|x| ReportId(u32::from(x % 4 == 3)))
        .collect();
    let op_inc1 = ForwardOpTable::from_total(
        OpId(0),
        (0..n).map(|x| NodeId((x + 1) % n)).collect(),
    );
    let op_inc2 = ForwardOpTable::from_total(
        OpId(1),
        (0..n).map(|x| NodeId((x + 2) % n)).collect(),
    );
    let rev1 = ReverseOpIndex::from_forward(&op_inc1);
    let rev2 = ReverseOpIndex::from_forward(&op_inc2);

    let mut part = PartitionTable::from_reports(&reports);
    assert_eq!(part.num_classes(), 2);

    let out = refine_myhill_nerode(&mut part, &[op_inc1.clone(), op_inc2.clone()], &[rev1, rev2]);
    assert_eq!(out.final_classes, 4);
    assert_eq!(out.splits_performed, 2);
    assert_eq!(part.verify_congruence(&op_inc1), Ok(4));
    assert_eq!(part.verify_congruence(&op_inc2), Ok(4));

    for x in 0..n {
        for y in 0..n {
            assert_eq!(
                part.class_of(NodeId(x)) == part.class_of(NodeId(y)),
                (x % 4) == (y % 4)
            );
        }
    }
}

```

---

## Key Invariants Guaranteed by This Implementation

* **Exact $O(\vert{}E\vert{} \log \vert{}V\vert{})$ Valmari Splitting (`partition.rs`):** `split_touched` always assigns the newly minted `ClassId` to the smaller half ($\le \lfloor \vert{}B\vert{}/2 \rfloor$), bounding `class_of` writes per node and reverse-edge traversals per edge to $\lfloor \log_2 \vert{}V\vert{} \rfloor$. Snapshotting `splitter_buf` prevents aliasing during intra-block `mark` swaps.
* **Canonical Equivalence Identity:** `PartitionTable::merkle_root` sorts each block's `NodeId`s and then sorts block digests, producing an invariant SHA-256 fingerprint independent of block-numbering order.
* **Zero Floating-Point Drift (`mdl.rs`):** `log2_scaled` uses overflow-free Q60 binary squaring in `u128` (`val * val < 2^122`) rounded to Q16 `ScaledBits`, making MDL tie-breaking bit-identical across x86_64, ARM64, and WASM.
* **Explicit Non-Canonical Audit (`MdlArbiter`):** Any tie broken solely by `partition_merkle_root` (as demonstrated in the symmetric $K_3$ edge-drop test) permanently stamps `non_canonical_tie: true` into the chained SHA-256 `EpochReceipt`.

<a id="source-muse-ir-005"></a>

## Source: MUSE-IR-005

The text in this section is the note formerly stored under `docs/` as its own file. Wording below is unchanged.

# MUSE-IR-005 · Let the mathematics develop Aleph

Grok, work in [dbccpage/omega_codex](https://github.com/dbccpage/omega_codex), starting in [fm/aleph_ir](https://github.com/dbccpage/omega_codex/tree/main/fm/aleph_ir). Review the implementation adversarially, repair it, refactor it, and run it against as much of the actual Lean corpus as you can. Build a system that can take another 20,000 files incrementally. Deliver working code, mathematics, measured runs and replayable evidence. Continue past the review and the first successful example.

My long-horizon question is whether **one rule can explain where structure comes from and why it takes the form it does**, ultimately including physical reality. You may discover that the proposed rule fails. I want the smallest failure as much as I want the strongest surviving theorem.

## 1. Put one rule at risk

> **Keep exactly the distinctions that some permitted continuation can expose.**

Treat this as a conjectured construction rule. Try to derive both forgetting and the creation of structure from it. Look for a simpler rival. Do not award the rule credit for structure supplied by the problem setter, the formal language, the indexing scheme or the solver.

State whose observations count, which parties share the terms and which comparisons each can actually perform. Do not silently pool their information.

Start where the claim is sharp. Given a carrier X, a report F, protected readouts and a family G of typed deterministic operations, let O contain F and all protected readouts. Include the empty continuation. For total endomaps use

$$
x \equiv_G y \quad\Longleftrightarrow\quad
\forall w\in G^*,\quad O(w(x))=O(w(y)).
$$

For declared partial operations preserve observable refusal, including when it occurs. Unknown inputs, missing artifacts and resource exhaustion remain unknown. Keep different types, domains, hypotheses and equality conventions explicit.

The target is the coarsest stable refinement of equality under O. Exhibit the induced operations on the **realized quotient**, the factor back to O, and a separating continuation for each required split. A total decoder on an arbitrary ambient codomain may need extra data. Distinguish equivalence, a canonical representative, an executable encoding, and minimum storage. Prove each claim you make on its own terms.

The research question begins when a new declaration arrives. **Can Aleph read a mathematical use it was never explicitly programmed to recognize, expose a previously invisible distinction, synthesize the repair, and reuse it on a second family?**

## 2. Start from the strongest existing work

Pin your base SHA and record any drift from the reference snapshot `c3e0477ac3a64f4fbc1470731a8cd021aca1bf06`. Follow the current `AGENTS.md`, `CONTRIBUTING.md`, and applicable nested instructions. Obtain the local atlas packet for derivation work. Record unavailable inputs and keep independent work moving. Use small reviewable commits on a work branch. Leave merges to Jeremy. Preserve existing files, original owners, license notices, historical evidence, public interfaces and unrelated changes. Keep `AuthorityEffect: None`.

Read the code behind these claims. Build an owner map before adding definitions.

| Existing work | What to recover or challenge |
| --- | --- |
| `fm/aleph_ir/{README,IMPLEMENTATION_STATUS,CLAIM_LEDGER,REMEDIATION_LOG}.md` and `tests/` | Scope of the 39-file pilot, regressions, skips, schema versions and unresolved claims. |
| `aleph_ir/{inventory,ir,index,schemas,detect,verify,evaluate,obstruction,refine}.py`, `lean/ExportIR.lean`, `llr/` under the project | Follow one declaration through every layer. Find lost terms, incompatible joins, false promotions, memory growth and stale evidence. Keep the independent LLR oracle. |
| `fm/aleph_ir/distinctions/` | CP2 owns finite quotient receipts and the independent checker. CP3 owns the marked-word result. CP4 uses CP2. Reconcile overlaps with `refine.py` without collapsing rejection, self-loop, absorbing-state and refusal semantics. |
| `fm/lean/Math/OmegaCodex/{Presentation,ReadoutDescent}.lean` | Inspect `Same`, `Compression.kernel_le_behavioral`, `kernelComparison_unique`, `quotient_coarsest_of_section`, `decideSame`, and modular descent. Locate today's buildable owners and verify imports. |
| `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`, `0.2.4.0.20.ThreePointMapInvalidation.lean`, `0.2.4.0.1.ClosureContinuation.lean` | Compare a joint report, a repaired observation that breaks an old map, and restoration of that map. Respect the documented incompatible import environments. |
| `_ow/aleph/ALEPH_DEVELOPED.md`, `_ow/AlephPilot/`, `fm/lean/Aleph/Woland/` | Recover earlier arguments, open questions and reusable results. Treat archives as historical evidence. |

Do not spend the campaign reimplementing a known quotient or renaming existing mathematics. A previously known theorem can be a valuable test of automated rediscovery. Label it accordingly.

## 3. Establish a trustworthy baseline and repair the bottlenecks

Run the existing Python suites, pilot checks and applicable pinned Lean checks. Record commands, exact versions, failures, skips and missing inputs. Start with these commands and the remainder of the two project READMEs.

```sh
(cd fm/aleph_ir && python3 -m unittest discover -s tests)
(cd fm/aleph_ir && python3 tests/run_regression.py)
python3 fm/aleph_ir/distinctions/counterexample.py
python3 fm/aleph_ir/distinctions/cp2/test_cp2.py
python3 -m unittest discover -s fm/aleph_ir/distinctions/cp3
python3 fm/aleph_ir/distinctions/cp3/regression.py --heldout
python3 -m unittest discover -s fm/aleph_ir/distinctions/cp4
python3 fm/aleph_ir/distinctions/cp4/transfer.py
python3 fm/aleph_ir/distinctions/cp4/attacks.py
python3 fm/aleph_ir/distinctions/cp4/run.py
lean fm/aleph_ir/distinctions/cp3/MarkedPartition.lean
```

Triage each exit individually. At the reference snapshot CP2 unittest discovery ran **zero** tests. Direct execution compared 654 systems with 7,425 assertions. Make the real suite run through the normal gate. CP3 held-out P2 predicted 51 classes and found 50. Preserve the original failed prediction and its exit status. Add a separate regression that checks the exact recorded failure, the sole-unprobed-letter boundary, and the corrected result. Never bless an arbitrary nonzero exit.

Reproduce these findings before changing the relevant code.

1. In `Inventory._closure_digest` a synthetic chain M1 through M100001 lost changes at M100001 while changes at M100000 were visible. Test it in the discovery table without creating 100,001 files. Measure real affected closures. Replace silent truncation with complete reusable dependency computation or an explicit incomplete status that blocks current evidence. Cover cycles, diamonds, absent dependencies and reverse invalidation.
2. `canon_module` flattens `A.«B.C»` and `A.B.C` to the same string. A block-commented import can enter `parse_imports`. Test quoted names, namespace collisions, nested comments and modern imports against Lean. Resolve module components in their package and search path. Never silently pick a first match to certify a dependency.
3. `detect.bucket_pairs` can score every pair before applying its output limit. Profile the entire detector, including joins and subterms. Bound **work and memory** with indexed retrieval, exact structural collision checks, deterministic candidate budgets and explicit omitted work. Compare recall with exhaustive results on small shards. Stress a heavily populated bucket with at least 10,000 declarations before wider detection.
4. CP2 v1 supplies a witness for each distinct block pair. Keep that checker independent and preserve v1 compatibility. For large finite systems test a compact certificate consisting of the initial readouts, independently recomputable refinement steps and a stable final partition. Explain why every split was forced and why further splitting is unnecessary. Replay witnesses on demand. Reject unjustified oversplitting, a swapped input and a forged split.

**Turn the rule on Aleph itself.** Treat the current module-name encoding as F. Use the five component lists `[]`, `[A]`, `[A,B]`, `[A,B,C]`, `[A,"B.C"]`. Take the parent operation to drop the last component and fix the empty list. Reproduce the collision and let the quotient checker show why a boundary must survive. Then find a real consumer in module resolution or invalidation and write a regression against it. Distinguish this finite model from the actual Lean resolver. Make the first change to the IR itself explainable by the same machinery that examines borrowed mathematics.

Refactor along observed failure boundaries. Separate pure mathematics, extraction, persistence, search, verification and scheduling where that eliminates duplicated logic or makes a claim independently testable. Preserve the distinction between index schema v4, declaration and evidence schemas, and CP2 receipt versions. Version changes need deliberate migration or safe re-ingestion and tests.

## 4. Absorb the corpus at increasing depths

Start a whole-tree census early. Use the pinned Git tree, for example `git ls-tree -r -z --full-tree HEAD`, and reconcile it against available bytes, sparse paths, archives, generated sources, dependencies and separately supplied roots. Count tracked Lean paths, unique blobs, packages, modules and declarations separately. The Math README records 189,342 intake files and a later 189,504-source census. Recount today's tree. Keep missing bytes visible.

**Absorption means that Aleph can reuse the mathematics while accounting for its source.** Report the following separately, with denominators and reasons for every remainder.

| Depth | Evidence required |
| --- | --- |
| Inventoried | Path, revision, blob, content digest when available, package, owner and status. |
| Dependency-resolved | Exact import identities, environment and completeness of closure. |
| Typed | Trusted matching artifacts, elaborated type, universe and binder data, available body, dependencies and reversible expression sharing. Explicitly mark omitted proofs and opaque bodies. |
| Recognized | Typed candidate law or demand with hypotheses, substitutions, orientation, domain and source location. |
| Verified | The exact claimed relation or separating instance independently replayed with its actual hypotheses and axiom dependencies. |
| Absorbed | A reusable Aleph construction with checked instantiation and recovery of the precise claim or behavior promised. Identify the source-specific remainder and every live dependency on the original. |
| Reused | A distinct consumer or withheld family successfully uses that construction. Record the avoided work and remaining cost. |

Track partial files by declaration. Separate statement recovery, proof reconstruction, verified transport and behavior preservation. An alias, a source pointer, a stored proof body or reimporting the target theorem cannot count as independent reconstruction. Audit transitive dependencies for circularity. Keep external mathematics in place. Avoid flooding the Aleph aggregate with imports.

Start with the smallest real end-to-end demonstration while the census progresses. Scale through a representative 500-source shard, the accessible Aleph family, disjoint Math families and every feasible remaining shard. These are checkpoints, never ceilings. Reuse compatible artifacts and run one heavy build at a time under repository rules. At the reference SHA the root and FM pins are Lean 4.33.0, the nested Math package pins 4.34.1, and earlier IR evidence used 4.35.0. The same source may belong to several builds. Keep them distinct. Check actual pins and avoid mass upgrades.

Implement a documented resumable command with bounded batches, transactional checkpoints, an external cache, explicit resource budgets and machine-readable receipts. Avoid repeating full discovery per small processing batch. Test interruption, a no-op replay, a changed dependency, an absent root, a renamed file, an added package and rollback. Preserve revision-specific provenance while reusing unchanged computations. Reconcile incremental results with a clean run. Provide one command to resume the current corpus and one to ingest a new root without treating the old root as deleted. Keep large derived databases and build products out of Git. Use deterministic local machinery for the bulk work. Cache proposals and failed attempts with their terms. Do not spend on external API calls.

## 5. Make the corpus change the IR

Implement one complete loop through the production path.

1. **Extract a demand.** From an elaborated theorem or actual use site recover a report, a consumer, their types, what must be preserved, and the relevant context. Show the declaration and subexpression that justify that reading. A function occurring in a theorem is only a lead. Separate a proposed demand from a checked preservation requirement.
2. **Try existing structure first.** Search for a decoder, factorization, composition or registered representation already adequate on these terms. Demand a replayable bridge. Failure of search is unresolved. A pair with equal reports and different required answers disproves every deterministic decoder of that report.
3. **Derive the missing distinction.** Generate candidate observations by pulling a protected readout back along the separating context. Try smaller components, existing expressions and symbolic simplifications. At first you may use the entire composite. Then remove redundant information with evidence. Avoid storing raw states as a universal repair.
4. **Close under use.** Repeat until stable or record the precise frontier. Emit a proposed report, operations on its image, an old-report decoder and the proof obligations. Show necessity and sufficiency separately. A separating pair proves that some repair is required. It does not prove this particular repair is minimal.
5. **Generalize and reuse.** Abstract typed parameters and common hypotheses across different sources. Register a versioned executable schema with a recognizer, constructor, checker, examples, counterexamples and invalidation conditions. On fresh input the saved schema must change what Aleph can do without changing its source code or asking the model again. Disable it and measure the difference.
6. **Try to erase the repair.** Remove each added component, weaken a hypothesis, add an operation, then retract it. Recompute from original evidence when distinctions can merge again. On fixed terms check idempotence, independence of insertion order and equality of incremental and batch fibres. Give the projection from the new quotient to the old one when applicable.

For open or infinite domains, use symbolic Lean proofs, explicit bounded experiments or an honest unresolved result. For binary operations test both argument positions with all permitted fixed contexts. For dependent terms require typed transports. Never infer a unique coarsest repair for arbitrary constraints without proof.

## 6. Run four experiments

**A. Known results.** Recover the LLR append obstruction and the marked-partition theorem. Distinguish actual unbounded append from the four-state absorbing fixture. Replay the three-point example directly from its owners. Test a demand that changes nothing, a demand that forces refinement, a separation visible only after composition, and a demanded repair that invalidates an earlier operation. Compare actual fibres, including retained merges.

**B. A guided transfer into arithmetic.** Read `fm/lean/Aleph/1.1.0.0.161.ShadowPhaseBlindDescent.lean`, especially `hadamard_not_descends`. Use its integer report and mixer as the source of a new question. For each n from 2 through 12 use the complete carrier and operations

$$
X_n=(\mathbb Z/n\mathbb Z)^2,\qquad
F(x,y)=(x^2,y^2),\qquad H(x,y)=(x+y,x-y).
$$

Derive a single symbolic candidate for the least information required by arbitrary repetitions of H. Record the derivation, rejected rivals, exact terms and predicted fibres **before** comparing with exhaustive refinement. Save `predictions.json` as one object keyed by the decimal strings "2" through "12". Each value is a list of n² integer class labels in order n·x+y, with 0 ≤ x,y < n. Freeze a digest and revision. Keep any separately supplied answer key closed until then. Run CP2 independently, compare every pair, preserve surprises and attempt a general Lean proof. Test the role of cancellation and the coefficient domain. This problem was supplied, so it cannot satisfy experiment C.

**C. Unscripted discovery.** Freeze a deterministic selection procedure, search budget, allowed grammar and comparison metrics. Mine actual consumers from the corpus. Find at least one demand and repair outside the examples, files and specific laws named in this prompt. Require a baseline miss, a replayable witness, a generated repair, and an independent check of the newly enabled operation. Then apply the frozen schema to a different import family. Hide target solutions, proof bodies, duplicates, translated copies, aliases and dependent leaks during discovery. Record exactly what the engine, the human and the model each supplied. Count a lookup table for one finite system as a local repair. A general schema must predict results on inputs absent from its construction. If no case qualifies, report the strongest near miss and keep broadening the search within budget.

**D. Try to break the one rule.** Start with a constant readout and only total endomaps. Prove what the rule can generate. Introduce a single extra term, then erase it. Separately take a constant report on three states with lawful answer sets {p}, {p,q}, {q}. Determine whether there is a unique coarsest refinement admitting a common answer per block. Also test the three pairwise-intersecting sets {p,q}, {q,r}, {r,p}. Explain what these examples force you to distinguish between deterministic observation, lawful choice and the origin of a demand.

## 7. The next 20,000 files are a prospective test

Reserve whole families now. Before the next delivery, freeze the engine, learned schemas, split manifest, metrics and resource budget. Rehearse incremental intake with a withheld shard. When new sources arrive, score the frozen system first. Only then permit adaptation. Measure which representations survive, split, become redundant or fail. Compare cold and incremental results. Report duplicate leakage separately. Do not wait for future files to finish today's campaign.

Compare name search, normalized trees, current typed detection with Lean replay, the new engine with its learned schemas disabled, and the full engine under comparable budgets. Report verified reuse, attempted and confirmed false promotions, abstentions, missed known bridges, coverage, cost per checked reuse, peak memory, elapsed time and persistent bytes. Include schema, residual, decoder, proof and receipt costs in any compression claim. Charge for tables, exceptions and any retained source needed for replay. Report distinct classes, encoded bytes and execution cost separately. One false promotion stops promotion in the affected path until repaired and replayed. Continue independent work.

## 8. What I want back

Deliver tested changes, reproducible commands, a current census, a compact evidence ledger and a restart checkpoint. If interrupted, persist the last completed shard, the first outstanding obligation and the exact resume command. On resumption verify the checkpoint and continue. Capture every substantive run by revision, inputs, environment, command, measured result and unresolved work. A partial environment fingerprint cannot certify provenance. A failed `rfl` proves no inequality. Reject mismatched contracts, hidden hypothesis loss, `sorryAx`, stale evidence, tampered receipts and vacuous promotion. Report exact theorem statements and `#print axioms` outputs. Distinguish **PROVED**, **FINITELY CHECKED**, **MEASURED**, **CONJECTURED**, **REFUTED** and **OPEN**.

Give me one page a mathematician can read without opening the code. Identify the source use, what Aleph previously forgot, the smallest witness you found, the representation it constructed, why each added distinction was required, what it still forgets, and where the same construction worked a second time.

End with the shortest surviving rule and an account of everything it still takes for granted. Include the carrier, the first contrast, admissible contexts, comparison, demand, witness and any selection principle. For each, attempt erasure or give the smallest countermodel you found. Separate a description of existing structure from a mechanism that generates it. If two inequivalent worlds satisfy the same rule, exhibit them and identify what the rule leaves undecided. Any proposed physical consequence needs an explicit interpretation and a discriminating observation.

**The decisive question is whether Aleph can explain why a distinction had to come into existence, on precisely which terms, and why no further distinction was needed.**
