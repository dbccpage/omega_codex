# Review of [ideas.md](aleph_ir_notes.md#source-ideas) — work that waits

AuthorityEffect: None. This note reviews [ideas.md](aleph_ir_notes.md#source-ideas) against [ir_0.md](aleph_ir_notes.md#source-ir-0), [ir_1.md](aleph_ir_notes.md#source-ir-1), [ir_2.md](aleph_ir_notes.md#source-ir-2), [MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005), and the approved digest campaign. Those five notes are sections of [aleph_ir_notes.md](aleph_ir_notes.md). This review does not replace those sections. The next step is to wait for the answers in `ideas_prompts.md`. Do not start the CEGAR crate, the ablation suites, or a full Mathlib build.

The digest campaign still stands. A Math declaration moves through seven depths: inventoried, dependency-resolved, typed, recognized, verified, absorbed, reused. Mathlib stays a supplied Lake root (`mathlib4` at `d13f23b723b8a846827a245b89c10fc7d3f11612`), outside the Aleph aggregate. Lean 4.33.0 (Aleph and the repo root), Lean 4.34.1 (the nested Math package), and Lean 4.35.0 (existing `fm/aleph_ir` evidence) stay distinct toolchains. [ir_0.md](aleph_ir_notes.md#source-ir-0) says to retain LLR as a verified component and to build the broader discovery engine around it. [ir_1.md](aleph_ir_notes.md#source-ir-1) refuses a claim of one globally optimal representation. [ir_2.md](aleph_ir_notes.md#source-ir-2) inventories the corpus before absorption and keeps the sealed Hadamard answer key separate until predictions are committed. [MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) keeps external mathematics in place.

## What [ideas.md](aleph_ir_notes.md#source-ideas) proposes

[ideas.md](aleph_ir_notes.md#source-ideas) describes a five-tier CEGAR and Myhill–Nerode pipeline for about 180,000 Lean files: a kernel harvester, a Merkle store, a Rust partition refiner, an untrusted escalation sandbox, and an exact-integer MDL arbiter. Section 2 sketches the Rust types. A later paste, after the verification notice, repeats those types inside a crate named `aleph_ir`. Section 3 writes an MDL objective. Section 4 sets numeric pass bars on an ablated Mathlib benchmark.

## Blocked before any build

### B1. The pasted Rust was not run

[ideas.md](aleph_ir_notes.md#source-ideas) says, in the verification notice above the crate paste: no Rust toolchain was available, so `cargo test` has not been executed. The fixed-point logarithm and the test constants were checked arithmetically. The Python `log2_scaled` snippet earlier in the file prints a short table and the line `Monotonicity 1..1024 OK`. That printed table is not a `cargo test` run of the crate.

The paste includes `src/tests.rs` covering a SHA-256 vector, scaled logarithms, a \(\mathbb{Z}_4\) split, a \(K_3\) tie, a \(\mathbb{Z}_2\) selection refusal, and a 64-state DFA stress. None of those tests has a recorded `cargo test` exit on this machine. Treating the paste as a compiling crate would invent that exit.

Each sibling note already requires an executed check before a wider claim, and the paste does not meet any of them.

[ir_0.md](aleph_ir_notes.md#source-ir-0) ran the repository's pinned Lean 4.33.0 compiler, compiled 32 Aleph files and 7 Math files, and states: "The pilot is reproducible. The full approximately 190,000-file census remains unperformed." That pilot has measured counts. The paste has no compiler exit of its own, so it is not that pilot and it is not the census.

[ir_1.md](aleph_ir_notes.md#source-ir-1) assigns Lean to "Verify mathematical relationships" and deterministic algorithms to "Index, compare, normalize and refine." An unrun `cargo test` is not a verified relationship under that assignment.

[ir_2.md](aleph_ir_notes.md#source-ir-2) places "Repair scalability, verification and evidence defects" at stage 2, before "Inventory and progressively absorb the 180,000-plus Lean corpus." An unexecuted crate is not that repair. The same note keeps the sealed Hadamard answer key separate until predictions are committed. This review leaves that key sealed and does not use it to stand in for the missing test exit.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) section 3 says to run the existing Python suites and pinned Lean checks, and to "Record commands, exact versions, failures, skips and missing inputs," starting from `unittest discover`, `tests/run_regression.py`, the distinction scripts, and `lean fm/aleph_ir/distinctions/cp3/MarkedPartition.lean`. The verification notice in [ideas.md](aleph_ir_notes.md#source-ideas) records a missing `cargo test`. That notice is not the section 3 baseline.

Wait until the prompt for B1 is answered. The paste stays evidence inside [ideas.md](aleph_ir_notes.md#source-ideas).

### B2. Obstruction and escalation types have two shapes in the same file

Section 2 and the later `src/types.rs` paste both define `ObstructionWitness` and `EscalationAction`. The variant names match. The fields do not.

`ObstructionWitness::Collision` in section 2 stores `img_a_class` and `img_b_class` as `ClassId`. The paste stores both as `Option<ClassId>`.

`ObstructionWitness::CompositionDefect` in section 2 has `op_left` and `op_right`. The paste has one field, `op`.

`EscalationAction::FiberEnrich` in section 2 carries `schema_id: u32`. The paste carries `fiber_cardinality: u32`.

`EscalationAction::CocycleWeaken` in section 2 has `op_a` and `op_b`. The paste has one `op`.

Two further shape clashes sit beside those enums. The loop text in section 1 interns each expression with a 64-bit `NodeId`. Both struct definitions use `NodeId(pub u32)`. Section 2's `EpochReceipt` ends at `non_canonical_tie`. The paste adds `receipt_hash: Digest`. Section 1 also calls the receipt signed. Neither struct carries a signer or a signature.

The four sibling notes already refuse to treat two layouts, or a newly pasted layout, as the obstruction record.

[ir_0.md](aleph_ir_notes.md#source-ir-0) gives IR-4 the job "Equivalence, obstruction and transformation testing" and IR-5 the job "Lean-certified relationships and counterexamples." The same note says identical types can conceal different mathematical commitments. Section 2 and `src/types.rs` share variant names and conceal different fields, so neither layout is yet the IR-4 record.

[ir_1.md](aleph_ir_notes.md#source-ir-1) section 6 states: "Different mathematical tasks can require incompatible representations" and "Minimal representations are not necessarily unique." It also refuses the claim that the system can discover "the globally optimal representation of all mathematics." Choosing one of these two pastes and calling it the obstruction type would be that stronger claim.

[ir_2.md](aleph_ir_notes.md#source-ir-2) already exhibits this kind of collision inside Aleph: `A.«B.C»` and `A.B.C` both become `A.B.C`, and introducing the parent operation moves the quotient from four classes to five. The note says "Aleph's mathematics can already explain why Aleph's own representation needs to change." Stage 5, "Generate new representations when existing ones fail," comes after one representation exists. Two witness layouts are two representations.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) names the live owners: `aleph_ir/{inventory,ir,index,schemas,detect,verify,evaluate,obstruction,refine}.py`, with a schema-v4 index, and says to reconcile overlaps with `refine.py` without collapsing rejection, self-loop, absorbing-state and refusal semantics. It also says: "Preserve the distinction between index schema v4, declaration and evidence schemas, and CP2 receipt versions." Section 5 adds: "A separating pair proves that some repair is required. It does not prove this particular repair is minimal." A second pair of witness enums is a new owner, and neither paste has been shown to be the required repair.

### B3. The 180,000-file pass bars have no harvested corpus and no single toolchain

Section 4.3 states these bars for one harvested `Expr` shard of the 180,000-file corpus plus Mathlib ablations:

| Bar in [ideas.md](aleph_ir_notes.md#source-ideas) | Threshold written there |
| --- | --- |
| Anti-memorization ratio \(\rho = \lvert Q_{\text{train}}\rvert / \lvert X_{\text{train}}\rvert\) | pass at \(\rho \le 0.05\); refute above \(0.25\) |
| Net operational MDL savings \((L_{\text{raw}} - L_{\text{IR}}) / L_{\text{raw}}\) | at least 25% against Baseline 1 and Baseline 3 |
| OOD collision rate | at most 5.0 hard collisions per 1,000 unseen proof steps, and strictly below Baselines 2 and 3 |
| Ablation rediscovery (NMI) | at least 0.80 on Suites A and B; at least 0.65 on Suite C (`Filter`); refute below 0.40 on A–B |

The same section splits that corpus 70% / 15% / 15% by subject (algebra and order for training, ring theory and category theory held out, measure theory and differential geometry out of domain) and asks for a Lean metaprogram `ablate_env` that unfolds `GaloisConnection`, the algebraic hierarchy, and `Filter`.

No such harvest exists in this review. `fm/lean/Math` on `origin/main` `c3e0477ac3a64f4fbc1470731a8cd021aca1bf06` holds 190,791 `.lean` files and zero paths under `fm/lean/Math/Mathlib`. Mathlib is the Lake pin, not a directory inside Math. The Math package pins Lean 4.34.1. Aleph pins Lean 4.33.0. Prior `fm/aleph_ir` receipts use Lean 4.35.0. A pass bar that needs one elaborated corpus and one compiler cannot be scored against three pins and an unfetched Mathlib root. The four notes already say so, in their own words.

[ir_0.md](aleph_ir_notes.md#source-ir-0) compiled 32 Aleph files and 7 Math files on Lean 4.33.0 and states: "The pilot is reproducible. The full approximately 190,000-file census remains unperformed." The bars in section 4.3 are written for that unperformed census.

[ir_1.md](aleph_ir_notes.md#source-ir-1) says two hundred thousand files "are, however, prohibitive for indiscriminate semantic comparison," because they "yield approximately 20 billion unordered file pairs." The same note says: "The significant achievement would not be compressing 200,000 Lean files into 20,000 files." The 25% MDL-savings bar is a compression score of that kind, and the NMI and collision bars are semantic comparisons over an unsplit corpus.

[ir_2.md](aleph_ir_notes.md#source-ir-2) stage 3 is "Inventory and progressively absorb the 180,000-plus Lean corpus," after the reproduced dependency-invalidation defect at 100,001 dependencies. Stage 7 is "Test the frozen engine against your next 20,000 files." Scoring \(\rho\), MDL savings, NMI, and the OOD collision rate on a 70/15/15 subject split skips both the inventory and the freeze.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) section 4 says the Math README records 189,342 intake files and a later 189,504-source census, and it says "Recount today's tree." It keeps three pins distinct: at the reference SHA the root and FM pins are Lean 4.33.0, the nested Math package pins 4.34.1, and earlier IR evidence used 4.35.0. It says to start with the smallest end-to-end demonstration, then a representative 500-source shard, and that "These are checkpoints, never ceilings." It also says "Keep external mathematics in place." The section 4.3 bars assume one harvested `Expr` shard and one compiler.

### B4. A new crate named `aleph_ir` collides with the Python package and with digest-by-depth

The crate layout and `Cargo.toml` in [ideas.md](aleph_ir_notes.md#source-ideas) name the package `aleph_ir`. The live digest tool is already `fm/aleph_ir`, a Python 3.12 package (`inventory`, `detect`, `verify`, `obstruction`, `refine`, `index`) plus `lean/ExportIR.lean`. On this Windows tree the directory name `aleph_ir` is the same string as that package.

Digest-by-depth keeps Mathlib outside the Aleph aggregate. Absorbed means a reusable Aleph construction plus a ledger row for the source remainder. Importing Mathlib into `lean_lib Aleph`, or replacing the Python pipeline with this crate, is outside that meaning. [ideas.md](aleph_ir_notes.md#source-ideas) section 1 instead runs one harvester over elaborated kernel expressions for the whole 180,000-file scale and then ablates Mathlib in that same pipeline. Building that crate under the name `aleph_ir` would overturn the campaign. The four notes already assign that name and that home.

[ir_0.md](aleph_ir_notes.md#source-ir-0) ends with: "My recommendation is to retain LLR as a verified component and build the broader mathematical discovery engine around it." A new crate that takes the directory name `aleph_ir` displaces the home of that component.

[ir_1.md](aleph_ir_notes.md#source-ir-1) gives the persistent IR the job "Retain discovered mathematical structures," and section 6 says "Different mathematical tasks can require incompatible representations." The Python package and the Rust paste are two representations. On this Windows tree they cannot share the directory name `aleph_ir`. The same section says discoveries should accumulate so that "You should not have to purchase the same reasoning twice."

[ir_2.md](aleph_ir_notes.md#source-ir-2) stage 1 is "Adversarially review and refactor Aleph IR." The interesting example in that note is inside the existing inventory, which conflates `A.«B.C»` with `A.B.C`. The assignment starts from that implementation. It does not start by occupying the same name with a new Cargo package.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) opens with "starting in `fm/aleph_ir`" and lists the Python modules, `lean/ExportIR.lean`, and `llr/` as the work to read before adding definitions. It says: "Do not spend the campaign reimplementing a known quotient or renaming existing mathematics." Section 4 defines Absorbed as "A reusable Aleph construction with checked instantiation and recovery of the precise claim or behavior promised" and requires "the source-specific remainder and every live dependency on the original." It also says "Keep external mathematics in place. Avoid flooding the Aleph aggregate with imports."

### B5. The MDL objective is not one formula

Section 3 titles the score an exact two-part objective, then displays three terms:

\[
L(Q,\mathcal{T}) = L_{\text{model}}(Q,\mathcal{T}) + L_{\text{data}}(X \mid Q) + L_{\text{obstruction}}(Q,\mathcal{T}).
\]

The same section says \(\log_2\) comes from precomputed integer lookup tables. The later implementation note and the Rust paste describe `log2_scaled` as Q60 binary squaring rounded to Q16, not a table. \(\lambda_{\text{fiber}}\) is restricted to \(\{0, 1\}\). The Pareto row in section 4.3 then varies soft-probe thresholds, which that pair of values does not name.

The tie-break list stops at `CommitmentDrop` (rank 4). The enum also has `HardRefusal` at rank 5. Section 1 step 5 offers repairs E1 through E4 and omits rank 0 `PartitionSplit` from that sentence, while the enum ranks `PartitionSplit` first. An implementer cannot score a candidate until one of these readings is the formula.

The MDL section also claims that, at \(\lambda_{\text{fiber}} = 0\) and with zero hard collisions, the global minimum is provably the Myhill–Nerode quotient. That sentence is part of the blocked formula. This review does not re-prove it. The four notes already withhold a unique minimum.

[ir_0.md](aleph_ir_notes.md#source-ir-0) states the compression criterion as a question: "What is the smallest representation of a mathematical construction that remains adequate under every permitted subsequent operation?" The pilot table leaves 15 relationships unresolved. The \(\lambda_{\text{fiber}} = 0\) sentence is not that question, and it is not one of the Lean checks in the pilot table.

[ir_1.md](aleph_ir_notes.md#source-ir-1) section 6 states: "I would not claim that the system can automatically discover the globally optimal representation of all mathematics." It lists "General mathematical equivalence is undecidable" and "Minimal representations are not necessarily unique." It also says the significant achievement "would not be compressing 200,000 Lean files into 20,000 files." The \(\lambda_{\text{fiber}} = 0\) sentence is that stronger claim.

[ir_2.md](aleph_ir_notes.md#source-ir-2) puts a different rule under test: "Keep exactly the distinctions that some permitted continuation can expose," and it tells the reader to attack that rule. The three-term display of \(L\) is a second scoring rule. The same note says that, given a constant observation and exclusively total operations, the proposed rule cannot generate the first observable distinction. A scorer that assumes the Myhill–Nerode quotient is already the minimum skips that obstruction.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) says: "Distinguish equivalence, a canonical representative, an executable encoding, and minimum storage. Prove each claim you make on its own terms." Section 5 says a separating pair "does not prove this particular repair is minimal," and "Never infer a unique coarsest repair for arbitrary constraints without proof." Section 6 experiment D asks the reader to determine whether a unique coarsest refinement exists; it does not grant one. Section 8 requires the status words PROVED, FINITELY CHECKED, MEASURED, CONJECTURED, REFUTED, and OPEN, and it says: "If two inequivalent worlds satisfy the same rule, exhibit them and identify what the rule leaves undecided." Until one expression for \(L\) is chosen and proved on stated terms, the \(\lambda_{\text{fiber}} = 0\) sentence stays CONJECTURED.

### B6. One harvester does not match the three roots already decided

Section 1 says parsing raw `.lean` text fails and the pipeline uses only elaborated kernel expressions from `.olean` environments, in one import DAG, with a 64-bit `NodeId` in the prose. The digest campaign's first typed shard is the Lean 4.33.0 subset already built by the root project (`DitaTorus`, `Computation`, `BornObserver`, `NumberTheory`, `FiniteToContinuum`, `PhaseKernels`). Imports that leave that subset, including `Mathlib.*`, stay external. Mathlib is attached only when a person asks for that part.

[ideas.md](aleph_ir_notes.md#source-ideas) gives no command for which package root, which `lean-toolchain` file, and which `.olean` directory the harvester reads. Building `ablate_env` against Mathlib, or `lake build` of the default `OAI` target, is the step this campaign postponed. The four notes already name a smaller first read and a repair that must precede a long import chain.

[ir_0.md](aleph_ir_notes.md#source-ir-0) used the pinned Lean 4.33.0 compiler on 32 Aleph files and 7 Math files, and it states that the full approximately 190,000-file census remains unperformed. One harvester over that census is the walk [ir_0.md](aleph_ir_notes.md#source-ir-0) says was not performed. The recommendation there is to retain LLR and build the discovery engine around it.

[ir_1.md](aleph_ir_notes.md#source-ir-1) calls programmatic indexing of two hundred thousand files feasible and calls indiscriminate semantic comparison prohibitive. One elaborated-kernel harvester over a single import DAG of that scale is the indiscriminate reading. The same note assigns Lean to verify relationships, which is a check on a stated pair, not one `.olean` directory for every package root.

[ir_2.md](aleph_ir_notes.md#source-ir-2) stage 3 is inventory and progressive absorption of the 180,000-plus corpus. The note says: "I also reproduced a dependency-invalidation defect at 100,001 dependencies and incorporated its repair into the assignment." A harvester that walks one import DAG of about 180,000 files meets that defect before the walk is evidence. Stage 7, the next 20,000 files, comes after the engine is frozen.

[MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) section 3 requires the closure-digest repair: a synthetic chain M1 through M100001 lost the change at M100001, and silent truncation must become complete computation or an explicit incomplete status that blocks current evidence. Section 4 says to start with the smallest end-to-end demonstration while the census progresses, then a representative 500-source shard and the accessible Aleph family, to keep Lean 4.33.0, 4.34.1, and 4.35.0 distinct, and that "The same source may belong to several builds." Absorbed still means a source-specific remainder and every live dependency on the original, and "Keep external mathematics in place." The digest campaign's first typed shard, which follows that smallest-first order on the Lean 4.33.0 root, is `DitaTorus`, `Computation`, `BornObserver`, `NumberTheory`, `FiniteToContinuum`, and `PhaseKernels`. `Mathlib.*` stays external until a person asks for that root. [MUSE-IR-005.md](aleph_ir_notes.md#source-muse-ir-005) does not name those six targets; it does require the smallest demonstration, the distinct pins, and external mathematics left in place.

## What can proceed without these answers

Nothing in B1–B6. Inventory repairs already named on the digest plan (closure digest past 100,000 modules, quoted module names, detector work bound) are a different task. They are not authorization to compile this paste, to fetch Mathlib, or to score \(\rho\), MDL savings, NMI, or the OOD collision rate.

The sealed Hadamard answer key stays sealed. This review does not use it.
