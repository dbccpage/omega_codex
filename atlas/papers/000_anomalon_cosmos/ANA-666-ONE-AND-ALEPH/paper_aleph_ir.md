# When must Aleph remember a distinction?

**Aleph IR research plan and decisions B1–B6**  
**AuthorityEffect: None. Disposition: WAIT.**

Aleph should earn a new representation by showing what a consumer could do with it that the old report made impossible. The smallest convincing result would fit on one page: a declaration supplies a demand, two inputs agree under the old report, a permitted continuation separates them, a checked repair explains both the split and the merges that survive, and a second family uses the repair. An inventory, a small quotient, and a short encoding each answer a different question.

The decisions below specify the design. Slice 0, the five-path component boundary, is commissioned in `lean4/ComponentBoundary.lean`, in `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py`, and in the production crate `src/aleph/ir`. A source inventory of `fm/lean/Aleph` and of `bignum-main`, measured with the repaired import parser, is recorded at the end, followed by elaboration of the two size-2 pairs on Lean 4.33.0. Ablation, harvest, the MDL scorer, and a full Mathlib build still wait.

## A distinction we can explain to a reader

Take two module paths, one with components `[A, "B.C"]` and one with components `[A, B, C]`. Flattening components with a dot displays both as `A.B.C`. Now ask for the displayed name of the parent. The first yields `A` and the second yields `A.B`. Any function of the flattened string alone must return the same answer on both. That proves a component boundary matters to this consumer.

The five-state fixture adds the empty path, `[A]` and `[A,B]`, with parent fixing the empty path. Flattening initially gives four classes. The two paths above constitute the sole ambiguous pair. Splitting it leaves five singleton classes, so parent descends and no further split is possible. This is a proof on five inputs. Moving to a Lean module resolver requires a separate check of quoted components, package identity, search paths and ambiguous imports. The supplied [ir_2.md](docs/aleph_ir_notes.md#source-ir-2) reports the finite checker result. A later slice should replay it and exhibit a real resolution or invalidation decision repaired by preserving that boundary.

**Theorem on fixed terms (paper proof).** Give one participant a carrier $X$, an observation $O$ comprising the report and protected readouts, and admitted deterministic total operations $G$ on that carrier. Include the empty word. Define

$$
x\sim y \quad\Longleftrightarrow\quad
  \forall w\in G^*,\ O(w(x))=O(w(y)).
$$

The empty word gives a decoder from the realized quotient to $O$. Prepending a generator to each tested continuation proves stability, so $[x]\mapsto[g(x)]$ is well defined. Conversely any stable equivalence that preserves $O$ preserves $O\circ w$ by induction on word length. Every such equivalence therefore refines $\sim$. This gives the unique coarsest partition on these terms, up to class labels. Finite exhaustive refinement begins at equality of $O$, splits by inverse images until stable, and can make at most $|X|-|X/\ker O|$ strict increases in block count. A separating word proves necessity. Decoding and stability prove sufficiency. Neither construction selects a canonical representative or proves minimum byte length.

Keep types, observers and equality conventions in the terms. For partial operations, specify what the participant observes when an operation refuses and at which step. For binary operations, test the admitted contexts in both slots. Dependent arguments require typed transports. With missing transitions or an exhausted search budget, return the unexamined frontier. With constant $O$ and only total operations, every pair agrees after every word. The rule forgets everything on those terms. The origin of the first contrast or demand remains open.

## B1. Preserve the paste as a sketch

Choose the rewrite path. Keep the pasted crate in [ideas.md](docs/aleph_ir_notes.md#source-ideas) as design history. A future implementation can reuse an algorithm or a test vector after checking it against B2 and B5. Compiling an unchanged copy first adds no evidence about the chosen contract. The verification notice records an arithmetic check of logarithm constants and no executed `cargo test`. The pilot's Lean results belong to a different artifact. The first Rust test claim must name the actual revision, command, toolchain, tests discovered, exit and failures of the rewritten crate.

## B2. One versioned wire contract

Use the following field list for **refiner schema v1**. This is a proposed contract for the later Rust component. It has its own version independently of the Python index, declarations, evidence records and CP2 receipts.

`NodeId` is **u32**, a dense handle local to one immutable shard manifest. `ClassId`, `OpId` and `ReportId` are u32 scoped to the relevant partition or registry. A persistent expression reference uses its shard manifest plus node handle, or a content digest with canonical bytes available for equality checks. Check capacity including exclusive-end offsets before allocation. Split an oversized shard or record a capacity limit. Never truncate an ID. `Digest` is 32 SHA-256 bytes.

| ObstructionWitness variant | Ordered fields |
|---|---|
| Collision | `a: NodeId, b: NodeId, shared_class: ClassId, op: OpId, img_a_class: Option<ClassId>, img_b_class: Option<ClassId>` |
| MissingImage | `op: OpId, unreached_target: ReportId` |
| CompositionDefect | `op_left: OpId, op_right: OpId, a: ClassId, b: ClassId, lhs_witness: NodeId, rhs_witness: NodeId` |
| SelectionSymmetry | `base_class: ClassId, symmetry_op: OpId, fiber_size: NonZeroU32` |
| JointGluingFailure | `conflict_cycle: Vec<(ClassId, OpId)>` |
| DiagonalWitness | `representation_class: ClassId, fixed_point_free_op: OpId` |

`Some(c)` means a defined successor in class $c$. `None` means a checked, observable refusal under a contract with one refusal outcome. Unknown input or an absent edge cannot produce `None`. Use explicit option tags, preserving the full ID range. A rejection, an actual self-loop, an absorbing state and an observed refusal each retain their declared behavior. A system with several distinguishable refusal outcomes needs those outcomes represented before this contract can accept it. Identify the composition diagram and its side order in the terms manifest. A witness points into evidence: for example, checking a missing image requires complete coverage of the stated domain, and a conflict cycle earns a minimality claim only after a separate check.

| EscalationAction variant | Ordered fields | Rank |
|---|---|---:|
| PartitionSplit | `splitter_class: ClassId, op: OpId` | 0 |
| BaseCover | `unrolled_cycle: Vec<ClassId>` | 1 |
| FiberEnrich | `target_class: ClassId, schema_id: u32` | 2 |
| CocycleWeaken | `op_a: OpId, op_b: OpId, cocycle_table: Digest` | 3 |
| CommitmentDrop | `dropped_op: OpId` | 4 |
| HardRefusal | `reason: Digest` | 5 |

Bind the schema registry to the run manifest. A schema identifies the actual fiber observations, their checker and decoder. Cardinality alone would identify many inequivalent repairs. Keep both operations in a cocycle repair. A change of terms must identify the old and new contracts. A weakened or dropped protected demand can never pass the old comparison. A permitted drop of a soft demand is recorded and scored against the original evaluation workload.

| EpochReceipt field, in wire order | Type and meaning |
|---|---|
| schema_version, epoch | u32, u64. Use version 1 and start at epoch 1. |
| prev_receipt, run_manifest | Digest, Digest. Use a zero predecessor at genesis. The manifest binds inputs, initial partition, environment, checker, registries, observations, commitments, scorer configuration and budgets. |
| partition_merkle_root, forcing_witnesses | Digest, vector of Digest. Record the resulting partition and sorted distinct replayable witnesses. |
| action, decision_record | EscalationAction, Digest. The decision record binds the candidate set, checked outcomes, resulting terms, score components, exclusions and any tied alternatives. |
| mdl_before, mdl_after | Tagged score in each position: finite Q16 u128, hard-infeasible, or unscored with a reason digest. |
| non_canonical_tie, receipt_hash | Boolean, Digest. Record a tie between distinct equally ranked candidates before the deterministic digest choice. |

The receipt is **hash-linked and unsigned**. It has no named signer, signing key or signature field. Compute its hash over the schema-specific domain tag and every preceding field in the displayed order, excluding the hash itself. Use big-endian fixed-width integers, explicit variant tags and length-prefixed vectors. Sort sets by canonical bytes and retain order in sequences such as a cycle traversal. Bind or canonically number classes before hashing. A replay checks the input manifest, predecessor, candidate, witness and resulting partition, then recomputes the hash. Authorship would require a separately specified signature protocol.

## B3. Register hypotheses now and score them only on counted evidence

The four families of thresholds are prospective empirical hypotheses. They do not gate starting a shard. Freeze the protocol before inspection, publish counts alongside rates, and record intermediate outcomes between a target and its stated refutation boundary. Failure speaks to the measured shard and specified comparison.

| Hypothesis | Quantity and interpretation |
|---|---|
| Anti-memorization | $\rho=\lvert Q_{\rm train}\rvert/\lvert X_{\rm train}\rvert$. Target ≤0.05, refutation band >0.25. Report exact counts. |
| MDL savings | For each of Baseline 1 (raw hash-consed terms) and Baseline 3 (frequency compression), report $(L_b-L_{IR})/L_b$ on the same finite workload and code convention. Target ≥25% against **each**. Also report actual serialized sizes, decoder, residual, evidence and retained-source costs separately. |
| OOD transfer | Per 1,000 evaluated unseen proof steps under a frozen schema, count distinct hard collision events using a fixed step/event identity. Target ≤5.0 and strictly lower than Baselines 2 (syntactic hashing) and 3. Record unseen inputs, abstentions, unsupported steps and coverage for every method. |
| Rediscovery | On the same aligned, labelled items, use arithmetic-normalized mutual information $2I/(H_1+H_2)$. Target ≥0.80 separately on A and B and ≥0.65 on C. Below 0.40 on A or B is a prespecified failure for that suite. Check whether C actually shares a construction across domains. Record degeneracies as unscored. |

For this design $X_{\rm train}$ means **distinct admitted, typed expression nodes** in the frozen discovery split under one root, pin and equality/interning convention. Publish the node-to-shard manifest, count only nodes the admission contract covers, and deduplicate across selected modules by checked structural identity. Record excluded nodes and reasons. File paths, declarations, visits to a shared subterm and external pins have different denominators. A missing harvest leaves the denominator **unknown**. A zero denominator is unscored. A missing proof trace precludes a per-step metric even if an expression shard exists. Do not infer tactic transitions from a final kernel term.

Hold out import families and their dependent leaks before training. Remove aliases, duplicates and solution-bearing bodies across splits, document shared prerequisites, and report the achieved split sizes. The proposed 70/15/15 shares are planning targets. Evaluate frozen schemas on new inputs through a specified recognizer and record out-of-support cases. A partition of the training nodes by itself makes no prediction on a new node. Any unsound promoted merge invalidates that evidence path regardless of its score.

## B4. Keep separate owners

Reserve **`fm/aleph_refiner/`** for a possible Cargo package named **`aleph-refiner`**. This is the proposed location if execution is commissioned. Keep `omega_engine_one_aleph_ir` as the Python digest and discovery owner. Start from its extractor, inventory, indexed retrieval, Lean replay, LLR and CP2 independent checker. A Rust component would consume immutable manifests and return checked finite proposals through a versioned interface. Its first justification would be a measured bottleneck and agreement with the existing checker.

Mathlib remains a separately supplied Lake root. An absorbed construction enters Aleph with a checked instantiation, precise recovery claim, source-specific remainder and live dependency list. Keep Mathlib outside `lean_lib Aleph`; wholesale `import Mathlib` would defeat that dependency accounting.

**Commissioned homes.** The application remains `omega_engine_one_aleph_ir`. Production Rust is the package `aleph-ir` at `src/aleph/ir`. The Lean check lives in this paper's `lean4/`. The earlier proposal of a separate package `fm/aleph_refiner` named `aleph-refiner` is not the location in use.

## B5. Freeze one scoring rule and separate its proof obligation

For a nonempty complete finite workload, let $n=|X|$, $q=|Q|$, $r$ be the number of active observable report labels, $s_c=|c|>0$, and $d_g$ the number of blocks with a defined transition under operation $g$. Let $w$ count distinct unresolved soft collision records keyed by the ordered operation and canonical unordered pair of input nodes on the frozen workload. Let $e$ be the whole-bit size of the canonical auxiliary payload needed to interpret the model beyond the costed tables, including masks for partial domains, schema and cover data, and any nonshared dictionary. Publish the payload and the common side information for all baselines. Define $S=2^{16}$, $h(k)$ as the Q16 integer logarithm below and $\delta(q)$ as the whole-bit Elias-delta length for a positive integer. On hard-feasible candidates the single score, in units of $1/S$ bit, is

$$
\begin{aligned}
L_\lambda ={}&
 S\,[\delta(q)+e]+q\,h(r)+\sum_{g\in G}d_g h(q)\\
 &+\sum_{c\in Q}s_c\,[h(n)-h(s_c)+\lambda h(s_c)]\\
 &+w\,[h(n)+h(r)] .
\end{aligned}
$$

The three lines charge model, data and soft exceptions. A witnessed hard violation has score $+\infty$ represented by the hard-infeasible tag. Incomplete hard checks, empty inputs, arithmetic overflow and budget exhaustion give unscored outcomes with reasons. Use checked integer arithmetic, keep the breakdown and use no floating point. This is an exact integer evaluation of a specified **MDL proxy**. Its idealized table widths and exception price are not a decodable bitstream. A claim about lossless storage requires an actual encoding, a round-trip, and measured bytes.

**One logarithm.** For positive u64 $k$, compute $b=\lfloor\log_2 k\rfloor$ by bit length. Normalize $k/2^b$ to Q60 by shifts, flooring a right shift. Square the Q60 integer in u128 and shift right 60. Append a one if the result is at least $2^{61}$, halving it by a right shift in that case. Otherwise append a zero. Repeat 17 times starting from an empty fractional bit string. For its resulting integer $f$, return $S b+\lfloor(f+1)/2\rfloor$. Thus $h(1)=0$; zero is outside the domain. This defines the approximation including rounding. Table lookup has no normative role. With $j=\lfloor\log_2 q\rfloor$, $\delta(q)=j+2\lfloor\log_2(j+1)\rfloor+1$.

**Two fiber modes.** Use exactly $\lambda\in\{0,1\}$. Zero prices operational forgetting. One charges the flat within-fiber residual. At one the entire data line reduces identically to $n\,h(n)$, a useful arithmetic invariant. A soft-probe sensitivity study varies a separately versioned probe manifest and holds the fiber mode fixed. Compare candidates only on the same terms and workload.

**Selection.** Require independent hard-feasibility replay first. Among eligible repairs minimize the tuple $(0,L_\lambda,\mathrm{rank},q'-q,\mathrm{partition\_root},\mathrm{candidate\_digest})$ lexicographically, using signed growth. The final digest covers canonical action, terms, auxiliary schema and evidence, resolving distinct actions with the same partition. Deduplicate identical packets first and verify canonical bytes on a digest collision; an unresolved collision blocks selection. Flag distinct candidates tied through growth and retain every tied alternative. Digest order chooses a reproducible representative. For an optional soft change, retain the existing feasible model unless the *total* score strictly falls. For a hard defect, restoring the contract takes priority over cost. Rank 5 `HardRefusal` is a terminal receipt outside the minimization. Record it when a checked obstruction remains and no authorized candidate repairs it among those evaluated. Record incomplete enumeration as such; a timeout cannot establish impossibility. A refusal leaves the partition and its score unchanged and binds its reason in the decision record.

**Proof status.** The fixed-terms coarseness theorem above has a paper proof. The assertion that the general scorer at $\lambda=0$ always minimizes at that quotient is **CONJECTURED** and unavailable as an implementation assumption. Even on one carrier, a soft exception charge can reward distinguishing a pair the hard operations never separate. A narrower theorem could fix total deterministic operations, a fixed report alphabet and auxiliary cost, no soft exceptions, and only stable refinements as competitors. It would still need to show monotonicity for the actual fixed-point score, handle equal scores, and say whether it proves a minimizer or uniqueness. Keep claims about covers, selection and minimum storage separate.

## B6. First typed shard

Use the **repository-root `omega_codex` Lake package** (`./lakefile.toml`, `./lean-toolchain`, `leanprover/lean4:v4.33.0`). The six allowed target names are **DitaTorus, Computation, BornObserver, NumberTheory, FiniteToContinuum, PhaseKernels**. Resolve their module memberships from that manifest, including explicit globs. Read only matching artifacts from that build environment, normally under the root's `.lake/build/lib/lean/`, after checking their source, pin and ownership. A missing artifact is an outstanding input. Modules from a nested build with the same source path do not substitute for it. The root target selection and pin were checked against the reference revision. [Root Lake manifest](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lakefile.toml) · [Root toolchain](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lean-toolchain)

Record each import leaving the shard, including bare `Mathlib` and every `Mathlib.*`, as external with its identity and resolution status. Mathlib closure at this stage is incomplete. Block promotions that require that closure. Keep the nested Math 4.34.1 package and historical 4.35.0 IR evidence in separate manifests. Leave the `mathlib4` pin `d13f23b723b8a846827a245b89c10fc7d3f11612` unfetched. Reading sources for a census and certifying a declaration at typed depth are separately counted activities.

## Campaign sequence after a separate instruction to proceed

| Slice | Work and acceptance evidence |
|---|---|
| 1. Reproduce the baseline | Pin revision, owner map and environment. Replay Python, CP2–CP4, LLR and applicable Lean checks. Verify CP2 actually discovers tests. The supplied baseline reports 654 systems and 7,425 assertions under direct execution. Preserve CP3's failed prediction of 51 classes against 50, including the exact failure and its separate corrected regression. |
| 2. Make evidence trustworthy | Replay the 100,001-dependency invalidation and prove the tail change reaches dependents or marks closure incomplete. Test cycles, diamonds, missing modules, nested comments, quoted names and ambiguous roots. Bound work before pair scoring, measure recall against exhaustive small cases, and profile one 10,000-declaration bucket. Keep CP2 v1 replayable. Test any compact certificate against a forged split, unnecessary refinement and swapped input. |
| 3. Trace one demand through the existing IR | At B6 scope, connect source and owner (IR-0), elaborated binders and expression (IR-1), operations and dependencies (IR-2), candidate law (IR-3), witness or bridge (IR-4), and a replayed Lean claim or counterexample (IR-5). Preserve universe, type, hypotheses and available bodies. Search for existing descent or reconstruction first. A failed search or failed `rfl` leaves the relation open. |
| 4. Admit a repair and try to erase it | Cite a specific use site and preservation obligation. Pull the protected readout back along a separating continuation. Minimize the repair by erasure, exhibit the old-report decoder and induced operations, and test a new demand that breaks an old map. Compare complete fibres across batch, incremental, reordered and repeated runs. On retraction permit merges from original evidence. |
| 5. Test discovery and transfer | Run the four experiments below on separate manifests. Register a versioned schema with recognizer, constructor, checker, counterexamples, dependencies and invalidation terms. Measure whether it enables a checked operation in a second import family. Disable the schema and repeat under the same budget. |
| 6. Scale by evidence depth | Start with one complete declaration, then a representative 500-source shard, accessible Aleph families and disjoint Math families as their roots become available. Reconcile tracked paths, blobs, modules, declarations and missing bytes. Count every declaration independently at inventoried, dependency-resolved, typed, recognized, verified, absorbed and reused depth. Record the denominator and remainder at each depth. |
| 7. Freeze for prospective intake | Before the next 20,000 files, freeze engine, schemas, root and split manifests, budgets, baselines and metrics. Rehearse interruption, rollback, no-op replay, renamed or changed dependencies and adding a root. Compare incremental output to a clean run. Score the new families before adaptation. Report verified reuse, false promotions, abstentions, misses, elapsed time, peak memory, persistent bytes and cost per checked reuse. |

The existing pilot in [ir_0.md](docs/aleph_ir_notes.md#source-ir-0) reports 32 Aleph and seven Math files, 2,415 declarations and 29 candidate pairs. Twelve pairs were definitionally equal, one more logically equivalent, one separated by counterexample, and 15 remained unresolved. Seven of the twelve definitional equalities had different expression trees. Those are historical pilot measurements. The review's 190,791 tracked Math source paths at the reference revision are a tree count. Neither supplies a training-node count or an observed savings rate.

**Four discovery experiments.** A recovers known append and marked-partition results and checks a separator visible only after composition. B is guided Hadamard transfer. An independent entrant freezes symbolic derivation, competing candidates, all predicted fibres for moduli 2–12, revision and digest before any exhaustive comparison or access to the answer key. Compare fibres modulo relabelling and keep every surprise. **Provenance disclosure:** the authoring session opened the supplied oracle before a prediction freeze. It produced no predictions and did not execute the oracle. Exclude this session from blind discovery credit; give a fresh entrant only the public problem and inputs. C freezes a selection rule and search budget, mines an unnamed consumer, records a baseline miss and checked repair, and tests reuse on an independent family. D attacks the construction rule. For lawful answer sets `{p}, {p,q}, {q}`, the middle state may join either end; the two coarsenings are incomparable. For `{p,q}, {q,r}, {r,p}`, every pair admits a common answer and the triple admits none. Deterministic continuation equivalence and lawful selection have different hypotheses.

The proposed **Mathlib ablation suites** are a separate future benchmark: A for Galois and closure structures, B for the algebraic hierarchy, C for filters across domains and D for obstruction and refusal controls. Their labels are independent of the four discovery experiments. Pin the supplied root, align gold labels, specify observable traces and budget, audit leakage and count the shard before scoring. The resource estimates and pass bars in [ideas.md](docs/aleph_ir_notes.md#source-ideas) remain forecasts.

**Receipt for a substantive result.** Give the revision and environment, source declaration and typed demand, original report, separating inputs and continuation, replay command and exit, repair and old-report decoder, attempted erasures, remaining merges, second consumer, source remainder and measured cost. Distinguish PROVED, FINITELY CHECKED, MEASURED, CONJECTURED, REFUTED and OPEN. Distinguish verified transport from independent reconstruction by auditing transitive dependencies, and record axiom dependencies for Lean claims. At a checkpoint record the last completed shard, first open obligation and exact resume command.

**Surviving rule.** Keep exactly the distinctions that a permitted continuation can expose to a protected observation. This rule takes a carrier, contrast, comparison, permitted contexts and a demand as inputs. A witness can force a split once those terms exist. Choosing the terms, choosing among lawful repairs, and discovering a reusable encoding each need their own evidence.

**Present disposition: SLICE 0.** B1–B6 remain the design. The five-path boundary is the checked component witness. The source inventory and the four-file elaboration below are measurements on revision `079cb43ad88`. Ablation, harvest, the MDL scorer, `aleph_ir.detect`, `aleph_ir.verify`, and a full Mathlib build remain open.

## Source inventory at 079cb43

The Lean sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. `fm/lean/Aleph` and `fm/lean/External` were clean at that revision. The parser under test is the uncommitted worktree edit of `omega_engine_one_aleph_ir/aleph_ir/inventory.py`. The pinned toolchain string is `leanprover/lean4:v4.33.0`. No checked toolchain was supplied, and `compile_status` stays `not_attempted`. `classification = ok` means the file was read as Lean source. `src/aleph/ir` was not changed. The scan databases were written outside the repository.

### AIR-C07. Import lines and the Aleph source graph

**Statement** `[AIR-C07]` (**Measured**). On this parser, `import all Foo` stores the target `Foo` and the modifier `all`. A plain import of the same target keeps that modifier. `public` and `private` are modifiers and are not inputs to `dep-fp/v1`. A line that begins as an import and does not finish as module names plus an optional `--` comment adds one anomaly and no target. Import lines whose file is not `.lean` are side records. They leave the Lean graph.

**Holds On (Terms)** The module root for Aleph is `fm/lean`, so `Aleph/Foo.lean` is `Aleph.Foo`. `package` is not a name prefix. The fingerprint version string is `dep-fp/v1`. A complete certificate is empty unless `closure_status` is `complete`, and then it equals the fingerprint. Modifiers are stored on the record and compared by the resume key. They are not hashed into the fingerprint.

**Discharges / Extends** The Aleph inventory command was `python -m aleph_ir.inventory` on `fm/lean/Aleph` with `--module-root fm/lean`, `--revision 079cb43ad88cc92920406835325faca42f83d7eb`, `--package aleph`, and `--pinned-toolchain leanprover/lean4:v4.33.0`. It saw 920 files in 17.5 seconds: 910 Lean files classified `ok` and 10 non-Lean files classified `unsupported`.

| Aleph edge count | Pre-repair inventory | Repaired parser |
|---|---:|---:|
| Resolved | 1108 | 1108 |
| External | 404 | 403 |
| Unsupported, Lean-graph | 17 | 0 |
| Non-Lean origin | counted in the 17 | 17 |
| Unresolved edges | 421 | 403 |
| Unresolved module names | 287 | 278 |
| Complete certificates | 530 | 536 |
| Ambiguous, missing, duplicate identities | 0 | 0 |

The 17 non-Lean origin edges are the Python import lines in `0.8.3.5.1.CosmosLadderWitness.py`, `Education/build_aleph_dag.py`, `Education/validate_taxonomy.py`, and `check_import_boundary.py`. Their tokens are `collections`, `hashlib`, `json`, `os`, `re`, `subprocess`, `sys`, and `tomllib`. Those eight names, plus the prose token below, are the nine names that left the unresolved set.

`fm/lean/Aleph` contains no line of the form `import all`. Under `fm/lean/External`, 28,084 files were read as text. 127 Lean files contain 218 such lines. Each line contributes one target. The target roots are `CslibFrontier` 176, `CslibFrontierTests` 25, `Mathlib` 5, `Batteries` 4, `Init` 4, `Complexitylib` 2, and `Physlib` 2. No target remains the bare name `all`, and the text parse reported no anomaly. One recorded line is `import all CslibFrontier.Computability.Circuit.Encoding.Combinators` in `cslib-frontier-main/CslibFrontier/Computability/Circuit/Boolean/BatcherPayload.lean`. This text parse does not rebuild the External union graph. The pre-repair union counts remain the baseline for those 28,059 Lean files.

**Counterexamples / Excluded Scope**

countermodel: In `0.8.6.0.0.ProposalFidelityCore.lean` the prose line `import wiring is not yet verified (see RECEIPT lake fence).` was stored by the unanchored parser as the module `wiring`. The repaired parser records one anomaly and no target. That file, and the five Lean files whose only obstruction was this edge (`0.2.3.1.5.FutureFaithfulCompression.lean`, `0.8.6.0.1.ReentryScopeFuel.lean`, `0.8.6.0.2.DetectorCustody.lean`, `0.8.6.0.3.AuthorityFirewall.lean`, and `0.8.6.1.0.OperadicInterface.lean`), change from incomplete to complete. That is the whole of the 530 to 536 certificate change.

obstructs: A prose line that merely begins with the word `import` is still seen. `0.4.4.0.8.Breaking.lean` and `1.2.0.0.32.LocalStrategyCapacity.lean` each gain an anomaly from `import.` and `import,`. Their target lists and closure status stay as they were. Block comments are not skipped. The 218 `import all` lines are not yet edges in a rebuilt External inventory, so they do not change the pre-repair union totals. The 99 files under `Aleph/AlephExternal` were not edited, and this scan does not decide whether their module identity is `AlephExternal` or `Aleph.AlephExternal`.

**Lean / Rust / Receipt Pointers** No `lake` build and no change to `src/aleph/ir`. From `omega_engine_one_aleph_ir`, `py -3.12 -m unittest` on the inventory, fingerprint, contract, production, and remediation modules ran 145 tests. The inventory modules passed. Two failures are outside this parser: `test_remediation_slice_b` compares a `Path` string that uses a backslash on Windows, and a local Lean environment digest left `Init` unresolved.

### AIR-C08. Smallest complete source closures

**Statement** `[AIR-C08]` (**Measured**). Among complete certificates, rank by closure size, then by the number of direct edges, then by path. Drop a closure that contains `Aleph.AlephExternal` or an unresolved edge whose root is `Mathlib`, `Batteries`, `Init`, `Std`, or `Lean`. The minimum may be a file that imports nothing. The minimum among closures with at least one edge is the first pair that carries a dependency.

**Holds On (Terms)** A closure is eligible only when `closure_status` is `complete` and the certificate equals the stored `dep-fp/v1` digest. The digest was recomputed from the stored source hashes and the resolved import names, with modifiers left out. Both selected pairs matched that recomputation. The bignum module root is the checkout directory `fm/lean/External/bignum-main`.

**Discharges / Extends** The Aleph filter removed 0 of the 536 certificates. The bignum filter removed 0 of the 16. The bignum inventory saw 42 files in 0.8 seconds: 41 Lean files classified `ok`, one non-Lean file, 69 resolved edges, one external edge, and 16 complete certificates, the same certificate count as the pre-repair bignum inventory. The external edge is `Bignum/Memory/Lemmas.lean` importing `Batteries.Data.Nat`. That file stays incomplete.

| Tree | Role | Path | Closure |
|---|---|---|---|
| Aleph | Minimum, no edge | `0.0.0.0.0.Mark.lean` | `Aleph.«0.0.0.0.0.Mark»`, digest `100736afae05a6db5e5a4e7af7c5f6f4da1ceb2d0373f0a2e2e358c3510856d3` |
| Aleph | Minimum with an edge | `0.0.0.0.1.Relation.lean` | imports `Aleph.«0.0.0.0.0.Mark»`, digest `f9f7789b7be482164de282f67e73c2a70a58d732d9aede41206d982bd31d5957` |
| bignum | Minimum, no edge | `Bignum/BitVec/Basic.lean` | `Bignum.BitVec.Basic`, digest `9d85d3a446171f42ccafdd3114860fcd8ebbb178a35fccdcb33901a1fe3b0c11` |
| bignum | Minimum with an edge | `Bignum/BitVec/Lemmas.lean` | `public import Bignum.BitVec.Basic`, digest `c8284472db051b059e258c34790bf9905fda7123db2068c861b2a3edb1dd69cd` |

The `public` modifier on `Bignum.BitVec.Lemmas` is stored. The matching recomputation does not hash it.

**Counterexamples / Excluded Scope**

countermodel: `0.0.0.0.0.Mark.lean` and `Bignum/BitVec/Basic.lean` are complete because they import nothing. A size-1 closure does not exhibit a dependency.

obstructs: These four digests are source fingerprints. They obstruct a compression claim and a claim that the External union or the Math corpus has been rebuilt. Their elaboration is AIR-C09. `Aleph.AlephExternal` did not occur in any complete Aleph closure selected here; that absence does not name the package.

**Lean / Rust / Receipt Pointers** Same inventory commands as AIR-C07, plus the bignum checkout scanned with its own directory as module root. Detect and verify were not run. Elaboration of these two pairs is AIR-C09.

### AIR-C09. Elaboration of the two size-2 pairs

**Statement** `[AIR-C09]` (**Finitely checked**). The four files of the two size-2 closures elaborate with Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, `x86_64-w64-windows-gnu`. Each `lean -o` exit code was 0. A second run elaborated `0.0.0.0.1.Relation.lean` with `Mark.olean` on `LEAN_PATH` and no `Mark.lean` in the source tree, and elaborated `Bignum/BitVec/Lemmas.lean` with `Basic.olean` on `LEAN_PATH` and no `Basic.lean` in the source tree. Both second runs exited 0.

**Holds On (Terms)** The sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. The binary was `leanprover/lean4:v4.33.0`. The command was the `lean` executable with `-o`. `lake` was not invoked, and the Eschaton package was not configured. `LEAN_PATH` for each pair was only that pair's output directory. Aleph's first working directory was `fm/lean`. bignum's first working directory was `fm/lean/External/bignum-main`. The `.olean` files were written under the temporary directory `aleph_ir_elab_079cb43`, outside the repository.

**Discharges / Extends**

| File | Bytes | SHA-256 |
|---|---:|---|
| `Aleph/0.0.0.0.0.Mark.olean` | 39936 | `be184e1e713dc41f4be2e8875c568bfca0e2941f2c386cdbfe030f6118ef03b5` |
| `Aleph/0.0.0.0.1.Relation.olean` | 195808 | `89def8d21930a0262567121ebd9c72dec018f82180c122b9036d7645b4d9ff39` |
| `Bignum/BitVec/Basic.olean` | 34232 | `c59159a0a6ce6714f967f6b83f74cedaaac569eefc22aa1475684619f3ed58de` |
| `Bignum/BitVec/Lemmas.olean` | 86672 | `68a5591d95ca265d5114e9cd53a37ab36d199e7e7695190d839af61cad1575df` |

`#print axioms` is in the two Aleph sources. The seven printed theorems in `0.0.0.0.0.Mark.lean`, covering `Aleph.Mark` and `Aleph.EmptyCarrier`, depend on no axioms. Twenty-three of the twenty-four printed theorems in `0.0.0.0.1.Relation.lean` depend on no axioms. `Aleph.Relation.finite_nested_attains_infCriterion` depends on `propext`, `Classical.choice`, and `Quot.sound`. Its proof uses `classical` and `Classical.byContradiction`.

The bignum sources do not print axioms. A checker outside the repository imported both elaborated modules and printed these fourteen declarations. `propext` alone: `BitVec.toBitString`, `BitVec.extractLsb'Alt`, `BitVec.overwriteLsb'Alt`, `BitVec.ofNat_mod_cancel`, `BitVec.ofNat_mod_cancel_of_ge`. `propext` and `Quot.sound`: `BitVec.setLsb`, `BitVec.overwriteLsb'`, `BitVec.toNat_lt_twoPow_length`, `BitVec.add_ofNat_ne_self`, `BitVec.toNat_add_mod_shift`. `propext`, `Classical.choice`, and `Quot.sound`: `BitVec.setLsb_getLsb`, `BitVec.overwriteLsb'_extractLsb'_low`, `BitVec.overwriteLsb'_extractLsb'_mid`, `BitVec.overwriteLsb'_extractLsb'_high`.

No printed declaration depends on an axiom outside `{propext, Classical.choice, Quot.sound}`. The four sources contain no `sorry`, no `admit`, and no `axiom`.

**Counterexamples / Excluded Scope**

countermodel: `finite_nested_attains_infCriterion` elaborates, and its axiom set is the standard three. The other twenty-three printed Relation theorems depend on no axioms.

obstructs: These four `.olean` files obstruct a claim about the other Aleph Lean files, the other bignum files, External, or `fm/lean/Math`. `aleph_ir.detect` and `aleph_ir.verify` were not run. The inventory `compile_status` column was not rewritten. This is not a compression.

**Lean / Rust / Receipt Pointers** Direct `lean -o` on the four paths named in AIR-C08. The bignum axiom checker was `axiom_check.lean` in the same temporary directory. `src/aleph/ir` was not changed. No repository Lean file was edited.
