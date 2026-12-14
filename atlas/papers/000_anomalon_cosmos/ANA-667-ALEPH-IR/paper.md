# When must Aleph remember a distinction?

**Aleph IR research plan and decisions B1–B6**  
**AuthorityEffect: None. Disposition: WAIT.**

Aleph should earn a new representation by showing what a consumer could do with it that the old report made impossible. The smallest convincing result would fit on one page: a declaration supplies a demand, two inputs agree under the old report, a permitted continuation separates them, a checked repair explains both the split and the merges that survive, and a second family uses the repair. An inventory, a small quotient, and a short encoding each answer a different question.

The decisions below specify the design. Slice 0, the five-path component boundary, is commissioned in `lean4/ComponentBoundary.lean`, in `fm/aleph_ir/aleph_ir/component_boundary.py`, and in the production crate `src/aleph/ir`. Ablation, harvest, the MDL scorer, and a full Mathlib build still wait.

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

Reserve **`fm/aleph_refiner/`** for a possible Cargo package named **`aleph-refiner`**. This is the proposed location if execution is commissioned. Keep `fm/aleph_ir` as the Python digest and discovery owner. Start from its extractor, inventory, indexed retrieval, Lean replay, LLR and CP2 independent checker. A Rust component would consume immutable manifests and return checked finite proposals through a versioned interface. Its first justification would be a measured bottleneck and agreement with the existing checker.

Mathlib remains a separately supplied Lake root. An absorbed construction enters Aleph with a checked instantiation, precise recovery claim, source-specific remainder and live dependency list. Keep Mathlib outside `lean_lib Aleph`; wholesale `import Mathlib` would defeat that dependency accounting.

**Commissioned homes.** The application remains `fm/aleph_ir`. Production Rust is the package `aleph-ir` at `src/aleph/ir`. The Lean check lives in this paper's `lean4/`. The earlier proposal of a separate package `fm/aleph_refiner` named `aleph-refiner` is not the location in use.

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

**Present disposition: SLICE 0.** B1–B6 remain the design. The five-path boundary is the check under way. No ablation, harvest, benchmark score, MDL scorer, or full Mathlib build follows from this paper.
