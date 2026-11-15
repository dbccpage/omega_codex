# Old ideas: AutoP and the Simplex Cosmos

Date: 2026-11-12. Read-only review. Nothing in the source folders was changed.

- Sources: `anomalon/omega_simplex_autop` and `anomalon/omega_simplex_cosmos`, both at anomalon revision 505934ac03.
- Compared against: `docs/codex_spine.md`, `dag/derivation_dag.json` (490 nodes, titles only), and the `lean4/` tree of this repository.
- Not read: the old compiler `anomalon/omega_engine/crates_rs/auto_p`. The AutoP script calls it, so every claim below about what the compiler does is taken from the grammar comments, the script and the contract file, not from the compiler source.
- The DAG matches below are by title. No theorem was re-checked.

## Coverage

| Item | Read |
|---|---|
| `autop_defined.md`, `backlog.md` | in full |
| `grammar/atp_grammar.ebnf` (1318 lines) | in full |
| `grammar/atp_grammar_01..06*.ebnf` | every line that differs from the combined file (parts 01 to 05 are near copies; part 06 is all new) |
| `grammar/AutoP.g4`, `grammar/upgrades_list.md` | in full |
| `scripts/verify_autop_examples.py`, `tests/test_autop_check_timeout.py`, `examples/autop_examples.contract.yaml` | in full |
| `examples/**/*.atp` (126 files: 97 textbook, 29 drafts) | 20 in full, 4 in part, all 126 by a count of leading keywords |
| simplex cosmos: 12 `.md` (5 are empty), 3 `.py` | in full |

The 20 `.atp` files read in full: textbook l001, l015, l020, l046, l072, l076, l081, l084, l101, l161, l166, l291, l296, l500, l504, l901, meron_cluster; drafts paper_000, paper_001, paper_013. In part: paper_alpha (first 110 lines), unified_specification (first 60 lines and its declaration headers), paper_999 and paper_9999 (first lines). The keyword count shows the 97 textbook files use only the core constructs listed in section 1.2, so the 17 read cover every construct that appears there. The drafts add `certify`, `observe`, `functional`, `law`, `countermodel`, `evaluator`, `proposition`, `theorem`, `correspondence`.

The five empty files are `000_smplfunc.md`, `000_smplnet.md`, `000_smploop.md`, `000_smplvx.md`, `000_smpl_sip.md`. They are names only.

---

## 1. What AutoP is

### 1.1 In one paragraph

AutoP is a declaration language. A `.atp` file names mathematical structures (categories, morphisms, sheaves, complexes), states equations and named proof obligations about them, and says which backend each obligation belongs to. It has no evaluation. The grammar header states the rule four times over: "AutoP describes structures, transformations, witnesses, and obligations. AutoP does not decide truth. AutoP does not execute repairs. AutoP does not override the evaluator" (`atp_grammar.ebnf` l.2-5).

`autop_defined.md` calls it "the grammar of governed claims about reality" and "the contract language that every MSS layer must pass through when it wants to assert, certify, observe, or act" (l.1-5). It splits AutoP into seven parts (l.9-31): AutoP-0 (the grammar), AutoP-Core (a small trusted kernel), AutoP-Bridge (translation in), AutoP-Lean (Lean 4 proofs of selected semantics), AutoP-Runtime (Rust evaluator and witness checker), AutoP-Gate ("AutoP cannot certify AutoP's own total consistency"), and AutoP-OraclePack (a package handed to a stronger outside system).

### 1.2 The grammar, by group

All examples are from the grammar comments or the example files.

**Core structure** (`atp_grammar.ebnf` section 3). `category`, `object`, `morphism`, `functor`, `natural`, `adjunction`, `tensor`, `orbit`, `manifold`, `bundle`, `section`, `sheaf`, `presheaf`, `topos`, `cohomology`, `operator`, `operad`, `network`, `deploy`.

```
category Cat where
  object SmallCategory
  proof associativity : forall f g h, ...

functor F : C -> D where
  object X -> FX
  morphism f -> Ff

adjunction A where
  left F : C -> D
  right G : D -> C
  unit : ...
  counit : ...
```

An `orbit` declares an intended cycle. Without one, a cycle in the dependency graph is reported as an "H^1 tear" (part 02, l.59-61).

**Utilities.** `module`, `import`, `type`, `structure` (with `include`), `involution` (`partner`, `law`), `sector`, `diagram` (`node`, `connect a.p -> b.q`), `rule name [l2r|r2l|bidi] : lhs = rhs`, `invariant` (`detect`, `bound`). Rules are rewrite statements with a direction and no strategy: "They do NOT define traversal order, search strategy, or scheduling policy" (l.500-501).

**Algebra and logic** (section 4). `algebra` with `operation` and `axiom`; `complex` with `degree n : T` and `boundary d : A -> B`; `proposition` with `variable`, `assume`, `conclude`.

```
proposition FreeL1SeminormClassification where
  variable nu : Seminorm(CochainSpace)
  assume P1 : EdgewiseAdditive(nu)
  conclude unique_l1_outer : exists alpha > 0, nu = alpha * sum_over(e, j_e)
  proof classification : lean Theorem_2_2
```

**Homotopy type theory and higher categories** (sections 5 to 7, syntax only). `universe (level 1) Type where closed_under Pi, Sigma, Id / univalent / cumulative`; `path`, `hitype` (point, path and homotopy constructors), `trunc`; `dtype`, `infcat`, weak functor `wf`, natural homotopy `nh`; `univalence on U : T`, `glue`, `cubical`; `tqft Z from Cob(n) to Vect`. The atoms `Id`, `refl`, `transport`, `ap`, `J`, `equiv` exist in type expressions. None of them reduce. The roadmap says: "Proofs remain opaque. AutoP does NOT interpret terms" (l.1179).

**Three proof levels** (section 8.5). This is the central design.

| Keyword | Backend | Meaning |
|---|---|---|
| `proof` | Lean 4 | an exact theorem, opaque to AutoP |
| `certify` ... `condition` | Rust | a runtime verifier over finite concrete data |
| `observe` | Python | an experiment; "cannot enter evaluator" (l.734) |

```
certify DualWitness(phi, h1, Phi1) where
  condition div_free     : d0_T(phi) = 0
  condition linf_bounded : linf_norm(phi) <= 1
  condition saturation   : pairing(phi, h1) = Phi1
  emits rust
  maps lean theorem L1Duality
```

Around these: `functional` (a typed value, so a norm is not a bare real), `observable` (diagnostic only), `law ... forbid X in Core / allow only A B as descent_functionals` (an architectural rule, not a computation), `countermodel` (`witness`, `satisfies`, `violates`), `evaluator` (the only place acceptance may live), and the annotations `emits rust|lean|python`, `requires lean theorem T`, `maps lean theorem T`.

```
countermodel DropP1 where
  witness nu = linf_norm
  satisfies P2
  violates P1
  maps lean theorem Necessity_P1
```

**Theorem compression and contracts** (section 8.6). `theorem` with `statement`, `python_witness`, `failure_mode`, `error_bound`; `contract` with `obligation` and `invalid if`.

```
contract DualCertificate(phi, h, Phi1) where
  invalid if: d0_T(phi) != 0
  invalid if: linf_norm(phi) > 1
  obligation finite_inputs : is_finite(phi, h)
```

**Langlands and arithmetic** (part 06). `duality`, `galois_rep`, `automorphic_form`, `hecke_operator`, `motive`, `l_function`, `hint motivic`. Quarantined on 2026-06-15: "it is NOT roadmap, MUST NOT be wired into the lexer/parser" (part 06, l.5-14).

**Expressions** (section 11). Composition `>>>` and `∘`, tensor `||`, then `+ -`, `* /`, `^`, unary minus, application, tuples, `let x = e in e`. Unicode arrows are normalised in the lexer. Norms are written as calls (`l1_norm(h)`) because `||` is taken.

**Quarantine** (section 15). `metric` and `repair` are recognised by the lexer only so they can be rejected. About 45 more words may never become keywords: `optimize`, `minimize`, `score`, `accept`, `reject`, `compute`, `solve`, `reduce`, `normalize`, `match`, `case`, `induction`, `update`, `async`, `retry` and others (l.1054-1073). The stated reason: these "encode hidden objectives, search policies, or evaluator semantics" (l.1022-1024).

### 1.3 What a `.atp` program expresses

A textbook file is a short description of one topic in a fixed template: one `category`, one `operator`, one `morphism`, and one `sheaf` or `manifold`, each with two or three named proof lines. A draft file is a paper turned into obligations: typed functionals, a lawfulness block, then propositions with assumptions and conclusions, countermodels for each dropped assumption, certificates for finite checks, and observations for numerics.

The proof lines carry no proofs. Most carry a name where a statement should be. Example: `proof yoneda_lemma : forall F A, Nat_Hom_A_F_iso_F_A` (l020 l.43). The right-hand side is one identifier. The grammar allows this because `proof_statement` is "tokens until a stop token" (l.887).

### 1.4 What the script and test check

`scripts/verify_autop_examples.py`:

1. Every textbook file is UTF-8 with no byte-order mark (l.119-131).
2. No textbook line starts with `metric` or `repair` (l.140-146). Only these two words, and only as the first token.
3. It runs `cargo run --bin autop-check -- --dir ... --cohomology --strict --json` in `omega_engine/crates_rs/auto_p` with a 900 second limit (l.30, l.151-182).
4. It checks the report: 97 files, 100% parse, 88 "Diamond" and 9 "Coal" (l.213-226).
5. For the 9 Coal files it checks six integers each: vertices, edges, components, beta_1, H1, and "h2_missing_proofs" (l.34-107, l.271-294).
6. It lists the files in `examples/` and prints that they were "audited" (l.197-201, l.303-305). It does nothing with them.

It needs `yaml`, which is not standard library.

`tests/test_autop_check_timeout.py` has one test. It replaces `subprocess.run` with a function that raises `TimeoutExpired` and checks that the script raises `RuntimeError` matching `AUTOP_CHECK_TIMEOUT` with the configured limit.

`examples/autop_examples.contract.yaml` records the same counts, marks the estate `authority_effect: evidence_only`, `runtime_enforcement: false`, `customer_claim_allowed: false`, and lists what is wrong with the 29 drafts: unnested `emits rust`, unquoted prose in proof blocks, markdown preambles, informal quantifiers.

So the check is: the files parse, and the graph of declared objects and arrows has the expected Betti numbers. It is a shape check on the declaration graph. It says nothing about whether any stated mathematics is true.

### 1.5 What was planned

`backlog.md` is a design note, not a task list. Its points:

- AutoP should become "a typed structural specification language that emits correct-by-construction Rust/Python scaffolds, tests, parsers, evaluators, and data structures for the parts whose semantics are explicitly licensed" (l.58). It should not be "a magical theorem-to-code machine" (l.288).
- Eight compiler stages: ANTLR syntax, AST, typed IR, quarantine pass, structural diagnostics, semantic licenses, codegen, testgen (l.170-192).
- Every construct carries a lowering status: `ParsedOnly`, `StructuralOnly`, `DiagnosticOnly`, `Executable`, `RequiresExternalVerifier`, `Quarantined` (l.201-208). `proof` is always `RequiresExternalVerifier`.
- "Perfectly made means tests, not vibes" (l.227). Generated tests such as `accept_reject_are_illegal_outside_evaluator` and `structural_only_decl_never_emits_runtime_action` (l.239-247).
- The source of truth is the typed IR plus licenses, not the grammar (l.265-268). "The useful next layer is not more grammar. It is the typed IR" (l.432).
- One open fix: `accept` and `reject` are globally banned in `AutoP.g4` but should be legal inside `evaluator` only (l.472-518).

`grammar/upgrades_list.md` is the long to-do list:

- Sections 0 to 23: freeze the core law; split the grammar from its "research diary" and make the status matrix machine-checkable (`atp_status.toml`); require lexer, parser, AST, printer, round-trip test and invalid-shape test for each declaration; build `RawAst -> ResolvedAst -> TypedAst -> CheckedProgram`; lock operator precedence; then algebra, certificates, sealed evaluator, contracts, a homological optimisation pack, higher cells, HoTT as syntax, sheaves, TQFT, Langlands last. New fields go in "domain packs, not grammar bloat" (l.466-490): mathematics, physics, chemistry, biology, computer science.
- Done-definition (l.690-712): every declaration is implemented, reserved or quarantined; the grammar "cannot execute repairs, decide truth, silently prove claims, call evaluator from operators".
- Hardware half (l.791-1166): AutoP should lower to a topological processing unit, not to load/store/jump. The pipeline is source, typed AST, obstruction IR (meaning), topological IR (placement and motion), hardware plan, runtime, evaluator report. New surface concepts: `placement`, locality, `schedule`, `readout`, and a `hardware` capability declaration. A hardware contract lists preserved invariants, allowed moves, readout fields, tolerances and failure modes. The named worst failure is `ObservedFieldCorrupted`: "If the hardware 'solves' the obstruction by mutating the evidence, that is invalid" (l.1052-1054). Simulator first, hardware after the simulator matches the Rust and Python oracle.

---

## 2. What the Simplex Cosmos is

In his order.

### 2.1 `000_simplex_cosmos.md`

1. **The object.** A ten-part tuple: smplos (operating system), smplvx (virtualisation), smplsip (internet protocol), smplnet, smpldb, smplvm, smploop (object programming), smplfunc (functional programming), AutoP, ATPU (l.10).
2. **Core law.** "Every computation, process, packet, file, query, stream, and permission is a finite simplex object with boundary, observer, certificate, and terminal" (l.56). No ambient authority, no string-authorised execution, no lock-centred concurrency.
3. **Root principle** (l.88-128). Operation = typed transformation of a finite complex. Write = boundary emission. Read = observer projection. Conflict = cohomology obstruction. Permission = certified authority path. Virtualisation = quotient or lift of a finite execution complex.
4. **smplos** (l.134-359). A tuple of a finite system complex, a cochain complex (C^0 states, C^1 transitions, C^2 commutation or conflict witnesses), observers, an operator algebra, a replay verifier, a terminaliser, and a lift/refusal discipline. A syscall is an edge e : S_i -> S_j with boundary S_j - S_i. It is authorised only if the pipeline represent, route, descend, verify, terminalise ends in an authority terminal. Locks are replaced by a boundary check with outcomes commit, merge, tear, refuse, budget. Ten terminals; three carry authority (Committed, Merged, Observed).
5. **smplvx** (l.364-563). A virtual environment is an authorised observer-bounded subcomplex with an inclusion, a projection, an observer set and transport rules. Escape is a morphism leaving the subcomplex without a transport certificate. A snapshot is states, edges since the checkpoint, conflict witnesses and replay certificates. "Virtualization does not create authority. It projects, restricts, transports, or refuses authority."
6. **smplsip** (l.569-835). A packet is (source, destination, proposed morphism, declared boundary effect, observer context, policy, certificate, optional terminal). Routing is by (destination, shape, policy, boundary). A mutating packet whose observed effect differs from its declared effect ends as `BoundaryMismatch`.
7. **SC-0** (l.840-1815). The first module is (smplsip, transport sip-to-vx, smplvx, transport vx-to-os, smplos). The law: "cross-layer authority is not inherited; it is transported by certificate." Authority is written as Kleisli composition over a refusal sum X -> T + F, with each layer returning an authority object (terminal, effect, replay certificate). Six axioms: layer soundness, transport necessity, boundary preservation, observer monotonicity (observers may shrink but not silently grow), refusal dominance, no shadow authority. A "main theorem" characterises composite authority, and a "deletion lemma" counts 5 components.

### 2.2 `000_smplos.md` (June 2026, v1.0 design note)

A more careful document. It withdraws the "replace Linux" reading: SmplOS is "a Simplex authority layer over a Linux-compatible kernel" (l.41). "Permission is a boolean. Authority is a dependent record" (l.37).

- Five primitives mapped to OS constructs: difference (C^1), repair (d0 : C^0 -> C^1), quotient (Q^1 = C^1 / B^1), closure (d1), authority (the pipeline) (l.62-68).
- A five-stage syscall gate: routing, realisation, descent, verification, terminalisation, each with a named failure (l.78-84).
- A refusal monad M(X) = X + F with eleven typed refusals in place of `errno` (l.98-112).
- Each process publishes an Obstruction ABI: carrier, boundary fields, admissible repairs, invariants, required evidence, quotient signature, closure checks, lift rules, refusal terminals, replay contract (l.149-159).
- Packet-carrying syscalls, inodes with a residual status and loss ledger, a boundary-aware journal with replay hashes, IPC with transport certificates, residual budgets in the scheduler, page metadata, a network option header.
- Evaluator sovereignty: "No process may terminalize its own authority claim" (l.383). A separate evaluator service, itself rooted in a hardware trust anchor: "the irreducible trust root is located, not eliminated" (l.403).
- An evidence ceiling lattice ShapeOnly < LocalReplay < BoundaryChecked < ExternalOracleRequired that a process cannot raise for itself (l.407-413).
- Local pass does not imply global pass, so a composition checker computes an evaluator gluing defect on syscall sequences (l.301-307, l.423-431).
- "Nonzero residual is not failure. Silent promotion of nonzero residual is failure" (l.504-505).
- A threat-model section that lists what is not defended: hardware attacks, side channels, kernel bugs, social engineering, denial of service (l.562-568).
- Every component's status is "Design" except the ABI definition (l.580-590).

### 2.3 `000_smplrepo.md`, `smplrepo.py`, `test_smplrepo.py`, `conftest.py`

A toy that is labelled as a toy. It evaluates boolean flags and returns `FIXTURE_ZERO_FLAGS` or a typed refusal. The note says it does no signature checks, no lease checks, no cochain or quotient computation and no git operations. Two tests: all flags false, and a policy mismatch.

### 2.4 `simplex_systems_v000.md`

- Thesis: "Simplex is proof-carrying state movement" (l.13).
- "Boundary-Certified Execution Theorem" (l.118-142): for a component L with d0 : C^0_L -> C^1_L and Q^1_L = C^1_L / im d0, a write e is locally repairable iff [h_L(e)] = 0.
- "Certified Commutation Gate" (l.146-162): two operations marked independent must carry a commutation proof, or construction fails.
- The stack: AutoP (IR for state movement), PTIR (proof-carrying topological IR), SimplexVM, SmplCache, SimplexDB, SimplexOS, TPU.
- A nine-instruction VM: AttachState, AttachEdge, ComputeBoundary, RouteBoundary, ApplyMask, UpdateAggregate, CheckCommutation, EmitCdc, Snapshot. "Each instruction should return a certificate, not just perform an action" (l.209).
- Naming discipline: keep quantum and topological names in the research layer (l.259).
- Product ladder: SmplCache first. The one thing to prove: "Given a query shape and CDC event, SmplCache can prove repair or prove obstruction" (l.364).

### 2.5 `simplex_topological_architecture_v1.md`

A short manifesto. Every operation follows X -> representation -> route -> descent -> verification -> terminal or refusal (l.14). Processes are local sections, syscalls are adjunctions, the scheduler evaluates quotient obstructions, storage is a limit of finite shadows, pointers are path equivalences, routing is representation transport. First build target: an access kernel mapping (user, object, operation, context) to AcceptCertified or a typed refusal (l.61-66).

### 2.6 `sql_server_vs_smpl_cache.md`

Demo scripts written in a chat assistant's voice. Part one: one aggregate view and two change events. With a partial payload the cache invalidates and says which evidence was missing; with full old and new rows it repairs. Part two: a plan-cache audit tool with six "obstruction classes" (missing predicate, late filter, join inversion, group-key over-specificity, memory grant, spools), then deadlock graphs as minimal cycles in a bipartite wait graph, then spinlock statistics.

### 2.7 `nf_q01_draft_v0002.md`

Sections 1 to 11 are a short paper, "Quantum Relational Algebra and Calculus". Sections 12 to 17 are product strategy in a chat assistant's voice.

- **Model** (l.45-56). A Q-relational database is (K, C, O, A, Omega, Gamma): a finite complex, a cochain complex, observers, an update algebra, a measurement structure, a certificate regime. Row versions are 0-cells, updates are 1-cells, conflicts are 2-cells. A relation is an observation R = O(K).
- **Dictionary** (l.89-104). Selection = projection. Projection = observer restriction or partial trace. Join = pullback, or tensor then constraint projection. Group-by = quotient. Aggregate = cochain evaluation. Commit = measurement. Conflict = noncommutation. Schema migration = licensed lift.
- **Three theorems** (l.108-119): classical recovery, selection is projection, join is constrained composition. Statements only.
- **Eight normal-form rules QNF-0 to QNF-7** (l.157-164): a classical shadow exists; every relation names its observer ("no view from nowhere"); reads declare their kind; updates declare an operator class; every commit emits a boundary; concurrent updates end in one of five certified outcomes; committed state is classically readable; everything is finite and replayable.
- **Strategy sections.** Masked change streams as observer quotients (12). Query-shape telemetry and security by shape (13). Shape-native storage in place of page layout (14). A local "topological data plane" (15). The ATPU (16): "Algebraic / AutoP Topological Processing Unit", with a fourteen-instruction set (l.2611-2624) and the advice "Build the software ATPU VM" first. A review of an earlier Rust categorical store, AutoPDB (17).
- The document's own summary (l.3674-3677) narrows the claim: it "Does Not Support: Actual quantum computation or infinite-dimensional Hilbert space physics" and holds only "in a toy theoretical setting".

---

## 3. Where each idea lands on the spine

Rungs: 1 Floor, 2 Distinction, 3 Succession, 4 Information, 5 Presentation, 6 Identity of presentations, 7 Own language. Bands: Obstruction geometry, Physics and quantum comparisons, Authority and receipts, Replay and ledgers, Outside models.

| # | Old idea | Lands on | Already in the Codex (by title) | New or missing |
|---|---|---|---|---|
| A1 | A declaration language with no evaluation; meaning lives after the parser | Rung 7 | IMG-10 names a self-hosted checker and nothing implements it. No Lean module or DAG node defines a syntax. | All of it is new to the Codex. But AutoP's vocabulary is host mathematics (categories, sheaves, manifolds), not the Codex's marks. See section 5. |
| A2 | Three proof levels: `proof` (Lean), `certify` (Rust, finite data), `observe` (Python, never enters acceptance) | Rung 7, with Authority band | The split is practised here already: Lean proofs, exact Rust, and AGENTS.md keeps "formal distinction, structural obstruction, operational specification, performed witnessing" apart. TFQ-0589 (non-authority evaluator), DER-123 (determination not truth). | Missing: the split as a typed part of a language, so that a statement's level is checked and cannot be raised silently. |
| A3 | Quarantine: words for search, scoring and acceptance are rejected by the lexer | Rung 7 | DER-92 (`require` is the unique guarded writer of `World.reqs`) is the nearest: one guarded channel. | New as a language rule. Cheap to carry. |
| A4 | The evaluator owns accept and reject; operators only propose | Authority band | DER-189, DER-190, TFQ-0684 (evaluator authorization boundary factorization), TFQ-0592, TFQ-0570. Lean: `Computation/AuthorizationBoundary.lean`, `ProjectionObstruction/Factorization/EvalAuthFactor.lean`. | Covered as theorems. Missing as syntax. |
| A5 | AutoP-Gate: AutoP cannot certify its own total consistency | Rung 7 | DER-108, DER-188 (diagonal halting obstruction), DER-142, DER-16, DER-17, DER-143, TFQ-0591. Lean: `Computation/DiagonalHalting.lean`, `InternalMetatheory.lean`, `InterpreterVerdict.lean`. | The Codex has diagonal obstructions. It has no statement about a proof checker of its own, because it has no checker. The AutoP statement is a slogan with no proof behind it. |
| A6 | `countermodel` with `satisfies` and `violates`, one per dropped assumption | Rung 7 form; content in Obstruction band | TFQ-0603 (M-compatible gauge classification), DER-14, DER-27, DER-76 (counting forces an l1 cost). Lean: `ProjectionObstruction/DualWitness/CertificateCountermodels.lean`. Rust: `gauge_selection/gs001_m_compatible.rs`. | The content of paper_001 is already here. The declaration form is new and useful: it makes "each assumption is needed" a checkable shape. |
| A7 | `certify DualWitness` with three conditions; `contract ... invalid if` | Obstruction band | DER-203, DER-216, DER-55, TFQ-0548, TFQ-0667. Lean: `ProjectionObstruction/DualWitness/{WeakDuality,ZeroGap,GeneralCertificate}.lean`. | Covered. The Codex versions are exact over integers; the AutoP examples carry float tolerances (1e-8). |
| A8 | The "homological optimisation core": d1 d0 = 0, quotient norm Phi1 on C^1 / im d0, closure mass Gamma2, ratio R_cl, exact sequence H^1 -> Q^1 -> im d1 | Obstruction band | DER-13, DER-30, TFQ-0546 (exact sequence H1 to Q1), DER-255 (Gamma reconciliation), DER-159, DER-173. | Covered. The band has no rung, which the spine already notes. |
| A9 | `rule name [l2r] : lhs = rhs` with no strategy | Rung 7, with Rung 5 | DER-182, DER-186 (word rewriting, contexts, decided bounded reach), DER-89 (Newman's lemma, normal-form quotient). Lean: `Computation/WordRewriting.lean`, `Computation/Rewriting.lean`. | The Codex has the semantics that AutoP rules lack. A rule syntax over admitted marks is the missing surface. |
| A10 | HoTT surface: `universe ... univalent`, `Id`, `refl`, `transport`, `ap`, `J`, `equiv`, `glue`, `univalence on U` | Rung 6 | DER-15, DER-132 (natural section iff trivial holonomy), DER-105, DER-106, DER-135, DER-256 (groupoid coordinates). OWE-30 is open. | Nothing here helps Rung 6. AutoP writes the word `univalent` as a flag with no content. The rung's exit test asks for a statement or an obstruction for finite presentations; a keyword is neither. |
| A11 | Declaration-graph cohomology: Diamond, Coal, "H^1 tear" for an unblessed cycle, `orbit` to bless one | Obstruction band applied to Rung 7 | Graph cycle counts are standard. DER-128 (footprint-derived commuting squares) is the nearest for "missing 2-cell". | New as a lint on a derivation DAG. Could be run on `dag/derivation_dag.json` itself: cycles and unfilled squares. Not a truth check. |
| A12 | Lowering status per construct (`ParsedOnly` ... `Quarantined`) and generated tests that fail when lowering breaks the declared boundary | Rung 7 | The DAG's status fields (derived, owed, imagined) play the same part for theorems. | New for a language. Matches how this repository already labels nodes. |
| A13 | Topological processing unit: lower to cell allocation, boundary routing, local repair, witness readout; hardware contract; evidence must not be mutated | Rung 7 (hardware) with Obstruction band | OWE-54 (cost model), OWE-55 (fixed interpreter), OWE-56 (fresh marks). DER-185 (circuit counting), DER-183 (NAND completeness) are the Codex's only circuit results. | All design, no artifact. Untestable until a simulator exists. The useful part is the contract shape and the "observed field corrupted" failure. |
| S1 | Write = boundary; C^0 states, C^1 transitions, C^2 conflict witnesses | Rung 3 (histories), then Obstruction band | DER-13, DER-30 for the complex. DER-28, DER-32, TFQ-0634 for replayed histories. | The Codex has both halves. It does not join "a history is a 1-chain" to "a conflict is a 2-cell". |
| S2 | Repairable iff the class is zero in C^1 / im d0 | Obstruction band | TFQ-0546, DER-05 (kernel zero-equivalence, residual quotient), DER-159. Lean: `ZeroEquivalence.lean`. | Covered. As stated in `simplex_systems_v000.md` it is a definition, not a theorem. See section 4. |
| S3 | Concurrency by commutation certificate instead of lock | Rung 3 (the swap), Obstruction band | DER-128, DER-57 (guarded schedule topology), TFQ-0641 (prefix safety). Lean: `WitnessedDifference/GuardedChainTransport.lean`. | The Codex has commuting squares and their failure on the tape. No node says anything about deadlock or liveness. |
| S4 | Authority is a record, not a bit; no self-issued terminal; evidence ceiling that cannot be self-raised | Authority band | DER-189, DER-190, TFQ-0589, TFQ-0592, TFQ-0570, DER-123. | The ceiling lattice with "output ceiling <= input ceiling unless an outside certificate is attached" is not a DAG node. It is a small, provable order statement. |
| S5 | Cross-layer authority is transported by certificate; Kleisli composition over X + F | Authority band; form belongs to Rung 6 (transport) | TFQ-0684, DER-189 (report factorization). TFQ-0597 (sound transport invariance). | The refusal-sum composition is ordinary. Nothing new mathematically. Useful as an interface. |
| S6 | Local pass does not imply global pass; evaluator gluing defect | Rung 6 (gluing) | DER-162 (evaluator gluing defect: trichotomy, countermodels). Lean: `LocalGlobalObstruction.lean`. | Covered. |
| S7 | Observer monotonicity: transport may restrict observers, not widen them | Rung 5 | TFQ-0553 (observer quotient preorder and resolution passivity), DER-39, DER-43, DER-59. | Covered in spirit. Masked streams as observer quotients are an application, not a result. |
| S8 | Replay: state at t1 = state at t0 plus the boundaries of the edges between | Replay band, Rung 3 | DER-28, DER-32, DER-33, DER-75, DER-190 (replay binding). Lean: `AdmissionReplay.lean`. | Covered. |
| S9 | Relational algebra dictionary (selection = projection, group-by = quotient, aggregate = cochain evaluation, commit = measurement) and QNF-0 to QNF-7 | Rung 5 for observers and quotients; Physics band for the quantum words | TFQ-0605 (vector and quantum observer geometries), DER-61. IMG-04 for measurement. | The three theorems have no proofs. "No view from nowhere" (QNF-1) and "every commit emits a boundary" (QNF-4) are good rules. The quantum vocabulary adds nothing the finite model uses. |
| S10 | Certified cache repair: required evidence versus available evidence decides repair or invalidate | Rung 4 (what it costs to tell things apart) | DER-209 (side-record minimum). Lean: `SideRecordMinimum.lean`, `RuleCoverageBlindness.lean`, `PricedObservation.lean`. | The idea "a repair needs these fields, the event carries those" is a clean instance of a side-record lower bound. Not on the DAG as such. This is his SmplCache work and lives elsewhere. |
| S11 | Shape-native storage, query-shape security, data plane, pricing | none | none | Product material. Off the spine. |
| S12 | ATPU instruction set (AttachState, AttachEdge, ComputeBoundary, RouteBoundary, ApplyMask, UpdateAggregate, CheckCommutation, EmitCdc, Snapshot) | Rung 7 (hardware) | none | Same status as A13. Two lists exist (9 and 14 instructions) and they differ. |

Summary of the fit. AutoP's discipline (A1 to A4, A6, A9, A12) lands on Rung 7 and is mostly new there. AutoP's mathematical content and all of the Simplex Cosmos mathematics land in the Obstruction geometry and Authority bands, where the Codex already has proved, exact versions. Nothing in either folder touches Rungs 1 and 2, and nothing helps Rung 6.

---

## 4. Ideas that look wrong, untestable or overclaimed

### AutoP

1. **The status matrix contradicts itself.** `atp_grammar.ebnf` l.1160 says "Totals: 48 IMPLEMENTED, 2 QUARANTINED". `atp_grammar_05_status_and_roadmap.ebnf` l.148-150 says "17 IMPLEMENTED, 1 LEXER-ONLY, 22 EBNF-ONLY, 14 QUARANTINED". The section headers inside the combined file still say `[EBNF-ONLY]` (l.513, l.730, l.848). Which is true can only be settled by reading the compiler. `upgrades_list.md` l.32 asks for a machine-checkable matrix; it was not done.
2. **Productions used but never defined.** `cell_decl`, `inductive_decl`, `site_decl`, `stack_decl`, `descent_decl` are listed in `declaration` (`atp_grammar.ebnf` l.305-312) and in the status matrix as implemented (l.1123-1132), but no production for them exists in any `.ebnf` file. `tolerance_decl` is used at l.852 and never defined. `path_expr` and `hitype_expr` are used (l.577, l.650) and not defined in the EBNF.
3. **The combined grammar pulls in the quarantined part.** `atp_grammar.ebnf` l.329-340 lists the twelve Langlands declarations in `declaration`, and l.1153 marks `duality_decl` as implemented. Part 06 l.5-14 and part 05 l.128-142 say these must not be wired in.
4. **`AutoP.g4` does not match the EBNF and may not compile.** `truncation_decl` uses a token `OF` that is never defined (l.457). `path_type_decl` uses `AT` for the word "at" (l.424), but `AT` is the symbol `@` (l.245). The `.g4` has no `functor`, `adjunction`, `sheaf`, `operator`, `evaluator`, `countermodel`, `law`, `contract` rules, so it would reject most of the example files. Its `category_decl` (l.576-585) has a different shape from the EBNF one. `IDENT` allows a prime (l.212); the EBNF does not.
5. **The quarantine is applied unevenly.** `tolerance` is banned (l.1059) and then used in the grammar's own example (l.1297). `error_bound` is named as part of the quarantined `repair` (l.1045, l.1052) and is also a Phase 7 keyword (l.185, l.857). `induction` is banned (l.1067) and is a field of `hitype_decl` (l.592). Example files use banned words freely: `operator solve` (l500 l.90), `proof compute` (l504 l.18), `tolerance` (l504 l.14), `proof timeout` (l084 l.46), `reject iff` (paper_013 l.57). The script only looks for `metric` and `repair` as a first token (`verify_autop_examples.py` l.121, l.144-146).
6. **"VERACITY VERIFICATION COMPLETE: ALL 97 EXAMPLES VALIDATED" overclaims** (`verify_autop_examples.py` l.317). What is checked is parsing and the Betti numbers of the declaration graph. "Diamond" means that graph has no unfilled cycle. It does not mean the mathematics in the file is right. The docstring calls this "Veracity" (l.2).
7. **`h2_missing_proofs` is a count given a cohomology name.** The contract's defect names read "missing_2cell_proof" and "missing_4_witness_cells" (`autop_examples.contract.yaml` l.63, l.108). l161 has 2 vertices and 0 edges and "second_cohomology_h2: 1" (l.76-79). A graph with no edges has no second cohomology. This is a count of missing proof lines.
8. **The audit of the 29 drafts does nothing.** `audit_research_drafts` returns a file list (l.197-201) and the script prints `[PASS] ... audited (all strictly segregated)` (l.305). No check of segregation or content is made. Two of the 29, `paper_999.atp` and `paper_9999.atp`, are single JSON-escaped strings, not AutoP.
9. **Proof lines are names, not statements.** `proof yoneda_lemma : forall F A, Nat_Hom_A_F_iso_F_A` (l020 l.43), `proof strong_normalization : forall simply_typed_t, all_reduction_sequences_terminate` (l046 l.19), `proof homotopy_hypothesis : forall infty_groupoid, equivalent_to_homotopy_type` (l072 l.45). A parser accepting these shows nothing about the theorems. l072 l.28 reads `proof slavic_morphology : forall 3_simplex_test, horn_filling_verifies_declension_coherence`, which is not about infinity-groupoids at all; `3_simplex_test` is also not a legal identifier under the grammar (l.249).
10. **Adjunctions whose unit is an inequality.** `unit : forall s, Inclusion(BoundedProjection(s)) != s` (l291 l.33; the same form at l296 l.18 and l901 l.37). An adjunction unit is a natural transformation, not a statement that a round trip differs. l291 l.27 calls the result a "Reflective Subcategory"; a reflection has a counit that is an isomorphism and a unit that exists, which is not what is written. The comments link this to Gödel incompleteness, the halting problem, a "Black Hole" and the "Bekenstein-Hawking bounded surface" (l291 l.6-8, l.24). None of that is in the declarations. These are in the textbook suite and counted as Coal for missing proof lines, not for being wrong.
11. **l166 states holography as an adjunction with both round trips equal to the identity** (l.27-31) and calls it "ER=EPR". That is an asserted equivalence of two two-object categories. It is not a result.
12. **l081 l.25: `H1_neq_0_iff_no_global_section`.** In the Abramsky-Brandenburger setting the cohomological obstruction is sufficient for contextuality, not necessary. There are contextual models with vanishing obstruction. The "iff" is wrong. The Codex's own contextuality nodes (DER-116, DER-164, DER-201) use parity certificates and contextual fraction and do not make this claim.
13. **l500 l.19: "End(Z_2^8), the endomorphism monoid on the 8-element boolean vector space."** Z_2^8 has 256 elements and dimension 8. `Not` is not linear, so the monoid meant is all functions on 8-bit strings, as l.20 says.
14. **`manifold TypeSpace : Dim(100)`** (l046 l.42), `operator verdict_gate : HilbertSpace -> HilbertSpace` (l084 l.14). The space of well-typed terms is not a 100-dimensional manifold, and a verdict gate is not an operator on a Hilbert space. The template forces a `manifold` or `operator` into every file whether or not one fits.
15. **`autop_defined.md` l.1: "the grammar of governed claims about reality".** The same file lists "AutoP is the grammar of reality" under what Lean cannot provide (l.49-51). The title should follow the body.
16. **`paper_alpha.atp` uses `definition` and `status`**, which are not keywords of the grammar. The contract file admits the drafts do not conform (l.134-138).

### Simplex Cosmos

17. **"deadlock is impossible because wait-for graphs are not authority objects"** (`000_simplex_cosmos.md` l.279-280) and "Deadlocks are mathematically impossible" (`simplex_topological_architecture_v1.md` l.24). Removing locks removes lock deadlock by definition. Two operations that each refuse or wait for a lift that depends on the other still make no progress. The same document lists `Refused`, `Budget` and `LiftRequired` terminals (l.319-329), which is where that case goes. No liveness property is stated or proved. `simplex_systems_v000.md` is more careful: locks are "fallback terminals" and deadlock becomes a "cyclic unresolved dependency/witness graph" (l.99, l.107), which concedes the cycle can still exist.
18. **"making buffer overflows structurally impossible"** and attacks, including side channels, "mathematically forced to terminalize as Refused" (`simplex_topological_architecture_v1.md` l.39-40). `000_smplos.md` l.562-568 says side channels, hardware attacks and kernel bugs are not defended. The two documents disagree; the later one is right.
19. **"RAM is dead"**, "SimplexOS operates outside of arbitrary time", the "von Neumann architecture ... paralyzed" computing (`simplex_topological_architecture_v1.md` l.7, l.20, l.22). Rhetoric. `nf_q01_draft_v0002.md` l.2581 itself says "'No CPU, no memory buses, no L caches' is not physically literal."
20. **The SC-0 main theorem is its own definition.** Composite authority is defined as the five-part conjunction (`000_simplex_cosmos.md` l.967-983). The theorem (l.1350-1420) states the same conjunction, and the proof (l.1426-1590) unfolds it in both directions. Axioms A5 and A6 follow from the definition as well. Nothing is proved.
21. **The deletion lemma "N = 5"** (l.1597-1625) counts the five listed components. It gives no task, comparison class or cost measure, which AGENTS.md requires of any minimum. It shows each component is used in the definition, not that five is least.
22. **"Boundary-Certified Execution Theorem"** (`simplex_systems_v000.md` l.118-142). im d0 is defined as "the space of changes L can repair exactly" (l.129). Then "[h] = 0 iff L can repair the write locally" is the definition of the quotient. It is a definition named a theorem.
23. **"Silent mutation during recovery is structurally impossible because the hash binds the terminal class to the descent witness"** (`000_smplos.md` l.256). A hash chain detects a change, under a collision-resistance assumption. It does not make one impossible.
24. **Float obstruction values.** `SmplPageFault(ObstructionNonzero(Φ₁=0.3, Γ₂=0.1), ...)` (`000_smplos.md` l.346). The Codex computes these exactly. A kernel that refuses on a float comparison needs a stated tolerance and a stated direction of rounding.
25. **`simplex_systems_v000.md` l.39: "The PTIR code is not vapor."** The code is not in these folders. Not checked here.
26. **NF Q.01 theorems 1 to 3** (`nf_q01_draft_v0002.md` l.108-119) have no proofs and, as stated, restate the dictionary. "Projection = observer restriction / partial trace" (l.94) and "Union = coproduct / superposition" (l.96) use quantum words for finite set operations. The draft's own summary (l.3675-3676) limits the claim to "a toy theoretical setting". The title still says "Quantum".
27. **Unsupported performance and money figures.** "hot key read: 2×-20× faster", "CDC emission: 5×-50× lower latency", "10×-100×", "3×-20× lower" cost (`nf_q01_draft_v0002.md` l.2853-2856); savings and revenue tables (l.2869-2917). No measurement exists. The references at l.670 and l.3276-3279 are links supplied by a chat assistant.
28. **`sql_server_vs_smpl_cache.md` has plain errors.** `CREATE MATERIALIZED VIEW` (l.13) is not SQL Server syntax, and the demo then runs on Postgres (l.136) while the title compares against SQL Server change capture. l.130 subtracts 75 from "the 'pending' group", but the view holds only paid rows. The comparison table claims "Uses math instead of thresholds" (l.275) and "This is not heuristics" (l.289), yet the spinlock audit is thresholds ("normal for this hardware: < 100k", l.600) and the six plan classes are standard tuning rules. The rewrite at l.352 (`UNION ALL ... AND @x IS NULL`) changes the result of the query.
29. **`smplrepo.py` has dead parts.** `path_conflicts` is always the empty list (l.95), the `lease` argument is never read, and `LANDING_FENCED` is never returned. The file says it is a toy, so this is a note, not a fault.
30. **Two documents share the number SMPLX-001** (`000_smplos.md` l.6-7 and l.635-638) and the toy is SMPLX-005 in a file named `000_smplrepo.md`. Five of the ten parts of the tuple are empty files.

---

## 5. What to carry forward for Rung 7

Rung 7's exit test is "The Omega engine builds from the Codex alone." Its "Missing" line is "Any syntax or checker of the Codex's own." The spine admits a fixed interpreter (OWE-55), unbounded fresh marks (OWE-56) and a cost model (OWE-54), and notes that everything is checked by Lean, an outside host.

AutoP is not that language. It starts from categories, sheaves and manifolds, which the Codex has not built. A Codex language has to start from marks and word rewriting (DER-182, DER-186, DER-187). What AutoP offers is discipline and a few shapes. Concretely:

**Carry these.**

1. **The four-line law, as the first page of any language note.** Describe; do not decide truth; do not execute repairs; do not override the evaluator (`atp_grammar.ebnf` l.2-5).
2. **Levels as types.** Every statement in the language carries one of: proved (checked by the kernel), certified (a finite exact check with listed conditions), observed (an experiment). The level is part of the syntax and cannot be raised by the author. This is A2, and it is already how this repository works by convention.
3. **A lowering status on every construct**, with the six values from `backlog.md` l.201-208, kept in a machine-read table next to the grammar. This fixes finding 1 at the root.
4. **One guarded acceptance channel.** Only an evaluator block may accept. Tie it to DER-92, DER-189 and TFQ-0684, which already prove the factorisation.
5. **The countermodel form** (`witness`, `satisfies`, `violates`). It is the right surface for "this assumption is needed", and the Codex has many such results.
6. **Rules with a direction and no strategy.** Give them the semantics of `Computation/WordRewriting.lean` and the confluence tools of DER-89. This is the one AutoP construct that already has a Codex meaning.
7. **The quarantine list**, applied by one checker to grammar, examples and docs alike, so finding 5 cannot recur.
8. **The declaration-graph lint** (A11), run on the DAG itself: report cycles and squares with no filling node. Report it as a lint. Do not call the result cohomology of the theory.
9. **From `upgrades_list.md`: packs, not grammar growth.** The kernel grammar stays small. Each rung is a pack that adds declarations, examples, forbidden claims and tests.
10. **From `upgrades_list.md`: round-trip as the acceptance test.** source -> tokens -> tree -> printed source -> tree, with equal trees (l.78-80).
11. **From the hardware half: the contract shape.** Input complex, preserved invariants, allowed moves, readout fields, failure modes; and the rule that a backend may not change the observed field to make the obstruction go away (l.1013-1054). Simulator before hardware. Use exact integers, not tolerances.
12. **From SmplOS: two small order statements that could be DAG nodes.** The evidence ceiling (output <= input unless an outside certificate is attached) and no self-issued terminal. Both are finite and provable in the style of the Authority band.

**Leave these.**

- The HoTT, infinity-category, TQFT and Langlands keywords. They are words without content, and Rung 6 is not met by a keyword.
- `manifold : Dim(n)`, `HilbertSpace`, and the fixed four-section template.
- The 97 textbook files as evidence of anything. They can serve as parser fixtures only.
- `AutoP.g4` as it stands.
- The "impossible" claims and the SC-0 theorem.
- Opaque proof bodies. A Codex language needs proof terms its own checker can read. "Tokens until a stop token" is the opposite.

**Smallest useful next piece** (a proposal for discussion, not a slice that has been agreed). A term syntax for what Rung 7 already has: an alphabet of admitted marks, words, a rule with a direction, a one-step judgement, and a reach certificate that is a list of (rule, position) pairs. A checker for that certificate is a short total function. `Computation/WordRewriting.lean` already proves what the checker must satisfy, so the checker can be stated in Lean first and then written in exact Rust. This would be the first object in the repository that is both written in the Codex's terms and checks something. It does not meet the exit test, and it leaves OWE-55 and OWE-56 as they are.

**Open questions for him.**

- Is the Codex language meant to replace Lean as the checker, or to be checked by Lean while describing itself? The spine's exit test says "from the Codex alone", which reads as the first.
- Should the old compiler (`omega_engine/crates_rs/auto_p`) be reviewed next? Findings 1 to 4 and 6 to 8 cannot be closed without it.
- Does the Obstruction geometry band become a rung? Almost all Simplex Cosmos mathematics sits there, and the hardware idea depends on it.
