# Archive versions beyond the flattened tree

Zip: `C:\Users\a343o\source\repos\omega_codex_1\_ow\omega_engine_archive-main.zip`
Zip comment: `1c98ea7b9bb1fd76a987dd29753973699e055cb5`
Namelist: 21,648 entries. Prefix: `omega_engine_archive-main/`.
Trees: `omega_engine_v0.0.0`, `omega_engine_v0.0.1`, `omega_engine_v0.0.2`, `omega_engine_v0.1.0`, `uros_ascent_tower`.

Namelist entry counts, directories included: v0.0.0 4,585; v0.0.1 4,565; v0.0.2 4,216; v0.1.0 8,194; `uros_ascent_tower` 86. These are not file counts.

Nothing below was built. A Lean file is not a proof. A later folder does not retire an earlier definition. A postgres dump is not a design.

## What the zip adds

The flattened disk tree already holds v0.0.0 `application`, `omega_py`, `omega_core/src` (as `src`), `.vault/.ooutwire/lambda-engine` (as `lambda-engine`), and `uros_ascent_tower` (as `ascent_tower`). This note does not re-review those.

What the zip still adds:

- v0.0.0 material that is not that flattened tree: `omega_engine.yaml`, `docs/`, `domain/`, `lean4/`, `.intelligence/`, `.cognition/`. `omega_core/src` matches the flattened `src` module list. Stop there.
- v0.0.1: four root notes, a `courage/` pipeline, and a `src/` whose module names are not v0.0.0 `omega_core/src`.
- v0.0.2: two review notes plus `legacy_oe/` (`omega_core` and `courage` only).
- v0.1.0: `obstruction_engine/`, `omega_engine_py/`, a larger `omega_core/`, `courage/`, `.canon/`, and `last_full_postgres_db_bak/`.
- `uros_ascent_tower` does not match the flattened `ascent_tower`. One extra member, four content differences. Details under Source index.

## v0.0.0 domain, docs, Lean, intelligence

### omega_core

**leave** the source review. Flattened `src` and zip `omega_engine_v0.0.0/omega_core/src/` have the same 181 relative paths. Byte sizes differ on 180 of them in the CRLF direction. After newline normalization, these three were byte-identical: `lib.rs`, `catkit/mod.rs`, `engines/sbe.rs`. The other 178 were not hashed.

`omega_core/Cargo.toml` is one package, `omega_core` version `0.1.0`, lib name `anomalon_core`, crate types `cdylib` and `rlib`. Bins `governance_checker`, `run_reactor`, and `run_conformal` point at files inside `src/`. No second crate. `lib.rs` declares the same module names the flattened tree already has (`arrows`, `catkit`, `prompt`, `ascent`, `engines` re-exported as top-level mods, and the rest). Not re-read.

### omega_engine.yaml

Member: `omega_engine_v0.0.0/omega_engine.yaml` (344 lines). Opened in full.

It calls itself the knob file for an "Anomalon Kernel pipeline", loaded by `omega_core::config`. It is not a claim ledger.

Knobs that later code might still be checked against, not adopted as terms:

- Characters: monkey generator, jester adversary, sentinel validator, cartographer mapper, stabilizer, curator judge. Pipeline: `max_rounds: 5`, adversarial rounds 2 and 3, deliverable rounds 4 and 5.
- SBE: `hilbert_dim: 384`, `coherence_threshold: 0.5`, `entropy_threshold: 3.0`, embedding model name `all-MiniLM-L6-v2`. A later `models` block sets embedding model `qwen2.5:0.5b` and `vector_dimension: 1536` while commenting that qwen is 896. The two embedding settings disagree inside this file.
- Curator: `sbe_threshold: 0.6`, `max_severe_alerts: 0`, `death_threshold: 3`.
- Trap weights from `conceptual_attractor_loop: 1.0` down to `hidden_boundary_condition: 0.4`, `severe_threshold: 0.8`.
- `epistemic_sieve.disallowed_patterns` rejects slogan strings (`breakthrough`, `revolutionary`, `fundamental discovery`, `unifying framework`, `elegant solution to the deepest`).
- `rules`: `max_loc: 50`, `max_complexity: 10`, `max_nesting: 3`, `max_args: 5`.
- `learning.auto_graduate: false`. Graduation wants 5 occurrences and success rate 0.95.

**adapt** the idea that thresholds and slogan bans are configuration, not terms. **leave** the numbers as binding.

### docs

`omega_engine_v0.0.0/docs/` has 47 files: `INDEX.md` plus 46 files under `research/bounties/solved_bounties/`. No `reference/`, `archive/`, or other research notes are in the zip. Searches for `rewrite_system`, `forge_system`, `agent_orchestration`, `ends_and_coends`, and `theoretical_targets` under v0.0.0 returned no members.

`docs/INDEX.md` (opened) is an encyclopedia index. It marks architecture docs `proven` / `empirical` / `conjectural` / `aspirational` / `archived`, and marks bounties 001-008 **SOLVED**. Those architecture targets are not in this zip. The bounty bodies do not match the index.

Status lines in the first 25 lines of each bounty file:

- Body says OPEN: 001-008, 012A-D, 014, 015, 018, 032, 032C, 033, 033A, 033B, 034-048, 049, 050, 053, 054.
- Body says SOLVED: `BOUNTY_020_MAGIC_STATE_BYPASS.md`, `BOUNTY_032A_FORMAL_MODEL.md`.
- `bounty_051_spin_systems_su2.md` had no status line in the first 25 lines. Title only: "Spin Systems & SU(2)".

**leave** the index SOLVED marks. The folder name `solved_bounties` is not a receipt.

Opened past the status line:

- `BOUNTY_018_l1_uniqueness_theorem.md`. States a class: a local faithful monotone diagnostic `J`, and asks whether `M_J(c) = c` for all `c >= 0` forces `J` to be a positive multiple of the l1 coboundary norm. That is a stated comparison class and a cost (the monotonicity constant). It is an open task in the file, not a proof. **adapt** the question. **leave** any claim that it is solved.
- `BOUNTY_033_OBSTRUCTION_OF_OBSTRUCTIONS.md`, `BOUNTY_033A_H2_OBSTRUCTION.md`, `BOUNTY_033B_H3_TERMINATION.md`. Conjectures that a meta-cohomology H^3 generates ordinary H^2, and that H^k = 0 for k >= 3 on a "primordial poset". No proof in the opened pages. **leave**.
- `bounty_049_lean4_bridge.md`. Asks for a Lean-to-Rust bridge from identity-type loops to a subobject classifier. Status Open. The Rust files it names live in the flattened `src`, which this note does not re-review. **leave** the bounty as a specification.

### domain

328 namelist entries under `omega_engine_v0.0.0/domain/`, 291 files. Package file counts from filenames: `agents` 107, `invariants` 47, `skills` 30, `rules` 17, `content` 15, `primitives` 10, `news` 10, `orchestration` 9, `capabilities` 5, `types` 5, `verification` 3, `metadata` 3, `pedagogy` 3, `ports` 3, `council` 2, `education` 2, `hierarchy` 2, `roles` 2, plus root modules.

There is no `Terms` type and no `Receipt` type in the domain modules opened or in a class-name scan for those words. Four sprint outputs are named `noether_receipt.md` under `.sprints/000_sprint_archive/137/outputs/`. Filename only. Not opened. **leave**.

`domain/context_map.md` (72 lines, opened). Four bounded contexts: Engine (execution), Workflow (saga, phase, step, invariant, congruence), Prompt (persona, meta-prompt), Sovereign (canon, tier, UROS, scalar). Integration rules: Engine conforms to Workflow; Sovereign exposes a taxonomy service; `sovereign_types.py` is named as an anti-corruption layer. **adapt** as a boundary sketch. The status field says Diamond. That is the file label, not a check.

`domain/lexicon.py` (opened). Enums, not a terms record: `SkillFamily`, `InvariantType` (`ECONOMIC_FITNESS`, `DIAMOND_HARDNESS`, `USAGE_DENSITY`, `RECURSIVE_DEPTH`, `SHEAF_CONDITION`), `SovereignRole`. The module docstring says every term must map to the Rust core. No such map is in this file.

`domain/base.py`. SQLAlchemy `DeclarativeBase` named `Base`. "Base class for domain entities."

`domain/news/claim.py`, `subclaim.py`, `claim_score.py` (opened). ORM rows in schema `news`. `Claim` stores `claim_text`, `claim_type`, `speaker`, `evidence_fragments`. `ClaimScore` stores `bullshit_score`. This is a news table, not a claim header with a countermodel. **leave** as a mathematical claim. **adapt** only if a later news schema needs the column list.

`domain/types/verdict.py` (20 lines, opened). `OmegaVerdict`: `DIAMOND`, `COAL`, `GOO`, commented as true, false, and undecidable. **adapt** as a three-way label. It does not record what was checked.

`domain/invariants/witness.py` (275 lines; opened through the `WitnessNode` constructor, line 118). Classes from a scan of the whole file: `WitnessError`, `DuplicatePendingError`, `ChainIntegrityError`, `Witness`, `WitnessNode`, `PendingWitness`, `MerkleDAG`. `Witness.verify` returns true iff `proofs` is non-empty. That is not a check against terms. `WitnessNode` hashes `step_id`, pre/post hash, proofs, fuel, and timestamp with SHA3-256. MerkleDAG methods were not read. **leave** `Witness.verify` as a receipt. **adapt** only the hash-at-construction idea, and only if a later receipt says which terms were checked.

`domain/governance.py` (55 lines, opened). `TopologicalTear`, `OmegaOrder`, `OmegaWitness` (hardness score, tears, orders, narrative). A report shape. **leave** as a proof.

`domain/primitives/result.py`. Class names only: `Monad`, `Bifunctor`, `Result`, `Ok`, `Err`. Bodies not read. `.intelligence/rules_registry.md` RULE 005 says handlers must return `Result[T, str]`. **adapt** the railroad shape. Not a mathematical result.

`domain/primitives/proposition.py` (opened). `CanonicalInternalRepresentation`: semantic body, title, HTML efficiency score. A scrape record. **leave**.

`domain/primitives/void.py` (opened). `IToposMorphism` with `effect_tag`, `__call__`, and `verify`. `HardenedLambda` holds a morphism and a `brier_score`. `compose` and `dimap` are thin wrappers. `verify` is a protocol method, not an implementation. **leave** the "section of a sheaf" wording.

`domain/rules/kernels.py` (54 lines, opened). `lambda_003_differentiate` and `lambda_004_integrate` call `anomalon_kernels`. Length cap 1000. The comment says the cap is derived from 4096/4 = 1024, then sets 1000. **leave**.

`domain/rules/meta10_axioms.py` (302 lines; opened through `TypeRef`, about line 120). The file name says axioms. The header says it is a pre-distinction vocabulary and that policy lives in `meta9_rules.py`. Public names in `__all__`: `CognitionMode`, `EmbodimentAnchor`, `Meta10Axioms`, `Distinction`, `Field`, `Route`, `LawRef`, `TypeRef`, `Signature`, `Evidence`, `Intent`, `KernelCall`, `KernelResult`, plus two assert helpers and a `signature` decorator. Read: `Distinction` (a label), `Field` (a name), `Route` (a path of lambda ids), `LawRef` (a name), `TypeRef` (started, not finished). `Evidence` and `KernelResult` fields were not read. **adapt** `LawRef` as a name pointing at a law, not as the law. **leave** the Spencer-Brown sentence in the header.

`domain/invariants/constraints.py` (opened through `UsageDensity`). `Invariant.verify` is abstract. `EconomicFitness.verify`, `DiamondHardness.verify`, and `UsageDensity.verify` each `return True`. **leave**. A check that always succeeds is not a check.

`domain/invariants/bedrock.py` (opened through `GenesisLedger.__init__`). `Bedrock` is an interned byte constant, SHA3-256 identity, subclassing blocked. `GenesisLedger` is a seal-once name registry. **adapt** the seal-once registry if a later ledger needs that shape. It is not a physical claim.

`domain/invariants/laws.py`. Class names: `Law`, `FunctorLaw`, `CompositionLaw`, `SyntaxLaw`, `MonadLaw`, `IdempotencyLaw`, `ImmuneSystem`. A fragment of a composition check compares `map(f . g)` with `map(g).map(f)` and returns `Ok` or `Err`. `SyntaxLaw.check` calls `compile` on a string. Monad law body not read. **adapt** `SyntaxLaw` as a narrow operational check (the string parses). **leave** the "laws of physics" header.

`domain/types/sovereign_types.py` (opened). `SovereignTier`, `InvarianceStatus`, `Aspect`. `SovereignTier.__post_init__` does not validate. **leave**.

`domain/types/invariants.py` (opened). `InvariantViolation` and `ManifoldPoint` for lint-like rule hits, with a sha256 fingerprint. **adapt** as an error record, not as cohomology.

`domain/verification/dimensional_analysis.py` and `limiting_case_checker.py`. Signatures only: `DimensionalAnalyzer.check_homogeneity`, `LimitingCaseChecker.check`. Bodies not read. They claim dimensional homogeneity and a classical limit. **leave** until a later slice reads the checks.

`domain/invariants/architecture_diagram.md` (opened). A mermaid news pipeline: strip, decompose claims, magic gap 0.4, translation fidelity 0.9, "Narrative Tear (Cohomology != 0)". `ObstructionClass` appears only in the diagram (`n`, `value`, `cause`, `is_trivial`). No Python class of that name was found in the domain class scan. **leave** the thresholds.

`domain/invariants/categorical_audit.md` (opened). A ladder M1-M20 from bytes to "The Sovereign". **leave**.

`domain/invariants/invariant_lexicon.md` (22 lines, opened). A translation table from English instructions to category-theory slogans ("Check for bugs" becomes "Calculate the Cohomology (H1)"). **leave**.

`domain/invariants/prd_topos_of_truth.md` (104 lines; opened through the Meta-9 sentence, then truncated). Draft PRD. News as a manifold, Monkey/Jester/Sentinel press, English/Russian isomorphism. **leave**.

`domain/ports/taxonomy_port.py` (opened). `Invariant` dataclass (`id`, `name`, `uros`, `state`, `description`) and `TaxonomyPort.validate_uros`. Protocol only. **adapt** if a later canon check needs a port. The protocol does not define the canon.

`content/__init__.py` and `orchestration/__init__.py` (opened). Education aggregate `Course` with entities `Unit`, `Lesson`, `Section`, `Atom`, `Asset`, `EngagementHistory`. Orchestration aggregate `Mission` with `AgentReport` and `SentinelAudit`. Imports say `backend.domain...`. **leave** for this reconstruction. They are a different product boundary.

`agents/` is 107 files of named roles (`procurator_*`, `monkey.py`, `jester.py`, `woland.py`, and others). Filenames only, except a keyword scan. **leave**.

### Lean

`omega_engine_v0.0.0/lean4/`. 28 `.lean` files. Toolchain file `lean-toolchain`: `leanprover/lean4:v4.29.0-rc1`. `lakefile.lean` requires Mathlib from `https://github.com/leanprover-community/mathlib4.git` with no pin. Default target `Anomalon`.

Not compiled here. Build logs exist as filenames only: `final_build_log.txt`, `lean_build.log`, `lean_build_adj.log`, `lean_build_co.log`, `lean_build_cohomology.log`, `lean_build_comonad.log`, `lean_build_free.log`, `lean_build_functor.log`, `lean_build_monad.log`, `lean_build_single.log`, `lean_build_yoneda.log`. Not opened. Do not treat them as a green build.

No `axiom` keyword and no `sorry` token in any of the 28 `.lean` files (text scan). Several files still do not prove the comment above the declaration. Header comments that say "DIAMOND (machine-checked)" are the file label.

`Anomalon.lean` (opened). Imports `CategoryTheory`, `Algebra`, `Physics`, `Topos`. No theorem.

`Anomalon/Algebra.lean` (opened). Imports `MonoidLaws`, `GroupLaws`, `FreeConstruction`.

Opened and read the declaration bodies:

- `Algebra/MonoidLaws.lean`. `monoid_associativity`, `monoid_left_identity`, `monoid_right_identity`. Each is `exact` of `mul_assoc`, `one_mul`, `mul_one` on a Mathlib `Monoid`.
- `Algebra/GroupLaws.lean`. `group_left_inverse`, `group_right_inverse`, `group_inv_id`, `group_inv_inv`. Each is `exact` of the Mathlib inverse lemma.
- `Algebra/FreeConstruction.lean`. `evaluate_free_word` is `FreeGroup.lift`. `evaluate_free_word_mul` is `exact MonoidHom.map_mul`.
- `CategoryTheory/MonadLaws.lean`. The three monad "laws" are `def`s aliasing Mathlib `Monad.right_unit`, `left_unit`, and `assoc`. The names left and right are swapped relative to the header comment. `evil_unit_violates_left_identity` proves `True` by `trivial`.
- `CategoryTheory/YonedaLemma.lean`. `noncomputable def` aliases of Mathlib `yoneda`, `yonedaEquiv`, and `yonedaFunctor_preservesLimits`. No theorem.
- `CategoryTheory/AdjunctionLaws.lean`. Header plus `def adjunction_left_triangle := @CategoryTheory.Adjunction.left_triangle`. Rest of file not read past line 40.
- `Physics/Grassmann.lean`. `def grassmann_determinant ... : Prop := grassmann_integral M = M.det`. The integral is an argument. Not a theorem.
- `Physics/JordanWigner.lean`. `def jordan_wigner_transform ... : Prop := Nonempty (ring equivalence)`. Existence is the statement, not a proof that a particular map exists.
- `Physics/SingleObstruction.lean` (opened through the end of `density_scaling_bound`).
  - `non_dilability_obstruction`: if an affine self-map fixes 0 off zero (`proj 0 != 0`), it is not a linear map. The comment talks about a nonlinear projection of a semigroup. The proof uses `proj 0 != 0` and `L.map_zero` only. `IsNonAffine` is defined and not used by this theorem.
  - `DiagnosticSystem`: locality, faithfulness, positive-homogeneous tight monotonicity, evenness, the same `j` on every edge, non-negativity.
  - `l1_rigidity`: from that structure, `J s = alpha * sum |s e|` for `alpha = j e0 1 > 0`. The proof script is a real `by` block, not `sorry`. It was not compiled.
  - `density_scaling_bound`: hypothesis `h_non_commuting : True` is unused. The proof shows a positive lower bound on an interval from a supplied approximation `|f(t) - gamma * t^k| < gamma * t^(k+1) / 2`. It does not mention a Hamiltonian or a system size `N`. The comment does.
- `Physics/CohomologyFoundations.lean` (declarations and the bodies that were printed).
  - `covering_map_persistence` is a sum reindexed along a bijection, not a covering-space argument. `IsCoveringMap` ends in `True`.
  - `coboundary_squared_zero` assumes `h_complex : d (n+1) (d n x) = 0` and returns it.
  - `cech_coboundary_squared_zero` unfolds `Cech1 (Cech0 c)` and uses `abel`. That one is an actual identity for those two formulas.
  - `sheafification_adjoint` takes an adjunction as an argument and returns `adj.homEquiv`.
  - `presheaf_is_topos_terminal` shows a constant `PUnit` functor receives a map from every presheaf. It does not show a subobject classifier.
  - `PlusStep` and `PlusIterate` return the input functor. `plus_construction_terminates` assumes `F n = F 1` for `n >= 1`.
  - `PosetDimension` is `:= 0` with comment `Placeholder`. `CohomologyGroup` is `PUnit`. `dimensional_collapse_possible` assumes `Subsingleton` above dimension `d`.

**adapt** `l1_rigidity` and `cech_coboundary_squared_zero` as statements worth a later build, on the hypotheses actually written. **leave** the DIAMOND banners, the `True` theorem, the placeholder dimension, and the unused `h_non_commuting`.

### .intelligence

476 files under `omega_engine_v0.0.0/.intelligence/`. No single index of ideas. Root files opened or sampled: `rules_registry.md`, `synthesis_report.json`, `kill_report.json`, `symmetry_semaphore.json`, `Modelfile.physics`, `.knowledge/.universal_basis/basis_manifest.json`, `basis_epistemology.jsonl`, the start of `basis_unification_chain.jsonl`, the first record of `.hardened_lambdas/lambda_registry.jsonl`.

Not read: 364 files under `.knowledge/.external_knowledge/`, the large jsonl corpora (`universal_basis.jsonl` is 58,223,530 bytes; `basis_cognitive_exploits.jsonl` is 10,160,117; `basis_cognitive_warfare.jsonl` is 5,436,286), `omega_manifold.json` (1,067,362 bytes). Filename and size only.

Eight direction documents:

1. `rules_registry.md` (741 lines; headings plus RULE 004, 005, 022). Twenty-seven file rules: headers, 4E embodiment anchor on a tier call, `Result[T, str]` for handlers, no bare `Any`, frozen dataclass default, and RULE 022: a convention used at least three times and not registered must be proposed as a rule. **adapt** RULE 022 as a documentation habit. **leave** the "ThermodynamicError" enforcement claim. Not executed.
2. `basis_manifest.json` (opened, truncated). A registry of domain jsonl paths and tiers. Several paths point at `.anomalon/cognition/universal_basis/`, which is not where these files sit in the zip. **leave** as a path index until rewritten.
3. `basis_epistemology.jsonl` (one record, opened). Defines "Diamond Hardness" as "Resonance >= 0.95 between intent and artifact." **leave**. That is not a check.
4. `basis_unification_chain.jsonl` (7 lines, 5,974 bytes; first records opened). A chain of labeled nodes (triangle, qubit, and further records not fully read) with morphism edges. **leave** as a map of names. It does not state a theorem.
5. `lambda_registry.jsonl`. 77 records. First record: `lambda-HL-T0-001`, name `cancellation_pairing`, domain `fermion_sign_problem`, status `hardened`, source file `cancellation_pairing.py`. The other 76 records were not read. **adapt** only as a list of names to look up. Status `hardened` is the record's word.
6. `kill_report.json` (opened, truncated). Red audit, 2026-02-23, of a blog against a single-obstruction note. One finding: density scaling was described without a finite-time caveat. The file says a parenthetical fix was applied in that blog, which is not in this docs tree. **adapt** the caveat as a warning. **leave** the audit as a receipt for code in this zip.
7. `synthesis_report.json` (opened, truncated). Green audit of the same blog. It recommends saying why an L2 norm fails a tight monotonicity constant. **adapt** that distinction (a constant `c` versus `c^2`) only together with the l1 question in bounty 018. **leave** the "HIGH" quality score.
8. `Modelfile.physics` (opened, first part). `FROM codegemma:2b`. System text lists physics topics and a "Diamond Press Protocol" starting with an energy audit. **leave**.

`symmetry_semaphore.json` is `{"status": "clean"}`. Not a direction.

### .cognition

Problem/solution set names under `omega_engine_v0.0.0/.cognition/.anomalon_problem_sets/` (filenames):

- ANA000000001 Causal set theory as sheaf extension. Problem, solution, Rust-port note.
- ANA000000002 Measure problem, Born rule from sheaf structure.
- ANA000000003 Sign problem papers, and a separate TQFT/Frobenius problem and solution.
- ANA000000004 Hard problem of consciousness as cohomological obstruction, plus code files. Not read.
- ANA000000005 Snake lemma.
- ANA000000006 Spectral sequence of 4E cognition.
- ANA000000007 FTL as causal-category obstruction.
- ANA000000008 Black hole information paradox as sheaf descent failure. Headings only.
- ANA000000009 Lawvere fixed point.
- ANA000000014 Unreasonable effectiveness of category theory.
- Also `cerebrus.md`, `mutation_policy.yaml`, `open_problems.md`, and three `omega_engine_upgrade_00x.md`. Not opened.

Two solutions opened because they state a construction:

`ANA000000005-SOLUTION-...md` (189 lines, opened through the lambda table). Front matter: status VERIFIED, 52/52 tests, module `anomalon_kernel/domain/invariants/catkit/snake_lemma.py`. That path is not in the v0.0.0 `domain/` file list (`invariants/catkit` has two files; those two names were not re-listed). The construction that is written: free abelian groups Z^n, integer matrices, kernel by integer row reduction, a diagram chase for `delta: ker(gamma) -> coker(alpha)`, exactness checked by rank on six listed families. That is a finite integer check of examples, not the snake lemma for all abelian groups. **adapt** as a finite witness design. **leave** "VERIFIED" and the 52/52 count. The tests are not in the opened member.

`ANA000000009-SOLUTION-...md` (opened through the four corollaries and the start of an example). Front matter: VERIFIED, 46/46, module `lawvere.py`. Statement written: in a cartesian closed category, a point-surjective `phi: A -> Y^A` implies every endomorphism of `Y` has a fixed point. The construction that is written: finite sets, the diagonal `g(a) = t(phi(a)(a))`, exhaustive search for `a0`. Cantor, Russell, Godel, and Turing are then drawn as instances by choosing `t` to be negation. The Godel and Turing rows use infinite `A` while the code mapping is finite sets. **adapt** the finite diagonal construction. **leave** the claim that those four theorems were proved here.

Also opened, because it separates its own claims: the ANA000000001 solution, sections 2, 5, and 8-10. It defines `Caus(C)` as the thin category of a causal set, an interval coverage, and a geometric presheaf `(volume, dimension, curvature, chain length)`. Section 8's table marks the realization-sprinkling adjunction Conjectural, the Hauptvermutung an open conjecture, and "sheaf descent = manifold-likeness" a novel framing. Section 10 then says the universe is a locally finite poset whose geometric sheaf satisfies descent. Those two sections do not have the same force. **adapt** the section 8 table. **leave** section 10.

## v0.0.1 courage and immune notes

Root notes, all opened:

- `courage_pipeline_architecture.md` (234 lines).
- `epistemic_immune_system.md` (141 lines).
- `tower_projection_and_rg_healing.md` (228 lines).
- `unified_trace_system.md` (155 lines).

### Pipeline

`omega_engine_v0.0.1/courage_pipeline_architecture.md` describes seven acts plus a consecration gate. Entry it names: `run_omega.py --mode solve` then `solve.py:solve()`.

- Act I Perception: `perceive`, an SBE density-matrix summary, antibody load, tower projection of top-5 lambdas.
- Act II Retinue: Begemot generates, Koroviev criticizes, Woland validates. All three are Gemini calls at temperatures 0.9, 0.3, 0.1.
- Act III Margarita: seven regex checks (unsafe, non-termination, file I/O, network, shell, obfuscation, unbounded mutability) and a purity "goo gate".
- Act IV Healing: sign flips aimed at H^1, plus a block-spin heal. The healing loop can send code back to Gemini.
- Consecration gate, three turns. This is the stage that claims a check. See below.
- Act V Master: a Gemini call, binary `CRYSTALLIZED` or `COMPOSTED`.
- Act VI intern: trace file exists, compost matches verdicts, motif counts.
- Act VII: write crystallized code into a tower registry, always append a trace.

The gate-survival section starts at line 170 ("5 sequential gates, each with ~60% pass rate"). The table body was not kept in the read. **leave** the pass-rate sentence.

### The check

Architecture text, lines 99-121: Turn 1 purity `>= 0.85`, H^1 = 0, entropy `<= 1.0` bits, top-2 eigenvalue mass `>= 80%`. Turn 2: no `sorry` except a `// sorry` exclusion, no `todo!()` or `unimplemented!()`, at least 20 lines. Turn 3: at least two functions, a doc comment. All three open means a candidate, not yet crystallized. Coal: Aletheia pass and purity `>= 0.60`.

The same thresholds are implemented, with holes, in:

- `omega_engine_v0.0.1/courage/application/solve.py`, `act_consecration` at line 1850 and coal promotion at line 2008. `courage/solve.py` is the same line count (2,271). Not diffed.
- `omega_engine_v0.0.1/src/omega_engine/oe_adapters/python_bridge/courage_bridge.rs`, `courage_consecration_gate` at line 980.

Python calls `anomalon_core.courage_consecration_gate` and, on `ImportError`, repeats the checks. Rust is the one registered with PyO3 (`m.add_function`, line 1608).

What the Rust function actually does:

- Purity `>= 0.85` is a real comparison.
- `h1 < 0 || h1 == 0`. Comment: unknown proceeds. A missing defect passes.
- `entropy > 900.0 || entropy <= 1.0`. A sentinel 999 passes.
- Empty eigenvalue list passes the 80% test.
- `sorry` fails only if the source contains `sorry` and does not contain the substring `// sorry` anywhere.
- Line count, `fn ` / `def ` count, and doc-comment substrings are text counts.
- Turn 3's struct/enum count is reported, not required.

Act V (`act_verdict`, line 1954) asks Gemini for JSON. Coal promotion then overwrites `COMPOSTED` when the text check and purity `>= 0.60` hold. The Master call is not a check against terms. The gate is an operational filter with explicit unknown-passes paths.

**adapt** the separation: a numeric gate, a text scan, and a model verdict are three different things. **leave** 0.85, 0.60, and H^1 = 0 as terms. **leave** the unknown-passes branches if anyone treats this gate as a witness.

### Immune note versus trace note

`epistemic_immune_system.md` says the sieve is not a quantum density matrix and not a neural net. It names a Heyting trichotomy Diamond / Coal / Paradox, a trap detector it counts as 48 types, `AntiMorphism`, Aho-Corasick "poison phrases" when entropy is above 0.7, and a logistic "hamiltonian antibody". It points at `l084/*.rs` and `l108/*.rs`.

Those `l108` files are present under `omega_engine_v0.0.1/src/ascent/algebra/lambdas/l108/` (filenames): `antibody.rs`, `antibody_system.rs`, `bezdomny.rs`, `crystallizer.rs`, `diamond_audit.rs`, `epistemic_immune.rs`, `hamiltonian_antibody.rs`, `immune.rs`, `obstruction_map.rs`, and others. Not opened, except that the directory exists. **leave** the kinetics story. **adapt** only if a later reader opens `obstruction_map.rs` before using the H1/H2 sentence.

`unified_trace_system.md` says the opposite about the SBE: a 28 by 28 density matrix, purity `Tr(rho^2)`, entropy `-Tr(rho log2 rho)`, an L1 off-diagonal sum. The schema it prints is one JSON object per run: `perception`, `sbe` (`purity`, `entropy_bits`, `l1_coherence`, `nonzero_eigenvalues`), `verdict` (`COMPOSTED`, `CRYSTALLIZED`, or `SOVEREIGN_MIRROR`). It says the file had 184 entries. That jsonl was not opened. **adapt** the field names as a trace schema to verify against a real jsonl. **leave** the healthy numeric ranges. The two notes are not on the same description of "SBE". Neither note is a receipt.

`tower_projection_and_rg_healing.md` (opened). Tower projection: keyword tags to a top-5 lambda list. RG heal: block-spin majority vote, `n` vertices to `ceil(n/block_size)`, greedy flip, lift. It says the Rust functions have 11 tests and are not wired to Python. Tests not opened. Coal tier repeats the 0.60 rule. **adapt** the block-spin formula only as an algorithm sketch (`sigma_B = sign(sum of sigma_i in the block)`). **leave** the "9x speedup" and the test count.

### src versus v0.0.0 omega_core/src

From filenames, not from a content diff.

v0.0.0 `omega_core/src` tops: `anomalon_series_analysis`, `arrows`, `ascent` (14 rust files in the flattened tree), `bin`, `bus.rs`, `catkit`, `config.rs`, `engines`, `functors`, `governance_checker`, `lib.rs`, `meta10_axioms`, `meta9_rules`, `prompt`, `quantum.rs`, `types`.

v0.0.1 `src` tops: `ascent` 1,587 files, `auto_p` 14, `auto_p_db` 15, `bin` 12, `compiler` 34, `lib.rs`, `omega_engine` 27, `tcp_omega` 2, `types` 5, plus two prompt markdown files.

v0.0.1 `src/lib.rs` (first 40 lines) declares `compiler`, `types`, `auto_p`, `auto_p_db`, `omega_engine`, `ascent`.

v0.0.1 `src/ascent/` tops: `algebra` 1,333, `engine` 44, `theory` 188, `.codex` 21, `mod.rs`.

v0.0.1 `src/omega_engine/` tops: `oe_adapters` 11, `oe_application` 3, `oe_domain` 5, `oe_infrastructure` 6, `omniversal_bridge.rs`, `mod.rs`.

**leave** any assumption that v0.0.1 `src` is a rename of v0.0.0 `omega_core/src`. The module names differ. `.oe_legacy/` (730 namelist entries) was not read.

`courage/` in v0.0.1 also holds `.cognition` 398, `.compost` 207, `.intelligence` 678, `application` 12, `tests` 19, and the pipeline modules `solve.py`, `pilate.py`, `govern.py`, `crystallize.py`. Those pipeline modules are the ones sampled above.

## v0.0.2 swarm and contract notes

Two root files. Everything else is `legacy_oe/`.

### Swarm report

`omega_engine_v0.0.2/OMEGA_SWARM_DEEP_DIVE_REPORT.md` (167 lines, opened). Date 2026-05-31. It says it is a read-only audit against a "canonical math spine" and branch `sprint-102-0`, and that it was not committed.

Its own section 7: Lean was not re-run, engine bodies were not line-read, papers were skimmed, no code was compiled in that session.

The paths it cites were searched in this zip: `operator_class.rs` 0 members, `canonical_omega_math_spine` 0, `symbol_game_operator_growth` 0, `CertifiedAuthority` 0. `classifier.rs` hits are other classifiers (`object_classifier.rs`, `subobject_classifier.rs`), not the operator classifier the report names. So the report's file:line evidence is not in this archive.

What the report asserts, as the report's text, not as a check performed here:

- Classification decision order M, R, C, E, I is not the same thing as composition order E, I, C, R. It says Rust checked the second and called it the first.
- The letter M is used both for a refusal and for something else. The report says these must not be collapsed.
- A symbol Xi is bound to a definition the report calls retired.
- Several products mint a pass from a keyword or a stage index rather than from a replay.

**adapt** those four distinctions as questions for whatever tree actually contains `omega_operator_algebra`. **leave** the report as evidence about this zip. **leave** its "mathematical core is sound" sentence. This archive does not contain the spine it used.

### Contract note

`omega_engine_v0.0.2/omega-contract-v1-design-review.md` (429 lines, opened; the file is stored with a blank line between content lines). Date 2026-05-31. Status in the file: DRAFT. It says `OmegaContractV1` should live at `omega_engine/crates/omega_contracts/src/registry/omega_contract_v1.rs`. That path is not in the zip (name search for `OmegaContractV1`: 0).

The schema it specifies, section 3: one YAML file. Identity keys `schema_version` literal `omega.contract.v1`, `contract_id` as a URN, `title`, `kind`, `status`, `layer`. The `descriptor` block is the only machine-authoritative part: `authority_effect`, `evidence_ceiling`, `runtime_enforcement`, `customer_claim_allowed`, contract dependencies, proof-obligation ids, `terminals`, `refusals`, `operator_classes`. Doctrine text is declared non-executable. Math contracts must say `authority_effect: none` and `runtime_enforcement: false`.

Section 5 is the check it wants but does not show implemented: schema version, URN uniqueness, descriptor present, the math-authority rule, operator classes in {E,I,C,R,M}, obligation ids matching `^(PO|SG|OB)-[A-Za-z0-9]+$`, no `compact_yaml`. Section 7 says migrating the existing corpus is out of scope.

A later tree in this same zip already has YAML in that shape. Opened the first 45 lines of both:

- `omega_engine_v0.1.0/omega_engine_py/omega_contracts/tests/fixtures/v1/good/finite_obstruction_trichotomy.contract.yaml`
- `omega_engine_v0.1.0/omega_engine_py/omega_contracts/contract_canonical_definitions/math/finite_obstruction_trichotomy.contract.yaml`

Both start `schema_version: "omega.contract.v1"`, id `urn:omega:math:finite_obstruction_trichotomy:v0.2.0`, `kind: math_contract`, `authority_effect: "none"`, `evidence_ceiling: "ShapeOnly"`, `runtime_enforcement: false`, `customer_claim_allowed: false`. They differ in `layer` (`GTFOC` versus `math`) and in the dependency URN list. The rest of each file was not read. No Rust loader was opened, so this is a document pair, not a running gate.

**adapt** the split: descriptor versus doctrine, and math contracts that do not emit authority. **leave** the draft's "definition of done" as if it had been run. **leave** `status: exact_rational_classifier_implemented` until a checker is read.

### legacy_oe

Not read file by file. `omega_engine_v0.0.2/legacy_oe/` has two tops: `omega_core` (2,188 files) and `courage` (1,338 files).

Top-directory names of `legacy_oe/courage` match `omega_engine_v0.1.0/courage` (same 1,338 files, no top-name only on one side). Top-directory names of `legacy_oe/omega_core` include every top name of `omega_engine_v0.1.0/omega_core` (42 shared) and add `hardened_lambdas`, `proptest-regressions`, `test_fixtures`, and `tests`. This is a filename comparison of the first path component, not a content hash. **leave** `legacy_oe` as a second copy of the v0.1.0 pair plus those four extra tops. It is not the small v0.0.0 `omega_core`.

## v0.1.0 obstruction engine

Namelist file counts (directory entries excluded): `obstruction_engine` 1,456; `omega_core` 2,091; `omega_engine_py` 2,230; `courage` 1,338; `.canon` 27; `omega_macros` 2; `prompts` 6; `scripts` 5. Root files seen by name only, not opened: `ana.md`, `anomalon_manifesto.md`, `anomalon_manifesto_ru.md`, `omega_engine_future_architecture.md`, `invariant_lexicon.yaml`, `rules_registry.md`, `explaining_the_quantum_mechanics_of_language.md`, `meron_cluster_prompt.md`, image files, `councils.xlsx`, `.env`.

### Map

`omega_core/src` tops and counts match v0.0.1 `src`: `ascent` 1,587, `compiler` 34, `omega_engine` 27, `auto_p_db` 15, `auto_p` 14, `bin` 12, `types` 5, `tcp_omega` 2, `lib.rs`. Same filename shape, not a content diff. This is not v0.0.0 `omega_core/src`.

`omega_engine_py` package directories (file counts): `omega_contracts` 844, `omega_solvers` 167, `omega_category_theory` 159, `omega_homology` 74, `omega_epk` 74, `omega_state` 65, `omega_pipelines` 62, `omega_search` 59, `omega_symbol_game` 56, `omega_functional` 43, `omega_agent_registry` 44, `omega_discrete_deformation_algebra` 41, `omega_engines` 42, `omega_linear_algebra` 59, `omega_higher_category_theory` 98, `omega_sheaf_theory` 33, `omega_homotopy_type_theory` 28, `omega_topos_theory` 21, plus smaller packages (`omega_mub` 6, `omega_governance` 3, `omega_kernels` 5, and others). Filenames only. Not read, except the two trichotomy YAML files above.

`courage/` file count matches `legacy_oe/courage`. The v0.0.1-only pipeline files (`solve.py`, `pilate.py`, `govern.py`, `crystallize.py`) are not in the v0.1.0 `courage/` top list. **leave** v0.1.0 `courage` as the same bulk tree; the consecration check sampled above is the v0.0.1 copy.

`omega_macros/`, `prompts/`, and `scripts/`: filenames only.

### Obstruction types

No README under `obstruction_engine/`. Entry is `obstruction_engine/mod.rs` (30 lines, opened). It declares modules: `adapters`, `algebra`, `compilers`, `constants`, `constructors`, `contracts`, `diagnostics`, `distributed`, `engines`, `evaluators`, `functionals`, `generators`, `learning`, `meta`, `observables`, `operators`, `pipeline`, `policies`, `proofs`, `runtime`, `searches`, `solvers`, `topological_compiler`, `trace`, `types`, `validation`, `analysis`, `ascent_tower`. `compilers` and `ascent_tower` are declared. The depth-2 file counter showed `topological_compiler/` and `archive/ascent_tower`, not a top-level `compilers/` or `ascent_tower/` file set. Possible empty modules. Not resolved.

`types/mod.rs` (169 lines, opened) re-exports `Obstruction` and `ObstructionError` from `types/obstruction.rs`. It also declares `sbe_obstruction` and `coend_obstruction`.

`types/obstruction.rs` (83 lines, opened). This is the structural object:

- `Obstruction { topology: Arc<Topology>, delta: Vec<f64> }`.
- `new` rejects a non-finite component (`ObstructionError::NonFinite`) and rejects `delta.len() != topology.edge_count()` (`DimensionMismatch`).
- `with_topology` wraps a `FinitePosetGraph` as `Topology::Graph`.
- Accessors: `topology`, `delta`, `dimension`.
- `BaseType::schema` is a static `SchemaRef` whose argument begins `STUB_SC` (the print cut the string). `BaseType::validate` returns `Ok(ValidationWitness { validation_id: "default_stub" })`. The constructor check and this validate method are not the same check.

**adapt** `Obstruction` as a pair (a topology, a real vector on edges) with a dimension and finiteness guard. **leave** `validate` until it stops returning a stub. This type does not say what `delta` means. Meaning has to come from a caller, not from the struct.

`types/sbe_obstruction.rs` (74 lines, opened, including the two tests). `ObstructionBridge`: `phi_hat_1: f64`, `h1_components: Vec<f64>`, `unresolved_edges: Vec<(String, String, f64)>`. `h1_total` is the L1 sum of absolute components. `is_discharged(eps)` is `phi_hat_1 < eps` and `h1_total < eps`. `mcts_reward` is the negation of those two. The tests check the empty case and one numeric example. **adapt** as an operational summary sitting beside `Obstruction`, not as a replacement. A float under `eps` is not a proof that a cohomology group is zero.

`types/coend_obstruction.rs` (21 lines, opened). `CoendObstruction { h1_dimension, n_sign_cycles, obstruction_metric }`. `validate` is the same `default_stub`. **leave** the stub. The three fields are a record, not a construction.

`observables/obstruction.rs` (18 lines, opened). `obstruction_support_observable` returns edge indexes where `|delta| > eps`. The comment says: "Diagnostic only. MUST NOT be used for acceptance, ranking, rewards, or descent." **keep** that sentence. It draws the line this review is supposed to keep: a structural vector, a diagnostic, and an acceptance policy are different.

`runtime/obstruction_runtime.rs` (883 lines; opened lines 1-280). This is the acceptance policy, separate from `Obstruction`.

- `ObstructionMetrics`: `phi_1`, `gamma_2`, optional `gamma2_delta`, optional `noether_drift`, `xi`. Comment: `phi_1` and `gamma_2` lower is better, `xi` in `[0, 1]` higher is better.
- `is_valid_range` checks `phi_1 >= 0`, `gamma_2 >= 0`, `xi` in `[0, 1]`. The comment above it also says optional deltas are non-negative. The function body does not check those options.
- `ObstructionVerdict`: `Accept`, `Reject`, `Oscillatory`, `Incoherent`, `Invalid`.
- Default thresholds: `phi_tol = 1e-9`, `gamma2_threshold = 1.0`, `gamma2_delta_threshold = 1.0`, `noether_drift_threshold = 1e-6`, `xi_threshold = 0.25`.
- `DefaultObstructionEvaluator::decide`: non-finite or out of range returns `Invalid`; `|noether_drift|` above threshold returns `Invalid`; `xi` below threshold returns `Incoherent`; `gamma_2` or `|gamma2_delta|` above threshold returns `Oscillatory`; else `Accept` iff `child.phi_1 <= parent.phi_1 + phi_tol`, otherwise `Reject`.
- `obstruction_score` is `-phi_1 - lambda_gamma * gamma_2 + lambda_xi * xi`, default weights `0.5` and `0.25`.
- Traits: `ObstructionFunctional::compute`, `ObstructionEvaluator::decide`. `new_unchecked` skips threshold validation. The comment says to use it only after a compiler already validated the thresholds.

**adapt** this evaluator as an operational policy with named gates. **leave** the default numbers as terms. **leave** the module comment "intentionally small and reviewable": the file is 883 lines and the rest (candidate, runtime step, selector) was not read.

`runtime/obstruction_proof_artifact.rs` is two lines. The first is a string that begins "SMT/Z3 Proof Artifact Generation". Not a proof object that was read through. **leave**.

`diagnostics/law_witness.rs` is one line: a module comment "Law witness bounds". **leave**.

Other obstruction-related filenames not opened: `solvers/solver_l1_obstruction_witness.rs`, `runtime/pharmacy_admission.rs`, `types/sheaf_cohomology_result.rs`, `algebra/homological` (44 files), `solvers/` (56 files), `contracts/` (211 files). Filename only.

### .canon

27 files, all under `.canon/.code/autop/`, all `*.atp`. Not a prompt dump.

Opened: `paper_000.atp` (first 25 lines) and `unified_specification.atp` (first 40 lines of 3,230). Both start as "Paper 000: Projection Obstruction for Factorized States". The header splits three acts: `proof` toward a Lean theorem, `certify` toward a Rust checker on finite data, `observe` toward a Python experiment. The body uses a custom notation: `functional DefectI : L1Norm`, `presheaf PresheafCoboundary`, `proof defect_positive`, `proof faithfulness`, `certify RepairConvergence` with conditions `finite(path)` and monotone `DefectI`. `unified_specification.atp` is long enough to be a concatenation. Only the opening was read, so that is a size observation, not a verified concatenation.

**adapt** the three-way split (proof / certify / observe) as a writing rule. **leave** the `.atp` text as theorems. Nothing here was checked by Lean or by Rust.

Other `.atp` names, not opened: `paper_000` through `paper_022` with some letter suffixes (`001b`, `002b`, `007a`), `paper_alpha.atp`, `unified_specification.atp`.

### Postgres

`last_full_postgres_db_bak/` has 17 `.sql` files. Names: `america`, `app_auth`, `biology`, `cognitive_warfare`, `content`, `education`, `llangwire`, `news`, `orchestration`, `postgres`, `religion`, `russia`, `scams`, `scams_test`, `sdlc`, `ukraine`, `worldnews`.

Opened only `news.sql`, first 20 lines. It says `PostgreSQL database dump: news`, date `2026-03-13`, then `CREATE EXTENSION` and `CREATE SCHEMA "news"` and sequences. **leave**. A dump is not a specification. The other sixteen files were not opened.

## What may still be useful

Marked on the member that states it.

- **keep** `obstruction_engine/observables/obstruction.rs`: the support of `delta` is a diagnostic and must not accept, rank, reward, or descend.
- **adapt** `types/obstruction.rs`: an obstruction value is a topology plus a finite edge vector of the right length. Do not adopt `BaseType::validate` while it returns `default_stub`.
- **adapt** `runtime/obstruction_runtime.rs` lines 209-250: acceptance is a separate policy (`Invalid`, `Incoherent`, `Oscillatory`, `Accept`/`Reject` on `phi_1` not increasing). Keep it separate from the vector type. Do not adopt the default thresholds as terms.
- **adapt** the v0.1.0 trichotomy YAML descriptor: a math contract can say `authority_effect: none`, `runtime_enforcement: false`, and `customer_claim_allowed: false`. The two opened copies already disagree on `layer` and dependency URNs, so neither copy is the unique ledger.
- **adapt** `lean4/Anomalon/Physics/SingleObstruction.lean` `l1_rigidity` and `CohomologyFoundations.lean` `cech_coboundary_squared_zero` as statements to rebuild later. They are not proofs until a pinned Mathlib build accepts them. The group and monoid files only re-export Mathlib lemmas.
- **adapt** ANA000000005's integer diagram chase as a finite check of examples, and ANA000000001 section 8's table that marks the adjunction conjectural. **leave** section 10.
- **adapt** `domain/context_map.md`'s four boundaries and `domain/invariants/bedrock.py`'s seal-once registry, as software boundaries. **leave** `constraints.py` verifiers that `return True`.
- **adapt** v0.0.1's consecration function as a warning: missing H^1 (`h1 < 0`) and missing entropy (`entropy > 900`) pass. A gate that passes on missing data is not a witness.
- **adapt** the swarm note's distinctions (classification order versus composition order; two uses of M; a retired Xi) only as questions for a tree that actually contains those files. They are not findings about this zip.

## Leave behind

- **leave** `docs/INDEX.md` SOLVED marks. The bounty bodies say OPEN, and the architecture files the index names are not in the zip.
- **leave** bounty 033, the M1-M20 ladder, and the invariant-lexicon slogan table.
- **leave** Lean files whose theorem is `True`, whose definition is `PUnit` or `:= 0`, or whose header says DIAMOND because a `def` aliases Mathlib.
- **leave** `domain/news/` claim tables and `ClaimScore.bullshit_score` as epistemology.
- **leave** `Witness.verify` (non-empty map) as a receipt.
- **leave** `.intelligence` corpora, Modelfiles, and the 77-row lambda registry's `hardened` status.
- **leave** the immune-note claim that the SBE is not a density matrix and the trace-note claim that it is. They disagree, and neither was executed.
- **leave** Gemini Master verdicts, coal promotion, and purity thresholds 0.85 and 0.60.
- **leave** the swarm report's confidence line and every file:line it cites. Those paths are not in the zip, and the report says it did not rebuild Lean.
- **leave** `omega-contract-v1-design-review.md`'s definition of done. The Rust type it names is not in the zip.
- **leave** `legacy_oe` as a near-copy of v0.1.0 `omega_core` plus `courage`, from top-directory names only.
- **leave** `last_full_postgres_db_bak/`. `news.sql` is a database dump dated 2026-03-13.
- **leave** v0.0.0 `agents/` role roster, image files, and `.env`.
- **leave** the claim that `uros_ascent_tower` matches the flattened `ascent_tower`. It does not. See below.

## Source index

Members opened, with the mark used above. Paths are under `omega_engine_archive-main/` unless noted.

| Mark | Member | What was read |
| --- | --- | --- |
| leave | `omega_engine_v0.0.0/omega_engine.yaml` | full, 344 lines |
| leave | `omega_engine_v0.0.0/omega_core/Cargo.toml` | full |
| leave | `omega_engine_v0.0.0/omega_core/src/lib.rs` | module lines only; body not re-reviewed |
| leave | `omega_engine_v0.0.0/docs/INDEX.md` | full |
| leave | `docs/.../BOUNTY_018_l1_uniqueness_theorem.md` | first 70 lines |
| leave | `docs/.../BOUNTY_033_OBSTRUCTION_OF_OBSTRUCTIONS.md` | first 70 lines |
| leave | `docs/.../BOUNTY_033A_H2_OBSTRUCTION.md` | first 70 lines |
| leave | `docs/.../BOUNTY_033B_H3_TERMINATION.md` | first 70 lines |
| leave | `docs/.../bounty_049_lean4_bridge.md` | full, 25 lines |
| leave | other bounty files | status line in the first 25 lines only |
| adapt | `domain/context_map.md` | full |
| adapt | `domain/lexicon.py` | full |
| leave | `domain/base.py`, `news/claim.py`, `subclaim.py`, `claim_score.py` | full |
| adapt | `domain/types/verdict.py` | full |
| leave | `domain/invariants/witness.py` | through line 118; class list of the rest |
| leave | `domain/governance.py` | full |
| leave | `domain/primitives/proposition.py`, `void.py` | full |
| adapt | `domain/primitives/result.py` | class names only |
| leave | `domain/rules/kernels.py` | full |
| adapt | `domain/rules/meta10_axioms.py` | through `TypeRef` |
| leave | `domain/invariants/constraints.py` | through `UsageDensity.verify` |
| adapt | `domain/invariants/bedrock.py` | through `GenesisLedger.__init__` |
| adapt | `domain/invariants/laws.py` | class names; one composition fragment and `SyntaxLaw` |
| leave | `domain/types/sovereign_types.py`, `types/invariants.py` | full |
| leave | `domain/verification/dimensional_analysis.py`, `limiting_case_checker.py` | signatures |
| leave | `domain/invariants/architecture_diagram.md`, `categorical_audit.md`, `invariant_lexicon.md` | full |
| leave | `domain/invariants/prd_topos_of_truth.md` | through the Meta-9 paragraph |
| adapt | `domain/ports/taxonomy_port.py` | full |
| leave | `domain/content/__init__.py`, `orchestration/__init__.py` | full |
| leave | `lean4/Anomalon.lean`, `Algebra.lean`, `Physics.lean`, `lakefile.lean`, `lean-toolchain` | full |
| adapt | `lean4/Anomalon/Algebra/MonoidLaws.lean`, `GroupLaws.lean`, `FreeConstruction.lean` | full |
| leave | `lean4/Anomalon/CategoryTheory/MonadLaws.lean`, `YonedaLemma.lean` | full |
| leave | `CategoryTheory/AdjunctionLaws.lean` | through line 40 |
| leave | `Physics/Grassmann.lean`, `JordanWigner.lean` | full |
| adapt | `Physics/SingleObstruction.lean` | through `density_scaling_bound` |
| adapt | `Physics/CohomologyFoundations.lean` | declaration bodies as printed in the read |
| leave | other `.lean` files | declaration scan only (`theorem` / `axiom` / `sorry` counts) |
| adapt | `.intelligence/rules_registry.md` | headings; RULE 004, 005, 022 |
| leave | `basis_manifest.json`, `basis_epistemology.jsonl`, start of `basis_unification_chain.jsonl` | as noted |
| leave | `lambda_registry.jsonl` | first record; 77 lines counted |
| adapt | `kill_report.json`, `synthesis_report.json` | opened, truncated |
| leave | `Modelfile.physics` | first part |
| adapt | ANA000000005 solution | through line 170 |
| adapt | ANA000000009 solution | through the corollaries |
| adapt | ANA000000001 solution | sections 2, 5, 8-10 |
| leave | ANA000000008 solution | headings only |
| adapt | `omega_engine_v0.0.1/courage_pipeline_architecture.md` | acts and gate; survival table not retained |
| adapt | `courage/application/solve.py` | `act_consecration` 1850-1950, `act_verdict` from 1954, coal at 2008 |
| adapt | `src/.../courage_bridge.rs` | `courage_consecration_gate` 956-1104 |
| leave | `epistemic_immune_system.md` | full |
| adapt | `tower_projection_and_rg_healing.md` | full |
| adapt | `unified_trace_system.md` | full |
| leave | `v0.0.1/src/lib.rs` | first 40 lines |
| leave | `omega_engine_v0.0.2/OMEGA_SWARM_DEEP_DIVE_REPORT.md` | full |
| adapt | `omega-contract-v1-design-review.md` | full |
| adapt | v0.1.0 trichotomy YAML, fixture and canonical | first 45 lines each |
| keep | `obstruction_engine/observables/obstruction.rs` | full |
| adapt | `obstruction_engine/mod.rs`, `types/mod.rs`, `types/obstruction.rs` | full |
| adapt | `types/sbe_obstruction.rs`, `types/coend_obstruction.rs` | full |
| adapt | `runtime/obstruction_runtime.rs` | lines 1-280 |
| leave | `runtime/obstruction_proof_artifact.rs`, `diagnostics/law_witness.rs` | opened; stub or string header |
| adapt | `.canon/.code/autop/paper_000.atp` | first 25 lines |
| adapt | `.canon/.code/autop/unified_specification.atp` | first 40 lines |
| leave | `last_full_postgres_db_bak/news.sql` | first 20 lines |

`uros_ascent_tower`: 69 non-directory members. Flattened `ascent_tower` has 68. Only in the zip: `master_registry.yaml`. After newline normalization, 64 shared files match and these four differ: `codex/universal_reasoning_kernel_codex.md`, `codex/universal_reasoning_kernel_encyclopedia.md`, `high_order/omniversal_ascent.md`, `registry.md`. Not re-reviewed. **leave**.

Filename-only, not opened: v0.0.0 `docs` bounty bodies other than the five named; Lean build logs; `.intelligence/.knowledge/.external_knowledge/`; v0.0.1 `.oe_legacy/`; v0.0.1 `l108/*.rs` except the bridge file; v0.0.2 `legacy_oe` file bodies; v0.1.0 `omega_engine_py` except the two YAML files; `obstruction_engine` solvers, algebra, and contracts; the other `.atp` files; the other sixteen SQL dumps; v0.1.0 root manifesto and `ana.md`.
