# Ascent tower

Reviewed folder only: `_ow/omega_epistemic/omega_engine_v0/ascent_tower`. YAML headers say the files were copied from `anomalon_kernel/.codex`. This review did not open the archive, did not run the Python self-test, and did not follow paths that point outside this folder.

No file here is a result that already holds on stated terms with a receipt. The source index therefore uses adapt or leave. Keep is unused.

## What the tower is

The folder is an index plus a large prompt library. `registry.md` names a ladder of "Lambda kernels" from series tests (IDs 1-7) up through a 420-slot "manifold," Meta5, Meta6, governance (tier 17), and a pre-distinction layer (tier 18). `registry.json` and `lambda_taxonomy.json` are the machine copies of that index. `tiers/` holds the prose that the index points at, when it points at a file that exists. `codex/` holds maps, spawn prompts, and one Python module. `high_order/` holds one-line kernel labels from 171 through 420, plus a separate Meta-11 through Meta-26 story about the fermion sign problem.

Three counts do not match:

- `registry.md` marks the kernels it lists as ACTIVE, including tiers 1, 3, 5, 7, 8, 9, 10, 11, 13, 14, and 15.
- `registry.json` has `lambdas_all_resolved` of length 420 and `lambdas_placeholders_auto` of length 403.
- `lambda_taxonomy.json` (generated 2026-02-19 by `scripts/build_lambda_taxonomy.py`) says 420 slots, 36 active, 384 unassigned.

The 36 taxonomy rows called ACTIVE are not the math kernels the markdown describes. Seven are the series names (and even those are renamed: `Lambda_power` is called "Identity", `Lambda_alt` is called "Enumeration"). Ten are the UROS names 151-160. The other nineteen are code-hygiene labels with no tier file: `LocalRewrite`, `LocalExtractFunction`, `LocalRefactorImports`, `Sovereign`, `LocalizeGlobals`, `PruneToSchema`, `AllowlistedTags`, `PurgeGlobals`, `RejectNondeterminism`, `SnapFloatGrid`, `AtomicCommit`, `AtomicFSOpsCheck`, `BindBudgeted`, `GuardedExecute`, `TellCapped`, `AREBoundedLiveness`, `ExplainOnFail`, `VerifyMerklePath`, `BaselineCompliance`.

Tier folders that exist: 1, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18. Absent: 2, 4, 6, 12, 16. Registry text says tier 2 (Fourier, complex analysis, summability) and tier 4 (special functions, numerical methods, three reserved IDs) are PLANNED. Tier 6 is not defined. Tier 12 appears only in the 2026-02-08 version history as an alternate "super-page" schema. Tier 16 is not a folder; Meta6 lives under `high_order/`.

Many `registry.md` report paths are not in this tree (`reports/analyst_ext.md`, `lambda_analyst_gr_difftop_reference.md`, `lambda_analyst_ml_dynamical_reference.md`, and the tier 15 `lambda_*_structural_metareasoning_reference.md` names). The tier files that do exist often claim a different ID and a different tier than the registry row that should own them. Same-day version history records three incompatible assignments of IDs 121-150.

Almost every file opens with the same header: `status: Goo`, `invariance_level: Tier 0`, `logic_system: Subobject Classifier (Omega)`. That header is not a check.

## Tier map

| Tier | Where | Subject | Checkable operation in the file? |
| --- | --- | --- | --- |
| 1 | `tiers/t01_series/sevenfold_engine.md` | Radius, integral test, comparison, alternating series, termwise calculus, asymptotics, closed forms | Yes, as a textbook decision list: absolute, then conditional, else divergent. Not run. |
| 2 | no folder | Fourier, complex analysis, summability | No. Registry says PLANNED. |
| 3 | `tiers/t03_advanced_math/` (2 files) | Multivariable calculus, linear algebra, measure and probability | Yes for gradient, Hessian, eigenvalues, SVD (named procedures) and for MCT / Fatou / DCT interchange. PDE and optimization are not in this folder. |
| 4 | no folder | Special functions, numerical methods | No. Registry says PLANNED. |
| 5 | `tiers/t05_gr_difftop/` | GR curvature and differential topology (Sard, degree, Morse) | A calculation order is written (Christoffel, Riemann, Ricci, scalar, Einstein, then divergence check). No instance is computed. |
| 6 | no folder | not defined | No. |
| 7 | `tiers/t07_computational/` (5 files) | PDE and optimization (filed here, labeled as Lambdas 11-15), ML and control, pedagogy, PLT and linguistics, a Meta-7 persona | PDE type by discriminant is a real procedure. Thompson, subset construction, and CYK are sketched. PAC and control text is definitions. Pedagogy files and `meta7_pedagogy.md` are prompts. |
| 8 | `tiers/t08_meta_architectural/` (14 files) | ADM and gauge, algebraic topology, complex analysis, functional analysis, quantum information, distributed systems and crypto, PL theory, Hoare and friends, plus several pedagogy and "meta-abstraction" files | Openings that were read state ordinary definitions (norm axioms, monad triple). Role lines say "verify." No receipt. Long bodies were not read through. Functional analysis calls itself Lambda 30; the registry tier 5 table lists only 26 and 29. |
| 9 | `tiers/t09_meta_orchestrator/` | Ten-step router: decompose, select, order, set level, fuse, explain, synthesize, score, recover, finalize | Input and output fields are written. The consistency step requires `score(d)` and a 0.8 cut, and never defines `score`. Example weights (0.35, 0.25, 0.20) are assigned in the prompt. |
| 10 | `tiers/t10_russian_science/` | Russian phrasing for math, physics, computing, and teaching | Templates and a homework shape (statement, solution, answer, check). Not a check of a claim. |
| 11 | `tiers/t11_umi_ruped/` (8 files) | Indexes of kernels, a "super-page," Russian pedagogy, and a second atlas that reuses IDs 121-150 | Prompt pipelines and catalogs. The files do not agree with each other or with the registry on what those IDs are. |
| 12 | no folder | Super-page, in the version history only | No file. |
| 13 | `tiers/t13_ru_textbook/` | Russian textbook generator, again on top of Meta5 | Prompt pipeline. |
| 14 | `tiers/t14_uros/` (3 files) | Compression, expansion, translation, representation switch, alignment, explanation, verification, synthesis (IDs 151-160) plus UROS-1 through UROS-10 | A pipeline is named. `uros_verification_synthesis.md` header says 159-160 and tier 14; the body says Lambdas 129-130 and tier 11. Alignment "checks" are instructions to an agent. |
| 15 | `tiers/t15_structural_meta/` (3 files) | Twenty named micro-kernels (invariant, symmetry, decomposition, and so on) and Lambdas 161-170 | Names only in the registry. The inspector file header says Lambdas 119-120 and tier 11, which is the Russian-science band in `registry.md`. |
| 16 | `high_order/meta6_trans_abstraction.md` and `lambda_401_420_meta6_integrated.md` | "Field of fields," regime selection, collapse | One sentence per kernel. No input, no output, no check. |
| 17 | `tiers/t17_governance/meta9_governance.md` | Five governance kernels, IDs 901-905 | Rules are listed. The predicates they name (resonance at least 0.95, `is_stable=True`, entropy audit) are not defined or run in this folder. |
| 18 | `tiers/t18_anomalon/` (2 files) | Pre-distinction, Lambda_Omega, councils | The longer file says nothing calls it and it is not an operator. The shorter file says it is a stub. |
`high_order/` also holds band files 171-175, 176-200, 201-250, 251-300, 301-350, and 351-400. The 171-175 file was read in full. Each kernel is one sentence ("map any structure to any other") plus "Uses: ENC-n." That is not an operation. `codex/lambda_review_171.md` uses the same number 171 for a different object: an "ecosystem audit" written as an integral of an unnamed symmetry engine.

`high_order/omniversal_ascent.md` is a second tower, Meta-11 through Meta-26, with character names (Azazel, Ariadne, Hermes, Charon, Euclid's Ghost, Koroviev, Demiurge, Grand Inquisitor, Harpagon, Giordano). It claims each step is an adjunction that compiles "sample Z(H)" into a polynomial problem, and that Rust modules under `omega_core/src/ascent/` already compute the partition function. Those modules are not in this folder. The file first says the tower only classifies, then strikes that out and says the tower is the solver. Neither version is witnessed here.

## Mechanisms that are actually specified

Specified means the file writes an input, a step, and an output. It does not mean the step was run, and it does not mean the statement is a theorem of this tree.

Series (`sevenfold_engine.md`, read through). Cauchy-Hadamard and the ratio formula for the radius. Integral test with the usual partial-sum bounds. Comparison and Leibniz. Decision list: test absolute convergence, else conditional tests, else divergent. Closed-form recognition is a table plus "match a ratio or a recurrence," not a decision procedure that terminates on a stated class. Borderline tests (Raabe, Bertrand, Gauss, condensation) are named, not given as algorithms.

Interchange (`measure_probability.md`, the decision block). Input: justify passing a limit under the integral. If the sequence is nonnegative and increasing, cite monotone convergence. If nonnegative but not increasing, Fatou gives an inequality only. If a dominating integrable function exists, cite dominated convergence. Otherwise the file says to use truncation, uniform integrability, or a direct estimate. Two standard counterexamples are written (indicator of `[n, n+1]`, and `n` on `[0, 1/n]`). The rest of the file, from the opening, is measure-theory notes.

PDE type (`pde_optimization.md`, the classification block). Input: second-order linear PDE in two variables. Compute `D = b^2 - ac`. Positive, zero, negative go to hyperbolic, parabolic, elliptic, with the usual canonical forms. Characteristic slope is written. Later headings name a separation procedure and optimization sketches. Those later sections were not read.

Multivariable and linear algebra (`multivar_linalg.md`). Headings name a gradient decision procedure, a critical-point procedure, an eigenvalue procedure, and an SVD procedure. The opening states the gradient and the directional derivative. The procedure bodies were not read line by line. Registry dependency text claims linear algebra "feeds" measure via Fubini and eigendecomposition. That is a slogan, not a theorem in the file.

GR calculation order (`general_relativity_differential_topology.md`, the quick-reference card). From a metric: Christoffel, Riemann, Ricci, scalar, Einstein tensor, then the instruction to check that the divergence vanishes. Morse theory is an outline (Morse function, Morse lemma, handles, inequalities). The middle of the file is a GR and differential-topology survey. No numeric example was checked in this review.

Automata sketches (`plt_linguistics.md`, the compiler section that was opened). Pipeline: regex, Thompson NFA, subset DFA, minimize. Thompson's inductive cases for concatenation, union, and star are drawn. Subset construction is started as Python (epsilon-closure, worklist) and was not read to the end. A CYK heading exists later in the file and was not read. These are reminders of standard algorithms, not implementations in this tree.

Router (`meta_meta_orchestrator.md`, decompose through recover). Input: a problem statement. Output of the first step: a tagged component vector. Selection maps tags to tier bands and caps the cluster (6 primary, 4 secondary, 3 bridge, prune past 12). Ordering says to consult the registry graphs. Consistency lists seven dimensions and then `if score(d) < 0.8`. Recovery stops after two iterations and says not to hide a remaining failure. There is no definition of the score, no record of a run, and the kernels it would "re-invoke" are the prose files above.

Python composition (`codex/categorical_kernel.py`, read through). `Morphism` with `apply` and left-to-right `>>`. Identity. A function-lifted endomorphism. `Functor` is an abstract class with no instance and no law test. `NaturalTransformation` is a function that may return `None`, composed by skipping `None`. That is a filter, not a naturality square. `KleisliArrow` is list-flatmap (`yield from`), with unit and zero. `ProductArrow` concatenates outputs; the comment calls this a product and then a coproduct. `Sheaf.glue` deduplicates by `hash`. The sheaf equalizer condition is not implemented. `_self_test` asserts: `(double >> add_one)(5) == 11`, identity and associativity for those functions, a filter, flatmap of expand-then-tag, and that two identical strings glue once. The success string says "All categorical laws verified." They were not. This review did not execute the file.

Governance list (`meta9_governance.md`, read through). Monitor, detect conflict, enforce, route. The stated cuts are: structural equivalence at least 0.95 "resonance," no merge until `sbe_audit` returns `is_stable=True`, every work order carries `primitive_id` and tier, an entropy auditor at end of sprint, regime change after three failed Meta5 collapses. None of those auditors are in this folder. "Bounded complexity" says depth and branching must stay "appropriate." No task, no comparison class, no cost measure.

What is not a mechanism: ENC-1 through ENC-10, UROS-1 through UROS-10, KERNEL-1 through KERNEL-20, Meta5's twenty-five lines, Meta6's ten lines, Lambdas 171-420, and the Omega-0 through Omega-5 sentences. They name an action and do not give a step.

## Prompt mass and overclaims

The bulk of the bytes is curriculum and role prompt, not the short math notes. The three cognitive-pedagogy files in tier 8 are about 150 KB, 124 KB, and 96 KB. Tier 11 and the Russian textbook file are another several hundred KB of index-of-an-index and lesson generation. Tier 14 and tier 15 are the same pattern again: analyst, cartographer, inspector, each told to synthesize everything.

`meta7_pedagogy.md` is explicit about its substrate: `LLM Prompt`. It assigns a persona ("The Old Friend," fireplace, Bulgakov, Feynman) and a sample news paragraph. That is not a pedagogical theorem. The larger pedagogy files are the same kind of object at more length: scaffolding, metaphor, spiral curriculum, misconception repair, Russian textbook traditions. A prompt that tells an agent to teach is not a statement that was checked.

Status words are ahead of the text. Files say CANONICAL and ACTIVE on the day the version history says they were generated in parallel by three subagents (2026-02-08, Sprint 132), including three alternate schemas for the same ID band. `master_spawn_team_super_prompt.md` then tells three agents to run the full 420-slot manifold, Meta5, and Meta6 until a "Diamond-Hardened" artifact passes an SBE and an entropy audit. The prompt cites `backend/engines/verification/sbe_audit.py` and `lambda_entropy_audit.py`. Those files are not here. `lambda_adjacency_map_reference.md` repeats the same hooks. `vital_signs_audit_report.md` reports line numbers in `backend/education/pipeline.py`, `lambda_commit.py`, and `gates.py`, and calls components alive or dead. Those sources are not in this folder, so the report is not a receipt for this tree.
ID collision is structural, not a typo in one row:

- 111-120 are Russian-science kernels in the registry, and "master" structural kernels in the tier 15 inspector header.
- 119-120 are Russian output in the registry, and "master equivalence / master synthesis" in that same inspector file.
- 121-150 are UMI and Russian pedagogy in one tier 11 set, a kernel atlas in another, and Meta5 plus a super-page plus a textbook in tier 13 and the version history.
- 129-130 are UMI navigation in the registry, and UROS verification in the body of the tier 14 inspector file, whose header instead says 159-160.
- 171 is an audit primitive in `codex/lambda_review_171.md` and "universal mapping" in `high_order/lambda_171_175_high_order_universal.md`. The audit writes `Lambda_171 = integral SBE(psi) d psi`. That is not an operator.

Character and "transcendent" labels do no mathematical work. High-order files use transcendent, omniversal, absolute, field-of-fields, and zero-computation. Tier 18 calls Omega-0 through Omega-5 axioms and then says they have no content. A label is not a term between parties. The file also says the layer is "not theology" while defining "the possibility of possibility," councils (Procurator, Jester, Oracle), and a closed loop from Lambda_Omega through triangle, qubit, field, and cognition. `anomalon_predistinction.md` ends by saying the council list is still a stub. Nothing in either file is a distinction that was drawn and checked.

`omniversal_ascent.md` is the sharp overclaim. It names a task (sampling a partition function, the fermion sign problem) and a comparison (free-fermion determinant, Marshall QMC, sector QMC, Lefschetz thimbles, or an NP-hard certificate). It states costs (`O(n^3)`, `O(E^3)`, polynomial, exponential). The witnessing code is cited by path and line (`categorical_z.rs:246`, `sign_problem_latch.rs:218`, `lefschetz_thimble.rs:642`) and is not in this folder. The prose then equates classification with computation and says the solver is complete and no new algorithm is needed. That equation is not a proof, and the cost table is not a lower bound established here. A lower bound would need the task, the comparison class, and the cost measure tied to an argument or a run that this folder contains. It does not.

Other numeric cuts in this folder fail the same test. Meta9's 0.95 resonance has no measurement. MMO's 0.8 score has no score. The cluster caps (6, 4, 3, 12) and the recovery cap (2) are prompt budgets. The PAC paragraph in `ml_dynamical_control.md` restates the textbook shape `poly(1/epsilon, 1/delta, n, size(c))`. It does not prove a sample size for a named class. Meta9's "bounded complexity" names no cost.

`category_theory_inventory.md` is a survey of other people's libraries (Haskell `recursion-schemes`, Scala, TypeScript, HLint). It is not an inventory of code in this folder. `sovereign_metabolism_architecture.md` describes `engines/metabolism.py` and a Maybe-then-Escalation pipeline. That module is not here. The pipeline shape is a sketch of a short-circuit, not a witnessed run.

Cross-tier "dependency graphs" in `registry.md` draw arrows such as closed-form series to measure theory, and compiler types to CCC semantics. The arrows are topic associations. They are not compositions that were checked.

## What may still be useful

Useful only after the Lambda frame, the ACTIVE flag, and the agent roles are stripped off. What remains is a checklist or a small library, not an engine.

- Series classification list in `sevenfold_engine.md`. Task: given a concrete series, say absolutely convergent, conditionally convergent, or divergent. Comparison class: the named tests in that file. Cost: which test was applied and what it returned. The file does not do this for a new series. The list is still a usable order of tests.
- The interchange block in `measure_probability.md`, including the two counterexamples. They separate "the limit passes inside" from "the inequality is all you get" and from "the hypothesis fails." That is an obstruction note, not a kernel.
- The two-variable discriminant in `pde_optimization.md`. Input and output are clear. It does not classify variable-coefficient edge cases beyond the sign of `D`, and it does not solve the PDE.
- The Christoffel-to-Einstein order in the GR quick-reference card, as a calculation checklist. Checking `div G = 0` on a metric you actually compute would be a receipt. The file does not contain one. The survey around it is not a GR development.
- Thompson's construction and the start of subset construction, as pointers back to a textbook. Do not treat the unfinished Python sketch as a lexer.
- `categorical_kernel.py`, only as function composition and list flatmap. The self-test, if someone runs it later, would witness those few asserts. It would not witness functor laws, naturality, or a sheaf. The class names should not be reused as if they were the mathematical objects.
- The mismatch between `registry.json` (403 placeholders) and `lambda_taxonomy.json` (384 unassigned, 36 dubiously active) and `registry.md` (ACTIVE). That mismatch is the useful receipt in the index: the 420-slot pyramid was not filled. The hygiene names inside the "active" 36 are a separate list of intended code checks, not evidence that those checks exist here.
- Tier 18's operational sentence: nothing calls Meta10. That negative statement is the only precise claim in the two files. It does not need the unmarked-state story.

Standard definitions sampled in tier 8 (norm axioms, monad unit and multiplication) are ordinary textbook openings. They might be worth adapting only after a line check against a source. This review did not do that check, so they are not listed as salvage yet.

## Leave behind

- The 420-slot pyramid, Meta5, Meta6, and Lambdas 171-420 as operations. They are one-line prompts and spawn instructions.
- `omniversal_ascent.md` as a solution of the sign problem, including the character tower and the claim that classification is the solver. If the Rust it cites matters, it has to be reviewed in the tree that contains the Rust, with the hypotheses of each method written down. This folder does not contain that argument.
- Meta9 cuts that have no measurement (0.95 resonance, unnamed entropy, `is_stable` from a program that is not here), the council stack, and Omega-0 through Omega-5.
- Spawn prompts, encyclopedias, visual maps, adjacency "hooks," and the vital-signs report. They assert health or verification of code this folder does not hold.
- Duplicate prompt stacks: tier 11 (eight files), tier 13, tier 14, tier 15, and the tier 8 pedagogy trilogy plus `pedagogy_linguistics_meta.md`, `meta_abstraction.md`, `computation_architecture.md`, `pedagogy_curriculum.md`, and `meta7_pedagogy.md`.
- Tier 10 and the Russian textbook generator as a reasoning engine. A style sheet is not a check.
- Every CANONICAL, ACTIVE, Diamond-Hardened, and "laws verified" banner in this tree.
- Registry dependency arrows that identify a topic link with a proved reduction (series to measure, optimization invariants to Hoare logic, normal forms to closed forms, lattice crypto to the linear-algebra kernel).
- `category_theory_inventory.md` and `sovereign_metabolism_architecture.md` as descriptions of this tree. They describe other codebases.
- Treating curriculum text, persona text, or a transcendent label as a theorem.

## Source index

Paths are relative to `ascent_tower/`. Adapt means a piece can be restated with an input, an output, and a receipt, after the kernel claim is dropped. Leave means do not carry the claim forward. Bodies not read in full are marked.

| File | Mark | Reason |
| --- | --- | --- |
| `registry.md` | adapt | Keep the planned-versus-absent tier list and the series test names. Drop the ACTIVE column and the dependency arrows. Report paths often name files that are not in this folder. |
| `registry.json` | adapt | The useful fact is 403 placeholders out of 420 resolved slots, and tier paths for the folders that exist. Do not read `lambdas_all_resolved` as implemented kernels. |
| `lambda_taxonomy.json` | adapt | Summary counts (36 active, 384 unassigned) contradict `registry.md`. The 36 names mix series labels, UROS labels, and code-hygiene labels, and they rename series kernels. Use it as a conflict record, not as a taxonomy. |
| `tiers/t01_series/sevenfold_engine.md` | adapt | Short, read through. Real test order. Not a kernel and not a run. |
| `tiers/t03_advanced_math/measure_probability.md` | adapt | Interchange decision and two counterexamples are usable. The file is otherwise unread measure notes, and it is not "the" measure kernel of a fifteenfold engine. |
| `tiers/t03_advanced_math/multivar_linalg.md` | adapt | Procedures are named; opening definitions are standard. Procedure bodies not fully read. PDE is missing from this folder despite the registry. |
| `tiers/t05_gr_difftop/general_relativity_differential_topology.md` | adapt | Calculation order at the end is a checklist. The long middle was not reviewed as a derivation. No computed example. |
| `tiers/t07_computational/pde_optimization.md` | adapt | Discriminant classification is specified. Filed under tier 7 while the header says Lambdas 11-15. Later sections not fully read. |
| `tiers/t07_computational/plt_linguistics.md` | adapt | Thompson construction and the start of subset construction only. The linguistics and Russian half was not read and should not be carried as a kernel. |
| `tiers/t07_computational/ml_dynamical_control.md` | leave | Opening is a PAC definition, not a proved bound. Role says "verify." Body not read through. |
| `tiers/t07_computational/pedagogy_curriculum.md` | leave | Curriculum prompt. Not a theorem. |
| `tiers/t07_computational/meta7_pedagogy.md` | leave | Persona prompt. Substrate line says LLM prompt. |
| `tiers/t08_meta_architectural/functional_analysis.md` | leave | Opening states norm axioms under a "Lambda 30" banner the registry does not list. Body not read. Do not promote it until the formulas are checked. |
| `tiers/t08_meta_architectural/computation_verification.md` | leave | Opening states a monad. Role claims a verification framework. No machine check. Body not read. |
| `tiers/t08_meta_architectural/advanced_pl.md` | leave | Role names dependent types, linear types, effects, compiler correctness. Not read past the role. No proof, no typechecker. |
| `tiers/t08_meta_architectural/distributed_crypto.md` | leave | Role names consensus, clocks, consistency, cryptography. Not read past the role. No protocol and no security definition checked here. |
| `tiers/t08_meta_architectural/adm_gauge.md` | leave | Role names ADM, constraints, gauge, holonomy. Not read past the role. |
| `tiers/t08_meta_architectural/algebraic_topology_differential_geometry.md` | leave | Role is a subject list. Not read past the role. |
| `tiers/t08_meta_architectural/complex_riemann.md` | leave | Role is a subject list. Not read past the role. |
| `tiers/t08_meta_architectural/quantum_info_statmech.md` | leave | Role is a subject list. Not read past the role. |
| `tiers/t08_meta_architectural/computation_architecture.md` | leave | Architecture and pedagogy routing prompt. |
| `tiers/t08_meta_architectural/meta_abstraction.md` | leave | Meta-pedagogy and "automatic Lambda routing." No router is implemented. |
| `tiers/t08_meta_architectural/pedagogy_linguistics_meta.md` | leave | Curriculum and typology prompt. |
| `tiers/t08_meta_architectural/cognitive_pedagogy_blending_memory.md` | leave | Large curriculum prompt. |
| `tiers/t08_meta_architectural/cognitive_pedagogy_metaarchitecture.md` | leave | Large curriculum prompt. |
| `tiers/t08_meta_architectural/cognitive_pedagogy_multimodal_metalearning.md` | leave | Largest curriculum prompt in the tier. |
| `tiers/t09_meta_orchestrator/meta_meta_orchestrator.md` | leave | I/O fields exist, but the consistency score is undefined and the thing being routed is this prompt pile. A 0.8 cut is not a check. |
| `tiers/t10_russian_science/russian_science_reasoning.md` | leave | Style templates. Not a scientific check. |
| `tiers/t11_umi_ruped/universal_metaarch_rupedagogy_analyst.md` | leave | Index of earlier prompts. Collides with other 121-150 schemas. |
| `tiers/t11_umi_ruped/universal_metaarch_rupedagogy_cartographer.md` | leave | Same. |
| `tiers/t11_umi_ruped/universal_metaarch_rupedagogy_inspector.md` | leave | Same. |
| `tiers/t11_umi_ruped/umi_structural_121_130.md` | leave | Alternate atlas for the same IDs. |
| `tiers/t11_umi_ruped/cartographer_121_150_meta.md` | leave | Alternate atlas. |
| `tiers/t11_umi_ruped/verification_curriculum_121_150.md` | leave | Curriculum generator. |
| `tiers/t11_umi_ruped/meta5_superpage.md` | leave | Orchestrator prompt. No operation beyond the role line. |
| `tiers/t11_umi_ruped/meta5_superpage_cartographer.md` | leave | Same. |
| `tiers/t13_ru_textbook/m5_superpage_russian_textbook.md` | leave | Textbook-generator prompt stacked on Meta5. |
| `tiers/t14_uros/uros_structural_compress_expand_metatrans_repswitch.md` | leave | Named structural verbs. Not read as an algorithm. Registry marks them ACTIVE. Taxonomy agrees they are "active" without a run. |
| `tiers/t14_uros/uros_alignment_concept_reason_explain.md` | leave | Alignment steps are agent instructions ("check that the map preserves the relation"). No witness. |
| `tiers/t14_uros/uros_verification_synthesis.md` | leave | Claims a final quality gate. Header and body disagree on IDs 159-160 versus 129-130. |
| `tiers/t15_structural_meta/structural_metareasoning_analyst.md` | leave | Micro-kernel name list expanded as prompt. |
| `tiers/t15_structural_meta/structural_metareasoning_cartographer.md` | leave | Same. |
| `tiers/t15_structural_meta/structural_metareasoning_inspector.md` | leave | Same, and it mislabels its own tier and IDs. |
| `tiers/t17_governance/meta9_governance.md` | leave | Rules without a defined measurement. Cites auditors outside this folder. |
| `tiers/t18_anomalon/meta10_predistinction.md` | leave | Says it is not an operator, then states empty-state axioms and a physics-cognition chain. The negative sentence does not rescue the file. |
| `tiers/t18_anomalon/anomalon_predistinction.md` | leave | Council stub. Same Omega list. Wrong tier label in the header ("Tier: 10"). |
| `codex/categorical_kernel.py` | adapt | Only the composition and flatmap helpers, and only if the self-test is later run and reported as those asserts. Leave the functor, naturality, product, and sheaf claims. |
| `codex/category_theory_inventory.md` | leave | External library survey. Not this tree. |
| `codex/sovereign_metabolism_architecture.md` | leave | Describes `engines/metabolism.py`, which is not here. |
| `codex/vital_signs_audit_report.md` | leave | Line-numbered audit of backend files that are not here. |
| `codex/lambda_review_171.md` | leave | Fake integral. Collides with Lambda 171 in `high_order/`. Cites a workflow outside this folder. |
| `codex/lambda_adjacency_map_reference.md` | leave | Cluster slogans and hooks to missing auditors. |
| `codex/master_spawn_team_super_prompt.md` | leave | Instruction to perform the 420-slot press. Not a specification of a check. |
| `codex/integrated_master_architecture.md` | leave | Route-anything prompt for the 350-slot story. |
| `codex/universal_reasoning_kernel_codex.md` | leave | Index of the encyclopedia and the master architecture. |
| `codex/universal_reasoning_kernel_encyclopedia.md` | leave | Ten named "systems" with no operation. |
| `codex/universal_structural_lambda_codex.md` | leave | Repeats the encyclopedia and the 171-420 bands. |
| `codex/uros_codex_umi_visual_map.md` | leave | Diagram of the same stack. |
| `high_order/lambda_171_175_high_order_universal.md` | leave | Read through. Five one-sentence kernels. |
| `high_order/lambda_176_200_ultra_high_order.md` | leave | Band labels (homotopy, topos, infinity-category, "universes"). No operation. |
| `high_order/lambda_201_250_transcendent_order.md` | leave | Same pattern under a transcendent label. |
| `high_order/lambda_251_300_transcendent_omniversal.md` | leave | Same pattern under an omniversal label. |
| `high_order/lambda_301_350_grand_codex_mmo_umi.md` | leave | Re-describes MMO and UMI as another ID band. |
| `high_order/lambda_351_400_trans_abstraction_omni_field.md` | leave | Field, collapse, and zero-computation labels. No operation. |
| `high_order/lambda_401_420_meta6_integrated.md` | leave | Meta6 repeated as Lambdas 401-420. |
| `high_order/meta6_trans_abstraction.md` | leave | Read through. Ten one-sentence kernels. |
| `high_order/absolute_orchestrator_meta5.md` | leave | Twenty-five one-sentence kernels, from the headings. "Zero-computation" is not a computation. |
| `high_order/omniversal_ascent.md` | leave | Sign-problem dispatch claim whose cited code is absent. Character names are not mathematics. Complexity figures are not a lower bound in this folder. |

Reading limit: full reads were the series file, both tier 18 files, Meta9, the Python module, the 171-175 file, the Meta6 file, the spawn prompt, the vital-signs report, the Lambda 171 audit, the metabolism note, the taxonomy summary and its active rows, and the registry tables, dependency prose, and version history. Opened in part: measure interchange, PDE classification, GR quick reference, PLT Thompson section, MMO through the recovery cap, functional-analysis and monad openings, category-theory inventory opening, omniversal ascent purpose and implementation-status sections. Tier 8 subject files other than those openings, and the long tier 11, 13, 14, and 15 bodies, were classified from titles, role lines, headings, and ID headers. Where a conclusion needs a line that was not read, this review does not treat that line as checked.