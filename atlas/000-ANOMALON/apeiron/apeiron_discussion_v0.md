# Mathematical Foundations of Automated Representation Discovery

**Review date:** 29 December 2026  
**Target setting:** Lean 4 + Mathlib, with transferable lessons from equational theorem proving, abstract interpretation, classical logic, rewriting, and program/library learning.  
**Central question:** Can a computational system discover — rather than merely operate within — the representational structures needed to express, reconstruct, and extend formal mathematics?

---

## Executive answer

**Yes for a bounded but important class of representations; no for the unrestricted question.**

Current systems have strong evidence that they can discover *definitions, lemmas, tactics, rewrite rules, canonicalizers, and indexing structures* that are new to the system, compress an existing corpus, and improve held-out proof search. They do **not** yet discover genuinely new semantic primitives, change the ambient logical framework, prove that a discovered representation is canonical or optimal, or guarantee transfer to mathematics unlike the discovery corpus. The strongest rigorous foundations cover the *semantics of sound approximation, forgetting, definability, equivalence of theories, rewriting, and index construction*; the strongest empirical results cover *compression-guided library learning over bounded grammars and proof corpora*. The gap between the two is precisely the research opportunity.

A defensible reading of the literature is:

1. **Representation discovery as definitional/conservative extension is established in practice.** DreamCoder/Stitch, Twitch, TacMiner, DreamProver, DUTA, and Enumo all discover reusable abstractions from a corpus and show held-out benefits or compression gains. These are conservative or proof-preserving extensions relative to their host formalism, not new foundations.
2. **The foundations explain both the power and the limit of abstraction.** Abstract interpretation provides soundness and exactness conditions; Galois connections and complete abstractions characterize when an abstraction loses no information relevant to an operation. Recursion-theoretic results show that the class of complete abstractions is not computably enumerable, even though it has effective coverings. This is a structural limit on any universal abstraction-discovery algorithm.
3. **Forgetting and reconstruction are well understood only in fragments.** Beth definability, Craig interpolation, uniform interpolation, and Morita equivalence give exact conditions under which a projection is reversible or two vocabularies are equivalent. In description logic ALC, deciding existence of uniform interpolants is already 2-EXPTIME-complete and interpolants can be triple-exponential in size. No comparable theory exists for Lean 4 dependent type theory and Mathlib at scale.
4. **Compression is a useful but insufficient objective.** Human mathematics is measurably compressed relative to fully expanded formal deductions, and compression-guided learners perform well on bounded benchmarks. But Kolmogorov complexity and optimal structure functions are uncomputable, library-learning gains can reflect benchmark distribution, and several recent results show that compression, probability of the generating hypothesis, and the value of changing representation are distinct quantities.
5. **The bottleneck is semantic certification under obstruction, not candidate generation.** Large language models and enumerative search are now good at proposing candidates; exact verifiers (Lean’s kernel, SageMath isomorphism tests, equational provers) are good at rejecting false ones. What is missing is a sound, terminating-enough *refinement operator* that turns a proof/definability failure into a representation change with guarantees — and an evaluation protocol that rules out leakage and mere premise retrieval.

### Evidence-status key

- **Established mathematical equivalence (EME):** a theorem or exact mathematical characterization with stated hypotheses.
- **Partial structural correspondence (PSC):** a theorem on a fragment, a one-directional guarantee, or a bounded empirical correspondence.
- **Conceptual analogy (CA):** a suggestive formal or empirical analogy without a theorem or task-matched validation.
- **Unresolved research opportunity (URO):** no established construction or validation.

### Seven-problem scorecard

| Problem | What is established | Strongest evidence | Hardest unsolved gap | Status |
| --- | --- | --- | --- | --- |
| 1. Representation discovery | Compression-guided search discovers reusable definitions, tactics, lemmas, and rewrite rules on bounded tasks. | DreamCoder/Stitch, Twitch, TacMiner, DreamProver, DUTA, Enumo; keyed by held-out reconstruction or theorem-proving gains. | Discovering non-definitional/new semantic primitives with canonicality and transfer guarantees. | **PSC** for bounded definitional abstractions; **URO** for open-ended semantic discovery. |
| 2. Mathematics beneath formal languages | Formal syntax hides massive elaborated structure; equivalence and normal forms must be defined modulo theories. | Mathlib network analysis; Lean 4 elaboration; theorem hashing modulo rewrites; short-statement/long-proof separation. | A faithful, proof-relevant semantic representation for dependent type theory that supports forgetting and quotients. | **EME/PSC** for formal facts; **URO** for a complete semantic layer. |
| 3. Obstruction-driven acquisition | Completeness, local completeness, homomorphism transfer, and CEGAR give exact soundness/refinement machinery. | Giacobazzi–Ranzato–Scozzari; Carpenter–Giacobazzi; state-abstraction transfer theorems; CEGAR. | A refinement operator for mathematical representations with progress, termination, and completeness guarantees. | **EME** in abstract interpretation; **URO** for Lean/Mathlib. |
| 4. Projection, forgetting, reconstruction | Definability and interpolation characterize when projections are reversible; Morita equivalence characterizes theory change. | Beth; Craig; Lutz–Wolter; LETHE; Morita equivalence; state-abstraction pullback/pushforward. | Forgetting and reconstruction inside dependent type theory and Mathlib, with manageable proof size. | **EME** in classical/description logics; **URO** for Lean. |
| 5. Learning as generative compression | Compression is a strong inductive bias; human mathematics is compressed in measured senses; MDL has exact ideal semantics. | Kolmogorov structure functions; macro-compression theorems; Mathlib length scaling; Yamazaki; library-learning benchmarks. | Turning compression into a guarantee of held-out semantic generation; avoiding benchmark/length artifacts. | **PSC** empirically; **URO** for general guarantees. |
| 6. Indexing and discovery | Scalable approximate retrieval and partial canonicalization work; exact equivalence is harder than retrieval. | LeanSearch v2, TheoremSearch, MELD, theorem hashing, e-graphs, hash consing. | Complete, semantic equivalence indexing for a large dependent type theory. | **PSC** for partial indexes; **URO** for completeness. |
| 7. Learning the discovery process | Wake-sleep and self-supervised loops learn libraries and search policies; meta-control has begun to be formalized. | DreamCoder/Stitch/DreamProver/DUTA; Structural Revision Environment; prospective-compression study. | Learning when and how to change the representation language under cost, with transfer beyond the training regime. | **PSC** on small synthetic/benchmark domains; **URO** for general meta-learning. |

---

## Scope and method

This review synthesizes three retrieval passes over keyword search, embedding-based discovery, and OpenAlex records, followed by reading primary papers and full texts where available. I treat alphaXiv PDF links as the primary citation link when a paper is indexed there, and DOI links for records where alphaXiv full text was unavailable. Claims are restricted to what the cited source supports. For several older classics, only metadata and abstracts were accessible in this pass; those cases are identified as such rather than presented as full-text readings.

Two recurring distinctions matter throughout:

- **Abbreviation versus representation change.** Adding a definitional abbreviation is always eliminable in principle; adding a new axiom, a new inductive type with new elimination principles, or a new logical connective can change what is provable and is not merely “compression.” Most current automated library learning lives on the abbreviation/lemma/tactic side.
- **Descriptive equivalence versus effective transformability.** Two representations can be mathematically equivalent while no feasible algorithm reconstructs the translation, or while the shortest translation is enormous. EME results should be read together with the complexity and proof-length results below.

## 1. Representation discovery

### 1.1 What would count as discovering a representation?

Fix a base formal theory $T_0$ in a signature $\Sigma_0$ (for Lean/Mathlib, a dependent type theory with its kernel and elaborated environment). A **representation extension** is a new signature $\Sigma = \Sigma_0 \cup \Delta$ together with axioms or definitions $D$ such that every new symbol in $\Delta$ has an interpretation in $T_0$ (definitional extension) or, more strongly, such that the extended theory is conservative over $T_0$ and supports a computable translation of statements and proofs back to $T_0$. A **representation change** also permits re-indexing, quotienting, canonicalization, or replacing a vocabulary by an equivalent one via an interpretation.

The weakest useful discovery task is therefore:

> Given a corpus $\mathcal C$ of formal statements and proofs and a cost measure, find an extension or change $R$ such that (i) every new item is certified relative to the kernel or an exact verifier; (ii) the total description length of held-out items plus the library decreases; and (iii) search succeeds more often or faster on held-out tasks.

This definition deliberately excludes two things that are often mislabeled discovery: selecting existing premises from a fixed library, and compressing the training corpus with an abstraction that is never used to prove or reconstruct held-out mathematics.

### Program card 1.1 — Compression-guided program library learning

**Sources.** DreamCoder (Kevin Ellis, Catherine Wong, Maxwell Nye, Mathias Sablé-Meyer, Lucas Morales, Luke Hewitt, Luc Cary, Armando Solar-Lezama, Joshua Tenenbaum; 2021) [paper](https://doi.org/10.1145/3453483.3454080); Stitch (Matthew Bowers, Theo Olausson, Lionel Wong, Gabriel Grand, Joshua Tenenbaum, Kevin Ellis, Armando Solar-Lezama; 2023) [paper](https://doi.org/10.1145/3571234).  
**Status.** PSC — empirical, bounded domains; the library extension is conservative by construction.

**Definitions and hypothesis.** DreamCoder represents a task solution as a program in a DSL. A **library** $L$ is a set of reusable program components; the objective is to explain a corpus of solved tasks with short programs over the current library while paying a description-length cost for the library. The **wake phase** solves tasks and proposes programs; the **sleep phase** refactors solutions and grows/compresses the library, while also training a neural search policy. The hypothesis is that jointly learning the library and the search policy produces a bootstrap: a better library makes search easier, and easier search produces more data for better abstractions.

**Principal results.** DreamCoder reports that joint library-and-policy learning solves more synthesis problems and solves them more quickly across eight domains, including program synthesis, planning, inverse graphics, and equation discovery. Stitch replaces the expensive refactoring search with top-down synthesis from the corpus and reports being 3–4 orders of magnitude faster than DreamCoder while using 2 orders of magnitude less memory, with comparable or better compressivity, and scaling to hundreds of complex programs.

**Limitations and counter-pressure.** These results are measured on DSLs whose primitive set and grammar are supplied by the experimenter. The learned library is useful within that DSL, not a new semantic foundation. Reportable gains are relative to the chosen corpus; they do not establish that the discovered abstraction is canonical, minimal, or likely to transfer outside the generator. The compression objective can reward syntactic regularities that do not correspond to mathematically natural notions.

**Implementation, data, and complexity.** DreamCoder’s original implementation includes a refactoring search over E-graphs; Stitch’s top-down search is designed specifically to reduce the cost of that search. The complexity of library learning is dominated by the number of candidate abstractions and the cost of matching/compressing the corpus; Stitch’s empirical speedup is evidence about practical search, not a polynomial-time guarantee.

**Bridge to a Lean engine.** This is the clearest template for the engine’s “proposal + refactoring” loop, but Lean requires stronger acceptance: candidate helper definitions, lemmas, and tactics must produce kernel-checked terms and must be evaluated on held-out declarations. The Stitch pattern — enumerate compressed patterns and refactor — can be lifted from programs to elaborator-normalized Lean terms and proof scripts.

### Program card 1.2 — Tactics, lemmas, and self-supervised theorem discovery in proof assistants

**Sources.** TacMiner (Yutong Xin, Jimmy Xin, Gabriel Poesia, Noah Goodman, Qiaochu Chen, Isil Dillig; 2025) [paper](https://www.alphaxiv.org/pdf/2503.24036); DreamProver (Youyuan Zhang, Jialiang Sun, Hangrui Bi, Chuqin Geng, Wenjie Ma, Zhaoyu Li, Xujie Si; 2026) [paper](https://www.alphaxiv.org/pdf/2604.26311); DUTA (Kazuki Ota, Takayuki Osa, Tatsuya Harada; ICLR 2027) [paper](https://www.alphaxiv.org/pdf/2606.28747).  
**Status.** PSC — strong empirical results; Lean kernel verification appears only in restricted fragments.

**Definitions.** TacMiner introduces the **Tactic Dependence Graph (TDG)**: nodes are tactic applications and edges record how outputs of one tactic feed inputs of another, abstracting away syntax irrelevant to proof structure. A subgraph is **collapsible** if it can be contracted into a new tactic while preserving proof validity. The paper formulates **semantic proof refactoring** and uses graph-grammar learning plus upper-bound pruning to find tactics that maximize corpus compression. DreamProver uses a wake-sleep loop over a **lemma library**: the wake phase proves training theorems and proposes intermediate lemmas; the sleep phase clusters, abstracts, refines, and prunes candidates. DUTA learns a library of lemmas/actions directly from axioms by generating candidate theorems, proving them, and selecting those that are reusable and reprovable.

**Principal results.**

- **TacMiner** learns about three times as many tactics as the Peano baseline, reduces proof-corpus size by 26% versus 9% for Peano, and runs to completion on its full corpus in about 13 minutes; ablations without graph-grammar learning or pruning did not terminate within a 30-minute limit. On 50 hard theorems, Copra with built-in tactics proves 11/50 (22%), with Peano tactics 18/50 (36%), and with TacMiner tactics 30/50 (60%) — a 172% relative increase over the built-in baseline. TacMiner is implemented in roughly 5,000 lines of Java, parses Ltac via Coq-SerAPI, and targets Rocq/Coq; it is not a Lean 4 implementation.
- **DreamProver** uses 100 training problems per domain (inequalities, number theory, combinatorics) and reports an average +61% relative improvement over Hilbert across those domains (20%, 114%, and 50% respectively), while reducing proof length by 50% and token usage by 48%. It is evaluated on Lean 4 benchmarks with several proprietary and open models. Its authors note that the learned libraries are currently small enough to fit in context windows and that adapting to smaller models or unknown domains is future work.
- **DUTA** discovers theorems from axioms in Hilbert-style propositional systems. From generation 2 onward, library actions are reused in 99.8% of successful proofs, and final libraries across seeds have average pairwise Jaccard 0.326. On a synthetic benchmark, GPT-5-high goes from 35 to 57 solved problems (21.7% to 35.4%), and on an “Extreme Hard” set GPT-6 Astra improves from 54% to 75% with discovered lemmas. GPT-3.5 does not improve, and GPT-4o does not improve on the synthetic benchmark. In a Lean 4 extension with unary predicates, implication, and universal quantification, DUTA discovers $4.1\times 10^3$ theorems; all 38 selected lemmas pass kernel verification, and 22 contain quantifiers.

**Limitations.** TacMiner preserves proof validity by construction within its graph-rewriting formalism, but its support is Ltac-specific and does not establish semantic canonicity of tactics. DreamProver’s gains depend on strong LLM backbones and domain-specific training sets; the “library” is a prompt/context artifact and may not scale to large libraries. DUTA’s main experiments are on small synthetic axiomatic systems, and its Lean extension is a fragment, not Mathlib-scale mathematics. The negative results for weaker models are an important warning: a discovered library does not help an agent that cannot use it.

**Implementation and complexity.** TacMiner’s runtime is empirical (13 minutes with both optimizations); the underlying graph matching and subgraph selection are combinatorial. DreamProver runs five wake-sleep cycles with bounded decomposition depth and sampling budgets. DUTA maintains and filters a theorem library whose growth is bounded by selection criteria; the expensive step is proof search and reprovability checking, not storage.

**Bridge to Lean.** TacMiner’s TDG/refactoring idea is directly portable to Lean tactic scripts and proof terms, but must be rebuilt around Lean’s metavariables and kernel-checked proof terms. DreamProver is a template for the engine’s “wake” search over Mathlib. DUTA is the cleanest existing evidence that a system can generate its own lemma library from axioms and have Lean verify the selected lemmas; extending it from a small fragment to Mathlib-scale dependent types is a core open problem.

### Program card 1.3 — Abstraction discovery in equational reasoning and rewriting

**Sources.** Twitch (Guy Axelrod, Moa Johansson, Nicholas Smallbone; 2026) [paper](https://www.alphaxiv.org/pdf/2603.06849); Enumo (Anjali Pal, Brett Saiki, Ryan Tjoa, Cynthia Richey, Amy Zhu, Oliver Flatt, Max Willsey, Zachary Tatlock, Chandrakana Nandi; 2026) [paper](https://www.alphaxiv.org/pdf/2609.14527).  
**Status.** PSC — empirical results on TPTP and rewriting benchmarks; formal guarantees are limited to specific operators and rewrite systems.

**Definitions.** Twitch learns **abstractions**: term patterns that recur across relevant proofs, represented as new function symbols/definitions with defining equations. It extracts abstractions from successful proofs of other theorems in a domain, and also from partial failed proof attempts; it extends the Twee equational prover to use them natively. Enumo synthesizes **rewrite rulesets** from a grammar of operators: `Compress` finds repeated subterms and proposes compressed terms; `EqSat` explores equalities under a candidate ruleset; `FastForward` extends rewriting with derived rules without evaluating in the target language. The goal is a ruleset that can be used by equality-saturation engines.

**Principal results.** Twitch evaluates on unsatisfiable unit-equality problems from TPTP (1,041 problems across domains). With domain abstractions and goal flattening, Twee solves roughly 25 more problems within a 300-second cutoff and roughly halves runtime on problems that baseline Twee could already solve within 300 seconds. Partial-proof abstractions solve 11 hard problems without preprocessing; the paper also reports proving 12 rating-1 TPTP problems. The authors note that adding more than a few abstractions as ordinary axioms harms the prover, which motivated native abstraction support. Enumo derives 90% of Halide’s 725 parseable handwritten rules, improves Herbie’s accuracy by 35%, and shrinks Szalinski’s constructive-solid-geometry benchmarks by 87% on average versus 90% for expert rules. Enumo also candidly reports that its minimization pass is incomplete and can leave redundant identities in a ruleset.

**Limitations.** Twitch’s abstractions are validated by their utility in Twee, not by a proof assistant kernel. A term pattern that compresses proofs can be a poor mathematical definition; the method has no semantic canonicity criterion. Enumo’s operators and benchmarks are domain-specific, and a derived ruleset can be incomplete, redundant, or dependent on the grammar. Neither system addresses dependent types, universes, or typeclass resolution.

**Implementation and complexity.** Twitch uses Stitch as the abstraction-discovery backend; Twee performs the proof search. Enumo is implemented as a rewriting/equality-saturation framework with an evaluator-free fast-forwarding operator. Equality saturation itself has a worst-case exponential blow-up in e-graph size; Enumo’s empirical gains do not change that. The practical cost of rule synthesis is driven by candidate grammar enumeration and equality saturation.

**Bridge to Lean.** The core reusable idea is **native abstraction support**: instead of adding a definition as an axiom that expands the search space, represent abstractions as first-class rewrite/definition objects with controlled unfolding. Lean’s kernel and simplifier already distinguish definitional unfolding from axiom addition; the engine can use that distinction as a soundness boundary.

### Program card 1.4 — Neurosymbolic discovery of compact structural descriptions

**Source.** “Neurosymbolic Discovery of Algebraic Graph Constructions” (David Seka, Stefan Szeider; 2026) [paper](https://www.alphaxiv.org/pdf/2608.08118).  
**Status.** PSC — empirical, with an exact verification oracle.

**Definitions.** Given a graph in raw adjacency or `graph6` form, the task is to find a short algebraic expression (for example a Cayley graph $\mathrm{Cay}(\Gamma,S)$ or a lexicographic product $C_5[K_3]$) whose evaluation is isomorphic to the input. An LLM agent proposes constructions and calls SageMath via an MCP server; **correctness is a single exact isomorphism test**, not an LLM judgment. The paper formalizes a construction grammar and a candidate-generation/verification loop.

**Principal results.** On 100 highly symmetric two-orbit graphs up to 25 vertices, the agent produced verified algebraic constructions for all 100, while a strong template-enumeration baseline covered 21 and catalog lookup against the House of Graphs covered none. The agent also found an algebraic construction for a 16-vertex two-orbit graph that is the smallest known counterexample to the Bernhart–Kainen dispersability conjecture, improving on the previously known 20-vertex Folkman graph. Construction quality declines when symmetry is removed, as expected.

**Limitations.** The benchmark is deliberately selected to be rich in algebraic structure; the verifier checks isomorphism, not that the discovered construction is mathematically explanatory or minimal. The LLM is a frozen general-purpose model, and candidate generation remains expensive. The approach is a **candidate-generation + exact-verification** pattern, not an end-to-end theory of representation discovery.

**Implementation and complexity.** The implementation releases a SageMath MCP bridge and uses exact graph isomorphism. Candidate generation/search is expensive and open-ended; verification is polynomial-time in the graph size for practical isomorphism routines (with the usual caveats about graph-isomorphism complexity). The paper explicitly notes the asymmetry: finding a candidate is costly, verifying it is cheap.

**Bridge to Lean.** This is the cleanest architectural analogy for a formal-math discovery engine: let an LLM or enumerator propose structural descriptions; require an exact checker (Lean kernel, decision procedure, or certified isomorphism) to accept. The engine’s main upgrade over this work would be to make the proposal itself a certified definition/lemma and to score held-out reconstruction.

### Program card 1.5 — Semantic generalization and algebraic anti-unification

**Source.** “Algebraic Anti-Unification” (Christian Antić; 2024, v2 2026) [paper](https://www.alphaxiv.org/pdf/2407.15510).  
**Status.** PSC — formal theory on general algebras; computability results on finite unary algebras; practical algorithms open.

**Definitions.** Classical **anti-unification** takes two syntactic terms and returns a least general generalization (LGG): a term with variables that instantiates to both inputs. Antić lifts this to algebras: an **algebraic generalization ordering** relates a general structure to its instances via homomorphisms/embeddings; a **minimally general generalization** is a least element in that ordering. The paper studies compatibility with homomorphisms and isomorphisms, and computability.

**Principal results.** The paper establishes the basic structural properties of the ordering, including compatibility with homomorphisms and isomorphisms, and investigates computability in finite unary algebras (semiautomata) and finite algebras via automata-theoretic methods. For finite unary algebras, upward generalization languages are regular and certain generalization operations are computable. The paper leaves efficient algorithms and general finite-algebra cases as future work.

**Limitations.** This is a theory of generalization over algebraic structures, not a discovery algorithm for mathematical definitions. Semantic anti-unification can be non-unique, and the minimal-general-generalization problem can be hard or undecidable outside restricted classes. It does not handle dependent types, binding, or proof relevance.

**Bridge to Lean.** A Lean-native engine needs semantic generalization, not just syntactic pattern matching: two proof states or theorem statements may be “the same” up to definitional unfolding, binder permutation, coercions, or representation isomorphisms. Algebraic anti-unification is a useful formal target for a generalization module, but a practical implementation would have to operate on a fragment with decidable equivalence.

### Program card 1.6 — Neural learning of algebraic structure

**Source.** “Can Neural Networks Learn Small Algebraic Worlds?” (Henry Kvinge, Andrew Aguilar, Nayda Farnsworth, Grace O’Brien, Robert Jasper, Sarah Scullen, Helen Jenne; 2026) [paper](https://www.alphaxiv.org/pdf/2601.21150).  
**Status.** CA/PSC — empirical probes on synthetic groups; not evidence of formal representation discovery.

**Definitions and findings.** Narrow MLPs and transformers are trained to predict group operations and then probed for algebraic properties such as commutativity, symmetry, and identity. The models show partial structural consistency but do not guarantee the axioms; the paper investigates what group-theoretic structure is actually encoded by narrow networks.

**Limitations.** This is an interpretability study on small synthetic groups, not a theorem-discovery system. It is useful as a caution against inferring that a network has learned an algebraic representation merely because it predicts operations accurately.

**Bridge to Lean.** If neural proposal models are used, their internal “understanding” should never be treated as a certificate; only external proof checking should. Probes can help diagnose whether a model is exploiting superficial statistics, but the engine should not rely on them for soundness.

### Synthesis for Problem 1

The established result is not “a machine discovered all of mathematics.” It is narrower and more useful: **when the hypothesis space of representations is specified by a grammar, a library of reusable abstractions can be searched for by compression, and the resulting library can be validated by proof checking or held-out task performance.** The strongest Lean-specific evidence is DUTA’s kernel-verified lemmas in a fragment, TacMiner’s proof-preserving tactic refactoring (in Rocq/Coq), and DreamProver’s Lean benchmark gains. There is no published system that discovers new **definitions** in Mathlib at scale, validates them as conservative extensions, and demonstrates held-out mathematical utility. That is the central URO.

## 2. Mathematics beneath formal languages

### 2.1 The formal-language layer is not the mathematical layer

**Sources.** Lean 4 (Leonardo de Moura, Sebastian Ullrich; 2021) [paper](https://doi.org/10.1007/978-3-030-79876-5_37); Mathlib (the mathlib Community; 2020) [paper](https://doi.org/10.1145/3372885.3373824); “The Network Structure of Mathlib” (Xinze Li, Nanyun Peng, Simone Severini, Patrick Shafto; 2026) [paper](https://www.alphaxiv.org/pdf/2604.24797).  
**Status.** EME for the formal definitions of Lean/Mathlib; PSC/empirical for the network measurements.

**Definitions.** Lean 4 is a dependently typed interactive theorem prover and programming language with an extensible parser, elaborator, macro system, typeclass resolution procedure, and tactic framework; the kernel checks proof terms against the type theory. Mathlib is a large community-maintained library of classical mathematics built on Lean, with a hierarchy of structures and substantial automation.

The **Mathlib dependency graph** of Li et al. is a multilayer graph over declarations and modules. Edges are classified by whether they come exclusively from a statement, exclusively from a proof, from both, or are synthesized by the compiler/elaborator (coercions, typeclass instances, macros, `to_additive`, etc.). The paper also studies the namespace/community graph and module-import graph.

**Principal empirical results.** The graph has **308,129 declarations**, **8.4 million edges**, and **7,563 modules**. Its main findings are:

- **74.2% of all dependency edges are invisible in the source code**, inserted by elaboration/typeclass resolution/coercions.
- Only **8.1%** of edges are statement-only, while **43.9%** are proof-only and **48.0%** appear in both. The dependency structure is therefore shaped as much by how theorems are proved as by what they state.
- Human naming/organization diverges from logical dependency: **50.9% of declaration edges cross namespaces**, while file/namespace agreement is high (NMI about 0.71) and agreement with dependency communities is lower (NMI about 0.34).
- The median import edge uses only **1.6%** of the imported scope; the module graph contains **17.5% transitive redundancy** even after Mathlib’s `shake` linter.
- Centrality is dominated by language infrastructure: `Eq.refl` ranks second by in-degree with 69,580 citations, while the Chinese Remainder Theorem is not in the top 100.

**Interpretation.** A representation-discovery system cannot operate on pretty-printed Lean source as if it were the mathematical object. The effective term contains coercions, instance arguments, implicit universes, and proof dependencies that are absent from the source text. Conversely, the source-level namespace is a poor proxy for mathematical relatedness. Any serious indexing or compression layer must be built on **elaborated, kernel-checked terms and dependency graphs**, not on token strings alone.

**Limitations.** These are snapshot-specific measurements of one library; the exact percentages will drift with Mathlib versions. The graph’s edges record dependencies, not semantic relevance; a high in-degree node can be infrastructure rather than a deep theorem. The paper is descriptive, not a causal study of formalization quality.

**Bridge to Lean.** The engine should maintain at least four linked indexes: elaborated term graph, proof/statement provenance, module/import graph, and source/namespace metadata. It should not infer equivalence from namespaces or imports.

### 2.2 Canonicalization modulo rewrites, hash consing, and proof-length separation

**Sources.** “Hashing Theorems Modulo Rewrites and Binder Permutation” (Samuel Leßmann, Simon Henniger, Gabriel Poesia, Nada Amin; 2026) [paper](https://www.alphaxiv.org/pdf/2611.29603); “Efficient Symbolic Computation via Hash Consing” (Bowen Zhu, Aayush Sabharwal, Songchen Tan, Yingbo Ma, Alan Edelman, Christopher Rackauckas; 2025) [paper](https://www.alphaxiv.org/pdf/2509.20534); “Short Propositions with Long Proofs, or Short Types with Long Programs in Martin-Löf Type Theory” (Yoshihiro Maruyama, Kiyoshi Seya; 2026) [paper](https://www.alphaxiv.org/pdf/2612.14016).  
**Status.** EME for the rewrite-normal-form and proof-length results; PSC for the engineering measurements.

**Definitions.** Theorem hashing defines an equivalence relation on Lean propositions generated by:

1. definitional unfolding of a fixed set of definitions;
2. a terminating rewrite system with **eight rules**;
3. permutation/renaming of binders and hypotheses;
4. an isomorphism-invariant signature for bucketing normal forms.

Two statements are identified only if they reduce to the same normal form up to renaming/reordering (and, within a bucket, an isomorphism check succeeds). The relation is deliberately **narrower than logical equivalence**. Each accepted duplicate is certified by a kernel-checked proof assembled from generic transfer lemmas.

**Principal results.** Applied to Lean core, Batteries, and Mathlib over **286,264 statements**, the tool finds **1,747 redundant proofs**. The authors argue the method is cheap and scales to over 200k Mathlib theorems. This is a genuine **partial canonicalizer**: it is sound on certified pairs and effective at library scale, but incomplete for semantic equivalence.

**Hash consing.** Zhu et al. integrate hash consing into JuliaSymbolics using a global weak-reference hash table that canonicalizes structurally identical expressions. They report up to **3.2× faster symbolic computation**, **2× lower memory**, up to **5× faster code generation**, **10× faster function compilation**, and **100× faster numerical evaluation** for larger models, with slight overhead on some small or low-duplication workloads. This is **syntactic/structural canonicalization**, not semantic equivalence: hash consing merges terms with identical canonical structure, not terms that are mathematically equal under a theory.

**Statement–proof separation.** Maruyama and Seya prove a quantitative separation in intensional Martin–Löf type theory: for every total computable function $F$ and every sufficiently large bit budget $H$, there are provable propositions of length $O_F(\log H)$ such that (i) every exact program for the specified Boolean answers, and every proof of the proposition, exceeds $\max\{H,F(H)\}$ bits; and (ii) in a second construction, $H$ bits of code suffice to compute the output bits, yet every proof certifying that output exceeds $\max\{H,F(H)\}$ bits. Hence **short statements do not bound short proofs or short certificates** by any computable bound.

**Consequences for representation discovery.**

- A canonicalizer can be sound but incomplete; a “hash” is not an equivalence class of mathematical objects unless a certificate is attached.
- Compression of statements and compression of proofs are different problems. A representation that makes a theorem statement short may leave its proof enormous, and a proof certificate may be far larger than the code that computes the answer.
- In Lean, definitional unfolding can blow up terms; structural sharing (hash consing / DAGs) is necessary for feasible proof checking, but sharing must respect binding, universes, and proof irrelevance.

**Bridge to Lean.** Build a layered canonicalization stack:

1. **Kernel term DAG** with hash consing and explicit binder/universe handling.
2. **Definitional normalizer** for a controlled set of definitions and rewrite rules, with a proof-producing certificate for every rewrite.
3. **Equivalence index** that stores certified normal forms and keeps approximate semantic embeddings strictly separate.

### 2.3 What is “the same theory” beneath different languages?

**Sources.** Morita equivalence (Thomas Barrett, Hans Halvorson; 2016) [paper](https://doi.org/10.1017/S1755020316000186); syntactic characterization (Dimitris Tsementzis; 2017) [paper](https://doi.org/10.1017/jsl.2017.59); Lawvere theories and monads (Martin Hyland, John Power; 2007) [paper](https://doi.org/10.1016/j.entcs.2007.02.019); homomorphism indistinguishability (Tim Seppelt; 2024) [paper](https://doi.org/10.1016/j.ic.2024.105224); bounded-interaction Myhill–Nerode (Anthony T. Nixon; 2026) [paper](https://www.alphaxiv.org/pdf/2603.21399).  
**Status.** EME for the named theorems; PSC/CA for transferring them to Lean/Mathlib.

**Morita equivalence.** Barrett and Halvorson study **Morita equivalence** as an intermediate criterion between definitional equivalence and categorical equivalence. Two theories are Morita equivalent when their categories of models are equivalent (naturally, in the relevant categorical setting), even if their vocabularies differ. Tsementzis gives a syntactic characterization: for cartesian, regular, coherent, geometric, and first-order theories, Morita equivalence coincides with having a **common definitional extension**. This is the right formal model for “the same mathematical structure expressed in different primitive vocabularies,” but it is a theory-level notion, not an algorithm for discovering translations in Mathlib.

**Lawvere theories and monads.** Hyland and Power review the categorical formulations of universal algebra: Lawvere theories are finite-product theories; monads on $\mathbf{Set}$ capture algebraic theories up to equivalence. This provides a precise setting in which an algebraic representation can be changed (e.g., changing operations vs. changing the monad) while preserving models. It does not cover dependent type theory, universes, or proof relevance.

**Homomorphism indistinguishability.** Seppelt characterizes many graph/logical equivalences as **homomorphism indistinguishability over a class of graphs** $\mathcal F$: graphs $G,H$ are indistinguishable if for every $F\in\mathcal F$, $\hom(F,G)=\hom(F,H)$. The paper shows that for self-complementary logics admitting such a characterization, the equivalence can be characterized by a **minor-closed** graph class, and classifies maximal “homomorphism distinguishing closed” classes. This is an exact semantic equivalence for restricted structures, not a general theorem about mathematical theories.

**Bounded-interaction Myhill–Nerode.** Nixon formalizes a canonical quotient for finite POMDPs under a fixed family of probe controllers: histories indistinguishable by all probes are merged into a canonical, minimal, unique quotient; clock-aware probes make the quotient decision-sufficient for agent-accessible objectives, and latent-state rewards require an observation-Lipschitz approximation. This is a precise **observer-relative semantic quotient**. It is a conceptual analogy for representation discovery in mathematics: what counts as “the same state” may depend on the family of probes/experiments available to the agent. It is not a theorem about mathematical theories.

**Limitations and open problem.** Morita equivalence is about whole theories and can be non-effective; homomorphism indistinguishability is fragment-specific; Lawvere theories are algebraic; the Myhill–Nerode quotient is finite and probe-relative. There is no established canonical equivalence notion for all of Lean/Mathlib that is simultaneously sound, complete, and computable. The practical compromise is **certified partial equivalence relations** (as in theorem hashing) plus approximate semantic indexes for discovery.

### Synthesis for Problem 2

The formal-language layer is a *compiled interface*, not a transparent notation. Mathlib’s graph shows that most dependencies are proof- or elaborator-generated; theorem hashing shows that a narrow rewrite relation can already find substantial duplication; proof-length separation shows that syntax-level compression cannot guarantee semantic/certificate-level compression. A Lean-native discovery engine should therefore treat **elaborated terms + proof objects + dependency provenance** as primary data, and treat source syntax and namespaces as metadata. The missing mathematical foundation is a **proof-relevant, dependent-type-aware theory of representation equivalence and forgetting**; classical Morita/Lawvere theory gives the right shape but not the required algorithmic content.

## 3. Obstruction-driven acquisition

The motivating picture is simple: a representation fails when a proof attempt gets stuck, a definition cannot be eliminated, an abstraction produces a spurious counterexample, or two local descriptions fail to glue into a global one. The system should use that failure as a signal to acquire a better representation. The literature supplies exact theories for several versions of this picture, but **no general theory of obstruction-driven representation change for formal mathematics**.

### Program card 3.1 — Abstract interpretation: soundness, completeness, and their limits

**Sources.** Abstract interpretation (Patrick Cousot, Radhia Cousot; 1977) [paper](https://doi.org/10.1145/512950.512973); “Making Abstract Interpretations Complete” (Roberto Giacobazzi, Francesco Ranzato, Francesca Scozzari; 2000) [paper](https://doi.org/10.1145/333979.333989); “Elusive but Coverable” (Nicklas Carpenter, Roberto Giacobazzi; 2026) [paper](https://www.alphaxiv.org/pdf/2607.09128).  
**Status.** EME for the core theory and the recursion-theoretic results.

**Definitions.** Let concrete and abstract domains be partially ordered sets with a Galois connection $\alpha:\mathcal P(C)\to A$ and $\gamma:A\to\mathcal P(C)$, so that $\alpha(C)\sqsubseteq a \iff C\subseteq\gamma(a)$. Soundness is automatic for the induced abstract operations; **completeness** means the abstraction commutes exactly with an operation: $\alpha\circ F_C = F_A\circ\alpha$ (pointwise completeness), or with respect to fixpoints (fixpoint completeness). An **abstract interpretation** is complete when no precision is lost relative to the properties represented by the abstract domain. **Local completeness** restricts exactness to a specific precondition.

**Principal results.**

- Giacobazzi, Ranzato, and Scozzari show that completeness and fixpoint completeness are properties of the underlying abstract domains, not merely of the particular semantic operations. Under continuity assumptions on the operations, they give constructive characterizations of the **least complete extension** and the **greatest complete restriction** of an abstract domain. This is the strongest existing mathematical guidance for “how to repair an incomplete abstraction”: extend the domain minimally or restrict it to a complete subdomain.
- Carpenter and Giacobazzi study local completeness from a computability perspective. For a nontrivial abstract domain, the class of programs that are locally complete is a **productive set**, hence not computably enumerable; it lies in $\Pi^0_2$ and, under mild hypotheses, its complement lies in $\Sigma^0_2$. Nevertheless, the class admits **decidable coverings** and an effective enumeration of a representative subset that covers the class from the outside. This is a sharp formal statement of the situation: one cannot enumerably capture all complete abstractions from inside, but one can build useful approximate coverings.

**Limitations.** The classical theory is developed for semantic operators and domains, not for the syntax of a dependent type theory. “Extending an abstract domain” in Lean may mean adding definitions, lemmas, typeclass instances, or normalizing rewrite rules, and the ordering/continuity assumptions are not automatically satisfied. Completeness of one operation does not imply completeness of the whole proof search. The recursion-theoretic theorem is a limitative result, not an algorithm for discovering complete abstractions.

**Implementation and complexity.** Abstract interpretation is implemented in static analyzers and abstract domains such as intervals, octagons, polyhedra, and trace partitions. The cost of an abstractions is usually polynomial in the size of the abstract objects for simple domains, but can be expensive or non-terminating for infinite-height domains. The paper’s constructive completion results are domain-theoretic constructions, not complexity-optimal algorithms.

**Bridge to Lean.** Abstract interpretation is the right semantic skeleton for the engine’s **proof-state abstraction**: abstract a proof state by the properties the prover cares about; prove the abstract step sound; when a failure occurs, use the least-complete-extension/restriction intuition to add a property or remove an unreliable abstraction. The hard part is making the abstract domain proof-relevant and making refinement effective in Lean.

### Program card 3.2 — Equality saturation as abstract interpretation

**Sources.** egg (Max Willsey, Chandrakana Nandi, Yisu Remy Wang, Oliver Flatt, Zachary Tatlock, Pavel Panchekha; 2021) [paper](https://www.alphaxiv.org/pdf/2004.03082); “Equality Saturation as an Abstract Interpretation” (Russel Arbore, Alvin Cheung, Max Willsey; 2026) [paper](https://www.alphaxiv.org/pdf/2612.00698).  
**Status.** EME/PSC — formal semantics for a fragment; implementation evidence in a prototype.

**Definitions.** An **e-graph** compactly represents a congruence relation over expressions: each e-class is a set of equivalent terms, and an e-node records a function symbol applied to child e-classes. **Equality saturation** applies rewrites without destructive replacement, exploring all represented equivalent terms, then extracts a term. **E-class analysis** attaches a semilattice value to each e-class (e.g., constant bounds or an abstract analysis), computed over the represented terms. Arbore et al. define an abstract domain in which a program state maps variables to symbolic values subject to a conjunction of equalities $\varphi$; rewriting is a local decreasing iteration that adds equalities to $\varphi$; e-class analysis adds constraints over symbolic values; the domain is represented by versioned e-graphs and supports flow-sensitive saturation.

**Principal results.** The paper shows that the standard e-graph operations and e-class analysis fit the abstract-interpretation framework, yields a natural flow-sensitive and control-flow-aware equality saturation, and is efficient in a prototype using relational versioned equality saturation. egg’s rebuilding algorithm gives amortized speedups and supports e-class analyses as semilattice data. Earlier work establishes that e-graph extraction is NP-hard in general and, in fact, hard to approximate within any constant ratio; sparse e-graph extraction admits faster optimal algorithms (Goharshady, Lam, Parreaux; 2024) [paper](https://doi.org/10.1145/3689801).

**Limitations.** Equality saturation reasons modulo a fixed rewrite theory; it does not invent the rewrite theory. If the rules are unsound, the e-graph collapses distinctions. Termination is not guaranteed for arbitrary rules; the abstract-interpretation presentation may require finiteness/ascending-chain conditions. Extraction is a separate combinatorial optimization and can be computationally hard. The abstract domain in Arbore et al. captures equality constraints, not dependent typing or proof irrelevance.

**Bridge to Lean.** E-graphs are the natural data structure for a **representation search space**: keep all equivalent forms of a term statement or proof skeleton, apply certified rewrites, and attach analysis values to classes. The Lean engine can restrict rewrites to certified lemmas and extract only well-typed terms, then re-check. The abstract-interpretation view provides guidance for adding flow-sensitive or proof-state-sensitive reasoning, but not yet a sound dependent-type semantics.

### Program card 3.3 — Counterexample-guided abstraction refinement (CEGAR)

**Source.** “Counterexample-Guided Abstraction Refinement” (Edmund Clarke, Orna Grumberg, Somesh Jha, Yuan Lu, Helmut Veith; 2000) [paper](https://doi.org/10.1007/10722167_15).  
**Status.** EME/PSC — established in program verification; CA for mathematical representation change.

**Definition and loop.** Given a concrete system and an initial abstract model, model-check the abstraction. If safety holds, the concrete system is safe (assuming the abstraction is sound). If a counterexample is found, check whether it is feasible in the concrete system. If feasible, it is a real counterexample. If spurious, use it to **refine** the abstract model (e.g., split an abstract state or add a predicate) and repeat.

**What transfers.** The conceptual pattern is directly relevant: an abstract proof attempt that fails may produce a **spurious obstruction** (the abstraction merged two proof states, lost a precondition, omitted a typeclass instance, or used an overly coarse notion of equality). The obstruction should drive the addition of a distinguishing predicate or definition. The loop gives a normative architecture for the engine’s repair module.

**Limitations.** CEGAR is not a complete decision procedure: the loop may not terminate, and the number of refinements can be exponential in the worst case. A math-specific CEGAR would need an analogue of “spurious counterexample” and a refinement operator that guarantees progress on the selected proof obligation. In a dependent type theory, the relevant obstruction may be a failure of unification or typeclass resolution rather than a spurious trace; the refinement theory is not worked out.

**Bridge to Lean.** Implement CEGAR over **proof obligations**, with three verdicts: proved (kernel accepts), real obstruction (kernel-checked impossible or explicitly axiomatized failure), spurious (the abstraction lost information). Refinement adds definitions, lemmas, or discriminating predicates; each step must be logged and bounded. This is the core control loop for the proposed prototype, but its termination/completeness properties are URO.

### Program card 3.4 — State abstraction and safe transfer

**Sources.** Universal coalgebra (Jan Rutten; 2000) [paper](https://doi.org/10.1016/S0304-3975(00)00056-6); “Compositional Behavioral Semantics for State Abstraction in Reinforcement Learning” (Yivan Zhang, Ziyan “Ray” Luo, Manuel Baltieri; 2026) [paper](https://www.alphaxiv.org/pdf/2606.25357).  
**Status.** EME for the transfer theorems in the stated setting; CA for type-theoretic verification.

**Definitions.** A behavioral system is an $F$-coalgebra $(X,t_X)$ with observation; a **homomorphism** $f:(X,t_X)\to(Y,t_Y)$ commutes with the transition/observation structure: $t_Y\circ f = Ff\circ t_X$. A **behavioral structure** is a post-fixed point (or fixed point) of a closure operator $T_X$. Pullback along a map $f$ pulls a structure on $Y$ back to $X$; pushforward pushes a structure on $X$ forward to $Y$.

**Principal results.** The paper proves:

- **Safe verification (Theorem 3.12):** if $f:(S,t_S)\to(Z,t_Z)$ is a **surjective homomorphism**, then the pullback $f^*$ reflects post-fixed points: $h_Z \preceq T_Z(h_Z)$ implies $f^*h_Z \preceq T_S(f^*h_Z)$. Surjectivity rules out abstract states with no concrete realization.
- **Safe construction (Theorem 3.13):** if $f$ is a homomorphism (not necessarily surjective), then the pushforward $f_*$ preserves post-fixed points: $h_S \preceq T_S(h_S)$ implies $f_*h_S \preceq T_Z(f_*h_S)$.
- A logical-to-quantitative bridge: under an operator-compatibility condition, quantitative bundles can be constructed from logical post-fixed points; the zero predicate relates logical and quantitative structures.

**What this contributes.** It gives a precise answer to “which properties survive an abstraction?” and distinguishes verification (needs a surjective encoder and pullback) from construction (any homomorphism and pushforward). The asymmetry is important for the engine: if a discovered abstraction is not surjective onto its image or not a homomorphism, transfer guarantees fail.

**Limitations.** The results are coalgebraic and model behavioral systems, not proof theories. They assume a suitable functor/lifting and a closure operator; the formal analog in Lean would require a category of proof states and an abstraction functor, which is not given. The paper’s quantitative bounds rely on observation-Lipschitz assumptions.

**Bridge to Lean.** Use the homomorphism/bisimulation perspective to type-check representation changes: an abstraction map between proof-state systems should be a homomorphism; safe verification versus safe construction tells the engine which direction of transfer is valid. The unresolved step is defining the right coalgebra of proof states for dependent type theory.

### Program card 3.5 — Hypothesis-space expansion as a value decision

**Sources.** “When Should an In-Context Learner Expand Its Hypothesis Space?” (Weihan Li, Xinlei Chen, Junhao Wu, Tianshi Zheng; 2026) [paper](https://www.alphaxiv.org/pdf/2610.09471); “Prospective Compression in Human Abstraction Learning” (Leonardo Hernandez Cano, Ivan Zareski, Luisa El Amouri, Pinzhe Zhao, Max Mascini, Emanuele Sansone, Yewen Pu, Bonan Zhao, Marta Kryven; 2026) [paper](https://www.alphaxiv.org/pdf/2605.09985).  
**Status.** PSC — controlled empirical results on small synthetic tasks; CA for Lean/Mathlib.

**Structural Revision Environment (SRE).** SRE generates matched prediction failures from noise, exceptions, within-family change, or structure outside the current family. It independently varies the price of expanding the hypothesis space and the remaining horizon, and admits an exact normative solution of the one-shot decision. The key finding is that **revision is a value boundary, not an evidence threshold**: except at the lowest prices, the richer family becomes the more probable explanation long before expanding becomes optimal. Small transformers trained in SRE reproduce this expansion boundary from utility alone. Pretrained 7B/8B language models fail at a definite point: their predictions carry a failure-sensitive signal that their decisions do not reflect. Told the gain of expanding, they weigh it against price and horizon only when they reason, and the one model that finishes on the history alone still does not estimate the gain.

**Limitations.** SRE is deliberately small: 16 inputs, binary labels, one richer family, exact posterior enumeration, and a two-step lookahead reference. The learner is told the price and horizon; a deployed system must estimate them. Language-model decisions are one-shot, and the study does not test sequential hypothesis-space changes at scale. It is a theory of when to expand, not what new structure to add.

**Prospective compression.** The human study uses the Pattern Builder Task: participants build geometric patterns from primitives, transformations, and reusable helpers that persist across trials. In two experiments with complementary curricula (sequential versus operator-group), 30 participants each completed the task with mean accuracy 92.4% and 81.9%. Nearly all created helpers (28/30 and 30/30). The sequential curriculum is designed so retrospective compression is effective; the operator-group curriculum is designed so only prospective compression of the generating structure is effective. On the operator-group curriculum, human helpers’ corpus compression consistently exceed retrospective-compression (RC) and LLM-based models, closely tracking an oracle that knows future tasks. No-library baselines fail early; greedy library learning fails from trial 9; the remaining retrospective models complete but do not match humans.

**Limitations.** Small sample sizes and a simple visual DSL; “prospective compression” is defined relative to the experiment’s generative process. The study is evidence about human abstraction, not a formal proof that prospective compression is the right objective for mathematical discovery.

**Bridge to Lean.** The engine’s meta-controller should not expand the representation language merely because a proof failed. It should compare the expected held-out gain from a new definition/lemma/tactic against the cost of library growth, context length, and proof-checking overhead. SRE provides a clean normative model for that decision; prospective compression says the value should be estimated against the **future task-generating structure**, not only retrospective corpus compression.

### Program card 3.6 — Obstruction as failure of a global section

**Source.** “The Sheaf-Theoretic Structure of Non-Locality and Contextuality” (Samson Abramsky, Adam Brandenburger; 2011) [paper](https://doi.org/10.1088/1367-2630/13/11/113036).  
**Status.** EME in contextuality theory; CA for mathematical representation discovery.

**Definition and result.** A measurement cover assigns local outcome distributions to contexts; a **global section** is a consistent assignment of outcomes/distributions across all contexts. Abramsky and Brandenburger show that contextuality (and non-locality as a special case) corresponds exactly to the **obstruction to the existence of a global section** of a sheaf over the measurement cover. They give a linear-algebraic method for computing obstructions and a hierarchy of strengths of no-go theorems.

**Why it is relevant.** The sheaf picture generalizes “local data fail to glue globally.” That is a powerful metaphor for representation discovery: locally valid abstractions (per module or per proof) may fail to assemble into a global definition or invariant; the obstruction is a cohomological/consistency datum that tells you what must be added or refined. It is also a rigorous foundation for certain obstruction arguments in quantum foundations.

**Limitations.** The theorem is about measurement contexts and sheaves of outcome distributions, not about mathematical theories or proof assistants. There is no established sheaf cohomology of Mathlib modules, and no theorem that a nonzero obstruction corresponds to a missing definition or lemma. Transfer to formal mathematics is URO; use only as a conceptual design guide.

### Synthesis for Problem 3

The rigorous core is **abstract interpretation plus completeness theory**. It tells us what a sound abstraction is, when it is exact, how to minimally repair incompleteness in the continuous setting, and why a universal enumeration of complete abstractions is impossible. CEGAR supplies the repair loop; state abstraction supplies direction-of-transfer theorems; equality saturation supplies a concrete data structure and semantic account; SRE/prospective compression supply a cost-sensitive account of when to change the hypothesis space. What is missing is a **Lean-specific obstruction calculus**: a classification of proof failures into noise, insufficient lemmas, wrong abstraction, missing definition, or genuinely false conjecture, together with a refinement operator that is sound and makes progress.

## 4. Projection, forgetting, and reconstruction

### 4.1 Definability and interpolation: the classical theory

**Sources.** Beth definability (institution-independent proof: Marc Aiguier, Fabrice Barbier; 2007) [paper](https://doi.org/10.1007/s11225-007-9043-z); interpolation in model theory (Jouko Väänänen; 2025) [paper](https://www.alphaxiv.org/pdf/2507.19097); uniform interpolation and forgetting in ALC (Carsten Lutz, Frank Wolter; 2011) [paper](https://www.alphaxiv.org/pdf/1104.2825); LETHE (Patrick Koopmann; 2020) [paper](https://doi.org/10.1007/s13218-020-00655-w); symbol elimination and uniform interpolation (Viorica Sofronie-Stokkermans; 2025) [paper](https://www.alphaxiv.org/pdf/2506.01664).  
**Status.** EME for the classical theorems; implementation-level PSC for LETHE and symbol-elimination procedures.

**Definitions.** Let $T$ be a theory in vocabulary $\Sigma$, and let $\Sigma'\subseteq\Sigma$.

- A **definitional extension** adds new symbols with defining axioms so that every formula in the larger language is equivalent (in the extended theory) to a formula in the old language.
- A theory $T'$ in a larger vocabulary is a **conservative extension** of $T$ if every sentence in the old vocabulary provable in $T'$ is already provable in $T$.
- **Beth definability:** if a symbol (or tuple of symbols) is *implicitly defined* by $T$ — every model of $T$ has at most one interpretation of those symbols — then it is *explicitly definable* by a formula using the remaining vocabulary, under the standard hypotheses of first-order logic (and suitable institutional generalizations).
- **Craig interpolation:** if $T\models \varphi\to\psi$, then there is an interpolant $\chi$ in the common vocabulary of $\varphi$ and $\psi$ such that $T\models \varphi\to\chi$ and $T\models\chi\to\psi$.
- **Projection/forgetting:** given $T$ and $\Sigma'$, the projection is the set of $\Sigma'$-consequences of $T$. A **uniform $\Sigma'$-interpolant** is a finite theory $T'$ over $\Sigma'$ with the same $\Sigma'$-consequences as $T$. Forgetting is the task of computing such a $T'$; it preserves all entailments expressible in the remaining vocabulary while eliminating the forgotten symbols.
- **Uniform interpolation** is stronger than ordinary Craig interpolation because the interpolant depends only on the theory and the kept signature, not on the particular formula decomposition.

**Principal results and complexity.**

- Lutz and Wolter give model-theoretic characterizations of uniform interpolants and forgetting in the description logic ALC in terms of bisimulations, and establish tight complexity bounds: **deciding whether a uniform interpolant exists is 2-EXPTIME-complete**. If one exists, there is one of at most **triple-exponential size** in the size of the TBox, and this bound is matched by a lower bound; the paper also notes that an earlier algorithm claiming at most double-exponential size is flawed. They also give upper bounds for deciding conservative extensions.
- LETHE implements uniform interpolation, forgetting, logical difference, and abduction for expressive description logics, exposed as a command-line tool, GUI, and Java library.
- Sofronie-Stokkermans defines a **general uniform interpolant** that generalizes cover and uniform interpolant, and identifies theory extensions where computing it reduces to symbol elimination followed by quantifier-free uniform interpolation in an extension with uninterpreted function symbols. The paper also identifies limitations of the method.

**What this buys a discovery engine.** Projection is the right formal model for *dropping a representation layer*: after forgetting definitions, rewrite rules, or auxiliary notions, one asks what remains expressible in the old vocabulary. Beth definability says when a forgotten notion can be reconstructed uniquely by a formula; uniform interpolation says when the entire projected theory has a finite, signature-restricted axiomatization. This is exactly the semantic content behind “reconstruct the original theorem after changing representation.”

**Limitations.**

- Beth definability gives an existence theorem, not an efficient reconstruction algorithm; the defining formula can be huge.
- Uniform interpolation can fail; when it exists, the minimal interpolant can be triple-exponential in the TBox. The complexity is already 2-EXPTIME-complete for ALC, a much weaker logic than Lean’s dependent type theory.
- Interpolation is not automatic across all logical extensions. Väänänen’s survey shows how interpolation interacts with compactness and fails or changes in infinitary, higher-order, and generalized-quantifier settings; there is no blanket transfer to dependent type theory.
- LETHE and related tools operate on description-logic ontologies, not on proof assistants with definitional equality, universes, coercions, and typeclass resolution.

**Bridge to Lean.** The long-term target is a **forgetting operator for Lean theories** that takes a set of declarations to hide and produces a conservative, kernel-checkable description of the remaining consequences. The classical theory says what such an operator would have to satisfy and why it will often be expensive or impossible. A realistic first version should restrict to a fragment where reconstruction is decidable (e.g., equational theories, simple typeclass structures) and certify every reconstructed lemma by the kernel. Full dependent-type uniform interpolation is URO.

### 4.2 Projection and reconstruction in representation-learning systems

**Sources.** Twitch [paper](https://www.alphaxiv.org/pdf/2603.06849); Enumo [paper](https://www.alphaxiv.org/pdf/2609.14527); EFAGen (Zaid Khan, Elias Stengel-Eskin, Archiki Prasad, Jaemin Cho, Mohit Bansal; 2025) [paper](https://www.alphaxiv.org/pdf/2504.09763); DUTA [paper](https://www.alphaxiv.org/pdf/2606.28747); Morita equivalence [paper](https://doi.org/10.1017/S1755020316000186).  
**Status.** PSC — empirical reconstruction/transfer in bounded systems.

**What reconstruction means in these systems.**

- **Twitch / Enumo:** the discovered abstraction or rewrite rule is a new syntactic object; reconstruction is the expansion of the abstracted term back to the base language (or the application of the derived rule in a rewrite proof). The papers measure proof/search success rather than a general reconstruction theorem. Enumo’s fast-forwarding explicitly derives new rules without evaluating in the target language; this is a form of rule-level reconstruction.
- **EFAGen:** an **Executable Functional Abstraction (EFA)** is an executable program that generates a family of math problems sharing a solution schema. Given a seed problem and solution, EFAGen synthesizes a candidate EFA, validates it with executable unit tests, and uses it to generate held-out problem variants. Giving a solved variant as an in-context example improves Llama3.1-8B-Instruct’s pass@1 on the seed problem from 15.66 to 38.73 (+23.07 points, 307 instances); on 1,000 held-out variants, a solved variant improves pass@1 from 14.58 to 31.23 (+16.65 points). EFA-based data augmentation also yields consistent +1.9% to +2.2% pass@1 gains on MATH-500 and FnEval in the reported table. EFAGen is trained with execution feedback as a reward.
- **DUTA:** the learned theorem library is used to reconstruct proofs of held-out problems in the same synthetic system; the Lean extension checks native proof objects. The reconstruction is proof search with a learned library, not a syntactic inverse of a projection.
- **Morita equivalence:** the “reconstruction” is a translation mediated by a common definitional extension; two theories are equivalent up to a change of vocabulary, but the translation is not unique.

**Limitations.** EFA reconstruction is validated by unit tests that encode the intended family, so it tests fidelity to a human-specified abstraction, not discovery of a canonical representation. A seed problem with a wrong or overly narrow EFA can produce misleading variants. Twitch/Enumo reconstruction is syntactic and can blow up; DUTA’s library is small; Morita translation can be non-effective.

**Bridge to Lean.** Distinguish three reconstruction tasks in the engine:

1. **Term reconstruction:** expand a definition/abstraction back to the base theory, with a proof that expansion is definitional (kernel conversion or rewrite certificate).
2. **Statement reconstruction:** given a projected/forgotten statement, recover it using explicit definitions (Beth) or show it is not uniquely recoverable.
3. **Proof reconstruction:** given a proof artifact and library, replay/check it in the kernel; measure proof size and proof-checking time, not just statement length.

### 4.3 The gap for dependent type theory

There is, at present, no established theory of forgetting or uniform interpolation for Lean 4’s dependent type theory with universes, quotient types, structures, coercions, and typeclass resolution. The obstacles are not cosmetic:

- **Types depend on terms and definitions.** Removing a definition can change the type of a later declaration, not merely the length of a formula.
- **Universe levels and coercions** are part of the elaborated term; projection must track them.
- **Proof irrelevance** means some proof differences are semantically irrelevant, but definitional equality and rewriting still need explicit treatment.
- **Typeclass resolution** synthesizes proof terms and instances; forgetting an instance can make an elaboration fail.
- **Quotient types and structures** are not first-order definitions; their elimination principles are part of the theory.

A sound approach must therefore be **fragment-first**: start with an equational/definitional fragment (e.g., explicit definitions, structures with no quotient, decidable unification), prove reconstruction theorems there, and gradually extend. This is also the right setting for a verified prototype because every step can be checked by the Lean kernel.

## 5. Mathematical learning as generative compression

### 5.1 The ideal theory: MDL, Kolmogorov structure, and uncomputability

**Source.** “Kolmogorov’s Structure Functions and Model Selection” (Nikolay Vereshchagin, Paul Vitányi; 2004) [paper](https://doi.org/10.1109/TIT.2004.838346).  
**Status.** EME.

**Definitions.** In the algorithmic MDL setting, data are finite binary strings and a model is a finite set of strings. For data string $x$, a **structure function** records, for each complexity budget $\alpha$, the smallest log-cardinality of a model $S$ containing $x$ with $K(S)\le \alpha$:
$$
h_x(\alpha)=\min\{\log|S|: x\in S,\ K(S)\le \alpha\}.
$$
A two-part description of $x$ consists of a model $S$ plus an index for $x$ in $S$; the total length is $K(S)+\lceil\log|S|\rceil$.

**Principal results.** Vereshchagin and Vitányi prove that the structure function determines all stochastic properties of the data: for every constrained model class, it determines the individual best-fitting model, regardless of whether the “true” model is in the class, and with certainty rather than high probability. They precisely quantify goodness of fit for an individual model and show that, within obvious constraints, every graph is realized by the structure function of some data. They also determine the (un)computability properties of the structure function and the algorithmic minimal sufficient statistic.

**Why it matters.** This is the cleanest formal answer to “what would it mean to find the best representation?” It is a two-part code with the library/model cost paid explicitly. It also supplies a hard limit: the optimal representation and the structure function are not computable in general. No representation-discovery engine can be optimal for unrestricted formal mathematics. Practical systems must use computable approximations, restricted hypothesis classes, and held-out validation.

**Bridge to Lean.** Define the engine’s metric as a two-part code length over a pinned formal corpus:
$$
L_{\text{total}}(D\mid L)=L(L)+L(D\mid L),
$$
where $L$ is the discovered library (definitions, lemmas, tactics, rewrite rules) and $L(D\mid L)$ is the length of held-out statements/proofs encoded using $L$. Report gains in bits per held-out theorem/definition and always charge for the library. This prevents “compression” by memorizing the test set or by moving all information into an uncharged oracle.

### 5.2 Compression as a model of human mathematics

**Source.** “Compression Is All You Need: Modeling Mathematics” (Vitaly Aksenov, Eve Bodnia, Michael H. Freedman, Michael Mulligan; 2026) [paper](https://www.alphaxiv.org/pdf/2603.20396).  
**Status.** EME for the monoid theorems; PSC for the Mathlib length measurements; CA for the broad thesis about human mathematics.

**Model and definitions.** A formal deduction is a string over primitive symbols. A definition or theorem is a named substring — a **macro** — whose use shortens the string. The paper studies two monoids:

- $A_n$, the free abelian monoid on $n$ generators (commutativity allowed);
- $F_n$, the free monoid on $n$ generators (order matters, as in formal proof strings).

For an element, **wrapped length** is the number of tokens in its defining expression, **unwrapped length** is the number of primitive symbols after fully expanding all references, and **depth** is the number of definitional nesting layers. The central theoretical question is how much a macro set can **expand** the set of strings reachable within a given length (the inverse of compression).

**Principal results.**

- In $A_n$, logarithmically many macros achieve exponential expansion (Theorem 1); by Waring-type constructions, macros with polynomial growth rate yield **infinite** expansion, meaning every element is expressible with bounded length (Theorem 3).
- In $F_n$, even a polynomially growing macro set yields only **linear** expansion (Theorem 4). Superlinear expansion in $F_n$ requires an exponentially large macro set of vanishing relative density (Theorem 5).
- The same phenomena extend to free nilpotent monoids, which have polynomial growth and are generally non-abelian.
- On Mathlib, unwrapped length grows exponentially with depth by about **one bit per level**, while wrapped length grows at most mildly with depth, and unwrapped length grows exponentially with wrapped length. The same qualitative relations are reported in several large Lean formalizations (Fermat’s Last Theorem, recent OpenAI Lean proofs, and a Lean proof of the Riemann Hypothesis, among others).
- The paper proposes compression — refined by a PageRank-style analysis of the dependency graph — as a measure of mathematical interest. Reductive compression (shortening an element using definitions) and deductive compression (short statements with long proofs) are distinguished. The code is public.

**Interpretation.** The results support a constrained but important claim: human mathematics looks like a hierarchy of definitions that compresses a much larger space of primitive derivations, and the observed scaling is more consistent with an abelian-like macro regime than with a free-monoid regime. The theorems are about monoid models, not about Lean’s dependent type theory; the Mathlib measurements are correlations on a snapshot, not causal evidence that compressibility causes human mathematical value.

**Limitations.** The monoid model ignores binding, typing, proof relevance, and the fact that definitional unfolding in dependent type theory is not commutative. The theorem statements concern expansion of macro sets, not whether a discovered macro is mathematically natural. The PageRank interest measure is a heuristic proposal, not a validated predictor of mathematical importance. The claim that human mathematics is *the* compressible subset of formal mathematics is a philosophical thesis supported by a model and measurements, not an EME about the space of all formal deductions.

**Bridge to Lean.** The wrapped/unwrapped length distinction is directly operational: an engine should report both definition-length and fully-unfolded size, and should expect exponential blow-up under naive unfolding. PageRank/centrality over the proof-dependency graph can be a useful **search priority**, but must not be treated as a semantic definition of importance. The method also reinforces the need for proof-producing expansion certificates: unfolding is cheap only if the kernel does not have to recompute gigantic terms without sharing.

### 5.3 Empirical evidence that compressibility helps learning

**Source.** “Is Human Mathematics Learnable Because It Is Compressible?” (Masahito Yamazaki; 2026) [paper](https://www.alphaxiv.org/pdf/2612.31380).  
**Status.** PSC — empirical on synthetic tasks and small models.

**Setup.** The paper trains roughly 12,000 networks, mostly small transformers, on synthetic tasks designed to test whether compressibility/hierarchical reuse lowers sample complexity. It tests flat versus hierarchical corpora, group-word problems, and a synthetic corpus calibrated to Mathlib’s dependency graph.

**Principal results.**

1. At fixed entropy, excess loss on flat controls is up to **34×** that on hierarchical corpora for small training sets.
2. On group-word tasks, growth degree and number of possible answers predict sample complexity poorly. Among nilpotent groups, higher nilpotency class generally requires more data in models from 0.8M to 85M parameters.
3. In the unitriangular group $UT_4$, a model trained to predict lower-weight coordinates learns the highest-weight coordinate more reliably, even when it predicts that coordinate first; given the highest-weight coordinate as input instead, it needs **8×** as many examples at $L=8$.
4. In a synthetic corpus calibrated on Mathlib’s dependency graph, training on intermediate statements lowers the negative log-likelihood of novel compositions by up to **36%**; at 25M parameters the gain is less consistent.

**Limitations.** The experiments are synthetic; the models are small; the “Mathematics” claim is indirect. The corpus calibration uses a graph statistic, not full Lean semantics. The 25M-parameter inconsistency is a warning that compression benefits can depend on model scale and training regime. The paper does not show that a network discovers formal definitions, only that hierarchical reuse in data makes prediction easier in these tasks.

**Bridge to Lean.** This supports a specific engine hypothesis: making intermediate lemmas/definitions explicit in training data should reduce the data needed to learn to prove held-out theorems. It also suggests that simple structural statistics (growth degree, number of answers) are poor proxies for difficulty; the engine should measure actual held-out proof-search loss and sample complexity.

### 5.4 Compression is not the same as generalization

**Source.** “Does Compression Imply Generalization? A Minimum Description Length Perspective” (Lincen Yang, Jiayang Shi, Nan Pu, Daniël Pelt, Matthijs van Leeuwen, Zhong Li, Shujian Yu; 2026) [paper](https://www.alphaxiv.org/pdf/2610.21376).  
**Status.** PSC — theory and experiments for neural networks; CA for formal mathematics.

**Result.** The paper proposes **prequential regret**, computable from the training trajectory alone, as a complementary signal to parameter description length. It proves that in the (nearly) interpolating regime, expected prequential regret upper-bounds the description length of the trained parameters under the algorithm-induced distribution, which yields a generalization bound; empirically, the regret tracks generalization error on CIFAR-10 and CIFAR-100 with Pearson correlations above 0.9.

**Why it is relevant.** A model can achieve low description length for reasons unrelated to the structure of future data, or can depend on the learning algorithm in ways not captured by a static model code. For representation discovery, this is a warning: **a library that minimizes corpus description length is not automatically a good representation for held-out mathematics**. The engine should evaluate held-out generation and compute cost, not just compress the discovery corpus.

**Limitations.** This is not a theorem about formal mathematics or library learning. The bound concerns trained neural-network parameters under specific assumptions; the empirical evaluation is on image classification. Use it as a methodological caution, not as a theorem about Lean.

### 5.5 The strongest empirical compression-to-competence results

The best evidence that a compression objective can drive **generative** competence comes from bounded library-learning and theorem-proving experiments reviewed above:

- **Twitch:** proof-derived term abstractions solve more TPTP UEQ problems and halve runtime on previously solvable problems.
- **TacMiner:** a compression objective over Tactic Dependence Graphs yields 26% corpus reduction versus 9% for the baseline and raises downstream Copra success from 22% to 60% on 50 hard theorems.
- **DreamProver:** wake-sleep lemma libraries improve theorem-proving success by 61% on average across domains and reduce proof length and token use.
- **DUTA:** a self-supervised theorem library is reused in 99.8% of successful proofs and improves GPT-5-high from 35 to 57 solved problems on a synthetic benchmark, with all 38 selected Lean lemmas kernel-verified.
- **Enumo:** derived rewrite rules match expert rules on benchmarks and improve downstream Herbie and Szalinski results.
- **EFAGen:** a learned executable abstraction improves pass@1 on the seed problem by 23.07 points and on held-out variants by 16.65 points.

**What these do and do not establish.** They establish that compression/abstraction search can produce **usable, held-out-validated** representations in bounded domains. They do not establish that compression is sufficient for discovering new mathematics, that the discovered representations are canonical, or that gains transfer outside the benchmark generator. The negative results (GPT-3.5/GPT-4o in DUTA; DreamProver’s small-library limitation; Enumo’s incomplete minimization; Twitch/ Twee rather than a proof assistant) are as important as the positive ones.

## 6. Indexing and discovery

### 6.1 The indexing problem

A representation-discovery engine needs an index for at least three distinct tasks:

1. **Occurrence and pattern search:** where does a term/proof shape recur? This drives compression and abstraction discovery.
2. **Retrieval:** given a goal, find premises, lemmas, or prior abstractions that might help.
3. **Equivalence lookup:** given a statement or proof, determine whether it is the same as, or a duplicate of, an existing object (up to a theory or rewrite system).

These tasks have different correctness requirements. Retrieval can be approximate and ranked; occurrence search can be approximate for discovery but must be exact for acceptance; equivalence lookup must be certified if it is used to merge representations.

### Program card 6.1 — Scalable semantic retrieval over formal and informal mathematics

**Sources.** LeanSearch v2 (Guoxiong Gao, Zeming Sun, Jiedong Jiang, Yutong Wang, Jingda Xu, Peihao Wu, Bryan Dai, Bin Dong; 2026) [paper](https://www.alphaxiv.org/pdf/2605.13137); TheoremSearch (Luke Alexander, Eric Leonen, Sophie Szeto, Artemii Remizov, Ignacio Tejeda, Jarod Alper, Giovanni Inchiostro, Vasily Ilin; 2026) [paper](https://www.alphaxiv.org/pdf/2602.05216); MELD (Jiaying Ye, Samarth Rao, Leo Carlin, Kedar Chintalapati, Saharsh Bhargava, Rachit Jaiswal, Michael Zhou, Jared Darlington, Jiahe Lu, Jarod Alper, Vasily Ilin, Henry Kvinge; 2026) [paper](https://www.alphaxiv.org/pdf/2606.23959).  
**Status.** PSC — strong benchmark evidence; retrieval is not representation discovery.

**LeanSearch v2.** The system distinguishes **single-query retrieval** (find individual declarations matching a query) from **global premise retrieval** (find the scattered set of lemmas needed for a whole theorem). Standard mode uses a hierarchy-informalized Mathlib corpus with an embedding–reranker pipeline. On a benchmark of 200 Mathlib declarations across subjects and declaration kinds, with up to six query styles per declaration (946 query rows), LeanSearch v2 (rerank) reaches **nDCG@10 = 0.623** versus 0.533 for the next-best system, **Recall@10 = 0.780** versus 0.698, and an LLM-judge mean rank of **1.63** versus 2.87. Reasoning mode iterates sketch–retrieve–reflect; on a 69-query research-level Mathlib benchmark it recovers **46.1%** of ground-truth premise groups within 10 candidates, versus 38.0% for a strong reasoning retrieval system and 9.3% for premise-selection baselines. In a controlled downstream evaluation with a fixed prover loop, replacing the retriever with LeanSearch v2 gives the highest proof success (20% versus 16% for the next-best system). The benchmark and code are public.

**TheoremSearch.** Builds a corpus of **9.2 million** theorem statements from arXiv, the Stacks Project, ProofWiki, and five other sources, represents each theorem by an LLM-generated natural-language “slogan,” embeds slogans and queries with Qwen3-Embedding-8B, and stores them in PostgreSQL with pgvector HNSW and binary quantization. On **111 queries** written by three research mathematicians, the best configuration reaches **45.0% Hit@20** at the theorem level versus 19.8% for ChatGPT 5.2 with search and 27.0% for Gemini 3 Pro; at the paper level it reaches **56.8%** versus 37.8% for Google Search. Building the corpus cost approximately \$6,000 (\$4,000 in LLM API calls and \$2,000 in compute/storage). Embedding natural-language slogans substantially outperforms embedding raw LaTeX, and slogan quality depends on the generating model and prompt. The paper notes that exact-match evaluation and the 111-query set are limitations.

**MELD.** The Mathematically Equivalent but Lexically Different dataset contains **270 pairs** of mathematical statements that are lexically dissimilar but mathematically equivalent. Across embedding models, retrieval recall of the equivalent statement varies sharply: the best reported model reaches **Recall@1 = 27.2** and **Recall@20 = 89.8**, while other models are much lower. The paper shows that many embeddings prioritize lexical/surface similarity over mathematical equivalence and that fine-tuning for equivalence can trade off performance on other retrieval tasks (e.g., Lean premise retrieval).

**What these results establish.** Semantic retrieval is now good enough to be a useful component of a discovery engine at scale, and natural-language abstraction (slogans) can be a better retrieval representation than raw formal syntax. They do **not** establish that retrieval finds representations: finding an existing lemma is premise selection, not discovering a new concept. The MELD result also warns that embedding proximity is not an equivalence relation and cannot certify a representation change.

**Complexity and scale.** Embedding retrieval is approximate nearest-neighbor search with sublinear query time in practice; the bottleneck is corpus construction (LLM calls, embedding, storage) and evaluation. LeanSearch v2’s reasoning mode adds iterative LLM calls and proof-loop integration, increasing latency. These systems scale to millions of statements, but their indexes are not proof-checked equivalence classes.

### Program card 6.2 — Exact and partial equivalence indexing

**Sources.** Theorem hashing modulo rewrites [paper](https://www.alphaxiv.org/pdf/2611.29603); hash consing [paper](https://www.alphaxiv.org/pdf/2509.20534); e-graph extraction [paper](https://doi.org/10.1145/3689801); equality saturation as abstract interpretation [paper](https://www.alphaxiv.org/pdf/2612.00698); Mathlib network [paper](https://www.alphaxiv.org/pdf/2604.24797).  
**Status.** EME for the negative complexity results and certified rewrite relation; PSC for scalable index performance.

**Canonical forms as keys.** Theorem hashing normalizes 286,264 Lean statements under definitional unfolding, an eight-rule terminating rewrite system, and binder permutation, buckets by an isomorphism-invariant signature, and certifies matches with kernel-checked proofs. It finds 1,747 redundant proofs. Its value as an index is that it is **sound** (accepted pairs have a proof of equivalence) and **cheap** relative to full theorem proving. Its limitation is **incompleteness**: statements logically equivalent but not related by the fixed rewrite schemata will not collide.

**Structural sharing as keys.** Hash consing canonicalizes structurally identical expressions in memory, yielding large speed/memory wins (up to 3.2× faster symbolic computation and 2× memory reduction in JuliaSymbolics). This is a lower layer: it identifies terms with the same canonical syntax, not terms equal under a theory. It is essential for making any large term index feasible.

**E-graphs as equivalence-class stores.** An e-graph represents a congruence relation over many expressions; each e-class is a set of equivalent terms. Equality saturation can explore many rewrite paths simultaneously. But **extracting** an optimal term from an e-graph is NP-hard and hard to approximate within any constant ratio in general; sparse e-graphs admit faster optimal extraction. The abstract-interpretation view of equality saturation makes the search space semantically structured (variables as symbolic values under equality constraints), but the extraction problem remains combinatorial. An e-graph index therefore needs an explicit extraction objective and cannot be treated as an exact canonical index.

**Dependency indexes.** The Mathlib network shows that a dependency index over 308,129 declarations and 8.4 million edges can reveal hidden proof/elaboration structure: 74.2% of edges are compiler-inserted, 43.9% are proof-only, and human namespaces are poorly aligned with dependency communities (50.9% cross-namespace edges; NMI about 0.34 with dependency communities). A dependency index is essential for finding reuse and impact, but it is not a semantic equivalence index: two theorems can be logically equivalent while having different proof dependencies, and a high-centrality lemma may be infrastructure rather than mathematically deep.

**Theoretical equivalence indexes.** Morita equivalence and homomorphism indistinguishability provide exact equivalence notions for whole theories and restricted graph/logical fragments. They are not scalable indexes for Mathlib: Morita equivalence is non-effective in general, and homomorphism indistinguishability applies to graph classes, not dependent type theory.

**Index architecture.** The evidence supports a **heterogeneous index** with explicit trust levels:

- **Certified layer:** kernel term DAG, hash-consed subterms, definitional normal forms, theorem-hashing normal forms, proof objects, and dependency edges. Lookups return certificates or “unknown.”
- **Derived layer:** rewrite-normal forms, e-graph classes, proof/statement provenance, typeclass-instance edges, module/import graph. Approximate but explainable.
- **Approximate layer:** semantic embeddings, slogans, natural-language retrievals, PageRank/centrality, LLM-proposed links. Used only to propose candidates for the certified layer.

**Missing piece.** There is no index that is simultaneously (a) complete for semantic equivalence in Lean/Mathlib, (b) sound, and (c) scalable. Completeness would require deciding equality/entailment in a dependent type theory; undecidability and the failure of uniform interpolation make this impossible in general. The practical target is a **certified partial equivalence relation with high recall**, backed by approximate search and a verifier.

## 7. Learning the discovery process

The first six problems concern *what* is discovered. This problem concerns *learning how to discover*: how a system allocates effort between solving, abstracting, checking, forgetting, and changing its language.

### Program card 7.1 — Wake-sleep learning of libraries and search policies

**Sources.** DreamCoder [paper](https://doi.org/10.1145/3453483.3454080); Stitch [paper](https://doi.org/10.1145/3571234); DreamProver [paper](https://www.alphaxiv.org/pdf/2604.26311); DUTA [paper](https://www.alphaxiv.org/pdf/2606.28747); TacMiner [paper](https://www.alphaxiv.org/pdf/2503.24036).  
**Status.** PSC — empirical on bounded domains; no general convergence or optimality theorem.

**What is learned.**

- **Library:** new functions, tactics, lemmas, rewrite rules, or abstractions.
- **Recognition/search policy:** DreamCoder trains a neural network to recognize useful abstractions and guide search; the wake-sleep loop couples library growth to policy improvement.
- **Selection criteria:** DreamProver clusters/prunes candidate lemmas; DUTA selects by generality and reprovability; TacMiner selects collapsible TDG subgraphs by compression; Twitch selects recurring term patterns.
- **Proof search behavior:** the library changes the search space itself, not just the policy over a fixed space.

**What is not learned.** In all of these systems the **base language and inference rules are fixed by the designer**: the DSL grammar in DreamCoder/Stitch, the tactic language/ITP in TacMiner/DreamProver, the Hilbert-style axioms in DUTA, or the term-rewriting language in Twitch/Enumo. The system learns *within* a representation language, not a new language.

**Why the loop works (hypothesis).** A better library shortens solutions, which makes search easier and produces more training signal; easier search discovers more useful abstractions. DreamProver’s sleep phase explicitly abstracts, refines, and consolidates lemmas to compress the library; DUTA’s reuse rate (99.8% of successful proofs from generation 2 onward) is direct evidence that learned objects become part of the search vocabulary. The average pairwise Jaccard 0.326 across DUTA seeds shows partial replication but also substantial run-to-run variation.

**Evidence and limits.** The held-out gains are real but domain-specific: DreamProver uses 100 training problems per domain; DUTA’s Main experiments use synthetic axiomatic systems; TacMiner’s downstream gain is measured on 50 hard theorems and copes with Rocq’s Ltac; Twitch is tested on TPTP UEQ; DreamCoder/Stitch on DSL corpora. None of these papers reports discovering a new definition in Mathlib and validating it at Mathlib scale. Wake-sleep is a heuristic outer loop, not a convergence-guaranteed algorithm; the refactoring/search step can be combinatorially expensive.

**Complexity.** Each wake-sleep cycle solves a batch of tasks (proof search/synthesis), refactors the library (search over abstractions/rewrite rules), and retrains/updates the policy. The dominant cost is typically search and repeated proof checking, not storage. Stitch’s speedup over DreamCoder shows that the refactoring algorithm is a major practical bottleneck. DUTA’s theorem generation and reprovability filtering likewise scale with the number and cost of candidate proofs.

**Bridge to Lean.** Wake-sleep is the natural outer loop for the proposed engine, but with three changes: (i) wake-phase proofs and sleep-phase abstractions must be kernel-checked; (ii) the library must be stratified by trust level (definition, theorem, tactic, rewrite rule, heuristic); (iii) evaluation must be on a held-out declaration split with library cost charged. DreamProver/DUTA provide initial templates; TacMiner’s TDG refactoring is a template for Lean tactic abstraction.

### Program card 7.2 — Learning when to revise structure

**Sources.** SRE [paper](https://www.alphaxiv.org/pdf/2610.09471); Prospective Compression [paper](https://www.alphaxiv.org/pdf/2605.09985).  
**Status.** PSC — controlled empirical/decision-theoretic results on small tasks.

**The two lessons.**

1. **Evidence and value are different.** SRE’s exact solution shows that the probability that a richer hypothesis family is the right explanation can cross 1/2 well before the expected value of expanding crosses the cost threshold. A learner that expands whenever the posterior favors the richer family will over-expand. A learner that waits for overwhelming evidence will under-expand. The optimal policy depends on price, horizon, and expected gain.
2. **Future-oriented compression matters.** In the operator-group curriculum, human helpers are better predicted by prospective compression over the task-generating process than by retrospective compression of the observed sequence. The study also shows that pretrained LLM program synthesizers do not automatically capture this prospective structure.

**What is learned.** Small transformers in SRE learn the expansion boundary from utility signals; humans in the Pattern Builder Task adapt helper libraries to latent non-stationary structure. No system in these papers learns a formal mathematical definition or a new inference rule. The “meta” level is a decision over a pre-specified family of hypotheses or helpers.

**Limitations.** SRE has a tiny state space and one richer family; it models a one-shot value decision, not a long-horizon representation-language change. The human study has 30 participants per experiment, a visual DSL, and a designed curriculum; it is evidence for a mechanism, not a benchmark for Lean. The learner in SRE is told price and horizon; estimating them in a proof assistant is itself an open problem.

**Bridge to Lean.** A meta-controller should treat representation change as a **costly investment** with uncertain future payoff. It should estimate (a) the probability that the current failure is due to the representation rather than a missing fact or a false conjecture; (b) the expected held-out gain from a new abstraction; (c) the library/context/checking cost; and (d) the remaining budget. The SRE value-boundary result suggests a strong baseline: a hand-specified utility rule may outperform an LLM’s implicit decision, and the learned controller should be trained against explicit utility, not just failure frequency.

### Program card 7.3 — Automated theory formation and self-supervised theorem discovery

**Sources.** Automated Theory Formation in Pure Mathematics (Simon Colton; 2002) [book](https://doi.org/10.1007/978-1-4471-0147-5); DUTA [paper](https://www.alphaxiv.org/pdf/2606.28747); algebraic graph discovery [paper](https://www.alphaxiv.org/pdf/2608.08118).  
**Status.** PSC/CA — historical and modern empirical work; no established general theory.

**Automated theory formation.** Colton’s book develops the HR (Hebrides) system for automated theory formation in pure mathematics: concepts are formed from existing concepts by production rules, conjectures are generated from empirical patterns, and theories are assessed by interestingness measures. It is a historical precursor to modern library learning and theorem discovery: the system explores a concept space rather than only proving user-given goals. Its limitations are the fixed production rules and the difficulty of validating interestingness as mathematical significance. (Metadata/abstract-level inspection only in this pass.)

**Self-supervised theorem discovery.** DUTA is the cleanest modern instance: it starts from axioms, generates candidate theorems, proves them, and selects a library that is reusable and reprovable, with no human-provided theorem library. The 99.8% reuse rate and held-out model improvements show that a self-generated library can be genuinely useful. The Lean extension verifies selected lemmas natively, which is the strongest existing evidence that self-supervised discovery can be made kernel-sound in a proof assistant. But the axiom system is small, the discovered theorems are not new definitions, and the evaluation is synthetic.

**Neurosymbolic structural discovery.** The graph-construction agent discovers short algebraic descriptions of raw graphs, with exact verification by isomorphism. It is a different kind of discovery — finding a generating construction rather than a new lemma — but the architecture (candidate generator + exact verifier + held-out benchmark) is directly relevant. The discovery of a smaller Folkman-graph counterexample shows that the loop can produce a result of interest to mathematicians, even though the benchmark was constructed to have algebraic structure.

**Bridge to Lean.** Theory formation suggests the engine should not be limited to proving given goals: it should also generate candidate definitions/lemmas from patterns, then filter by compression, reuse, and kernel verification. DUTA’s selection criteria are a starting point. The graph work suggests a division of labor: neural/heuristic proposal for structural descriptions, exact checking for acceptance. The unresolved step is generating **new definitions** that are not just instantiations of a fixed grammar and proving that they are conservative/valuable.

### Program card 7.4 — What “learning the discovery process” would require in Lean

**Status.** URO.

The literature supports the following requirements, but no system meets all of them:

1. **Stratified actions.** Distinct actions for adding a definition, theorem, tactic, rewrite rule, canonicalization rule, index key, forgetting/projection, or changing the working fragment. Each must have a soundness condition and a cost.
2. **Failure taxonomy.** Classify a stuck proof into: missing library lemma, wrong abstract state, insufficient rewriting/normalization, missing typeclass instance, missing definition, false conjecture, or resource exhaustion. The refinement action depends on the class. CEGAR/abstract interpretation provide the semantic skeleton; no Lean-specific taxonomy is established.
3. **Utility estimation.** Estimate expected held-out gain and cost, as in SRE/prospective compression. Use held-out validation, not training-corpus compression alone.
4. **Credit assignment.** A library change can help some proofs, hurt others, and interact with search policy. The system needs ablations or counterfactual evaluation on held-out declarations, not just aggregate proof success.
5. **Safety and guardrails.** No unchecked axioms, no changes to the kernel, no `sorry`, no benchmarking on the held-out split, no silent expansion of the trusted computing base. Every accepted abstraction must have a proof term or a checked definition.
6. **Non-stationarity and transfer.** The controller should be trained across domains/snapshots with a fixed evaluation protocol, and tested on a genuinely held-out module/time split. Current benchmarks are mostly small and within-domain.

**Complexity and impossibility.** Any general meta-level learner faces the same uncomputability and non-enumerability barriers as the object level: optimal representation selection is not computable (Kolmogorov/MDL), complete abstractions are not c.e., and exact equivalence is undecidable in rich theories. A practical controller must be evaluated empirically and bounded to fragments; it cannot be justified by a universal theorem.

## 8. Cross-program links and integration opportunities

The seven literatures are not independent toolkits. Several pairs are linked by exact correspondences, and several of the most promising research directions sit precisely at their intersections.

| Programs linked | Nature of the link | Evidence label | Consequence for a Lean discovery engine |
| --- | --- | --- | --- |
| Library learning ↔ compression | Library learning searches for macros that shorten a corpus; the compression objective is what makes the search well posed. | **PSC** empirically (DreamCoder, Stitch, Twitch, TacMiner, Enumo); **EME** for the monoid theorems of [Compression Is All You Need](https://www.alphaxiv.org/pdf/2603.20396). | Use two-part code length as the proposal objective, but validate every candidate by held-out reconstruction or proof success, never by corpus compression alone. |
| Library learning ↔ algebraic anti-unification | Anti-unification is the syntactic core of “find the common pattern”; the algebraic version is the semantic version of the same operation. | **PSC** for syntactic anti-unification; **URO** for semantic anti-unification in dependent type theory ([Antić](https://www.alphaxiv.org/pdf/2407.15510)). | Parameterize abstraction discovery by a semantic generalization ordering; require a decidable fragment or a certified equivalence check. |
| Theorem hashing ↔ equivalence indexing | A certified rewrite-normal form is both a canonicalization result and an index key; theorem hashing is a sound partial equivalence index. | **EME** for the rewrite system and kernel-checked certificates; **PSC** for the 286k-statement scale ([Leßmann et al.](https://www.alphaxiv.org/pdf/2611.29603)). | Treat normal forms as keys in the trusted layer; never merge two representations without a proof object or an explicit “unknown” verdict. |
| Abstract interpretation ↔ equality saturation | E-class analysis is a lifted abstract interpretation; the abstract domain records equalities and constraints over symbolic values. | **EME/PSC** — theorem for the fragment; prototype efficiency ([Arbore et al.](https://www.alphaxiv.org/pdf/2612.00698)). | Attach sound analyses to e-classes; use completeness theory to understand when an analysis loses no relevant information, and extraction theory to bound optimization. |
| Abstract interpretation ↔ CEGAR/state abstraction | Sound abstraction gives “sandwich” guarantees; counterexamples drive refinement; coalgebraic homomorphisms give direction-of-transfer laws. | **EME** in the respective settings; **URO** for proof states ([Cousot–Cousot](https://doi.org/10.1145/512950.512973); [Clarke et al.](https://doi.org/10.1007/10722167_15); [Zhang et al.](https://www.alphaxiv.org/pdf/2606.25357)). | Build the repair loop around proof obligations with explicit pullback/pushforward invariants; do not assume the abstraction is surjective without proof. |
| Forgetting/interpolation ↔ Morita equivalence | Uniform interpolants are syntactic projections; Morita equivalence characterizes when two vocabularies have a common definitional extension. | **EME** in ALC and first-order/categorical settings ([Lutz–Wolter](https://www.alphaxiv.org/pdf/1104.2825); [Barrett–Halvorson](https://doi.org/10.1017/S1755020316000186); [Tsementzis](https://doi.org/10.1017/jsl.2017.59)). | Study “hide a definition and reconstruct it” as a bounded forgetting experiment; use the classical theory to state what success and failure mean. |
| SRE/prospective compression ↔ MDL model selection | Deciding to change hypothesis space is sequential model selection under cost; prospective compression is a future-facing, task-distribution-sensitive version of MDL. | **EME** for the ideal decision problem; **PSC** for human/transformer experiments ([Li et al.](https://www.alphaxiv.org/pdf/2610.09471); [Hernandez Cano et al.](https://www.alphaxiv.org/pdf/2605.09985)). | Separate the object-level abstraction search from a cost-aware controller that decides *whether* to add, reuse, or discard a representation. |
| Semantic retrieval ↔ representation discovery | Retrieval finds existing objects; discovery creates new ones. Embedding indexes are useful candidate generators but are neither sound nor complete equivalence tests. | **PSC** for retrieval benchmarks; **EME** for the undecidability/limits of full equivalence ([LeanSearch v2](https://www.alphaxiv.org/pdf/2605.13137); [MELD](https://www.alphaxiv.org/pdf/2606.23959); [TheoremSearch](https://www.alphaxiv.org/pdf/2602.05216)). | Put retrieval in the proposal layer, never in the acceptance layer; measure whether retrieval merely supplies premises when evaluating discovery. |

### 8.1 Three integration opportunities not realized in any single work

**1. Proof-producing abstraction refactoring for Lean.** TacMiner refactors Ltac proof trees with graph grammar and preserves validity syntactically; theorem hashing normalizes statements with a terminating rewrite system and kernel-checked equivalence proofs. No system combines both ideas to refactor **Lean proof terms and tactic scripts** into new definitions, lemmas, and tactics while emitting a kernel-checked certificate for every refactoring step. The obvious prototype is a Stitch/TDG-style pattern miner over elaborated Lean proof DAGs, restricted to a fragment with certified rewrites (definitional unfolding, binder permutation, and a small certified rule set), with every candidate abstraction expanded back to the base term and checked. Evidence label: **PSC** for each component; **URO** for the combined Lean system.

**2. A “hide and reconstruct” benchmark for projection and forgetting.** The classical theory — Beth definability, uniform interpolation, Morita equivalence, state abstraction — says what reconstruction should mean, but there is no Mathlib-scale experiment. One can take a pinned Mathlib snapshot, hide a set of definitions or intermediate lemmas from the training corpus, ask the system to (i) reconstruct a definably equivalent statement, (ii) prove that the hidden notion is *not* definable from the remaining vocabulary, or (iii) prove a theorem using only the projected vocabulary. This directly operationalizes Problem 4 and creates a falsifiable test: a discovered definition is a genuine representation discovery only if it supports reconstruction or conservative extension, not merely shorter syntax. Evidence label: **URO**; classical reconstruction theorems provide **EME** foundations for fragments.

**3. A certified index for discovered abstractions, not just declarations.** Theorem hashing indexes declarations modulo a fixed rewrite system; LeanSearch/TheoremSearch index existing statements; e-graphs store congruence classes. None indexes **parameterized abstractions** (definitions with parameters, tactics with premises, rewrite schemas with side conditions) in a way that can answer “have we discovered this abstraction before, up to its instances?” This is the indexing bottleneck for any system that accumulates libraries over time. It requires a representation of abstraction schemas, a matching/anti-unification procedure, and a soundness check that an abstraction's instances are derivable from its definition. Evidence label: **URO**; partial machinery exists in [theorem hashing](https://www.alphaxiv.org/pdf/2611.29603), [e-graphs](https://doi.org/10.1145/3689801), and [LeanSearch v2](https://www.alphaxiv.org/pdf/2605.13137).

### 8.2 A note on “neurosymbolic” division of labor

Across the empirical systems a consistent architecture emerges: a **proposer** (LLM, enumerative synthesizer, pattern miner, retrieval model, or graph search) generates candidate abstractions or structural descriptions; an **exact verifier** (kernel, isomorphism tester, rewrite checker, unit-test suite) accepts or rejects; and a **utility evaluator** (compression, held-out proof success, runtime) selects among verified candidates. The graph-construction work makes the asymmetry explicit: candidate generation is expensive, verification is cheap and exact ([Seka–Szeider](https://www.alphaxiv.org/pdf/2608.08118)). EFAGen uses executable unit tests as the verifier ([Khan et al.](https://www.alphaxiv.org/pdf/2504.09763)); DUTA uses proof search and kernel checking ([Ota et al.](https://www.alphaxiv.org/pdf/2606.28747)); Twitch and Enumo use proof-success and rewriting behavior ([Axelrod et al.](https://www.alphaxiv.org/pdf/2603.06849); [Pal et al.](https://www.alphaxiv.org/pdf/2609.14527)); DreamProver uses held-out proof performance ([Zhang et al.](https://www.alphaxiv.org/pdf/2604.26311)).

This division is robust but not a theory of discovery. **PSC:** it is validated piecemeal across domains. The unsolved question is how to make the proposer *depend on the failure structure* (obstruction-driven) rather than only on surface frequency, and how to make the utility evaluator *prospective* rather than retrospective. That is where Problems 3, 5, and 7 meet.

---

## 9. A Lean-native integration architecture and evaluation protocol

The following architecture is a synthesis of the evidence, not a claim that all components have been implemented together. It is designed so that each component has an explicit correctness condition and a measurable contribution.

### 9.1 Layers of the system

1. **Kernel-anchored data layer.** Ingest a pinned Lean 4/Mathlib snapshot; store elaborated terms, proof terms, universe levels, implicit arguments, typeclass instances, and declaration provenance. Hash-cons terms and share DAGs. Source text, namespaces, docstrings, and imports are metadata, not the semantic object. Rationale: [Mathlib Network](https://www.alphaxiv.org/pdf/2604.24797) shows that most dependency edges are invisible in source and that namespaces correlate poorly with dependency communities; [hash consing](https://www.alphaxiv.org/pdf/2509.20534) shows large practical gains from structural sharing.

2. **Representation store with trust levels.** Every stored object has a type and a certificate:
   - *Definition*: Lean declaration with a checked type; conservative by construction.
   - *Theorem/lemma*: kernel-checked proof term; tagged with dependencies and proof size.
   - *Tactic/procedure*: Lean metaprogram with a soundness argument or a “syntax-preserving” tag plus checking of generated proof terms.
   - *Rewrite/canonicalization rule*: a certified equation with termination/orientation evidence, or an explicitly unverified heuristic kept out of the trusted layer.
   - *Index key*: certified normal form (theorem hashing), structural hash, or approximate embedding; the layer is recorded.
   - *Conjecture/pattern*: no proof; usable only as a search target, never as an accepted fact.
   This directly follows the theorem-hashing separation of certified normal forms from approximate semantic search and the Enumo/Twitch lesson that adding abstractions as ordinary axioms can hurt search.

3. **Proposal layer.** Generate candidates from (a) repeated patterns in elaborated proof terms (Stitch/TDG-style), (b) anti-unification and generalization over terms with certified unfolding, (c) e-graph exploration under certified rewrites, (d) semantic retrieval of existing lemmas (LeanSearch/TheoremSearch-style) as analogies and premises, (e) LLM-proposed definitions/tactics and structural descriptions, and (f) failure-driven mutation of existing abstractions. Rationale: every successful empirical system uses a restricted grammar plus a proposal engine; neural or LLM proposals alone are not reliable enough for soundness, while pure enumeration is too slow.

4. **Obstruction and refinement layer.** Classify a failed proof attempt into:
   - **Missing lemma/definition**: the goal is true in the current signature but search cannot reach it; proposal should add a lemma or definition and verify conservativity.
   - **Insufficient normalization/rewriting**: definitional equality could close the gap; add a certified rewrite rule or simplify with a normalizer.
   - **Over-strong abstraction**: the abstract proof state merged distinguishable states; refine using CEGAR-style discrimination, analogous to [Clarke et al.](https://doi.org/10.1007/10722167_15) and the completeness/extension theory of [Giacobazzi et al.](https://doi.org/10.1145/333979.333989).
   - **Unsound/incorrect abstraction**: pull back a failed post-fixed point via a surjective homomorphism to diagnose it ([Zhang et al.](https://www.alphaxiv.org/pdf/2606.25357)).
   - **False conjecture or resource exhaustion**: stop and report; do not force a representation change.
   Each refinement step must be logged, bounded, and checked. The Lean-specific taxonomy and progress measure are **URO**; CEGAR gives the architecture but no termination guarantee.

5. **Utility and meta-control layer.** Estimate expected held-out gain and cost before expanding the library. Use a two-part code objective over the training corpus plus held-out validation, with separate costs for library size, context window, proof checking, and search. The controller should learn or be told the cost/horizon trade-off, following the value-boundary result of [SRE](https://www.alphaxiv.org/pdf/2610.09471). It should prefer **prospective** usefulness — performance on held-out tasks drawn from the same mathematical process — over retrospective corpus compression, following [Prospective Compression](https://www.alphaxiv.org/pdf/2605.09985).

6. **Evaluation harness.** Fixed benchmark splits, no leakage, ablation controls, and reproducible commands. This is not an afterthought: most of the empirical literature reports gains on small, in-domain tasks, and the few large-scale results are retrieval or partial canonicalization. A credible evaluation is the main missing ingredient.

### 9.2 Evaluation protocol

**Splits and leakage control.** Pin the Lean/Mathlib commit and construct splits by declaration/module/time, not by random theorem statements. Run theorem-hashing-style deduplication **before** splitting so that equivalent restatements do not cross train/test; check that test declarations' proof dependencies do not appear in training-target form. Report both an easy module-held-out split and a harder “recent declarations” split. Evidence for the need: [theorem hashing](https://www.alphaxiv.org/pdf/2611.29603) finds 1,747 redundant proofs among 286,264 statements, so naive random splits can leak near-duplicates. Label: **PSC** (methodological recommendation grounded in demonstrated duplication).

**Primary metrics.** For held-out declarations $D_{\text{test}}$ and discovered library $L$:

- **Two-part code length:** $L(L) + L(D_{\text{test}}\mid L)$ in bits per declaration, with explicit encoding of definitions, lemmas, tactics, and rewrite rules. This follows the MDL/Kolmogorov-structure ideal ([Vereshchagin–Vitányi](https://doi.org/10.1109/TIT.2004.838346)) and the macro-length accounting of [Aksenov et al.](https://www.alphaxiv.org/pdf/2603.20396).
- **Held-out proof success** under a fixed prover and fixed time/token budget, with and without $L$.
- **Kernel-checked correctness:** every accepted proof checks; count `sorry`/axiom violations as failures, not partial credit.
- **Proof size and checking time:** separate statement length from proof term size and kernel time; [Maruyama–Seya](https://www.alphaxiv.org/pdf/2612.14016) shows short statements can have arbitrarily long proofs.
- **Reuse and transfer:** fraction of held-out proofs that use a discovered object; gains on a domain not represented in the discovery corpus; performance after removing the top-k library entries (credit assignment).
- **Reconstruction/forgetting:** for hidden definitions or lemmas, accuracy and certified equivalence of reconstructed statements; rate of correct “not definable” verdicts on controlled cases.
- **Calibration of expansion decisions:** when the controller chooses to expand, does the realized held-out gain exceed cost? Compare to an oracle with hindsight.

**Baselines and negative controls.** (i) no discovered library; (ii) fixed hand-curated library; (iii) retrieval-only premise selection; (iv) LLM without library growth; (v) a library learned by shuffling dependencies/corpora (tests whether structure, not mere extra tokens, drives gains); (vi) random or anti-useful abstractions; (vii) an ablated learner without obstruction feedback. Report the same fixed prover and budget. This mirrors the ablations in Twitch, TacMiner, DreamProver, and DUTA and addresses their small evaluation scopes.

**Falsification criteria.** The programme is refuted if: gains disappear once library cost is charged and test near-duplicates are removed; discovered “definitions” are only syntactic abbreviations with no held-out reconstruction/proof benefit; improvements are explained by retrieval of existing premises; or the controller expands the library without net value under a pre-registered cost model. These criteria should be stated before the experiments, not selected after seeing results.

**Scope limits.** A Lean-native engine cannot be expected to prove its own completeness or optimality. The right claims are: specific discovered objects are kernel-certified; specific held-out gains are measured against strong baselines; specific fragments have soundness/completeness theorems; and specific negative results bound what the approach can do. Universal claims about “discovering all of mathematics” are not supported by any result in this review.

---

## 10. Conclusion: strongest support and genuinely open problems

### 10.1 Strongest existing results supporting a mechanical representation-discovery system

1. **Certified partial canonicalization and equivalence at library scale is real.** [Theorem hashing modulo rewrites and binder permutation](https://www.alphaxiv.org/pdf/2611.29603) normalizes 286,264 Lean statements with an eight-rule terminating rewrite system, finds 1,747 redundant proofs, and attaches kernel-checked equivalence certificates. **EME** for the rewrite/certification method; **PSC** for the scale and duplication findings. This is the strongest direct demonstration that a mechanical system can impose a nontrivial, sound representation normal form on Mathlib-scale content.

2. **Soundness and exactness of abstraction have an exact mathematical theory.** Galois connections and abstract interpretation define sound abstraction; completeness theory characterizes exactness and provides least complete extensions and greatest complete restrictions under continuity assumptions ([Cousot–Cousot](https://doi.org/10.1145/512950.512973); [Giacobazzi et al.](https://doi.org/10.1145/333979.333989)). **EME.** Equality saturation has been given an abstract-interpretation semantics for an equality-constraint domain ([Arbore et al.](https://www.alphaxiv.org/pdf/2612.00698)). **PSC/EME** for the fragment. This is the strongest formal foundation for “what a representation abstraction is” and “when it loses information.”

3. **Vocabulary change and reconstruction have exact characterizations in fragments.** Beth definability, Craig interpolation, uniform interpolation, and Morita equivalence specify when a projection is reversible, when symbols are explicitly definable, and when two theories are equivalent up to a common definitional extension ([Lutz–Wolter](https://www.alphaxiv.org/pdf/1104.2825); [Barrett–Halvorson](https://doi.org/10.1017/S1755020316000186); [Tsementzis](https://doi.org/10.1017/jsl.2017.59)). For ALC, uniform interpolation is 2-EXPTIME-complete and interpolants can require triple-exponential size; LETHE implements forgetting/uniform interpolation for expressive description logics ([Koopmann](https://doi.org/10.1007/s13218-020-00655-w)). **EME** in the stated logics; **PSC** for tooling. This is the strongest formal account of projection and reconstruction available.

4. **Compression-guided library learning works on bounded formal tasks and transfers to held-out proof search.** Twitch, TacMiner, DreamProver, DUTA, Enumo, EFAGen, DreamCoder, and Stitch all report either compression gains or held-out performance gains. The strongest end-to-end evidence includes TacMiner’s 22%→60% downstream success on 50 hard theorems, Twitch’s roughly 25 additional TPTP UEQ problems and halved runtime with domain abstractions and goal flattening, DreamProver’s average +61% relative gain across three domains, DUTA’s 35→57 solved problems with 99.8% library reuse after generation 2, and DUTA’s 38 kernel-verified Lean lemmas in a fragment. **PSC** — strong but bounded and benchmark-specific.

5. **Semantic retrieval and structural search are now strong enough to propose candidates at scale, even though they do not discover representations.** LeanSearch v2 attains nDCG@10 0.623 and Recall@10 0.780 on its 946-row benchmark, with a 20% downstream proof success in its fixed-prover test; TheoremSearch indexes 9.2 million theorem statements and reaches 45.0% Hit@20 on 111 research-level queries; the graph-construction agent verifies algebraic descriptions of highly symmetric graphs by exact isomorphism and improves a known graph counterexample ([Gao et al.](https://www.alphaxiv.org/pdf/2605.13137); [Alexander et al.](https://www.alphaxiv.org/pdf/2602.05216); [Seka–Szeider](https://www.alphaxiv.org/pdf/2608.08118)). **PSC.** These systems supply the proposal machinery; they do not supply the acceptance semantics for new definitions.

6. **There are sharp impossibility and hardness barriers that any honest programme must respect.** Kolmogorov structure functions and optimal MDL model selection are not computable in general ([Vereshchagin–Vitányi](https://doi.org/10.1109/TIT.2004.838346)); locally complete programs for a nontrivial abstract domain form a productive, non-c.e. set in $\Pi^0_2$ ([Carpenter–Giacobazzi](https://www.alphaxiv.org/pdf/2607.09128)); e-graph extraction is NP-hard and hard to approximate within any constant ratio ([Goharshady et al.](https://doi.org/10.1145/3689801)); short statements can force arbitrarily long proofs with no computable bound ([Maruyama–Seya](https://www.alphaxiv.org/pdf/2612.14016)); and low corpus description length does not guarantee generalization ([Yang et al.](https://www.alphaxiv.org/pdf/2610.21376)). **EME.** These results rule out any claim of a universal, optimal, complete discovery procedure.

Taken together, these results support a **realistic mechanical representation-discovery system** with this division of labor: an approximate proposer over an explicit grammar or library; a soundness boundary enforced by the kernel and certified rewrites; a sound but incomplete equivalence/normalization layer; a completeness-guided abstraction/refinement theory for fragments; and a cost-aware controller evaluated on held-out formal tasks. They do not support a system that invents arbitrary new foundations without a fixed target theory.

### 10.2 Genuinely unsolved problems

1. **Discovering genuinely new semantic primitives at Mathlib scale.** Current successful systems learn definitions, lemmas, tactics, or rewrite rules within a grammar supplied by the designer; DUTA’s Lean extension has 38 verified lemmas in a small fragment, not new Mathlib definitions. There is no published system that proposes a new definition or theory extension in Mathlib, proves it conservative or characterizes its semantic content, and demonstrates held-out mathematical value. **URO.** This is the central gap between “library compression” and “representation discovery.”

2. **A proof-relevant theory of forgetting and equivalence for dependent type theory.** The classical Beth/Craig/interpolation/Morita results do not cover Lean’s dependent types, universes, quotients, coercions, typeclass resolution, and proof irrelevance. There is no known sound, reasonably complete forgetting operator for Lean, nor a tractable canonical form for semantic equivalence of Mathlib statements beyond certified partial rewrite systems. **URO**; **EME** only on fragments.

3. **Obstruction-driven refinement with guarantees.** Abstract interpretation tells us what completeness means and how to extend a complete domain under continuity; CEGAR tells us how to refine from spurious counterexamples; the local-completeness result says the class of complete programs is not c.e. But there is no Lean-specific failure taxonomy, no refinement operator for definitions/lemmas/rewrites with a progress measure, and no theorem that the loop terminates or reaches a useful representation on a mathematically meaningful class. **URO.**

4. **A complete or high-recall semantic index under resource bounds.** Existing indexes are either approximate (embeddings, slogans, PageRank) or partial (certified rewrite normal forms, structural hash consing). No index is sound, complete, and scalable for Lean’s full semantics; completeness is blocked by undecidability and by the complexity of even ALC forgetting. The practical target — a **certified partial equivalence relation with high recall**, complemented by approximate retrieval — has not been built and benchmarked at scale. **URO**; **PSC** for components.

5. **Learning when to change the representation language.** SRE shows that the expansion decision is a value boundary and that small transformers can learn it in a tiny controlled setting; humans on a visual pattern task show prospective-compression behavior that LLMs do not match. Neither result addresses a real proof assistant with thousands of interacting abstractions, unbounded horizon, unknown task distribution, and severe checking/context costs. There is no controller that learns when and how to expand a mathematical representation language under realistic costs, and no benchmark for it. **URO / PSC** (small-scale only).

6. **Generalization beyond the discovery corpus.** Every strong empirical result is bounded: Twitch on 1,041 TPTP UEQ problems, TacMiner on Rocq/Ltac and 50 hard theorems, DreamProver on 100 training problems per domain with context-sized libraries, DUTA on small synthetic axiom systems, Enumo on Halide/Herbie/Szalinski, EFAGen on competition math problems, and the graph agent on highly symmetric graphs. None demonstrates that a learned abstraction transfers to a genuinely novel mathematical domain or to formalization work whose relevant concepts were absent from the discovery corpus. **PSC** within domains; **URO** for robust transfer.

7. **A non-gameable utility measure.** Corpus compression, proof length, proof search time, kernel-checking cost, human readability, and mathematical interest are distinct quantities. The PageRank-refined compression measure is a proposal, not a validated criterion; proof-length separation shows that statement compression can coexist with enormous proof cost. There is no agreed measure that rewards mathematically valuable representations without rewarding benchmark-specific shortcuts or re-encoding the test set. **URO**; methodological work on MDL and prospective compression gives partial guidance.

### 10.3 Final assessment

The literature supports a **qualified yes** to the question “can a machine discover representations for formal mathematics?” It does so in the precise sense that bounded, certified search over definitions, lemmas, tactics, rewrite rules, and canonicalizations can be driven by compression and validated by held-out proof tasks, with real gains documented across several formal systems and with exact soundness certificates in Lean fragments. It does **not** support an unqualified yes: there is no established system that discovers new semantic foundations for dependent type theory, proves completeness or canonicality of the result, or guarantees transfer beyond the corpus.

The strongest mathematical foundations are already available in pieces — abstract interpretation and completeness theory, rewriting and e-graph semantics, Beth/Craig/interpolation and Morita equivalence, and Kolmogorov/MDL limits. What is missing is their **integration inside a proof assistant with an explicit obstruction-to-refinement loop, a certified partial equivalence/index layer, and a prospective, cost-aware controller**, together with a leakage-resistant benchmark that charges for the discovered library. That is a well-posed research programme, not a solved problem.
