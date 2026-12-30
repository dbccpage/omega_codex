# ALEPH IR RESEARCH

## Initial Discussion

There are several tools that overlap with AlephIR, but the distinction between **mathematical retrieval, mathematical equivalence, and mathematical compression** is important. Most existing tools concentrate on the first. AlephIR is intended to address all three.

And yes, I think your local PostgreSQL and pgvector installation could be useful, particularly for the discovery stages of AlephIR. However, I would approach vectorization somewhat differently from conventional RAG systems.

## 1. Existing tools comparable to AlephIR

| Tool | Primary capability | Relevance to AlephIR |
|---|---|---|
| [Loogle](https://loogle.lean-lang.org/?utm_source=chatgpt.com) | Structural Lean theorem search | Very high |
| [LeanSearch](https://leansearch.net/?utm_source=chatgpt.com) | Natural-language mathematical search | High |
| [LeanExplore](https://github.com/justincasher/lean-explore?utm_source=chatgpt.com) | Lean declaration discovery and retrieval | High |
| [LeanDojo / ReProver](https://leandojo.org/?utm_source=chatgpt.com) | Premise retrieval and proof generation | Very high |
| [Moogle](https://www.moogle.ai/?utm_source=chatgpt.com) | Semantic mathematical search | High |
| [egg](https://github.com/egraphs-good/egg?utm_source=chatgpt.com) | Equality saturation and expression rewriting | Very high |
| [egglog](https://github.com/egraphs-good/egglog?utm_source=chatgpt.com) | Equality saturation combined with relational reasoning | Very high |
| [TPTP](https://www.tptp.org/?utm_source=chatgpt.com) | Automated reasoning infrastructure and benchmarks | Moderate |
| [Mathlib DuplicateDecls](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/DuplicateDecls.html?utm_source=chatgpt.com) | Duplicate declaration detection | Direct overlap |

These are a mixture of research projects, open-source libraries and publicly accessible search services, rather than exclusively commercial products.

LeanDojo is particularly relevant because it extracts ASTs, dependencies, proof states, tactics and premises directly from Lean repositories. Its ReProver system uses retrieval to identify useful premises during theorem proving. [Lean Dojo](https://leandojo.org/leandojo?utm_source=chatgpt.com)

### Where AlephIR could differentiate itself

| Capability | Conventional mathematical search | AlephIR objective |
|---|---|---|
| Find a theorem by name | Yes | Yes |
| Find a theorem by statement | Yes | Yes |
| Find conceptually related mathematics | Yes | Yes |
| Find structurally equivalent declarations | Some tools | Yes |
| Verify equivalence | Some tools | Yes |
| Discover a common generalization | Limited | Yes |
| Discover reusable mathematical constructors | Limited | Yes |
| Measure the complete cost of representation | Not generally the objective | Yes |
| Compress a mathematical corpus structurally | Not generally the objective | Yes |
| Reconstruct mathematics from compressed IR | Not generally the objective | Yes |
| Operate without an LLM | Some tools | Yes |

I would not claim that AlephIR has no competitors. There is substantial prior work in term indexing, automated reasoning, equality saturation, program synthesis and mathematical knowledge management.

The potentially distinctive product is the **integration of these capabilities into a verified mathematical discovery and compression engine**.

## 2. AlephIR is already considerably beyond regex

Based on the implementation we have been reviewing through Phases 01–04, AlephIR already has access to information that ordinary code-search systems generally do not.

| Information | Available through the native exporter |
|---|---|
| Elaborated expressions | Yes |
| Expression trees | Yes |
| Declaration types | Yes |
| Declaration bodies | Where available |
| Universe parameters | Yes |
| Binder information | Yes |
| Dependencies | Yes |
| Axiom census | Environment extraction |
| Attributes | Within supported scope |
| Module provenance | Yes |
| Structural hashes | Existing IR machinery |
| Shared expression DAGs | Existing Rust implementation |

This is a considerable advantage.

We do not need to infer mathematical structure from strings when Lean can provide that structure directly.

The question is therefore not:

> How do we vectorize Lean source code?

It is:

> How do we index mathematical structure so that previously unrecognized relationships become inexpensive to discover?

Those are different problems.

## 3. PostgreSQL provides several complementary search mechanisms

You already have most of the database infrastructure necessary to experiment with this.

| Index or mechanism | AlephIR application |
|---|---|
| B-tree | Exact declaration identities, hashes, arities |
| Hash index | Exact structural fingerprint lookup |
| GIN + `tsvector` | Names, documentation and mathematical terminology |
| GIN + arrays | Constants, dependencies, operators and structural features |
| GIN + JSONB | Selected expression metadata |
| `pg_trgm` | Approximate declaration-name matching |
| Recursive CTEs | Dependency and reverse-dependency traversal |
| pgvector exact search | Structural and semantic similarity |
| pgvector HNSW | Approximate nearest-neighbor discovery |
| pgvector IVFFlat | Alternative approximate vector retrieval |

PostgreSQL supports combining native full-text search with pgvector, including reciprocal rank fusion to combine independently ranked candidate lists. pgvector also supports exact search, HNSW, IVFFlat and sparse vectors. [GitHub](https://github.com/pgvector/pgvector?utm_source=chatgpt.com)

Documentation: [pgvector](https://github.com/pgvector/pgvector?utm_source=chatgpt.com)

But I would not begin with conventional text embeddings.

## 4. Mathematical vectorization without an LLM

This is where I think the most interesting opportunity lies.

We can construct vectors directly from Lean's elaborated expressions.

Consider:

```lean
theorem t1 (a b : Nat) : a + b = b + a
```

and:

```lean
theorem t2 (x y : Int) : x + y = y + x
```

A structural feature extractor might produce:

| Feature | t1 | t2 |
|---|---:|---:|
| Universal binders | 2 | 2 |
| Equality nodes | 1 | 1 |
| Addition operations | 2 | 2 |
| Variable occurrences | 4 | 4 |
| Maximum expression depth | Same | Same |
| Reversed operand pattern | 1 | 1 |
| Natural-number type | 1 | 0 |
| Integer type | 0 | 1 |

Their mathematical structures are closely related despite differences in their underlying types.

We can represent a declaration by several independent feature maps:

\[
\phi(T)=
\left(
\phi_{\text{syntax}}(T),
\phi_{\text{structure}}(T),
\phi_{\text{dependencies}}(T),
\phi_{\text{proof}}(T),
\phi_{\text{algebra}}(T)
\right).
\]

None of these requires an LLM.

### Candidate representations

| Representation | What it captures | LLM required |
|---|---|---|
| Operator-frequency vector | Mathematical operations | No |
| Expression subtree hashes | Shared mathematical constructions | No |
| Tree-path n-grams | Arrangement of operators and binders | No |
| Dependency vector | Mathematical prerequisites | No |
| Normalized expression fingerprint | Structural equivalence candidates | No |
| Graph-neighborhood features | Position within the mathematical corpus | No |
| Proof-body fingerprint | Common proof mechanisms | No |
| Natural-language embedding | Conceptual similarity | Optional |

We could construct multiple representations of every declaration and search them independently.

This is much more informative than embedding the original `.lean` file as a block of text.

## 5. Structural indexing may be more valuable than dense vectors

Suppose we have these mathematical expressions:

\[
f(g(x)),\qquad
h(k(y)),\qquad
p(q(z)).
\]

A structural abstraction might recover:

\[
F(G(X)).
\]

Rather than assigning three floating-point embeddings and hoping that they cluster, we can explicitly extract the common construction.

That suggests several classical indexing techniques worth investigating.

| Technique | Purpose |
|---|---|
| Discrimination trees | Retrieve expressions matching structural patterns |
| Substitution trees | Retrieve generalizations, instances and unifiable terms |
| Feature-vector indexing | Rapidly eliminate incompatible expressions |
| Path indexing | Find shared expression positions and substructures |
| MinHash | Approximate similarity of subtree or feature sets |
| Weisfeiler–Lehman graph features | Compare structural graph neighborhoods |
| Anti-unification | Recover common expression schemas |
| E-graphs | Maintain expressions related by established equalities |

**Substitution trees and anti-unification are especially relevant to AlephIR.**

Instead of merely discovering that two declarations are similar, we want to discover precisely which substitutions make them instances of a common construction.

That common construction is potentially a new compression rule.

## 6. A PostgreSQL experiment

I would create a separate experimental database, without modifying AlephIR's existing Rust/SQLite architecture.

A minimal schema could look like this:

```sql
CREATE EXTENSION IF NOT EXISTS vector;
CREATE EXTENSION IF NOT EXISTS pg_trgm;

CREATE TABLE lean_declaration (
    id                  bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    qualified_name      text NOT NULL,
    module_name         text NOT NULL,
    corpus_version      text NOT NULL,

    type_hash           bytea,
    normalized_hash     bytea,
    body_hash           bytea,

    type_tree           jsonb,
    body_tree           jsonb,

    constants           text[],
    dependencies        text[],
    axioms              text[],
    subtree_hashes      text[],

    node_count          integer,
    max_depth           integer,
    binder_count        integer,

    structural_vector   vector(256),
    semantic_vector     vector(384),

    search_text         tsvector,

    UNIQUE (corpus_version, qualified_name)
);
```

Then create independent indexes:

```sql
CREATE INDEX ix_decl_normalized
ON lean_declaration (normalized_hash);

CREATE INDEX ix_decl_constants
ON lean_declaration USING gin (constants);

CREATE INDEX ix_decl_subtrees
ON lean_declaration USING gin (subtree_hashes);

CREATE INDEX ix_decl_text
ON lean_declaration USING gin (search_text);

CREATE INDEX ix_decl_name
ON lean_declaration
USING gin (qualified_name gin_trgm_ops);

CREATE INDEX ix_decl_structure
ON lean_declaration
USING hnsw (structural_vector vector_cosine_ops);
```

The dimensions 256 and 384 are illustrative choices, not experimentally established optimal dimensions.

This database would support exact retrieval, structural matching, dependency analysis and semantic similarity simultaneously.

## 7. The discovery pipeline

I would use these mechanisms as successive stages rather than competing alternatives.

```text
Lean native exporter
        |
        v
Elaborated mathematical expressions
        |
        v
Structural feature extraction
        |
        +--- Exact fingerprints
        +--- Subtree indexes
        +--- Dependency indexes
        +--- Structural vectors
        +--- Semantic vectors (optional)
        |
        v
Candidate retrieval
        |
        v
Structural matching / anti-unification
        |
        v
Candidate generalization
        |
        v
Lean verification
        |
        v
Full-cost accounting
        |
        v
Retain economical verified construction
```

Vector search serves as a **candidate discovery accelerator**, not a source of mathematical authority.

Two declarations having cosine similarity of 0.999 establishes no mathematical equivalence whatsoever.

But if that similarity allows us to reduce one million potential comparisons to fifty promising comparisons, it may be extremely valuable.

## 8. The scale question

Suppose we eventually have one million declarations.

The number of unordered declaration pairs is:

\[
\frac{10^6(10^6-1)}{2}
=
499{,}999{,}500{,}000.
\]

Almost 500 billion comparisons.

If indexing produces 50 candidates per declaration, we have at most 50 million directed candidate comparisons before deduplication.

That is roughly four orders of magnitude fewer comparisons, although it does not guarantee that the same relationships will be discovered.

### Raw vector storage requirements

Using 32-bit floating-point components:

| Declarations | 256 dimensions | 384 dimensions | 768 dimensions |
|---:|---:|---:|---:|
| 100,000 | 102 MB | 154 MB | 307 MB |
| 500,000 | 512 MB | 768 MB | 1.54 GB |
| 1,000,000 | 1.02 GB | 1.54 GB | 3.07 GB |

These exclude database row overhead and index storage. Half-precision vectors approximately halve the component storage.

This is entirely worth experimenting with locally, subject to your available RAM and disk capacity.

## 9. The experiment I would actually run

We should benchmark retrieval quality rather than assume more sophisticated indexing is better.

| Experiment | Retrieval mechanism |
|---|---|
| RET-06A | Exact normalized hashes |
| RET-06B | Indexed subtree overlap |
| RET-06C | Sparse structural feature similarity |
| RET-06D | Dense structural vectors |
| RET-06E | Dependency graph similarity |
| RET-06F | Natural-language embeddings |
| RET-06G | Hybrid retrieval |

Measure:

- Recall@10, Recall@50 and Recall@100 against known mathematical relationships.
- Query latency, indexing time and peak memory.
- Number of expensive structural comparisons avoided.
- Number of previously unknown generalizations discovered.
- Number of discoveries verified by Lean.
- Net representational savings after charging the indexes, schemas and residuals.

The final two measurements are particularly important. We are not building another mathematical search engine merely to retrieve relevant results. We want retrieval to produce reusable mathematical structure.

## 10. Where this belongs in our current development plan

I would **not interrupt Claude's ten-phase refactor**.

| Phase | Relevance |
|---|---|
| 04 | Verified compression accounting |
| 05 | Scalable Rust orchestration |
| 07 | Normalization and structural clustering |
| 08 | Integrated corpus audit |
| 09 | Schema mining and structural discovery |
| 10 | Verified reconstruction |

The PostgreSQL experiment could run independently and inform Phases 07–09.

We already have a native exporter, an expression DAG representation, and structural matching machinery. PostgreSQL can serve as an experimental indexing laboratory without requiring us to rebuild any of those components.

My preference would be to begin with **deterministic structural vectors, subtree indexing and substitution-based retrieval**, and then measure whether learned semantic embeddings contribute anything beyond those mechanisms.

There is also a deeper connection to the mathematics we have been studying: every index is itself a representation that forgets certain distinctions. Its adequacy depends on the discovery demand. We can therefore use AlephIR's own obstruction calculus to investigate which indexing representations are sufficient, which fail, and which additional structural features need to be acquired.

That would make the indexing experiment part of the research program rather than merely a database optimization.

**Limitations:** I have not benchmarked these approaches against your current corpus or inspected your local PostgreSQL configuration. The competitor comparison is preliminary, and I have not verified every listed project's current availability or feature set. The proposed database is an independent experiment, not a recommendation to replace the existing storage engine.

## Prompt

I think we should start a parallel research thread while Claude finishes AlephIR. But rather than investigate indexing, normal forms, machine learning and foundational mathematics as separate subjects, we should give the research models a single problem that forces them to confront all four.

**Assume AlephIR is finished. What mathematical discoveries can it make that we have not explicitly programmed it to make?**

That is a much more demanding question than whether it can retrieve, normalize, deduplicate or compress Lean declarations.

## 1. The distinction between search and discovery

I would provisionally distinguish seven capabilities.

| Level | Capability | Example |
|---|---|---|
| 0 | Retrieval | Find a declaration |
| 1 | Recognition | Recognize two equivalent expressions |
| 2 | Generalization | Recover a common schema from several declarations |
| 3 | Structural acquisition | Discover a reusable mathematical constructor |
| 4 | Representation acquisition | Discover a more economical mathematical language |
| 5 | Discovery mechanism acquisition | Discover a better way of performing levels 1–4 |
| 6 | Foundational descent | Identify which distinctions a mathematical language introduces and which are actually necessary |

These are research targets, not an established hierarchy or a claim about what AlephIR currently implements.

Levels 4–6 are where the mathematics becomes particularly interesting for Anomalon.

For example, we might discover that 500 Lean declarations can be represented by 12 constructions. But perhaps those 12 constructions are themselves instances of two constructions that Lean does not explicitly name.

Can AlephIR discover those two constructions? Can it subsequently discover that one of them is unnecessary?

And can it do this without our supplying the mathematical vocabulary in which the answer is expressed?

## 2. Where indexing becomes mathematics

An index is a representation of a corpus that retains some distinctions and forgets others.

Let \(X\) be a finite collection of mathematical expressions and let

\[
I:X\longrightarrow R
\]

be an indexing representation.

Let \(D(x,y)\) be a specified discovery demand—for example, whether \(x\) and \(y\) admit a useful common generalization.

An obstruction arises when

\[
I(x)=I(x'),\qquad I(y)=I(y')
\]

but

\[
D(x,y)\ne D(x',y').
\]

The index has forgotten a distinction required by the discovery procedure.

This gives us a concrete research direction:

**Can an indexing system discover which features it needs by examining the failures of its own retrieval representation?**

Instead of deciding beforehand that we need 256-dimensional vectors, perhaps the system should begin with a very small feature vocabulary and acquire additional features only when witnessed obstructions require them.

That connects PostgreSQL indexing directly to our recent mathematics of economical representation acquisition.

## 3. Local models: the four-gigabyte constraint

I would treat your 4 GB of VRAM as a research budget rather than an obstacle.

We should not initially attempt to train a general mathematical LLM from scratch. We have several potentially much cheaper problems.

| Model | Task | Likely resource requirement |
|---|---|---|
| Sparse statistical model | Candidate ranking | CPU |
| Decision tree or boosted trees | Select discovery mechanism | CPU |
| Small neural classifier | Predict structural compatibility | CPU or modest GPU |
| Siamese encoder | Learn mathematical similarity | Modest GPU |
| Graph encoder | Embed expression DAGs | Modest GPU |
| Small transformer | Generate candidate schemas | GPU |
| Quantized 0.5B–3B language model | Local mathematical assistance | Potentially feasible within 4 GB |
| Fine-tuned larger model | Specialized mathematical generation | External GPU training |

The upper end of the local model range would depend on quantization, context length, runtime overhead and your particular GPU.

The training data is potentially more interesting than the model itself. AlephIR could generate supervised examples from its own operations:

- Verified equivalent and inequivalent declaration pairs.
- Successful and unsuccessful anti-unifications.
- Useful and useless generalizations.
- Accepted and rejected normalizations.
- Successful and unsuccessful reconstruction attempts.
- Discovery trajectories and their measured costs.

A small decision model trained on those records might be more useful to AlephIR than a much larger general-purpose language model.

The model proposes. The deterministic machinery investigates. Lean verifies.

## 4. The research programme

I would organize this as a new prompt-and-response series, independent of Claude's implementation work.

| Round | Research target |
|---|---|
| 001 | Mathematical discovery as an operational problem |
| 002 | Demand-relative normal forms |
| 003 | Structural indexing and adaptive feature acquisition |
| 004 | Anti-unification and discovery of mathematical constructors |
| 005 | Generators of generators and recursive abstraction |
| 006 | Discovery beneath types and categories |
| 007 | Learned decision mechanisms |
| 008 | Mathematical representation learning |
| 009 | Self-generated training corpora and local models |
| 010 | Discovery of improved discovery mechanisms |
| 011 | Integration with Anomalon |
| 012 | Unified mathematical and computational architecture |

These are provisional directions. We should allow the results of each round to determine the next prompt, as we have been doing with DeepSeek and Gemini.

For the first round, I would use the strongest reasoning model you currently have available on OpenRouter. DeepSeek or GLM could subsequently investigate individual mathematical obligations. When Gemini Neon becomes available again, we can give it the accumulated results for convergence.

I have not checked the current OpenRouter model catalogue, so I would not select a particular model version on the basis of potentially stale availability information.

---

# ALEPHIR DISCOVERY — ROUND 001

The following is the prompt I would send. It deliberately does not prescribe the mathematical machinery that the model must discover.

# ALEPHIR DISCOVERY 001

## From Mathematical Retrieval to Autonomous Structural Acquisition

### SYSTEM PROMPT

You are conducting foundational mathematical and computational research into the nature of mathematical discovery.

Your task is not to design another theorem search engine, retrieval-augmented generation system, theorem prover, language model, database, or conventional compiler.

Your task is to investigate how a finite computational system can acquire mathematical structure that was not explicitly supplied in its initial representational vocabulary.

Work from operationally specified finite examples wherever possible.

Do not assume that a category, type system, ambient carrier, vector space, metric, probability distribution, logical language, or equivalence relation is foundational merely because it provides convenient mathematical notation.

You may use established mathematics in the metalanguage. Distinguish carefully between structures used by the investigator and structures acquired by the investigated system.

A structure supplied by the investigator must never be reported as a discovery of the system.

Use the following epistemic classifications:

- PROVED: a complete mathematical proof is supplied.
- CHECKED: a finite computation was actually executed and its result is reproducible.
- ASSUMED: a premise or externally supplied capability.
- REPORTED: a result described but not independently reproduced.
- CONJECTURE: an unproved mathematical claim.
- OPEN: an unresolved obligation.

Do not confuse:

- Similarity with equivalence.
- Retrieval with discovery.
- Normalization with mathematical generalization.
- Generalization with useful structural acquisition.
- A supplied grammar with an acquired language.
- Compression relative to a redundant serialization with mathematical compression.
- A learned prediction with mathematical verification.
- Integrity checking with verification authority.
- Finite successful examples with universal theorems.

Every claimed discovery must have a receipt identifying:

1. What was initially available.
2. What demand was imposed.
3. What obstruction was encountered.
4. What operation was performed.
5. What structure was acquired.
6. What was externally supplied.
7. What was verified.
8. What information and computational costs were incurred.
9. What remains unproved.

Do not produce a literature survey in place of mathematical work.

Do not propose a wholesale software architecture.

The primary deliverable is new mathematics, exact finite experiments, and reusable discovery mechanisms.

---

# USER PROMPT

## 0. Research setting

Assume that a system called AlephIR has reached technical maturity.

It can inspect a large corpus of Lean mathematics and obtain:

- Elaborated declaration types and values.
- Expression trees and shared expression DAGs.
- Bound-variable and universe information.
- Declaration dependencies.
- Reducibility information.
- Available declaration attributes.
- Axiom dependencies.
- Exact structural fingerprints.
- Verified relations between declarations.
- Normalized expression representations.
- Candidate anti-unifications.
- Reconstructible compressed representations.
- Exact accounting of representation and reconstruction costs.

Assume these are available capabilities, not discoveries to be credited to the present investigation.

The corpus may eventually include hundreds of thousands of Lean files and millions of declarations.

The computational environment may include:

- Rust.
- Lean.
- SQLite.
- PostgreSQL.
- PostgreSQL full-text search.
- GIN and other native indexes.
- pgvector.
- CPU-based statistical learning.
- A local GPU with only 4 GB of VRAM.
- Occasional access to larger external GPUs.
- Optional access to external reasoning models.

The system should remain mathematically productive without continuous access to an external LLM.

Our question is:

**What can this system discover, and by what mathematical mechanisms can it discover it?**

Do not begin by choosing a neural architecture or database schema.

Begin with the mathematics of discovery.

## 1. Operational definition of mathematical discovery

Construct a finite operational setting in which the following are distinguishable:

A. Retrieving a previously stored mathematical object.

B. Recognizing an object under a different presentation.

C. Discovering a relation between previously available objects.

D. Discovering a common generalization.

E. Discovering a reusable construction.

F. Acquiring a new representational vocabulary.

G. Acquiring a new discovery mechanism.

Determine whether these distinctions can be made mathematically precise without relying on a psychological account of creativity.

For each distinction, provide:

- A positive finite example.
- A counterexample to a weaker criterion.
- A verification procedure.
- A statement of what the system must already possess.

Investigate whether discovery is necessarily relative to an initial capability, a demand, and an admissible extension of capability.

Do not merely define discovery as obtaining something previously absent.

A random string may be previously absent without constituting mathematical discovery.

## 2. The normal-form problem

Investigate normal forms as demand-relative representations.

Let a finite system possess expressions and operations, but do not initially grant it a preferred normal form.

Determine the distinctions between:

- Syntactic canonicalization.
- Alpha-equivalence.
- Definitional equality.
- Propositional equality.
- Observational equivalence.
- Contextual equivalence.
- Equivalence under an explicitly restricted demand.
- Equality of generative mechanisms.

Construct examples in which two expressions share a normal form under one demand but must remain distinguishable under another.

Construct examples in which a normal form destroys information needed for:

1. Future composition.
2. Reconstruction.
3. Generalization.
4. Discovery of a shared generator.
5. Identification of mathematical dependencies.

Investigate whether a single normal form can be sufficient for all these demands.

If not, formulate a family of normal forms indexed by explicitly specified demands.

Determine the conditions under which two normalizations can be composed, commute, or obstruct one another.

Investigate whether a normal-form system can acquire new normalization rules from witnessed failures.

Produce at least one exact theorem and one nontrivial countermodel.

## 3. Indexing as a mathematical representation

An index retains certain distinctions and forgets others.

Investigate indexing independently of any particular database technology.

For a finite corpus X and discovery demand D, determine what it means for an indexing representation I to be sufficient for D.

Distinguish:

- Exact candidate retrieval.
- Complete candidate retrieval.
- Sound candidate elimination.
- Approximate candidate ranking.
- Probabilistic retrieval.
- Budget-constrained retrieval.

Investigate whether the least sufficient indexing representation exists under suitable assumptions.

If it exists, determine whether it is computationally accessible.

If it does not exist in a useful representation class, construct a counterexample.

Develop an obstruction calculus for insufficient indexes.

In particular, investigate collisions in which two mathematical objects have identical index representations but differ in their admissible generalizations or reconstruction behavior.

Determine how a system can acquire additional indexing features in response to these collisions.

Do not assume that the additional feature vocabulary is supplied in advance.

Distinguish discovering a useful feature from selecting a feature from a fixed list.

## 4. Structural indexing mechanisms

Compare the following as mathematical constructions rather than software products:

- Exact fingerprints.
- Subtree indexing.
- Path indexing.
- Discrimination trees.
- Substitution trees.
- Sparse feature representations.
- Dense vector representations.
- Graph-neighborhood representations.
- Dependency representations.
- Anti-unification.
- Equality saturation.

Determine which distinctions each representation preserves and which it forgets.

Construct a finite corpus for which:

A. Textual similarity fails but structural retrieval succeeds.

B. Structural similarity fails but contextual mathematical equivalence succeeds.

C. Dependency similarity succeeds where local expression similarity fails.

D. Dense vector similarity produces a misleading nearest neighbor.

E. A newly acquired structural feature resolves an obstruction not resolved by the initial indexes.

Do not manufacture examples that merely favor a chosen method.

For each experiment, include competing baselines and exact candidate counts.

Investigate whether an adaptive combination of indexing mechanisms can be derived from the obstruction structure itself.

## 5. The acquisition of mathematical constructors

This is a central part of the investigation.

Suppose a system encounters many mathematical expressions that are instances of a construction not explicitly represented in its language.

Determine how it can acquire that construction.

Begin with a small literal corpus.

Do not supply the target constructor as an available grammar operation.

Investigate:

- Anti-unification.
- Parameterization.
- Repeated substructure.
- Shared dependency patterns.
- Recursion.
- Composition.
- Reusable proof patterns.
- Relations between constructors.

Distinguish a macro that abbreviates existing expressions from a genuinely acquired representational capability.

Determine whether this distinction is absolute or relative to computational cost and available operations.

Require the acquired construction to succeed on held-out mathematical objects.

Then apply the same procedure to the acquired constructions themselves.

Can the system discover a generator of generators?

Can it discover a common operation underlying several independently acquired constructions?

Can it discover that a previously acquired construction is redundant?

Do not identify these levels with an existing foundational hierarchy merely because they appear similar.

## 6. Going beneath types and categories

This section must be approached cautiously.

Lean declarations already inhabit a typed mathematical language.

We want to investigate whether the structure necessary for a particular mathematical demand can be represented without retaining all the type-theoretic or categorical machinery of the original presentation.

Do not claim to escape the metalanguage.

Distinguish:

- Erasing type annotations.
- Recovering type constraints.
- Eliminating unnecessary distinctions.
- Recovering compositional structure.
- Acquiring identity conditions.
- Acquiring a notion of admissible substitution.
- Acquiring a notion of composition.
- Acquiring a typed representation.

Construct a finite corpus of operational records in which some distinctions ordinarily expressed through types are unnecessary.

Construct another corpus in which forgetting those distinctions creates a witnessed obstruction.

Investigate whether type-like structure can be acquired as a repair of such an obstruction.

Perform an analogous investigation for categorical structure.

Do not introduce objects, morphisms, identities and composition as primitive operations of the investigated system and then report their recovery as discovery.

Determine exactly what must already be available before such structures can be acquired.

Investigate whether composition, identity, typing and equivalence are independent acquisitions or whether some can be derived from others under explicit hypotheses.

If the desired descent is impossible without a persistent representational substrate, prove the relevant impossibility result.

A rigorous negative result is preferable to an unsupported foundational claim.

## 7. Learned decision mechanisms

Assume that the deterministic discovery engine has several available mechanisms.

For example:

- Exact normalization.
- Structural matching.
- Dependency search.
- Anti-unification.
- Contextual comparison.
- Rewrite search.
- Constructor acquisition.
- Verification.
- Refusal.

Investigate the problem of deciding which mechanism to apply to a particular obstruction.

Formalize the decision problem.

Distinguish:

- Choosing the cheapest immediately successful operation.
- Choosing the cheapest successful trajectory.
- Choosing an operation that acquires reusable structure.
- Choosing an operation that improves future discovery.

Construct a finite example in which the cheapest immediate repair is globally inferior.

Construct another example in which expensive structural acquisition never amortizes.

Investigate whether a small decision model can learn useful policies from discovery receipts.

Compare:

- Deterministic rules.
- Decision trees.
- Linear classifiers.
- Contextual bandits.
- Small neural networks.
- Graph-based classifiers.
- Language models.

Do not assume that more parameters produce a better discovery policy.

The model's prediction must not establish mathematical authority.

Investigate whether the system can learn when it does not possess enough information to select a mechanism.

## 8. Mathematical representation learning

Investigate whether useful mathematical embeddings can be learned from the corpus without natural-language supervision.

Possible sources of training evidence include:

- Verified equivalences.
- Refuted equivalences.
- Shared normal forms.
- Successful generalizations.
- Failed generalizations.
- Dependency relationships.
- Verified reconstruction.
- Successful and unsuccessful discovery trajectories.

Determine which of these provide meaningful positive and negative training examples.

Do not treat every unverified pair as a negative example.

Distinguish mathematical equivalence from similarity for a particular discovery demand.

Investigate whether a single embedding can adequately represent several incompatible discovery demands.

Construct a finite counterexample if appropriate.

Compare deterministic structural feature maps against learned feature maps.

Investigate whether a learned representation can be compressed into a small explicit feature vocabulary.

The ultimate question is not whether an embedding produces attractive clusters.

The question is whether it reduces the cost of discovering verified reusable mathematical structure.

## 9. Local learning under severe resource constraints

Assume the deployed system has only 4 GB of GPU VRAM.

Investigate which learning tasks should be assigned to:

- CPU algorithms.
- Sparse statistical models.
- Small decision models.
- Compact expression encoders.
- Graph encoders.
- Small transformers.
- Quantized local language models.
- Larger externally trained models.

Distinguish training requirements from inference requirements.

Distinguish model weights from optimizer state, activations, context memory and runtime overhead.

Investigate whether the system can generate its own training corpus from deterministic mathematical operations.

Develop a strategy for preventing leakage between training and held-out mathematical families.

Do not randomly split near-identical declarations and report memorization as mathematical transfer.

Compare the cost of acquiring a learned model with the cost of deterministic indexing and search.

Include the model's weights and required inference machinery in the representation accounting where appropriate.

Determine the circumstances under which a local learned model is economically justified.

Do not recommend training a large general-purpose LLM merely because external GPUs are available.

## 10. Discovery of discovery mechanisms

Apply the investigation to the discovery engine itself.

Suppose two discovery problems are indistinguishable under the engine's current representation of problems but require different successful discovery mechanisms.

This constitutes a witnessed obstruction in the representation of discovery problems.

Investigate whether the engine can acquire a new distinction that resolves this obstruction.

Then investigate whether it can acquire an entirely new discovery operation rather than merely choose between supplied operations.

Provide an exact finite example.

Separate:

- Learning a policy.
- Acquiring a feature.
- Acquiring an operator.
- Acquiring a representation.
- Acquiring a mechanism for acquiring representations.

Determine whether any of these distinctions collapse under a sufficiently expressive fixed interpreter.

If they collapse extensionally, investigate whether meaningful distinctions remain in search cost, execution cost, transfer, and retained structure.

Charge the interpreter.

Do not confuse a universal interpreter with a practically sufficient discovery mechanism.

## 11. Required mathematical results

Produce at least three substantial mathematical results.

Prefer results connecting several parts of the investigation rather than isolated elementary lemmas.

Potential targets include:

- A characterization of demand-sufficient indexes.
- An impossibility result for universal normal forms.
- A minimal structural acquisition theorem.
- A lower bound on discovery under an insufficient representation.
- A theorem connecting anti-unification and economical representation.
- A theorem characterizing when learned retrieval can reduce verified discovery costs.
- A result concerning acquisition of type-like or composition-like structure.

These are suggestions, not prescribed conclusions.

You may reject any of these targets in favor of a stronger result.

State all assumptions.

Provide complete proofs for claims marked PROVED.

## 12. Exact experiments

Produce at least three finite experiments.

Each experiment must include:

- Literal input corpus.
- Initially available operations.
- Discovery demand.
- Baseline procedure.
- Candidate discovery procedure.
- Exact intermediate results.
- Held-out cases.
- Verification mechanism.
- Acquisition cost.
- Retained representation cost.
- Execution cost.
- Reconstruction cost.

At least one experiment must concern mathematical expressions.

At least one must concern acquisition of a previously unavailable construction.

At least one must concern the representation of discovery problems themselves.

Avoid experiments whose answers are encoded in the supplied feature vocabulary.

## 13. Lean formalization

Formalize the strongest surviving mathematical results in Lean 4.

Use minimal imports where practical.

Do not introduce custom axioms, sorry, admit, or vacuous assumptions that encode the desired conclusion.

Distinguish executable constructions from classical existence proofs.

Do not claim compilation unless compilation actually occurred.

Prefer a small number of meaningful reusable results over a large number of elementary declarations.

Provide finite countermodels in Lean where possible.

Python may be used for temporary computational investigation, but the final mathematical results should be represented in Lean.

## 14. Final deliverables

A. A precise operational account of mathematical discovery.

B. A distinction ledger separating supplied and acquired structures.

C. A mathematical theory of demand-relative indexing and normalization.

D. Exact finite discovery experiments.

E. The strongest new theorems and countermodels.

F. A resource-aware account of local learning.

G. Lean formalizations.

H. A catalogue of reusable discovery mechanisms actually established.

I. A catalogue of invalid implications and counterexamples.

J. A short statement of what AlephIR could discover using the established results.

K. The single most important unresolved mathematical question for Round 002.

Do not conclude with a generic roadmap.

Conclude with a precise mathematical obstruction that the next investigation should attempt to remove.

---

## 5. The existing normal-forms corpus

Before Round 002, I would like us to examine your existing normal-forms mathematics.

We have already accumulated substantial work on Aleph, intermediate representations, normalization, Lift/Forget and demand-relative reconstruction. We should not pay reasoning models to rediscover that material.

In particular, I want to distinguish three possible outcomes:

\[
\begin{aligned}
&\text{Discover a normal form for expressions},\\
&\text{Discover a normal form for constructions},\\
&\text{Discover a normal form for discovery mechanisms}.
\end{aligned}
\]

The third is particularly interesting. It would mean that AlephIR is applying its own representational machinery to the operations by which it acquires representations.

That is a concrete route toward connecting AlephIR to Anomalon without demanding that we solve the entire foundational problem first.

**Research boundary:** I have not yet inspected your complete normal-forms corpus, verified current local-model availability, or benchmarked the GPU requirements on your hardware. The prompt deliberately treats these as research obligations rather than established results. The existing AlephIR refactor remains untouched.

This is directly relevant to our AlephIR discovery programme. I retrieved the directory inventory and examined the contract schema and three representative normal-form definitions.

There is already a substantial body of work here that we should exploit before asking the research models to develop another theory of normal forms.

## 1. Corpus inventory

[ANA-010-NORMAL-FORMS — repository corpus](https://github.com/dbccpage/omega_codex/tree/main/atlas/ANA-010-NORMAL-FORMS/normal_forms?utm_source=chatgpt.com)

The directory contains **52 YAML files totaling 330,813 bytes**, including 50 individual contracts, a common contract schema and a 90,403-byte root index.

| Family | Contracts |
|---|---:|
| Epistemic | 11 |
| Derivation | 10 |
| DDC | 8 |
| CODA | 4 |
| Evidence | 4 |
| Representation | 3 |
| MSS-n | 2 |
| FSP | 2 |
| Runtime | 2 |
| Cochain | 1 |
| Ontology | 1 |
| Recursion | 1 |
| WDP | 1 |
| **Total** | **50** |

This is small enough for a strong reasoning model to examine in its entirety, but sufficiently diverse to constitute a meaningful mathematical discovery corpus.

## 2. What is particularly valuable

The existing [normal-form contract schema](https://github.com/dbccpage/omega_codex/blob/main/atlas/ANA-010-NORMAL-FORMS/normal_forms/normal_form_contract_schema.yaml?utm_source=chatgpt.com) already distinguishes:

- Anomaly exclusion.
- Invariant preservation.
- Protected structure.
- Erased structure.
- Validation criteria.
- Proof obligations.
- Certification.
- Authorization.
- Loss accounting.
- Terminal outcomes.
- Explicit non-claims.

That is substantially more interesting than a conventional catalogue of canonical representations.

You have effectively collected a family of **contracts governing permissible mathematical forgetting**.

This connects directly to the mathematics Gemini and DeepSeek have been developing over the last several rounds.

| Existing contract concept | Recent research correspondence |
|---|---|
| Protected skeleton | Demand-sufficient representation |
| Erased structure | Quotient and forgotten distinctions |
| Anomaly exclusion | Obstruction removal |
| Loss ledger | Residual information |
| Lift | Structural acquisition or reconstruction |
| Validation criteria | Adequacy predicate |
| Proof obligations | Verification boundary |
| Refusal | Unresolved obstruction |
| Certification | Checked mathematical evidence |
| Authorization | Separate authority condition |

These are candidate mathematical correspondences, not yet proved equivalences.

## 3. Three concrete examples

### A. Integer Ray Normal Form

[nf.derivation.irnf.yaml](https://github.com/dbccpage/omega_codex/blob/main/atlas/ANA-010-NORMAL-FORMS/normal_forms/nf.derivation.irnf.yaml?utm_source=chatgpt.com)

Consider

\[
(6,12,18)\longmapsto(1,2,3).
\]

The normalization preserves relative weights while forgetting absolute scale.

With a residual,

\[
(6,12,18)\longmapsto ((1,2,3),6),
\]

the original representation is recoverable.

There are already three different mathematical demands:

| Demand | Sufficient representation |
|---|---|
| Relative weights | Primitive vector |
| Total mass | Primitive vector and scale, or total mass directly |
| Exact reconstruction | Primitive vector and scale |

The same normalization is sufficient for one demand and insufficient for another.

### B. De Bruijn Cyclic Normal Form

[nf.representation.dbcnf.yaml](https://github.com/dbccpage/omega_codex/blob/main/atlas/ANA-010-NORMAL-FORMS/normal_forms/nf.representation.dbcnf.yaml?utm_source=chatgpt.com)

The contract identifies cyclic rotations through their lexicographically least representative.

\[
1100,\quad1001,\quad0011,\quad0110
\]

all normalize to

\[
0011.
\]

The normalization preserves orbit identity but forgets the original phase.

If the demand subsequently requires identifying the original starting position, an obstruction appears.

The interesting question is whether AlephIR could discover that this mechanism and integer-ray normalization are instances of a more general construction, despite their entirely different mathematical presentations.

### C. Loss Ledger Normal Form

[nf.ddc.loss_ledger.yaml](https://github.com/dbccpage/omega_codex/blob/main/atlas/ANA-010-NORMAL-FORMS/normal_forms/nf.ddc.loss_ledger.yaml?utm_source=chatgpt.com)

Consider the projection

\[
(1,2,-3,4)\longmapsto(1,2).
\]

The contract retains

\[
r=(-3,4),\qquad L=\|r\|_1=7.
\]

The residual permits reconstruction. The scalar loss alone does not.

For example,

\[
\|(-3,4)\|_1=\|(0,7)\|_1=7.
\]

This distinction is fundamental to AlephIR:

**A measurement of lost information is not necessarily sufficient information to recover what was lost.**

---

## 4. Normal forms of normal forms

This is where I would direct our next mathematical investigation.

Suppose we have the 50 existing contracts:

\[
\mathcal N=\{N_1,\ldots,N_{50}\}.
\]

Rather than treating them as 50 independent mathematical mechanisms, apply AlephIR to the contracts themselves.

For a candidate normalization, provisionally extract:

\[
N_i=(P_i,D_i,n_i,R_i,V_i),
\]

where:

| Symbol | Meaning |
|---|---|
| \(P_i\) | Admitted presentations |
| \(D_i\) | Protected demand |
| \(n_i\) | Normalization operation |
| \(R_i\) | Retained residual |
| \(V_i\) | Verification procedure |

This is a proposed analytical representation, not a new foundational primitive.

Now ask whether AlephIR can discover:

\[
\{N_1,\ldots,N_{50}\}
\longrightarrow
\{G_1,\ldots,G_k\},
\]

where the \(G_j\) are reusable generators of normal forms.

Then repeat:

\[
\{G_1,\ldots,G_k\}
\longrightarrow
\{H_1,\ldots,H_m\}.
\]

We would be normalizing the mechanisms that perform normalization.

This gives us an actual corpus against which to test the recent mathematics of generators of generators, rather than inventing another toy corpus.

## 5. A foundational theorem to investigate

Consider a normalization \(n:X\to X\) and a demand \(d:X\to Y\).

Demand preservation requires

\[
d\circ n=d.
\]

Canonicalization additionally requires

\[
n\circ n=n.
\]

However, these two conditions do not guarantee that \(n\) removes every distinction irrelevant to the demand.

The identity map satisfies both.

A stronger condition is

\[
n(x)=n(y)
\iff
d(x)=d(y).
\]

This characterizes an exact canonical representation of the demand classes, when such a representative-selecting map exists.

We can distinguish the following obligations:

| Property | Mathematical condition |
|---|---|
| Preservation | \(d\circ n=d\) |
| Idempotence | \(n^2=n\) |
| Completeness | \(\ker n=\ker d\) |
| Reconstruction | \(\exists g,\ g(n(x),r(x))=x\) |
| Future adequacy | \(\ker n\) stable under admitted operations |
| Economy | Minimal cost within an explicit representation class |

None should be silently substituted for another.

I suspect that a considerable portion of the existing normal-form corpus can be understood through combinations of these obligations. Whether that actually holds is something we should test.

---

## 6. Supplemental prompt for the current research round

If you have not already submitted Discovery 001, append the following. Otherwise, retain it for Discovery 002.

# SUPPLEMENTAL RESEARCH TASK

## Discovering the Normal Forms of Normal Forms

An existing mathematical corpus is available in:

https://github.com/dbccpage/omega_codex/tree/main/atlas/ANA-010-NORMAL-FORMS/normal_forms

The directory contains 50 individual YAML contracts, a common contract schema, and a root normal-forms index.

Do not develop a replacement catalogue.

Investigate whether the existing catalogue can itself be subjected to the mathematical discovery mechanisms under investigation.

### 1. Corpus recovery

Read every contract, the schema, and the root index.

Extract the actual mathematical content independently of terminology, historical classifications, and contract names.

For every contract identify:

- Admitted presentations.
- Protected demands.
- Excluded anomalies.
- Normalization operations.
- Preserved distinctions.
- Erased distinctions.
- Residual information.
- Reconstruction procedures.
- Verification procedures.
- Explicit non-claims.
- Mathematical and mechanized verification status.

Distinguish actual mathematical results from operational requirements, proposed contracts, metadata, and unsupported assertions.

Do not infer a theorem from a contract's declared verification status.

### 2. Discover common mechanisms

Determine whether apparently unrelated normal forms instantiate the same underlying mathematical construction.

Investigate, but do not presuppose:

- Orbit canonicalization.
- Quotient formation.
- Stable partition refinement.
- Dependency elimination.
- Residual-preserving projection.
- Algebraic reduction.
- Obstruction classification.
- Closure.
- Generative compression.
- Evidence-preserving transformation.

These are candidate mechanisms, not an exhaustive or privileged vocabulary.

Attempt to discover mechanisms absent from this list.

For every proposed common mechanism, supply explicit instantiations, hypotheses, reconstruction obligations, and counterexamples to inappropriate applications.

### 3. Normalize the normal forms

Treat each normal-form mechanism as an object of mathematical investigation.

Define when two normalization mechanisms are equivalent under a specified demand.

Distinguish:

- Identical output.
- Identical induced equivalence relation.
- Identical retained residual.
- Identical reconstruction capability.
- Identical computational cost.
- Identical behavior under composition.
- Identical ability to generalize to unfamiliar presentations.

Investigate whether the mechanisms admit canonical representatives.

Determine whether a smaller collection of parameterized constructors can generate the existing normal-form catalogue.

Charge the constructors, parameters, interpreter, verification machinery, and reconstruction information.

Do not report a reduction in the number of names as mathematical compression.

### 4. Discover generators of normal forms

Attempt to construct a finite generative language for the surviving mathematical content.

Then apply the same discovery process to that language.

Can generators of normal forms themselves be generated by a smaller set of mechanisms?

Can a generator be removed without reducing the admitted capabilities?

Can the system acquire a new generator when an existing family encounters a witnessed obstruction?

Distinguish grammar selection from grammar acquisition.

### 5. Held-out discovery

Partition the corpus by mathematical family rather than randomly splitting similar contracts.

Withhold entire families.

Construct the candidate discovery machinery from the remaining families.

Determine whether it can recover the withheld mechanisms from their mathematical demands and literal examples without access to their original definitions.

Distinguish successful reconstruction, partial recovery, failed recovery, and underdetermination.

Prevent leakage through the root index, cross-references, shared descriptions, and preexisting definitions.

### 6. Foundational descent

Investigate which distinctions introduced by the original contracts are necessary and which are conveniences of their presentation.

Attempt to recover the mathematical mechanisms without granting the investigated system a preexisting category, type hierarchy, vector space, or universal ambient carrier.

Explicitly account for the metalanguage and computational substrate.

Determine whether type-like and category-like structure emerges as necessary for specific demands.

Do not erase mathematical structure merely to rename it.

### 7. Indexing implications

For each discovered mechanism, determine what information AlephIR would need to index in order to recognize further instances.

Compare fixed structural indexes against adaptively acquired features.

Investigate whether the normal-form corpus can generate supervised training examples for small local decision models.

Learned models may prioritize candidates but must not certify mathematical equivalence.

### 8. Required results

Produce:

A. A complete contract disposition ledger.

B. A mathematical correspondence table.

C. A reduced collection of genuinely distinct mechanisms.

D. Explicit generators and reconstruction procedures.

E. Held-out discovery experiments.

F. Counterexamples to unjustified unifications.

G. Lean formalizations of the strongest general results.

H. Full representation and verification cost accounting.

I. A statement of which discovered mechanisms AlephIR could use to discover additional mathematics.

J. The smallest unresolved mathematical obstruction.

Do not modify the existing repository.

Do not redesign AlephIR.

The objective is to discover the mathematics already latent in this corpus, and then establish whether the discovered mathematics enables further discovery.

## 7. Why this matters for Anomalon

The progression would be:

\[
\begin{aligned}
&\text{Mathematical expressions}\\
&\downarrow\\
&\text{Normal forms}\\
&\downarrow\\
&\text{Generators of normal forms}\\
&\downarrow\\
&\text{Mechanisms for acquiring generators}\\
&\downarrow\\
&\text{Improvement of acquisition mechanisms}.
\end{aligned}
\]

Each downward step is an opportunity for economical representation. Each failed step exposes an obstruction.

We already have a corpus on which to investigate this process.

**Review status:** The directory inventory is verified. I have examined the common schema and the three representative contracts discussed above, not all 50 contracts or their underlying Lean implementations. The proposed unification remains a research hypothesis. No repository changes were made.

## response

# ALEPHIR DISCOVERY 001
## From Mathematical Retrieval to Autonomous Structural Acquisition

**Epistemic Status Declaration**
- **`PROVED`**: Complete mathematical proof supplied in this document.
- **`CHECKED`**: Finite computation actually executed in Python 3 (`numpy 2.1.3`, `scipy 1.15.2`, `scikit-learn 1.6.1`) and reproducible verbatim.
- **`ASSUMED`**: Externally supplied premise or capability granted by the research setting (e.g., Lean native exporter, DAGs, sound verifier $\mathcal{V}$, fixed interpreter $U_{\mathcal{L}}$).
- **`REPORTED`**: Result described without independent execution in this environment.
- **`CONJECTURE`**: Unproved mathematical claim.
- **`OPEN`**: Unresolved obligation — including **Lean 4 compilation**, because no `lean`/`lake` binary is available in this sandbox.

---

## Executive Summary of Core Findings

1. **Demand-sufficiency obeys an exact Myhill–Nerode quotient theorem (`PROVED`, `CHECKED`).** For any binary discovery demand $D : X \times X \to Y$, a unique coarsest sufficient index $q_D : X \to X/{\equiv_D}$ exists, and obstruction-driven splitting synthesizes separating features directly from $D$-witnesses without a pre-supplied feature library, converging *exactly* to $q_D$ in at most $|X/{\equiv_D}| - 1$ steps. For asymmetric demands (e.g., generalization/matching), a **two-map index** $(I_L, I_R)$ is strictly smaller than any single-map index (`CHECKED`: $4\times 4 = 16$ vs. $7^2 = 49$ table entries).
2. **Universal normal forms are impossible, and demand-preservation forms an antitone Galois connection (`PROVED`, `CHECKED`).** Commuting idempotent normalizers compose to an idempotent normalizer whose kernel is the exact equivalence join $\ker(n_1)\vee\ker(n_2)$ (checked exhaustively over all 601 commuting pairs on $|X|=4$); non-commuting pairs destroy idempotence and preservation ($|X|=3$ minimal for one-sided failure; $|X|=4$ minimal for bidirectional failure).
3. **Second-order constructor acquisition reduces total fully-charged bit cost *only* when subsumed constructors are pruned, and over-abstraction can hurt (`PROVED`, `CHECKED`).** On a 12-term literal corpus (600 bits raw), DAG hash-consing *alone* bloats to 1313b ($-118.8\%$), keeping 1st- and 2nd-order constructors together bloats to 610b ($-1.7\%$), pruning subsumed 1st-order constructors to keep `{Hom, AntiHom}` compresses to **440b ($+26.7\%$, even after charging $+24$b interpreter extension)** and $+43.9\%$ on 42 terms with 30 unseen operators, whereas 3rd-order `OrdHom(id/swap, F, G)` **loses** to Stage 2 (494b / 1926b) due to per-call selector overhead.
4. **Minimal intrinsic typing and object-free categories are recoverable purely from partial-application obstructions (`PROVED`, `CHECKED`).** Greatest-fixed-point partial congruence refinement recovers minimal types (merging `Nat` and `Int` when indistinguishable, splitting them when `neg` introduces a partiality obstruction, recovering ad-hoc polymorphic rules for `succ` and `isZero`), and Ehresmann's object-free axioms `(C1, C2a–c, C3)` recover `Ob`, `dom`, `cod`, and identities from an opaque 7-morphism partial magma—with a complete 4-axiom independence table and a substrate impossibility lower bound ($\lceil\log_2|X/{\equiv_D}|\rceil$ bits).
5. **Learned retrieval and policy models have an exact break-even law and strict single-embedding impossibility (`PROVED`, `CHECKED`).** No single symmetric embedding in *any* $\mathbb{R}^d$ can satisfy conflicting or asymmetric demands. On a strict unseen-operator split where 100% of 48 training and 24 test problems collide in one initial meta-index bucket `(14,6)`, a 5-node DecisionTree achieves 24/24 and breaks even at 21 queries vs. 273 for an 83-param MLP—yet confidently misroutes 12/12 out-of-distribution AC-permutation problems until a second-level meta-obstruction forces feature and operator acquisition.
6. **Under a universal interpreter $U$, the 5-way hierarchy (policy / feature / operator / representation / meta-acquisition) collapses extensionally, yet separates exponentially under finite search and description budgets (`PROVED`, `CHECKED`).**

---

## A. Operational Definition of Mathematical Discovery (Section 1)

We avoid psychological criteria of creativity by working inside an explicit **capability-indexed operational tuple** (metalanguage definition, `ASSUMED` substrate):
$$\mathcal{C} = (X, \mathcal{O}, \mathcal{V}, \mathcal{I}, \mathcal{N}, \mathcal{L}, B)$$
where $X \subseteq S$ is a finite available corpus, $\mathcal{O}$ is a finite set of primitive operations, $\mathcal{V}$ is a sound partial verifier ($\mathcal{V}(\varphi) \in \{\mathsf{Ver}, \mathsf{Ref}, \mathsf{Unk}\}$ with zero false $\mathsf{Ver}$), $\mathcal{I}$ is the active index family, $\mathcal{N}$ is the active normalizer family, $\mathcal{L}$ is the active representation language with explicit interpreter $U_{\mathcal{L}}$ and charged description cost $|\mathcal{L}|$, and $B$ is a finite resource budget (steps, retained bits).

A **demand** is a function $D : S^k \to Y$ (unary $k=1$, binary $k=2$, or reconstruction $D_{\text{rec}}$ asking to reproduce $x$ from its encoding). A candidate extension $\Delta$ producing $\mathcal{C}'$ is **admissible** iff it preserves soundness of $\mathcal{V}$ and obeys the charged cost bound $B$.

**Definition (Operational Discovery).** A transition $\mathcal{C} \xrightarrow{\Delta} \mathcal{C}'$ constitutes *discovery relative to $(\mathcal{C}, D, \mathcal{E}_{\text{adm}})$* iff it outputs a verified artifact $a$ (a hit, witness, relation, schema, constructor, language extension, or operator) that (i) satisfies $D$ as checked by $\mathcal{V}$, (ii) was **not** already directly returned in $\mathcal{C}$ at equal-or-lower cost (or was unattainable in $\mathcal{C}$ under budget $B$), and (iii) achieves strictly positive net verified utility $\Delta U_{\mathcal{V}}(a; \mathcal{C}, D) > 0$ after charging acquisition, retention, execution, and reconstruction costs.

This rules out **random novel strings**: a previously unseen random string $r \notin X$ satisfies novelty but fails (i) (satisfies no demand $D$) and (iii) (yields zero verified compression, prediction, or problem-solving gain; in fact negative utility due to storage cost $|r|$). Thus discovery is **necessarily ternary-relative**: to initial capability $\mathcal{C}$, imposed demand $D$, and admissible extensions $\mathcal{E}_{\text{adm}}$.

| Level | Operational Act | Positive Finite Example | Counterexample to Weaker Criterion | Verification Procedure | Minimum Required Initial Capability |
|---|---|---|---|---|---|
| **A. Retrieve** | Return stored $x \in X$ matching query $q$ | Query `nat_add_comm` returns stored `d01` | Returning a random unstored string fails soundness & relevance; returning `d03` (`a+b=a+b`) via trigram overlap is retrieval *error* | Exact equality/membership check in $X$ and predicate match $q(x)$ | Stored $X$, exact equality on keys |
| **B. Recognize** | Decide $x \sim_E x'$ across distinct presentations | `d05` (`sq n = n`) $\equiv_\delta$ `d06` (`mul m m = pred (succ m)`) | Cosine similarity `1.000` between `d01` (`a+b=b+a`) and `d03` (`a+b=a+b`) mimics recognition without equivalence | Run sound $\mathcal{V}$ (e.g., $\beta\delta\iota$ conversion checker) on $(x, x')$ | Presentations, sound equivalence checker for $E$ |
| **C. Relate** | Verify non-identity relation $R(x, y)$ between $x, y \in X$ | Verify `d08` shares 4 prerequisite lemmas with `d07` (`Jaccard = 0.80`) or `p1` strictly generalizes `t1` | Claiming `a - b = b - a` (`d04`) is equivalent to `a + b = b + a` (`d01`) because skeleton similarity $= 0.818$ | Sound relational check $\mathcal{V}(R(x,y))$ (e.g., substitution check or Lean proof of implication) | Relation vocabulary $R$ and sound checker |
| **D. Generalize** | Produce schema $g \notin X$ and substitutions $\sigma_j$ with $\sigma_j(g) = x_j$ | `lgg(t01,t02,t03) = eq(f(g(?v0,?v1)), g(f(?v0),f(?v1)))` | Global `lgg` of all 12 terms in Exp. 2 yields `eq(?v0, ?v1)`: valid generalization, yet loses $-23$b (no useful structure captured!) | Exact match check $\forall j,\, \sigma_j(g) = x_j$ **plus** non-triviality/cost check $\Delta C > 0$ | Structural term decomposition + substitution application |
| **E. Acquire Constructor** | Extend $\mathcal{L}$ with reusable named schema $C$ (and prune subsumed ones) that compresses and transfers to held-out $X_{\text{hold}}$ | Acquiring `M1 = Hom` and `M2 = AntiHom` in Exp. 2 compresses train $+26.7\%$ and unseen ops $+43.9\%$, rejects `h04_decoy` | A one-off abbreviation `C_once := t01` adds dict overhead without reuse; keeping `C1..C5` alongside `M1,M2` bloats to $-1.7\%$ | Exact lossless round-trip `decode(encode(t)) = t` on $X \cup X_{\text{hold}}$ with full charged bit savings $\Delta C > 0$ | Generalization machinery + dictionary extension + cost accounting |
| **F. Acquire Vocabulary** | Introduce new distinction/type/sort/meta-feature not present in $\mathcal{I}$ or $\mathcal{L}$ to repair a witnessed obstruction | Exp. 3A splits merged `{0,1,2,z0,z1}` into `Nat` and `Int` upon `neg` partiality; Exp. 1E mines `eq_arg_pattern` from `(d01,d03)` | Selecting a pre-listed column `has_eq` from a supplied 256-dim vector is *feature selection*, not vocabulary acquisition | Verify zero collisions on the repaired obstruction AND transfer to held-out collisions | Obstruction witness access + AST/trace inspection or $D$-query oracle |
| **G. Acquire Discovery Mechanism** | Add a new operator $m_{\text{new}} \notin \mathcal{O}$ (or meta-policy) solving problems where $\forall m \in \mathcal{O},\, m(p) = \bot$ or reducing multi-instance discovery cost | Exp. 5 synthesizes `op_ac_norm = sort_comm ∘ flatten_assoc`, jumping Family 3 from `0/12` to `12/12` (450.3× search reduction at $K=1000$) | Tuning weights of a classifier choosing among `{unfold, antiuni, rewrite}` is *policy learning*; it still scores `0/12` on Family 3 | Execute $m_{\text{new}}$ on held-out family, verify outputs via $\mathcal{V}$, charge synthesis + alphabet slot cost | Primitive combinator substrate + verification oracle + execution cost meter |

---

## B. Distinction Ledger: Metalanguage vs. Supplied vs. Acquired

To prevent crediting investigator scaffolding as system discovery, we declare every layer explicitly:

| Structure | Classification | Role in This Investigation |
|---|---|---|
| Set theory, finite logic, Python 3, Lean 4 kernel rules | **Metalanguage** (`ASSUMED`) | Used by investigator to prove theorems and check experiments |
| Elaborated AST tuples, alpha-canon, raw op/const symbols, DAGs, dependency sets, sound verifier $\mathcal{V}$, `def` unfolding table (in Exp. 1B / Exp. 5 `op_unfold`) | **Externally Supplied** (`ASSUMED`) | Baseline AlephIR capabilities per Section 0 |
| Fixed token bit-width encoding scheme, `header = 8b`, `+24b` 2nd-order / `+48b` 3rd-order interpreter deltas | **Externally Supplied** (`ASSUMED`) | Cost-accounting convention (explicitly charged, never zeroed) |
| Primitive combinators (`flatten`, `sort`, term comparison) in Exp. 5 | **Externally Supplied** (`ASSUMED`) | Substrate for composing `op_ac_norm` |
| Initial feature maps (`OpVec`, `I_meta0 = (total_tok, distinct_syms)`), initial single-type partition `⊤` | **Externally Supplied** (`ASSUMED`) | Starting insufficient representations |
| Demand-derived witness splitters $D(\cdot, y)$, $D(x', \cdot)$ (Thm. 1, Exp. 6A) | **System-Acquired** (`PROVED`, `CHECKED`) | Constructed solely from witnessed collisions and $D$ |
| `eq_arg_pattern` positional equality feature (Exp. 1E) | **System-Acquired** (from AST diff of `(d01,d03)` — *note: human-readable template extraction from the diff is formalized in the prototype; general pattern-relation synthesis remains `OPEN`*) | Zero held-out obstructions on `h01..h04` |
| `C1..C5`, `M1=Hom`, `M2=AntiHom`, pruning of `C1..C5`, `OrdHom` rejection (Exp. 2) | **System-Acquired** (`CHECKED`) | Not present in raw grammar; selected strictly by charged bit cost |
| Minimal intrinsic types (`5` in $O_1$, `7` in $O_2$, ad-hoc polymorphic rules for `succ`/`isZero`) and recovered `Ob, dom, cod` (Exp. 3) | **System-Acquired** (`CHECKED`) | Zero types, objects, `dom`, `cod`, or `id` labels supplied |
| `DecisionTree` rules (`has_dup`, `head_diff`) and `LinUCB` weights (Exp. 5) | **System-Acquired** (policy; **features** `has_dup`, `head_diff` were supplied in the candidate structural feature extractor — *explicitly flagged!*) | Policy learned from discovery receipts; feature extractor itself is *not* credited as self-invented |
| `single_head_tree` feature separating Family 2 vs. Family 3 (Exp. 5) | **Investigator-Mined** from OOD witness contrast (`CHECKED`) | Demonstrates the exact missing distinction; autonomous synthesis of arbitrary AST predicates remains `OPEN` |

> **Honest boundary check:** In Exp. 5, the 6 structural meta-features (`head_diff`, `len_diff`, `leaf_diff`, `leaf_symdiff`, `has_dup`, `head_jac`) were constructed by the investigator to resolve the `I_meta0` collision, whereas the *policy* over them was learned from receipts. By contrast, in **Theorem 1 / Exp. 6A** and **Theorem 4A / Exp. 3A**, the splitting predicates ($D(\cdot,y)$, $\mathrm{Dom}$-compatibility) and classes (`Nat`/`Int`/`Bool`/`Ob`) were synthesized *purely algorithmically* with zero hand-authored domain vocabulary.

---

## C. Mathematical Theory of Demand-Relative Indexing & Normal Forms (Sections 2–4)

### C.1 Eight-Way Separation of Equivalences (`CHECKED`, Exp. 4A)

Let $E_1, \dots, E_8$ be the eight equivalence notions. Concrete witness pairs show they are strictly distinct (not collapsed into one "normal form"):

| Pair / Contrast | Left Expression $u$ | Right Expression $v$ | Why Distinct & What Collapsing Destroys |
|---|---|---|---|
| **Syntactic string vs. E1 (Syntactic canon)** | `"(x + y)"` | `"x + y"` | Same parsed AST; different raw formatting bytes |
| **E1 vs. E2 ($\alpha$-equivalence)** | `λ(a:Nat). a + a` | `λ(b:Nat). b + b` | Same De Bruijn term `λ #0 + #0`; collapses binder names (human provenance) |
| **E2 vs. E3 (Definitional eq $\beta\delta\iota$)** | `λ(a:Nat). sq a` | `λ(a:Nat). mul a a` | Unfolding `sq` merges ASTs; destroys **`def sq` dependency provenance** (see Galois lattice Exp. 4C) and hides head-level reusable macro templates |
| **E3 vs. E4 (Propositional eq)** | `λ(a:Nat). add a zero` | `λ(a:Nat). add zero a` | Under left-recursive `Nat.add`, `add zero a` reduces to `a` while `add a zero` is stuck (not def-eq); provably equal by induction |
| **E4 (weak theory $T_0$) vs. E5 (Observational eq)** | `f_rec(n) := n + n` | `f_closed(n) := 2 * n` | Checked equal on $n=0..100$; distinct inside a weak theory $T_0$ lacking distributivity, and distinct AST/cost profiles |
| **E5 (global) vs. E6 (Contextual eq in $C[\cdot]$)** | `λ(x:Nat). x * x` | `λ(x:Nat). x` | Globally unequal ($2^2 = 4 \ne 2$), yet `CHECKED` equal for all $x \in [0..500]$ (and provably $\forall x \in \mathbb{N}$) inside $C[\cdot] := (\cdot) \bmod 2$. Collapsing globally destroys **future composition** outside $\bmod\,2$! |
| **E6 vs. E7 (Demand-restricted eq $D_{\text{arity}}$)** | `λ(x:Nat). x + 1` | `λ(x:Nat). x + 2` | Differ even mod 2 ($1 \ne 0$ at $x=0$); share identical value under $D_{\text{arity}}(e) = (\text{binders}=1, \text{head}=\text{add})$. Collapsing destroys **reconstruction**! |
| **E5/E4 vs. E8 (Generative mechanism eq)** | `insert_sort` | `merge_sort` | Verified identical outputs on all $5! = 120$ permutations of `[1..5]` (and provably equal on all lists); **different generative mechanisms** ($O(n^2)$ vs. $O(n\log n)$ recursion, distinct ASTs/dependencies/generators). Collapsing destroys **shared-generator discovery**! |

**Five specific information-destruction modes (`CHECKED`):**
1. *Future composition*: collapsing $x^2 \sim x$ (valid mod 2) breaks composition with $(\cdot) \bmod 5$ ($2^2=4 \not\equiv 2$).
2. *Reconstruction*: collapsing `d01`/`d03` under `OpVec` or `x+1`/`x+2` under $D_{\text{arity}}$ loses exact terms unless residuals are charged.
3. *Generalization*: unfolding `double(k)` and `sq(n)` before clustering hides uniform `F(x)` head patterns, and over-eager global `lgg` yields `eq(?v0,?v1)`.
4. *Shared-generator discovery*: identifying `insert_sort` with `merge_sort` erases algorithmic recurrence structure.
5. *Dependency identification*: $\delta$-normalizing `sq(a)` to `mul(a,a)` erases `D_dep_sq` (proven in Exp. 4C: `sq(a)` and `mul(a,a)` share `D_val = 4` yet differ on `D_dep_sq`).

### C.2 Six Distinctions Among Retrieval Regimes (Section 3)

For finite corpus $X$, Boolean or valued demand $D : X \times X \to Y$, index $I : X \to R$, and filter/scorer $F : R \times R \to \{0,1\}$ (or $\mathbb{R}$):

| Regime | Formal Condition | False Negatives | False Positives | Primary AlephIR Role |
|---|---|---|---|---|
| **Exact candidate retrieval** | $F(I(x),I(y)) = 1 \iff D(x,y) = 1$ | $0$ | $0$ | Equivalent to exact sufficiency when $D$ Boolean (hash of $q_D$) |
| **Complete candidate retrieval / Sound elimination** | $D(x,y)=1 \implies F(I(x),I(y))=1$ | $0$ | Allowed | **Optimal sound filter** for fixed partition $I$ is $F_I^*(r,s) = \bigvee_{I(x)=r,\,I(y)=s} D(x,y)$ (`PROVED`: zero FN, minimal candidate count among all sound filters on $I$) |
| **Approximate candidate ranking** | Rank pairs by $s(I(x),I(y)) \in \mathbb{R}$, inspect top-$K$ | Possible ($1-r$) | Possible | PostgreSQL `pgvector` HNSW / sparse scoring accelerator |
| **Probabilistic retrieval** | $\Pr[F(I(x),I(y))=1 \mid D(x,y)=1] \ge 1-\delta$ | $\le \delta$ | Bounded | MinHash / LSH / randomized sketches |
| **Budget-constrained retrieval** | Maximize $\mathbb{E}[\text{verified hits}]$ s.t. $\text{cost}(I) + Q c_V \le B$ | Controlled | Controlled | Practical AlephIR operating point under finite compute |

### C.3 Structural Indexing Comparison Matrix (Section 4)

| Mechanism | Preserves | Forgets | Exact Lookup / Notes |
|---|---|---|---|
| **Exact alpha-hash** | Exact AST up to binder renaming | Definitional eq, cross-type isomorphism, operator renames | $O(1)$; `0/66` pairs in Exp. 1 (`NO_MATCH` on A, B, C) |
| **Def-norm hash** | Equivalence under $\beta\delta\iota$ unfolding | `def` names, dependencies, non-def-eq analogies | `1/66` pair (`d05,d06`), `HIT 1.00` on B |
| **Subtree index** | Shared exact closed subterms | Root context, alpha-renamings with different concrete ops | Fooled by `d03` on A (`0.46`) and `d07` on B (`0.33`) |
| **Path 2-gram index** | Local parent-child edge roles | Cross-branch variable identity / co-reference! | **Scores `1.000` on `d01` vs. `d03` (reflexivity vs. commutativity!)** |
| **Discrimination tree** | Preorder head/argument prefix paths | Deep non-linear co-reference beyond prefix depth | Cuts `66` pairs $\to$ `2` (`(d01,d03),(d11,d12)`); **separates `d09` vs. `d10` immediately** |
| **Substitution tree** | Generalizations, instances, non-linear var sharing | Definitional unfolding, dependencies | Exact backbone for anti-unification & schema retrieval |
| **Sparse `OpVec` / Dense `SVD`** | Weighted operator multisets, depth, binder count | Argument order, branch topology, co-reference | **Exact `1.000` collisions on `(d01,d03)`, `(d09,d10)`, `(d11,d12)`!** |
| **Graph-neighborhood (WL)** | Local labeled graph message-passing neighborhoods | Non-local symmetry/co-reference beyond $k$ hops, exact global equality | Strictly stronger than multisets, bounded by $k$-WL indistinguishability |
| **Dependency Jaccard** | Prerequisite lemma overlap | Local expression syntax/shape | `HIT 0.80` on C (margin `0.55` vs. next `0.25`), `0.00` on A |
| **Anti-unification (`lgg` skeleton)** | Structural shape + non-linear variable sharing across ops | Semantic truth of ops (`a-b=b-a` vs. `a+b=b+a`), dependencies | `TIE([d02,d04]: 0.82)` on A; **must pass to Lean verifier $\mathcal{V}$!** |
| **Equality saturation (e-graphs)** | Congruence closure over supplied equational rewrites | Generalizations outside rewrite rules, undecidable/blow-up risk | Solves `B` and `F2/F3` when rules are supplied; needs bounded cost extraction |

**Adaptive Combination Principle (derived from obstructions):** Maintain a *product index* $I_t = (I^{(1)}, \dots, I^{(r)})$ and start from the cheapest sufficient component. Whenever a verified discovery failure witnesses $(x,x',y,y')$ colliding under $I_t$, invoke the **cheapest** auxiliary representation (or synthesize a witness splitter / AST contrast feature) that strictly separates the witness pair, and intersect it into $I_{t+1}$. Never combine representations indiscriminately: Theorem 2 shows intersections refine kernels monotonically, whereas dense averaging merges incompatible demand distinctions.

---

## D. Exact Finite Discovery Experiments (Section 12)

*(All experiments were executed in Python 3 and are `CHECKED`. Random seeds fixed where used.)*

### Experiment 1 — Structural Indexing Comparison (A–E) & Adaptive Feature Acquisition

- **Literal Input Corpus (12 elaborated theorem ASTs, `alpha`-canonicalized):**
  - `d01`: `theorem nat_add_comm (a b : Nat) : a + b = b + a` | deps: `{nat_rec, nat_add_zero, nat_add_succ}`
  - `d02`: `lemma int_plus_sym (x y : Int) : plus x y = plus y x` | deps: `{int_cases, int_plus_zero, int_plus_succ}`
  - `d03`: `theorem nat_add_refl (a b : Nat) : a + b = a + b` | deps: `{eq_refl}`
  - `d04`: `theorem nat_sub_swap (a b : Nat) : a - b = b - a` | deps: `{bogus_axiom}` *(false in `Nat`!)*
  - `d05`: `theorem sq_eq_self (n : Nat) : sq n = n` | deps: `{def_sq, nat_mul_id_cond}`
  - `d06`: `theorem mul_self_pred_succ (m : Nat) : mul m m = pred (succ m)` | deps: `{def_pred_succ, nat_mul_id_cond}`
  - `d07`: `theorem even_double (k : Nat) : even (double k)` | deps: `{nat_add_comm, nat_add_assoc, even_zero, even_add2}`
  - `d08`: `theorem odd_succ_sum (u v : Nat) : odd (succ (add u u))` | deps: `{nat_add_comm, nat_add_assoc, even_zero, even_add2, odd_iff_succ_even}`
  - `d09`: `theorem comp_fg (x y : Nat) : f (g x) (h y) = x` | deps: `{fg_spec, proj_left}`
  - `d10`: `theorem comp_hg (x y : Nat) : f (h x) (g y) = x` | deps: `{hg_spec, proj_left}`
  - `d11`: `theorem add_mul_comm (a b : Nat) : add (mul a b) b = add b (mul a b)` | deps: `{nat_add_comm}`
  - `d12`: `theorem add_mul_refl (a b : Nat) : add (mul a b) b = add (mul a b) b` | deps: `{eq_refl}`
- **Held-out (4 unseen expressions):** `h01` (`nat_mul_comm`), `h02` (`nat_mul_refl`), `h03` (`list_append_comm_shape`), `h04` (`xor (not u) v = xor (not u) v`).
- **Demand:** A (`d01→d02` cross-type shape), B (`d05→d06` def-eq), C (`d07→d08` shared proofs/deps), D (`d09` vs decoy `d10`), E (unary `D_comm_shape`: lhs/rhs binary operands swapped).
- **Exact Strict Non-Zero Hit@1 Results (no zero-score alphabetical tie-breaking!):**

| Method | A: `d01→d02` | B: `d05→d06` | C: `d07→d08` |
|---|---|---|---|
| `Text-Trigram` | miss (`d03`: 0.66) | **HIT** (`d06`: 0.25, margin 0.013) | miss (`d05`: 0.22) |
| `Exact-AlphaHash` | `NO_MATCH` (0) | `NO_MATCH` (0) | `NO_MATCH` (0) |
| `DefNorm-Hash` | `NO_MATCH` (0) | **HIT** (`d06`: 1.00) | `NO_MATCH` (0) |
| `Subtree-Jacc` | miss (`d03`: 0.46) | miss (`d07`: 0.33) | miss (`d05`: 0.33) |
| `Path2-Jacc` | miss (`d03`: **1.00**) | miss (`d09,d10`: 0.31) | miss (`d05`: 0.20) |
| `Sparse-OpVec` | miss (`d03`: **1.00**) | miss (`d09,d10`: 0.96) | HIT (`d08`: 0.94, margin 0.014) |
| `Dense-SVD4` | miss (`d03`: **1.00**) | miss (`d09,d10`: 1.00) | HIT (`d08`: 0.99, margin 0.011) |
| `Dep-Jaccard` | `NO_MATCH` (0) | HIT (`d06`: 0.33) | **HIT** (`d08`: 0.80, margin **0.55**) |
| `LGG-Skeleton` | **TIE** (`[d02,d04]`: 0.82) | HIT (`d06`: 0.33) | TIE (11-way: 0.20) |

- **Exact Bucketed Pair Counts (out of $\binom{12}{2} = 66$ unordered pairs):**
  - No index: `66/66`.
  - `Exact-AlphaHash`: `0/66` (misses `d05,d06`).
  - `DefNorm-Hash`: `1/66` (`(d05,d06)`).
  - `Init-OpVec-exact`: `3/66` (`(d01,d03), (d09,d10), (d11,d12)`) — **exact 1.000 collisions!**
  - `DiscTree-prefix4`: `2/66` (`(d01,d03), (d11,d12)`) — separates `(d09,d10)` (`eq f g` vs `eq f h`).
  - `Skeleton-Hash`: `4/66` (`(d01,d02,d04), (d09,d10)`).
  - `Init-OpVec + mined eq_arg_pattern`: `1/66` (`(d09,d10)` — eliminates both `D_comm_shape` obstructions!).
- **Phenomenon D (dense vector failure):** `d09` and `d10` have **identical** `OpVec` (`{__binders__:2, __max_depth__:7, bv:3, eq:1, f:1, forall:2, g:1, h:1}`), giving `Sparse-OpVec = 1.000` and `Dense-SVD4 = 1.000` despite distinct argument topologies. Same exact collision occurs for `(d01,d03)` and `(d11,d12)`.
- **Phenomenon E (adaptive feature acquisition & transfer):** AST contrast of colliding `(d01, d03)` finds exact leaf mismatches:
  - `(forall.1, forall.1, eq.1, add.0, bv.0)`: `#1` vs `#0`
  - `(forall.1, forall.1, eq.1, add.1, bv.0)`: `#0` vs `#1`
  - Abstracting the positional equality pattern `eq_arg_pattern(t) = (l0==r0, l0==r1, l1==r0, l1==r1)` maps `d01,d02,d04,d11` $\mapsto$ `(F,T,T,F)` and `d03,d12` $\mapsto$ `(T,F,F,T)` (`0` obstructions on train), and transfers cleanly with **`0` obstructions** to all 4 held-out expressions: `h01 → (F,T,T,F)`, `h02 → (T,F,F,T)`, `h03 → (F,T,T,F)`, `h04 → (T,F,F,T)`.
- **Cost & Verification:** Initial `OpVec` stores $12$ sparse dicts; acquired `eq_arg_pattern` adds **4 bits/decl** (0.5 byte) and costs 1 AST comparison at `eq` depth. Verification of `d01` vs. `d04` (`nat_sub_swap`) is rejected by $\mathcal{V}$ (counterexample $a=1, b=0$: $1\ne 0$).

---

### Experiment 2 — Constructor Acquisition, Generator of Generators, Redundancy Pruning, & Recursion

- **Literal Input Corpus (12 terms, 120 raw tokens, 20 base symbols, $b_0 = \lceil\log_2 20\rceil = 5$ bits/token; raw cost $= 600$ bits; NO `Hom`, `AntiHom`, `OrdHom`, or `iter` in initial grammar):**
  - `t01..t03`: `eq(f(g(a,b)), g(f(a),f(b)))`, `(c,d)`, `(e,e)`
  - `t04..t06`: `eq(p(q(a,b)), q(p(a),p(b)))`, `(c,d)`, `(u,v)`
  - `t07..t08`: `eq(r(s(a,b)), s(r(a),r(b)))`, `(w,z)`
  - `t09..t10`: `eq(rev(append(a,b)), append(rev(b),rev(a)))`, `(c,d)`
  - `t11..t12`: `eq(inv(mul(a,b)), mul(inv(b),inv(a)))`, `(u,v)`
- **Held-out (4 expressions):** `h01_hom` (`neg/add`), `h02_hom` (`hom/op`), `h03_antihom` (`trans/mmul`), `h04_decoy` (`eq(neg(add(x,y)), add(neg(x), y))`).
- **Stage 1 (1st-order `lgg` within operator-identical clusters) acquires 5 constructors:**
  - `C1`: `eq(f(g(?v0,?v1)), g(f(?v0),f(?v1)))` ($m=3$)
  - `C2`: `eq(p(q(?v0,?v1)), q(p(?v0),p(?v1)))` ($m=3$)
  - `C3`: `eq(r(s(?v0,?v1)), s(r(?v0),r(?v1)))` ($m=2$)
  - `C4`: `eq(rev(append(?v0,?v1)), append(rev(?v1),rev(?v0)))` ($m=2$)
  - `C5`: `eq(inv(mul(?v0,?v1)), mul(inv(?v1),inv(?v0)))` ($m=2$)
- **Stage 2 (2nd-order head-variable `lgg` over `C1..C5`) acquires 2 generators of generators:**
  - `M1 (Hom)`: `eq(?F0(?F1(?v0,?v1)), ?F1(?F0(?v0),?F0(?v1)))` — subsumes `C1, C2, C3`
  - `M2 (AntiHom)`: `eq(?F0(?F1(?v0,?v1)), ?F1(?F0(?v1),?F0(?v0)))` — subsumes `C4, C5`
  - *Global baselines:* Global 1st-order `lgg` = `eq(?v0, ?v1)`; Global 2nd-order `lgg` = `eq(?F0(?F1(?v0,?v1)), ?F1(?F0(?v2),?F0(?v3)))` *(loses non-linear sharing!)*.
- **Full Charged Bit Accounting** (preorder self-delimiting tokens, uniform width $b = \lceil\log_2|\Sigma_{\text{ext}}|\rceil$, dictionary framing header $= 8$ bits/def, `+24b` charged for 2nd-order head-variable evaluator, `+48b` for 3rd-order `id/swap` combinator evaluator; **100% lossless round-trip verified by assertion `apply_schema(pat, ve, fe) == term` on all 12 terms!**):

| Representation | Total Bits | Dict Bits | Call Bits | Interp Ext | Savings vs. Raw (600b) | Continuous $\log_2$ Bits |
|---|---:|---:|---:|---:|---:|---:|
| `L0`: Raw preorder | 600 | 0 | 600 | 0 | 0b (0.0%) | 518.6 |
| `L0+DAG`: Hash-consed DAG only | **1313** | 1229 | 84 | 0 | **$-713$b ($-118.8\%$)** | — |
| Global 1st-order `lgg` (`G1`) | 623 | 23 | 600 | 0 | $-23$b ($-3.8\%$) | — |
| Global 2nd-order `lgg` (`G2`) | 502 | 58 | 420 | 24 | $+98$b ($+16.3\%$) | — |
| Stage 1: `C1..C5` (1st-order) | 470 | 290 | 180 | 0 | $+130$b ($+21.7\%$) | 448.9 |
| Stage 1+2 (**unpruned, redundant!**) | **610** | 406 | 180 | 24 | **$-10$b ($-1.7\%$)** | 605.1 |
| **Stage 2 (PRUNED: `M1, M2`)** | **440** | **116** | **300** | **24** | **$+160$b ($+26.7\%$)** | **416.0** (`392.0` if interp amortized) |
| Stage 3: `OrdHom(id/swap, F, G)` | 494 | 86 | 360 | 48 | $+106$b ($+17.7\%$) | — |

  *(Exact Stage 2 arithmetic: $|\Sigma_{\text{ext}}| = 20 + 2 + 2 + 2 = 26 \implies b = 5$; Dict $= 2\times(8 + 10\times 5) = 116$b; Calls $= 12\times 5\times 5 = 300$b; Interp $= 24$b; Total $= 440$b.)*

- **Held-Out & Amortization Check:**
  - `h01_hom`: Stage 1 `[]`, **Stage 2 `['M1']`**, Stage 3 `True`
  - `h02_hom`: Stage 1 `[]`, **Stage 2 `['M1']`**, Stage 3 `True`
  - `h03_antihom`: Stage 1 `[]`, **Stage 2 `['M2']`**, Stage 3 `True`
  - `h04_decoy`: Stage 1 `[]`, Stage 2 **`[]`**, Stage 3 **`False`**
  - **42-term corpus (12 train + 30 unseen operator pairs, $|\Sigma_0|=110, b_0=7$, Raw = 2940b):** Stage 1 = `2742b` (matches **0/30** unseen ops!); **Stage 2 = `1650b` ($+1290$b, $+43.9\%$)**; Stage 3 `OrdHom` = `1926b` ($+1014$b, $+34.5\%$).
  - **Key honest negative result:** `OrdHom` is *more* unified conceptually than `{M1, M2}`, yet loses economically because spending a whole selector token (`id`/`swap`) per call to distinguish only 2 schemas wastes bits compared to encoding the choice in the constructor tag itself.
- **Recursive Constructor Extension (`iter(n, F, x)` on $f^1(x)\dots f^K(x), g^1(y)\dots g^K(y)$, dict+rec interp = 56b):**
  - $K=6$: Raw 108b vs. `iter` 176b (**$-68$b, loses!**)
  - $K=10$: Raw 260b vs. `iter` 276b (**$-16$b, loses!**)
  - $K=20$: Raw 920b vs. `iter` 536b (**$+384$b, wins!**)
  - $K=50$: Raw 5300b vs. `iter` 1356b (**$+3944$b, wins!**; $\Theta(K^2)$ raw vs. $\Theta(K\log K)$ with `iter`).

---

### Experiment 3 — Beneath Types & Categories (Untyped Partial Application & Opaque Composition)

#### 3A. Intrinsic Minimal Typing via Greatest-Fixed-Point Congruence (`CHECKED`)
- **Corpus $O_1$ (10 untyped tokens, 12 observed defined applications, ZERO types supplied):**
  `succ(0)=1, succ(1)=2, succ(2)=2, succ(z0)=z1, succ(z1)=z1, isZero(0)=T, isZero(1)=F, isZero(2)=F, isZero(z0)=T, isZero(z1)=F, not(T)=F, not(F)=T`.
- **Refinement from 1 trivial type `⊤`:**
  - *Iter 1 (pure `Dom` compatibility):* `['0','1','2','z0','z1'], ['F','T'], ['isZero','succ'], ['not']`. **`Nat` and `Int` merged automatically!**
  - *Iter 2 (subject reduction):* `['0','1','2','z0','z1'], ['F','T'], ['succ'], ['isZero'], ['not']` (5 minimal intrinsic types!).
  - *Induced rules:* `T2 • T0 → T0`, `T3 • T0 → T1`, `T4 • T1 → T1`.
- **Corpus $O_2$ (add token `neg` with `neg(z0)=z0, neg(z1)=z0`):**
  - Witnessed partiality obstruction splits `Nat` vs. `Int` into **7 minimal intrinsic types**: `T0={0,1,2}`, `T1={z0,z1}`, `T2={F,T}`, `T3={succ}`, `T4={isZero}`, `T5={not}`, `T6={neg}`.
  - **Autonomously recovered ad-hoc polymorphism:** `T3•T0→T0` & `T3•T1→T1`; `T4•T0→T2` & `T4•T1→T2`; `T5•T2→T2`; `T6•T1→T1`.
- **Total-magma baseline (3 tokens, all 9 pairs defined):** converges in 0 iterations to **1 type** `[['a','b','c']]` — proving types are unnecessary under totality!

#### 3B. Object-Free Category Recovery & 4-Axiom Independence Table (`CHECKED`)
- **Opaque 7-morphism partial magma (`m0..m6`, 15 defined pairs, zero objects/`dom`/`cod`/`id` supplied):**
  - `m0∘m0=m0, m1∘m1=m1, m2∘m2=m2, m1∘m3=m3, m3∘m0=m3, m2∘m4=m4, m4∘m1=m4, m2∘m5=m5, m5∘m0=m5, m1∘m6=m6, m6∘m1=m6, m4∘m3=m5, m6∘m3=m3, m4∘m6=m4, m6∘m6=m6`.
  - Algorithm identifies $\mathcal{U} = \{\mathsf{m0},\mathsf{m1},\mathsf{m2}\}$, verifies `(C1, C2a–c, C3)`, and recovers exact signatures: `m0:m0→m0, m1:m1→m1, m2:m2→m2, m3:m0→m1, m4:m1→m2, m5:m0→m2, m6:m1→m1` (with `dom(g)=cod(f) ↔ (g,f)∈Dom` verified on all $49$ pairs!).
- **Complete Independence Table of `(Difunctional, C1: Local Ids, C2: 3-Term Comp, C3: Assoc)`:**

| Finite Partial Magma | $|M|$ | `dif` | `C1` | `C2` | `C3` | $\mathcal{U}$ | Mathematical Meaning |
|---|---:|:---:|:---:|:---:|:---:|---|---|
| Opaque 7-morphism magma | 7 | **T** | **T** | **T** | **T** | `m0,m1,m2` | Genuine small category recovered |
| `CM1` (`g∘f = h`, 3 elems) | 3 | **T** | **F** | **T** | **T** | `∅` | Semicategory (identities absent) |
| `CM4` (`e1∘e1=e1, e2∘e2=e2, e1∘a=a, a∘e1=a, a∘a=e2`) | 3 | **T** | **T** | **F** | **T** | `e1,e2` | Endpoint-typed codomain escape (`a:e1→e1`, `a∘a=e2`) |
| `CM3` (3-element unital loop) | 3 | **T** | **T** | **T** | **F** | `e` | Non-associative unital loop |
| `CM2` (`g1∘f1=f1, g1∘f2=f2, g2∘f2=f2`) | 4 | **F** | **F** | **F** | **T** | `∅` | Zigzag obstruction `((g1,f1),(g1,f2),(g2,f2),(g2,f1)∉Dom)` blocks *every* single-object-per-endpoint typing! |

*(Note: `(F, T, T, *)` is **impossible** because Theorem 4B proves `C1 ∧ C2 ⇒ dif` — also checked on 5,000 random 3-element partial magmas!)*

---

### Experiment 4 — Demand-Relative Normal Forms & Non-Commuting Normalizer Countermodels (`CHECKED`)

- **Minimal non-commuting idempotent pair ($|X|=3$):**
  $n_1 = \{0\mapsto 0, 1\mapsto 0, 2\mapsto 2\}$, $n_2 = \{0\mapsto 0, 1\mapsto 1, 2\mapsto 1\}$.
  Both are idempotent. Yet $n_1\circ n_2 = \{0\mapsto 0,1\mapsto 0,2\mapsto 0\}$ (idempotent) while $n_2\circ n_1 = \{0\mapsto 0,1\mapsto 0,2\mapsto 1\}$ (**NOT idempotent**: $(n_2\circ n_1)^2(2) = 0 \ne 1$!). Setting $D_1=n_1, D_2=n_2$, $n_1$ preserves $D_1$ and $n_2$ preserves $D_2$, yet **both** composites destroy **both** demands!
- **Minimal *bidirectional* non-idempotent pair ($|X|=4$):** Exhaustive check found **none** on $|X|=3$; minimal witness on $|X|=4$ is $n_1 = \{0\mapsto 0, 1\mapsto 0, 2\mapsto 2, 3\mapsto 2\}$, $n_2 = \{0\mapsto 0, 1\mapsto 1, 2\mapsto 1, 3\mapsto 3\}$: $n_1\circ n_2 = \{0\mapsto 0,1\mapsto 0,2\mapsto 0,3\mapsto 2\}$ (not idem) and $n_2\circ n_1 = \{0\mapsto 0,1\mapsto 0,2\mapsto 1,3\mapsto 1\}$ (not idem).
- **Exhaustive commuting check on $|X|=4$:** All **601** commuting pairs of idempotent endomaps satisfied both idempotence of $n_1\circ n_2$ and $\ker(n_1\circ n_2) = \ker(n_1)\vee\ker(n_2)$.
- **Galois Closure Lattice on `{e0=sq(a), e1=mul(a,a), e2=mul(b,b), e3=sq(b)}` with demands `{D_val, D_head, D_dep_sq, D_exact}`:**
  - `[(0,1,2,3)]` (1 NF) $\leftrightarrow$ `[]`
  - `[(0,1),(2,3)]` (2 NFs) $\leftrightarrow$ `['D_val']`
  - `[(0,3),(1,2)]` (2 NFs) $\leftrightarrow$ `['D_dep_sq', 'D_head']` *(preserving `D_dep_sq` automatically preserves `D_head`!)*
  - `[(0),(1),(2),(3)]` (4 NFs) $\leftrightarrow$ `['D_dep_sq', 'D_exact', 'D_head', 'D_val']` *(adding `D_val` after a witnessed `D_dep_sq` failure forces exact identity!)*

---

### Experiment 5 — Meta-Discovery, Strict Family-Split Policies, OOD Obstruction, & Operator Acquisition (`CHECKED`)

- **Problem Corpus (strict unseen-operator split; NO near-duplicate train/test leakage):**
  - Supplied operators (costs): `op_unfold` (`2`), `op_antiuni` (`5`), `op_rewrite` (`18`). Sequential fallback ceiling $= 25$/query.
  - **Family 0** (16 train using `sq/double/id_fn`, 8 test using unseen `pred_succ`): solved **only** by `op_unfold`.
  - **Family 1** (16 train using `{f/g/p/q, r/s/t/u, h/k/m/n, c1/c2/d1/d2}`, 8 test using unseen `{alp/bet/phi/psi, sig/tau/rho/gam}`): solved **only** by `op_antiuni`.
  - **Family 2** (16 train / 8 test swapped neutral-element `add+0`/`mul+1` patterns): solved **only** by `op_rewrite`.
  - **Family 3** (12 held-out-only AC-permutation tasks, e.g., `add(add(a,b),c)` vs `add(c,add(b,a))`): **0/12 solved by ANY supplied operator!**
- **Total Initial Meta-Obstruction:** Under `I_meta0(p) = (tok_count(lhs)+tok_count(rhs), |syms(lhs)∪syms(rhs)|)`, **ALL 48/48 train problems and ALL 24/24 test problems collide inside a single bucket `(14, 6)`!** (Even `|tok(lhs)|-|tok(rhs)| = 0` for all 3 families!) Every policy using only `I_meta0` achieves at most **8/24 (33.3%)**.
- **After adding 6 purely structural features (NO `isDef` metadata, NO operator names!):** `[head_diff, len_diff, leaf_diff, leaf_symdiff, has_dup, head_jac]` separates Families 0, 1, 2 cleanly: `F0=(3,0,1,0,1,0.25)`, `F1=(2,0,0,0,1,0.5)`, `F2=(0,0,0,0,0,1.0)`.
- **Held-Out Policy Comparison (24 unseen-op problems; fallback executes remaining ops cheapest-first on misprediction):**

| Policy | Hit@1 | Total Cost (per q) | Model Params | Est. Train Cost | Break-Even $K^*$ vs. Fallback |
|---|---:|---:|---:|---:|---:|
| Cheapest-first fallback | 8/24 | 272.0 (11.33/q) | 0 | 0 | 0 |
| Oracle (upper bound) | 24/24 | 200.0 (8.33/q) | — | — | — |
| Deterministic rule (2 thresholds) | 24/24 | 202.4 (8.43/q) | 2 | 12 | **5 queries** |
| DecisionTree (`max_depth=3`) | 24/24 | 202.4 (8.43/q) | 5 nodes | 60 | **21 queries** |
| LogisticRegression | 24/24 | 204.8 (8.53/q) | 21 | 120 | **43 queries** |
| Contextual Bandit (`LinUCB`, 3 passes) | 24/24 | 204.8 (8.53/q) | 21 | 144 | **52 queries** |
| MLP (`hidden=8`) | 24/24 | 219.2 (9.13/q) | 83 | 600 | **273 queries** |

  *(Learned DT rules: `has_dup ≤ 0.5 → Fam 2`; else `head_diff ≤ 2.5 → Fam 1`; else `Fam 0`.)*
- **Unplanned Second-Level Meta-Obstruction (OOD Family 3):** All 12/12 Family 3 tasks produce signature `(0,0,0,0,0,1.0)` — **identical to Family 2!** The trained DecisionTree confidently predicts `op_rewrite` on **12/12**, paying the maximum penalty (25/query) and solving **0/12**. Acquiring a 7th feature `single_head_tree` (`|{heads(lhs)∪heads(rhs)}|==1`) separates Fam 2 (`False`, 16/16) from Fam 3 (`True`, 12/12) — zero collisions across all 84 problems! *(Honest limitation: `single_head_tree` alone would miss mixed-operator AC tasks like `(a+b)*c = (b+a)*c`.)*
- **Operator Acquisition & Prefix-Search Collapse:** Adding `op_ac_norm := sort_comm ∘ flatten_assoc` raises Family 3 from **0/12 → 12/12**. In a 4-primitive combinator language where `op_ac_norm` has shortest length $\ell=6$ ($4^6 = 4096$ search steps): at $K=1$, uncached `4096` vs. acquired `4101` ($1.0\times$); at $K=12$, `49,152` vs. `4,156` (**$11.8\times$**); at $K=100$, `409,600` vs. `4,596` (**$89.1\times$**); at $K=1000$, `4,096,000` vs. `9,096` (**$450.3\times$**).

---

### Experiment 6 — Myhill–Nerode Asymmetric Kernels & Non-Uniqueness of Minimal Feature Subsets (`CHECKED`)

- **6A (Asymmetric Proper-Generalization Demand on 9 terms: `p1=f(?X,?X)`, `p2=f(?X,?Y)`, `p3=g(?X)`, `t1=f(a,a)`, `t2=f(a,b)`, `t3=f(b,b)`, `t4=g(a)`, `t5=g(b)`, `t6=h(a)`):**
  - Left kernel `≡_D^L`: **4 classes** (`{p1}`, `{p2}`, `{p3}`, `{t1..t6}`).
  - Right kernel `≡_D^R`: **4 classes** (`{p1,t2}`, `{p2,p3,t6}`, `{t1,t3}`, `{t4,t5}`).
  - Two-sided kernel `≡_D`: **7 classes** (`{p1}`, `{p2}`, `{p3}`, `{t1,t3}`, `{t2}`, `{t4,t5}`, `{t6}`).
  - **Table size:** Single-map index $= 7^2 = \mathbf{49}$ vs. asymmetric two-map index $= 4\times 4 = \mathbf{16}$ (**$3.06\times$ smaller!**).
  - Obstruction-driven refinement converged in **exact 6 steps** ($\le 7-1 = 6$) to `≡_D` (and asymmetric refinement in **6 steps** $\le 4+4-2 = 6$ to `(≡_D^L, ≡_D^R)`), preserving `≡_D ⊆ ker(I_t)` at every step. Also verified on **50/50** random $4\times 4$ binary demands.
- **6B (Non-uniqueness & varying cardinality of minimal sufficient feature subsets):** On 4 objects with Boolean features `f0=(1,1,0,0), f1=(1,0,1,0), g0=(1,0,0,0), g1=(0,1,0,0), g2=(0,0,1,0)`, exhaustive search yields **one minimal subset of size 2** `('f0','f1')` and **five incomparable minimal subsets of size 3** (e.g., `('g0','g1','g2')`).
- **6C (Non-existence of least sufficient index inside a restricted class $\mathcal{F}$):** On $X=\{0,1,2,3\}$ with $D(x,y)=\mathbf{1}[\lfloor x/2\rfloor = \lfloor y/2\rfloor]$, let $\mathcal{F}=\{p_1, p_2\}$ with $p_1=\{\{0\},\{1\},\{2,3\}\}$ and $p_2=\{\{0,1\},\{2\},\{3\}\}$. Both are sufficient with size 3, neither factors through the other, and the unique global coarsest quotient $\{\{0,1\},\{2,3\}\}$ lies outside $\mathcal{F}$.

---

## E. Six Interconnected Theorems & Complete Proofs (Section 11)

### Theorem 1 — Characterization, Optimality, & Exact Obstruction Refinement of Demand-Sufficient Indexes (`PROVED`, `CHECKED`)

Let $X$ be a finite set and $D : X \times X \to Y$ any binary demand. Define:
$$x \equiv_D x' \iff \forall y \in X,\; \bigl(D(x,y) = D(x',y) \;\land\; D(y,x) = D(y,x')\bigr),$$
and define the left/right kernels $x \equiv_D^L x' \iff \forall y,\, D(x,y)=D(x',y)$ and $y \equiv_D^R y' \iff \forall x,\, D(x,y)=D(x,y')$. Call $I : X \to R$ *sufficient for $D$* iff $\forall x,x',y,y',\, I(x)=I(x')\land I(y)=I(y') \implies D(x,y)=D(x',y')$.

**Claims:**
1. *(Characterization)* $I$ is sufficient for $D$ iff $\ker(I) \subseteq {\equiv_D}$.
2. *(Existence & Uniqueness)* The canonical quotient $q_D : X \to X/{\equiv_D}$ is sufficient for $D$, and for every sufficient $I : X \to R$ there is a unique map $h : I(X) \to X/{\equiv_D}$ with $q_D = h \circ I$. Hence $q_D$ minimizes cardinality $|I(X)|$, Shannon entropy $H(I(X))$ under *every* distribution on $X$, and worst-case index length $\lceil\log_2|I(X)|\rceil$.
3. *(Asymmetric Decomposition)* A two-map index $(I_L, I_R)$ satisfies $\forall x,x',y,y',\, I_L(x)=I_L(x')\land I_R(y)=I_R(y') \implies D(x,y)=D(x',y')$ iff $\ker(I_L)\subseteq{\equiv_D^L}$ and $\ker(I_R)\subseteq{\equiv_D^R}$; its product table size $|X/{\equiv_D^L}|\cdot|X/{\equiv_D^R}|$ can be strictly smaller than $|X/{\equiv_D}|^2$ (Exp. 6A: $16 < 49$).
4. *(Exact Convergence of Obstruction-Driven Refinement)* Start from $I_0 \equiv 0$. While there exists a witnessed obstruction $(x,x',y,y')$ with $I_t(x)=I_t(x')$, $I_t(y)=I_t(y')$, and $D(x,y)\ne D(x',y')$:
   - If $D(x,y)\ne D(x',y)$, split the class $[x]_{I_t}$ into $\{z \in [x]_{I_t} : D(z,y)=D(x,y)\}$ and its complement;
   - Otherwise $D(x',y)\ne D(x',y')$, so split $[y]_{I_t}$ into $\{z \in [y]_{I_t} : D(x',z)=D(x',y)\}$ and its complement.
   Then this terminates in **at most $|X/{\equiv_D}| - 1$ steps** with $\ker(I_T) = {\equiv_D}$ (exact convergence, zero over-splitting!).
5. *(Failure in Restricted Classes)* Within an arbitrary admissible subclass $\mathcal{F}$, a least sufficient index need not exist, and minimal sufficient feature subsets need not share the same cardinality (Exp. 6B, 6C).

**Proof.**
(1) If $I$ is sufficient and $I(x)=I(x')$, taking $y'=y$ (using $I(y)=I(y)$) gives $D(x,y)=D(x',y)$, and symmetrically $D(y,x)=D(y,x')$; hence $x\equiv_D x'$. Conversely, if $\ker(I)\subseteq{\equiv_D}$ and $I(x)=I(x'), I(y)=I(y')$, then $D(x,y) = D(x',y) = D(x',y')$.
(2) Clearly $\equiv_D$ is an equivalence relation and $\ker(q_D) = {\equiv_D}$, so $q_D$ is sufficient by (1). Given any sufficient $I$, setting $h(I(x)) := q_D(x)$ is well-defined because $I(x)=I(x') \implies x\equiv_D x' \implies q_D(x)=q_D(x')$, and unique on $I(X)$. Since $q_D(X) = h(I(X))$, $|q_D(X)|\le |I(X)|$, and by the data-processing / deterministic-function inequality $H(h(I(X))) \le H(I(X))$.
(3) Direct analogue of (1) separating the left and right equations; strict inequality witnessed by Exp. 6A.
(4) *Invariant:* ${\equiv_D} \subseteq \ker(I_t)$. Holds at $t=0$ since $\ker(I_0)=X\times X$. Suppose it holds at $t$ and $(x,x',y,y')$ is an obstruction. In Case 1 ($D(x,y)\ne D(x',y)$), any $z\equiv_D z'$ satisfy $D(z,y)=D(z',y)$ and $I_t(z)=I_t(z')$, so they receive the same split label; hence ${\equiv_D}\subseteq\ker(I_{t+1})$. Case 2 is symmetric using $D(x',z)=D(x',z')$. *Progress:* $x$ and $x'$ (resp. $y,y'$) belonged to the same class at step $t$ and receive distinct labels at step $t+1$, so $|I_{t+1}(X)| \ge |I_t(X)| + 1$. Since $|I_t(X)| \le |X/{\equiv_D}|$ by the invariant, termination occurs in at most $|X/{\equiv_D}|-1$ steps. At termination $t=T$, no obstruction exists, so $I_T$ is sufficient, giving $\ker(I_T)\subseteq{\equiv_D}$ by (1); combined with the invariant, $\ker(I_T) = {\equiv_D}$. $\square$

*Crucial caveat (`OPEN` transfer gap):* The synthesized witness splitter $s_{y,r}(z) = D(z,y)$ is *extensional* — evaluating it on unseen $x_{\text{new}}\notin X$ requires querying $D(x_{\text{new}}, y)$ unless the system compresses $s_{y,r}$ into an *intensional* structural rule (as in Exp. 1E).

---

### Theorem 2 — Impossibility of Universal Normal Forms, Galois Connection, & Commuting Join Theorem (`PROVED`, `CHECKED`)

Let $X$ be finite and $\mathcal{D} = \{D_i : X \to Y_i\}_{i\in J}$ a family of demands (binary demands lift identically via $\equiv_D$). A *normalizer* is an idempotent endomap $n : X \to X$ ($n^2 = n$). Define:
$$\mathrm{Ker}(S) := \bigcap_{D\in S} {\equiv_D} \quad (S\subseteq\mathcal{D}),\qquad \mathrm{Pres}(E) := \{D\in\mathcal{D} : E\subseteq{\equiv_D}\} \quad (E\in\mathrm{Eq}(X)).$$

**Claims:**
1. *(Antitone Galois Connection)* $\forall S\subseteq\mathcal{D},\forall E\in\mathrm{Eq}(X),\; S\subseteq\mathrm{Pres}(E) \iff E\subseteq\mathrm{Ker}(S)$.
2. *(Impossibility of Universal Normal Forms)* If $\mathcal{D}$ is point-separating ($\mathrm{Ker}(\mathcal{D}) = \Delta_X$) and $E\in\mathrm{Eq}(X)$ is nontrivial ($\exists x\ne x',\, (x,x')\in E$), then **no** normalizer $n : X\to X$ simultaneously collapses $E$ ($E\subseteq\ker(n)$) and preserves all demands in $\mathcal{D}$ ($\forall D\in\mathcal{D}, D\circ n = D$).
3. *(Commuting Composition = Equivalence Join)* If $n_1, n_2$ are idempotent and commute ($n_1\circ n_2 = n_2\circ n_1$), then $n_1\circ n_2$ is idempotent and $\ker(n_1\circ n_2) = \ker(n_1)\vee_{\mathrm{Eq}}\ker(n_2)$.
4. *(Non-Commuting Obstruction)* Without commutativity, idempotence of $n_2\circ n_1$ and preservation of $D_1$ (even when $n_1$ preserves $D_1$ and $n_2$ preserves $D_2$) both fail (Exp. 4B: $|X|=3$ one-sided; $|X|=4$ bidirectional).
5. *(Monotone Failure-Driven Refinement)* When a witnessed failure exposes $(x,x')\in\mathrm{Ker}(S)$ with $D_{\text{new}}(x)\ne D_{\text{new}}(x')$, replacing $S$ by $S\cup\{D_{\text{new}}\}$ strictly refines the coarsest adequate normalizer kernel to $\mathrm{Ker}(S)\cap{\equiv_{D_{\text{new}}}}$.

**Proof.**
(1) $S\subseteq\mathrm{Pres}(E) \iff \forall D\in S,\, E\subseteq{\equiv_D} \iff E\subseteq\bigcap_{D\in S}{\equiv_D} = \mathrm{Ker}(S)$.
(2) Suppose $n$ preserves all $D\in\mathcal{D}$ and collapses $x\ne x'$ with $(x,x')\in E$. Then for every $D\in\mathcal{D}$, $D(x) = D(n(x)) = D(n(x')) = D(x')$, so $(x,x')\in\mathrm{Ker}(\mathcal{D}) = \Delta_X$, contradicting $x\ne x'$.
(3) *Idempotence:* $n_1(n_2(n_1(n_2(x)))) = n_1(n_1(n_2(n_2(x)))) = n_1(n_2(x))$ using commutativity then idempotence of $n_1, n_2$. *Inclusion $\supseteq$:* if $n_1(a)=n_1(b)$, then $n_1(n_2(a))=n_2(n_1(a))=n_2(n_1(b))=n_1(n_2(b))$; if $n_2(a)=n_2(b)$, apply $n_1$. Since $\ker(n_1\circ n_2)$ is an equivalence relation, it contains the equivalence join $\ker(n_1)\vee_{\mathrm{Eq}}\ker(n_2)$. *Inclusion $\subseteq$:* suppose $n_1(n_2(x))=n_1(n_2(y))$. By idempotence, $x \sim_{n_2} n_2(x) \sim_{n_1} n_1(n_2(x)) = n_1(n_2(y)) \sim_{n_1} n_2(y) \sim_{n_2} y$, a 4-step chain in $\ker(n_1)\vee_{\mathrm{Eq}}\ker(n_2)$.
(4)–(5) Directly from Exp. 4B and (1). $\square$

---

### Theorem 3 — Exact Anti-Unification Compression Law, Suboptimality of `lgg`, & Macro-vs-Constructor Separation (`PROVED`, `CHECKED`)

Let $g \in T_\Sigma(V)$ be a pattern with $k$ distinct variables $v_1,\dots,v_k$ occurring with multiplicities $\mu_1,\dots,\mu_k \ge 1$, non-variable internal weight $W(g)$, and hole weight $c_{\text{hole}}$. Let $t_j = \sigma_j(g)$ for $j=1,\dots,m$. Under additive AST cost with definition header $c_{\text{def}}$, parameter-slot cost $c_{\text{param}}$, and call overhead $c_{\text{call}}$:

**Claims:**
1. *(Exact Savings Law)* $\Delta C(g; t_1,\dots,t_m) = C_{\text{raw}} - C_{\text{factored}} = (m-1)W(g) + \sum_{j=1}^m\sum_{i=1}^k (\mu_i - 1)|\sigma_j(v_i)| - \bigl(c_{\text{def}} + k c_{\text{param}} + \sum_{i=1}^k \mu_i c_{\text{hole}} + m c_{\text{call}}\bigr)$.
2. *(Suboptimality of Global `lgg`)* For linear patterns ($\mu_i = 1$), savings come *exclusively* from $(m-1)W(g)$; global multi-term `lgg` destroys non-linear variable sharing across heterogeneous clusters and can yield strictly negative compression (Exp. 2: `G1` = $-23$b vs. `M1,M2` = $+160$b; `G2` = $+98$b vs. `M1,M2` = $+160$b).
3. *(Cost-Relative Separation of Macros vs. Recursive Constructors)* Let $\mathcal{L}_0$ be a recursion-free first-order term language with finite signature $\Sigma$.
   - Any finite set of non-recursive macros $\mathcal{K} = \{C_1,\dots,C_r\}$ satisfies $\mathrm{Expr}(\mathcal{L}_0\cup\mathcal{K}) = \mathrm{Expr}(\mathcal{L}_0)$ extensionally, yet a macro of depth $h>1$ reduces the call depth needed to emit $C^s(x)$ from $sh$ to $s$, cutting depth-bounded enumerative search from $|\Sigma|^{sh}$ to $(|\Sigma|+r)^s$ (exponential search-cost collapse).
   - No finite non-recursive macro library $\mathcal{K}$ can express the uniform unbounded-depth family $\{f^n(x) : n\in\mathbb{N}\}$ in $O(1)$ call depth: if $d_{\max} = \max_{C\in\mathcal{K}}\mathrm{depth}(C)$, emitting $f^n(x)$ requires call depth at least $n / d_{\max}$. Adding a recursive constructor `iter` strictly expands $O(1)$-call-depth expressibility and lowers corpus cost from $\Theta(K^2)$ to $\Theta(K\log K)$ (Exp. 2: $+3944$b at $K=50$).
4. *(Redundancy Criterion)* A constructor $C_j \in \mathcal{K}$ is economically redundant on $X$ whenever $C_{\text{total}}(\mathcal{K}\setminus\{C_j\}; X) \le C_{\text{total}}(\mathcal{K}; X)$ (Exp. 2: retaining `C1..C5` alongside `M1,M2` loses 170b: `610b` vs. `440b`!).

**Proof.** (1) $|t_j| = W(g) + \sum_{i=1}^k \mu_i |\sigma_j(v_i)|$. Summing over $j=1..m$ and subtracting $c_{\text{def}} + k c_{\text{param}} + \bigl(W(g) + \sum_i \mu_i c_{\text{hole}}\bigr) + \sum_{j=1}^m\bigl(c_{\text{call}} + \sum_i |\sigma_j(v_i)|\bigr)$ cancels one copy of $\sum_{j,i}|\sigma_j(v_i)|$, yielding the stated identity. (2) Immediate from Exp. 2. (3) Expansion of any non-recursive macro tree of call depth $c$ increases AST depth by at most a factor of $d_{\max}$ per call level, so depth $n$ requires $c \cdot d_{\max} \ge n$ (or $d_{\max}^c \ge n$ if nested/doubling macros; wait — **be exact!**: a non-recursive macro that *duplicates* its argument, `dup(x) = g(x,x)`, achieves depth $c$? No, for unary `f^n(x)`, `dbl(F)(x) = F(F(x))` is *second-order*! A **first-order** non-recursive macro `m(x) = f^d(x)` composes linearly, adding at most $+d_{\max}$ depth per macro call, so $c \cdot d_{\max} \ge n$ — **strict linear lower bound $c \ge n / d_{\max}$!** — whereas *second-order* `dbl` only gives $c \ge \log_2 n$, still non-constant!). (4) Immediate from cost definition. $\square$

---

### Theorem 4 — Intrinsic Minimal Typing, Object-Free Category Recovery, & Substrate Impossibility (`PROVED`, `CHECKED`)

#### 4A. Unique Minimal Intrinsic Type System (`PROVED`, `CHECKED`)
Let $(A, \bullet)$ be a finite partial magma with domain $\mathrm{Dom}\subseteq A\times A$. Call an equivalence relation $\sim$ on $A$ *type-sound* iff (i) $x\sim x'\land y\sim y' \implies ((x,y)\in\mathrm{Dom}\iff (x',y')\in\mathrm{Dom})$, and (ii) $x\sim x'\land y\sim y'\land (x,y)\in\mathrm{Dom} \implies (x\bullet y)\sim (x'\bullet y')$.

**Claim:** There exists a unique coarsest type-sound equivalence $\equiv_{\mathrm{ty}}$ on $A$, computed constructively by the greatest-fixed-point refinement operator $\Phi(\sim)$ starting from $A\times A$, terminating in at most $|A|-1$ iterations. If $\mathrm{Dom} = A\times A$, then ${\equiv_{\mathrm{ty}}} = A\times A$ (1 type suffices).

**Proof.** On the finite lattice $\mathrm{Eq}(A)$ (ordered by $\subseteq$), define $\Phi(R) := \{(x,x')\in R : \forall y\in A,\, \mathrm{sig}_R(x,y)=\mathrm{sig}_R(x',y)\land \mathrm{sig}_R(y,x)=\mathrm{sig}_R(y,x')\}$, where $\mathrm{sig}_R(u,v) = \bot$ if $(u,v)\notin\mathrm{Dom}$ and $[u\bullet v]_R$ otherwise. $\Phi$ is monotone and deflationary ($\Phi(R)\subseteq R$). Since $A$ is finite, the chain $A\times A \supseteq \Phi(A\times A) \supseteq \cdots$ stabilizes at a greatest fixed point $R^* = \Phi(R^*)$ in at most $|A|-1$ strict refinements. Fixed points of $\Phi$ are precisely type-sound equivalences: (i) follows from distinguishing $\bot$ vs. non-$\bot$, (ii) follows from chaining $(x,y)\sim(x',y)\sim(x',y')$ via $\mathrm{sig}_{R^*}$. By monotonicity, every type-sound $R\subseteq A\times A$ satisfies $R\subseteq R^*$. When $\mathrm{Dom}=A\times A$, $\mathrm{sig}_{A\times A}(u,v)=[A]$ identically, so $\Phi(A\times A) = A\times A$. $\square$

#### 4B. Object-Free Category Recovery (Ehresmann Criterion) & Difunctionality (`PROVED`, `CHECKED`)
Let $(M, \circ)$ be a partial magma with domain $\mathrm{Dom}\subseteq M\times M$. Define the *intrinsically detectable partial identities*:
$$\mathcal{U} := \{u\in M : (u,u)\in\mathrm{Dom} \;\land\; \forall x\in M,\, ((u,x)\in\mathrm{Dom}\implies u\circ x=x)\land ((x,u)\in\mathrm{Dom}\implies x\circ u=x)\}.$$
Consider:
- `(C1)` $\forall f\in M,\; \exists e_L, e_R\in\mathcal{U},\; (e_L,f)\in\mathrm{Dom} \land (f,e_R)\in\mathrm{Dom}$.
- `(C2a)` $(h,g)\in\mathrm{Dom}\land (g,f)\in\mathrm{Dom} \implies (h\circ g, f)\in\mathrm{Dom}\land (h, g\circ f)\in\mathrm{Dom}$.
- `(C2b)` $(g,f)\in\mathrm{Dom}\land (h, g\circ f)\in\mathrm{Dom} \implies (h,g)\in\mathrm{Dom}$.
- `(C2c)` $(h,g)\in\mathrm{Dom}\land (h\circ g, f)\in\mathrm{Dom} \implies (g,f)\in\mathrm{Dom}$.
- `(C3)` $(h,g)\in\mathrm{Dom}\land (g,f)\in\mathrm{Dom} \implies (h\circ g)\circ f = h\circ (g\circ f)$.

**Claim:** $(M,\circ)$ arises as the morphism composition of a small category (with zero externally supplied objects) **if and only if** `(C1, C2a–c, C3)` hold—in which case setting $\mathrm{Ob}:=\mathcal{U}$, $\mathrm{id}(u):=u$, $\mathrm{cod}(f):=e_L$, $\mathrm{dom}(f):=e_R$ yields the canonical recovered small category, with $\mathrm{dom}(g)=\mathrm{cod}(f)\iff(g,f)\in\mathrm{Dom}$. Moreover, **`(C1, C2a–c)` alone imply $\mathrm{Dom}$ is difunctional**: $(g_1,f_1),(g_1,f_2),(g_2,f_2)\in\mathrm{Dom}\implies(g_2,f_1)\in\mathrm{Dom}$. Conversely, any zigzag failure blocks every single-object-per-endpoint typing.

**Proof.** ($\Rightarrow$) Immediate from small category axioms (taking $\mathcal{U}=\{\mathrm{id}_X : X\in\mathrm{Ob}\}$). ($\Leftarrow$) *Uniqueness of $e_L$:* if $e_1,e_2\in\mathcal{U}$ and $(e_1,f),(e_2,f)\in\mathrm{Dom}$, then $e_1\circ f=f$, so $(e_2,e_1\circ f)\in\mathrm{Dom}$; by `(C2b)`, $(e_2,e_1)\in\mathrm{Dom}$; since both lie in $\mathcal{U}$, $e_2 = e_2\circ e_1 = e_1$. Uniqueness of $e_R$ follows symmetrically from `(C2c)`. Thus $\mathrm{cod}(f),\mathrm{dom}(f)\in\mathcal{U}$ are uniquely defined. *Exact composability:* if $u=\mathrm{dom}(g)=\mathrm{cod}(f)$, then $(g,u),(u,f)\in\mathrm{Dom}$, so by `(C2a)` $(g,u\circ f)=(g,f)\in\mathrm{Dom}$. Conversely, if $(g,f)\in\mathrm{Dom}$ and $u=\mathrm{dom}(g)$, then $(g\circ u, f)=(g,f)\in\mathrm{Dom}$, so by `(C2c)` $(u,f)\in\mathrm{Dom}$, forcing $u=\mathrm{cod}(f)$ by uniqueness. *Difunctionality:* if $(g_1,f_1),(g_1,f_2),(g_2,f_2)\in\mathrm{Dom}$, then $\mathrm{dom}(g_2)=\mathrm{cod}(f_2)=\mathrm{dom}(g_1)=\mathrm{cod}(f_1)$, hence $(g_2,f_1)\in\mathrm{Dom}$. *Closure of `dom`/`cod`:* for $(g,f)\in\mathrm{Dom}$ and $u=\mathrm{dom}(f)$, `(C2a)` yields $(g\circ f, u)\in\mathrm{Dom}$, so $\mathrm{dom}(g\circ f)=u=\mathrm{dom}(f)$; symmetrically $\mathrm{cod}(g\circ f)=\mathrm{cod}(g)$. *Identity endpoints:* for $u\in\mathcal{U}$, $(u,u)\in\mathrm{Dom}$ forces $\mathrm{cod}(u)=\mathrm{dom}(u)=u$. Identity laws and associativity follow from $\mathcal{U}$ and `(C3)`. $\square$

*(Relationship among acquisitions: endpoint typing can exist without identities (`CM1`) or associativity (`CM3`), and identities+typing+assoc can exist without closed composition (`CM4`). Thus typing, identity, composition-closure, and associativity are **independent** acquisitions—only difunctionality is derived from `(C1, C2a–c)`!)*

#### 4C. Substrate Impossibility Theorem (`PROVED`)
Let $D : X \times X \to Y$ be any discovery demand. Any finite system executing through an intermediate substrate state space $R$ (a map $I : X \to R$) with $|R| < |X/{\equiv_D}|$ **cannot** solve $D$ with zero error—regardless of algorithm, learner, or compute budget. Equivalently, **at least $\lceil\log_2|X/{\equiv_D}|\rceil$ bits** of distinction-preserving substrate must persist (and $\lceil\log_2|X|\rceil$ bits for exact reconstruction).

**Proof.** If $|R| < |X/{\equiv_D}|$, by pigeonhole there exist $x, x' \in X$ with $I(x)=I(x')$ and $x\not\equiv_D x'$. By definition of $\equiv_D$, some $y\in X$ satisfies either $D(x,y)\ne D(x',y)$ or $D(y,x)\ne D(y,x')$. Any solver $A : R\times R\to Y$ maps $(I(x),I(y))=(I(x'),I(y))$ (or reversed) to a single value, forcing an error on at least one of the two pairs. $\square$

*(Meaning: "going beneath types and categories" cannot eliminate **all** substrate; it strictly replaces a **richer supplied substrate**—e.g. Lean's dependent types—by a **coarser $D$-sufficient substrate**—e.g. $\equiv_{\mathrm{ty}}$ or the difunctional endpoint quotient.)*

---

### Theorem 5 — Learned Retrieval Break-Even Law & Single-Embedding Conflict Impossibility (`PROVED`, `CHECKED`)

1. *(Exact Justification Threshold)* Let deterministic index $I$ yield $Q_I$ candidate pairs (cost $C_I$), containing all $P$ positives of net verified value $v$ each, with verifier cost $c_V$. Let learned ranker $h$ incur total acquisition + charged-weight cost $C_{\text{model}} = C_{\text{train}} + \lambda|h|$, score $Q_I$ candidates at $c_{\text{inf}}$ each, and pass $Q_h \le Q_I$ candidates to $\mathcal{V}$ with recall $r \in [0,1]$. Then $h$ strictly dominates $I$ in net verified value **if and only if**:
   $$(Q_I - Q_h) c_V \;>\; C_{\text{model}} + Q_I c_{\text{inf}} + (1 - r) P v.$$
   *Proof:* Subtract net value $Pv - C_I - Q_I c_V$ from $rPv - C_I - C_{\text{model}} - Q_I c_{\text{inf}} - Q_h c_V$. $\square$
   - **Small-corpus ban:** If $Q_I c_V \le C_{\text{model}}$, *no* learned model of any accuracy can ever justify itself (e.g., $Q_I=5\times 10^4, c_V=1, C_{\text{model}}=5\times 10^5$).
   - **Cross-encoder LLM ban:** Even at $C_{\text{model}}=0, r=1, Q_h=P$, pairwise scoring fails if $c_{\text{inf}} \ge (1 - P/Q_I)c_V$ (at $Q_I=5\times 10^7, P=5\times 10^5, c_V=1, v=50, C_{\text{model}}=5\times 10^5$: heavy LLM $c_{\text{inf}}=1.2$ yields gain $4.95\times 10^7 <$ cost $6.05\times 10^7$, **loses**; bi-encoder dot product $c_{\text{inf}}=10^{-3}, Q_h=2\times 10^6, r=0.95$ yields gain $4.8\times 10^7 >$ cost $1.8\times 10^6$, **wins**!).
2. *(Locally Inferior Cheap Repair vs. Amortization)* With immediate ad-hoc repair cost $c_{\text{cheap}}$ vs. one-time acquisition cost $c_{\text{acq}}$ plus reuse cost $c_{\text{use}} < c_{\text{cheap}}$, over horizon $H \ge 1$ acquisition beats greedy cheap repair iff $H > (c_{\text{acq}} - c_{\text{use}})/(c_{\text{cheap}} - c_{\text{use}})$ (Exp. numeric check: $c_{\text{cheap}}=4, c_{\text{acq}}=12, c_{\text{use}}=2 \implies$ wins iff $H > 5$; never amortizes for $H\le 5$!).
3. *(Demand-Conflict & Asymmetry Impossibility for Single Embeddings)* Let $\phi : X \to E$ be *any* embedding into *any* space $E$ (any dimension $d$, finite or infinite!) with *any* real-valued distance $d_E$ (or similarity $s_E$).
   - If two demands $D_1, D_2$ require $D_1(a,b)=1, D_1(a,c)=0$ and $D_2(a,c)=1, D_2(a,b)=0$, then **no** thresholds $\tau_1,\tau_2\in\mathbb{R}$ allow $D_i(x,y)=\mathbf{1}[d_E(\phi(x),\phi(y))\le\tau_i]$ simultaneously (since $d_E(\phi(a),\phi(b))\le\tau_1 < d_E(\phi(a),\phi(c))\le\tau_2 < d_E(\phi(a),\phi(b))$, contradiction!).
   - If $s_E$ is symmetric ($s_E(u,v)=s_E(v,u)$), **no** threshold $\tau$ can represent any asymmetric demand $D(p,t)=1, D(t,p)=0$ (e.g. `generalizes`).
   *(Escape hatch: multi-head asymmetric projections $s_i(\phi(x),\phi(y))$ over a shared $\phi$ that preserves $\mathrm{Ker}(\{D_1,D_2\})$ per Theorem 1!)*

---

### Theorem 6 — Meta-Obstructions, Operator Incompleteness, & Resource-Charged Non-Collapse Under a Universal Interpreter (`PROVED`, `CHECKED`)

Let $\mathcal{P}$ be a space of discovery problems, $\mathcal{M}$ the current library of mechanisms $m:\mathcal{P}\to\mathrm{Ans}\cup\{\bot\}$, and $I_{\text{meta}}:\mathcal{P}\to Q$ the engine's meta-representation. Define $D_{\text{sel}}(p) = \{m\in\mathcal{M} : m(p)\ne\bot\}$.

1. *(Policy Failure Under Meta-Obstruction)* If $I_{\text{meta}}(p) = I_{\text{meta}}(p')$ and $D_{\text{sel}}(p)\cap D_{\text{sel}}(p') = \emptyset$, **every** deterministic policy $\pi : Q\to\mathcal{M}$ fails on at least one of $p, p'$, and every randomized policy achieves expected success at most $\frac{1}{2}$ on the uniform pair $\{p,p'\}$. *Proof:* If $\pi(I_{\text{meta}}(p))=m$, $m$ cannot lie in both disjoint sets; for randomized $\pi$, $\frac{1}{2}(\Pr[m\in D_{\text{sel}}(p)] + \Pr[m\in D_{\text{sel}}(p')]) = \frac{1}{2}\Pr[m\in D_{\text{sel}}(p)\cup D_{\text{sel}}(p')] \le \frac{1}{2}$. $\square$
2. *(Operator-Completeness Obstruction)* If $D_{\text{sel}}(p) = \emptyset$, **no** meta-feature acquisition and **no** policy $\pi : \mathcal{P}\to\mathcal{M}$ (even an oracle!) solves $p$ (Exp. 5 Family 3: `0/12`). Resolving $p$ strictly requires operator acquisition $\mathcal{M}' = \mathcal{M}\cup\{m_{\text{new}}\}$.
3. *(Universal Interpreter: Extensional Collapse vs. Resource-Charged Non-Collapse)* Over a fixed Turing-complete universal interpreter $U$ (charged cost $|U|$), *all five* acquisitions—policy learning, feature acquisition, operator acquisition, representation acquisition, and meta-acquisition—**collapse extensionally** to selecting finite programs $e \in \mathrm{Prog}(U)$ (the computable function class never grows). **Yet under finite search budgets they separate exponentially:** if $\mathcal{M}_0$ has primitive branching factor $b \ge 2$ and compound operator $m^*$ has shortest $\mathcal{M}_0$-program length $\ell$, re-discovering $m^*$ per instance via breadth-first program search across $K$ problems takes $\Omega(K \cdot b^{\ell})$ steps, whereas caching $m^*$ once (one-time cost $C_{\text{acq}}$ plus expanding the alphabet from $b$ to $b+1$) invokes it in $O(K\cdot(b+1))$ steps — an exponential separation in $\ell$ for $K \gg C_{\text{acq}} / b^\ell$ (Exp. 5: $450.3\times$ at $b=4,\ell=6,K=1000$). $\square$

---

## F. Learned Decision Mechanisms, Representation Learning, & the 4 GB VRAM Budget (Sections 7–9)

### F.1 Valid Training Evidence (Section 8)
- **Valid positives:** $\mathcal{V}$-verified equivalences, successful anti-unifications with $\Delta C > 0$, accepted normalizations, verified reconstructions, winning trajectory steps `(state, op, cost)`.
- **Valid negatives:** $\mathcal{V}$-*refuted* pairs (e.g., `d04` counterexample $1\ne 0$), failed anti-unifications (yielding trivial `eq(?v0,?v1)` or $\Delta C \le 0$), rejected normalizations causing witnessed obstructions, failed reconstruction, timed-out/failed operator invocations.
- **Invalid negative label:** **Unverified pairs!** Treating every unverified pair as negative injects massive false-negative corruption (missing true cross-library generalizations — precisely what AlephIR seeks!). Train via positive-unlabeled / hard-verified-negative objectives instead, split strictly by **mathematical family / operator namespace** (never random declaration splits, which measure memorization!).
- **Compressing learned embeddings to explicit vocabularies:** Train a sparse/linear probe or shallow decision tree on candidate AST/graph features to mimic the learned ranker's verified hits; retain the explicit feature set whenever recall matches (eliminating GPU inference cost and model-weight overhead — directly validated by Exp. 5 where a 2-threshold rule matched an 83-param MLP at $55\times$ earlier break-even!).

### F.2 Exact 4 GB (`4096 MiB`) VRAM Memory Arithmetic & Task Allocation (Section 9)

| Model Class | Params | Weights (`fp32`) | Weights (`fp16`) | Weights (`int4`) | `AdamW fp32` State* | Recommended Assignment |
|---|---:|---:|---:|---:|---:|---|
| Sparse stats / Decision Tree / LinUCB | $<10^4$ | $<0.04$ MiB | — | — | $<0.2$ MiB | **CPU** (primary discovery policy & feature ranking) |
| Compact Siamese / Structural Encoder | 10M | 38.1 MiB | 19.1 MiB | 4.8 MiB | **152.6 MiB** | **Local 4 GB GPU** (trainable locally with headroom!) |
| Small Graph/DAG Encoder | 30M | 114.4 MiB | 57.2 MiB | 14.3 MiB | **457.8 MiB** | **Local 4 GB GPU** (trainable locally w/ activations!) |
| Quantized 0.5B LLM | 500M | 1,907.3 MiB | 953.7 MiB | **238.4 MiB** | 7,629.4 MiB | Local **inference** only (`int4`/`fp16` + KV cache); LoRA only w/ care |
| Quantized 1.5B LLM | 1.5B | 5,722.0 MiB | 2,861.0 MiB | **715.3 MiB** | 22,888.2 MiB | Local **`int4` inference** (tight w/ KV cache + CUDA ctx ~500+ MiB) |
| Quantized 3B LLM | 3B | 11,444.1 MiB | 5,722.0 MiB | **1,430.5 MiB** | 45,776.4 MiB | Borderline local `int4` inference (short context); **external GPU** for training |

*\*`AdamW fp32` = 16 bytes/param (weights 4 + grads 4 + $m$ 4 + $v$ 4), **excluding** activations, batch tensors, KV cache, and CUDA runtime overhead.*

**Economic conclusion (from Thm. 5 + table):** Do **not** train a general-purpose LLM merely because external GPUs exist. First generate AlephIR's own receipt corpus deterministically (verified equivalences, refutations, anti-unifications, costed failures), train **CPU decision trees / linear models** and **10M–30M structural bi-encoders** locally inside 4 GB VRAM (using bi-encoder vector dot products, NOT pairwise LLM cross-encoding!), and invoke quantized local or external LLMs strictly as *low-frequency proposal generators* on rare `OPEN` / operator-incomplete obstructions (`Family 3`-like cases), always verified by $\mathcal{V}$.

---

## G. Lean 4 Formalizations (Section 13)

> **Epistemic Status: `OPEN` (NOT COMPILED IN THIS ENVIRONMENT).** No `lean` or `lake` binary is present in this sandbox (`which lean → None`). The code below is pure core Lean 4 (**zero imports, zero `sorry`, zero `admit`, zero custom axioms**) manually audited for kernel soundness, with executable/constructive proofs separated from the two `noncomputable` `Classical.choose` definitions. **It must be compiled externally via `lean AlephDiscovery001.lean` to upgrade from uncompiled draft to `CHECKED`.**

```lean
/-
  ALEPHIR DISCOVERY 001 — Core Lean 4 Formalization (Zero Imports)
  No sorry, no admit, no custom axioms.
  NOTE: Not compiled in sandbox (no lean binary available).
-/

namespace AlephDiscovery001

/-! ## 1. Theorem 1: Myhill-Nerode Demand-Sufficient Indexes -/

def demandEquiv {α β : Type} (D : α → α → β) (x x' : α) : Prop :=
  ∀ y, D x y = D x' y ∧ D y x = D y x'

def IsSufficient {α β ρ : Type} (D : α → α → β) (I : α → ρ) : Prop :=
  ∀ x x' y y', I x = I x' → I y = I y' → D x y = D x' y'

theorem suff_iff_ker_le {α β ρ : Type} (D : α → α → β) (I : α → ρ) :
    IsSufficient D I ↔ ∀ x x', I x = I x' → demandEquiv D x x' := by
  constructor
  · intro hSuff x x' hI y
    exact ⟨hSuff x x' y y hI rfl, hSuff y y x x' rfl hI⟩
  · intro hKer x x' y y' hIx hIy
    have h1 : D x y = D x' y := (hKer x x' hIx y).1
    have h2 : D x' y = D x' y' := (hKer y y' hIy x').2
    exact Eq.trans h1 h2

def demandSetoid {α β : Type} (D : α → α → β) : Setoid α where
  r := demandEquiv D
  iseqv := {
    refl  := fun x y => ⟨rfl, rfl⟩
    symm  := fun h y => ⟨(h y).1.symm, (h y).2.symm⟩
    trans := fun h1 h2 y => ⟨Eq.trans (h1 y).1 (h2 y).1, Eq.trans (h1 y).2 (h2 y).2⟩
  }

def canonIndex {α β : Type} (D : α → α → β) : α → Quotient (demandSetoid D) :=
  Quotient.mk (demandSetoid D)

theorem canonIndex_sufficient {α β : Type} (D : α → α → β) :
    IsSufficient D (canonIndex D) := by
  rw [suff_iff_ker_le]
  intro x x' h
  exact Quotient.exact h

-- Constructive coarseness: every sufficient I refines canonIndex D
theorem canonIndex_coarsest {α β ρ : Type} (D : α → α → β) (I : α → ρ)
    (hSuff : IsSufficient D I) :
    ∀ x x', I x = I x' → canonIndex D x = canonIndex D x' := by
  intro x x' hI
  exact Quotient.sound ((suff_iff_ker_le D I).mp hSuff x x' hI)

-- Constructive uniqueness of factorization on the image of I
theorem canonIndex_factor_unique {α β ρ : Type} (D : α → α → β) (I : α → ρ)
    (h₁ h₂ : ρ → Quotient (demandSetoid D))
    (hh₁ : ∀ x, h₁ (I x) = canonIndex D x)
    (hh₂ : ∀ x, h₂ (I x) = canonIndex D x) :
    ∀ x, h₁ (I x) = h₂ (I x) := fun x => Eq.trans (hh₁ x) (hh₂ x).symm

-- Constructive/executable witness splitter respecting demandEquiv
theorem witness_splitter_exists {α β : Type} [DecidableEq β]
    (D : α → α → β) (x x' y y' : α) (hObs : D x y ≠ D x' y') :
    (∃ z₀, D x z₀ ≠ D x' z₀ ∧ (∀ a b, demandEquiv D a b → D a z₀ = D b z₀)) ∨
    (∃ z₀, D z₀ y ≠ D z₀ y' ∧ (∀ a b, demandEquiv D a b → D z₀ a = D z₀ b)) := by
  by_cases h : D x y = D x' y
  · right
    refine ⟨x', ?_, fun a b hab => (hab x').2⟩
    intro hEq
    exact hObs (Eq.trans h hEq)
  · left
    exact ⟨y, h, fun a b hab => (hab y).1⟩

/-! ## 2. Theorem 2: Demand-Relative Normal Forms & Countermodels -/

def Idempotent {α : Type} (n : α → α) : Prop := ∀ x, n (n x) = n x

theorem commuting_idem_is_idem {α : Type} (n₁ n₂ : α → α)
    (hi₁ : Idempotent n₁) (hi₂ : Idempotent n₂)
    (hcomm : ∀ x, n₁ (n₂ x) = n₂ (n₁ x)) :
    Idempotent (fun x => n₁ (n₂ x)) := by
  intro x
  have h1 : n₁ (n₂ (n₁ (n₂ x))) = n₁ (n₁ (n₂ (n₂ x))) := congrArg n₁ (hcomm (n₂ x)).symm
  have h2 : n₁ (n₁ (n₂ (n₂ x))) = n₁ (n₂ (n₂ x)) := hi₁ (n₂ (n₂ x))
  have h3 : n₁ (n₂ (n₂ x)) = n₁ (n₂ x) := congrArg n₁ (hi₂ x)
  exact Eq.trans h1 (Eq.trans h2 h3)

inductive EqJoin {α : Type} (R₁ R₂ : α → α → Prop) : α → α → Prop where
  | inl  : ∀ {a b}, R₁ a b → EqJoin R₁ R₂ a b
  | inr  : ∀ {a b}, R₂ a b → EqJoin R₁ R₂ a b
  | symm : ∀ {a b}, EqJoin R₁ R₂ a b → EqJoin R₁ R₂ b a
  | trans : ∀ {a b c}, EqJoin R₁ R₂ a b → EqJoin R₁ R₂ b c → EqJoin R₁ R₂ a c

theorem commuting_idem_ker_eq_join {α : Type} (n₁ n₂ : α → α)
    (hi₁ : Idempotent n₁) (hi₂ : Idempotent n₂)
    (hcomm : ∀ x, n₁ (n₂ x) = n₂ (n₁ x)) (x y : α) :
    n₁ (n₂ x) = n₁ (n₂ y) ↔
      EqJoin (fun a b => n₁ a = n₁ b) (fun a b => n₂ a = n₂ b) x y := by
  constructor
  · intro hxy
    have s1 : EqJoin (fun a b => n₁ a = n₁ b) (fun a b => n₂ a = n₂ b) x (n₂ x) :=
      EqJoin.inr (hi₂ x).symm
    have s2 : EqJoin (fun a b => n₁ a = n₁ b) (fun a b => n₂ a = n₂ b) (n₂ x) (n₁ (n₂ x)) :=
      EqJoin.inl (hi₁ (n₂ x)).symm
    have s3 : EqJoin (fun a b => n₁ a = n₁ b) (fun a b => n₂ a = n₂ b) (n₁ (n₂ y)) (n₂ y) :=
      EqJoin.inl (hi₁ (n₂ y))
    have s4 : EqJoin (fun a b => n₁ a = n₁ b) (fun a b => n₂ a = n₂ b) (n₂ y) y :=
      EqJoin.inr (hi₂ y)
    rw [hxy] at s2
    exact EqJoin.trans s1 (EqJoin.trans s2 (EqJoin.trans s3 s4))
  · intro hJ
    induction hJ with
    | inl h =>
      exact Eq.trans (hcomm _) (Eq.trans (congrArg n₂ h) (hcomm _).symm)
    | inr h =>
      exact congrArg n₁ h
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

-- Antitone Galois Connection
theorem galois_demand_equiv {α δ β : Type} (D : δ → α → β)
    (S : δ → Prop) (E : α → α → Prop) :
    (∀ d, S d → ∀ x y, E x y → D d x = D d y) ↔
    (∀ x y, E x y → ∀ d, S d → D d x = D d y) :=
  ⟨fun h x y hE d hS => h d hS x y hE, fun h d hS x y hE => h x y hE d hS⟩

-- Impossibility of universal normal forms
theorem no_universal_normalizer {α δ β : Type} (D : δ → α → β) (E : α → α → Prop)
    (hSep : ∀ x y, (∀ d, D d x = D d y) → x = y)
    (hNT  : ∃ x y, x ≠ y ∧ E x y) :
    ¬ ∃ n : α → α, (∀ x y, E x y → n x = n y) ∧ (∀ d x, D d (n x) = D d x) := by
  intro ⟨n, hCol, hPres⟩
  obtain ⟨x, y, hne, hE⟩ := hNT
  apply hne
  apply hSep
  intro d
  exact Eq.trans (hPres d x).symm (Eq.trans (congrArg (D d) (hCol x y hE)) (hPres d y))

-- Kernel-checked Fin 3 non-commuting idempotent countermodel
def n1_cm3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

def n2_cm3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

theorem cm3_n1_idem : Idempotent n1_cm3 := by
  intro x; match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

theorem cm3_n2_idem : Idempotent n2_cm3 := by
  intro x; match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

theorem cm3_noncomm : n1_cm3 (n2_cm3 ⟨2, by decide⟩) ≠ n2_cm3 (n1_cm3 ⟨2, by decide⟩) := by decide
theorem cm3_comp_not_idem : ¬ Idempotent (fun x => n2_cm3 (n1_cm3 x)) := by
  intro h; have h2 := h ⟨2, by decide⟩; revert h2; decide

/-! ## 3. Theorem 4B: Object-Free Category Recovery (Ehresmann Criterion) -/

def isPartialId {M : Type} (comp : M → M → Option M) (u : M) : Prop :=
  comp u u = some u ∧
  (∀ x y, comp u x = some y → y = x) ∧
  (∀ x y, comp x u = some y → y = x)

def Difunctional {M : Type} (comp : M → M → Option M) : Prop :=
  ∀ g₁ f₁ g₂ f₂,
    (comp g₁ f₁).isSome → (comp g₁ f₂).isSome → (comp g₂ f₂).isSome → (comp g₂ f₁).isSome

structure EhresmannCat {M : Type} (comp : M → M → Option M) : Prop where
  c1_left  : ∀ f, ∃ eL, isPartialId comp eL ∧ (comp eL f).isSome
  c1_right : ∀ f, ∃ eR, isPartialId comp eR ∧ (comp f eR).isSome
  c2a : ∀ h g f hg gf, comp h g = some hg → comp g f = some gf →
        (comp hg f).isSome ∧ (comp h gf).isSome
  c2b : ∀ h g f gf, comp g f = some gf → (comp h gf).isSome → (comp h g).isSome
  c2c : ∀ h g f hg, comp h g = some hg → (comp hg f).isSome → (comp g f).isSome
  c3  : ∀ h g f hg gf, comp h g = some hg → comp g f = some gf → comp hg f = comp h gf

theorem unique_left_id {M : Type} {comp : M → M → Option M} (E : EhresmannCat comp)
    {e₁ e₂ f : M} (h1 : isPartialId comp e₁) (h2 : isPartialId comp e₂)
    (d1 : (comp e₁ f).isSome) (d2 : (comp e₂ f).isSome) : e₁ = e₂ := by
  cases he1 : comp e₁ f with
  | none => rw [he1] at d1; cases d1
  | some y =>
    have hy : y = f := h1.2.1 f y he1
    subst hy
    have d21 : (comp e₂ e₁).isSome := E.c2b e₂ e₁ f f he1 d2
    cases he21 : comp e₂ e₁ with
    | none => rw [he21] at d21; cases d21
    | some z =>
      have hz1 : z = e₁ := h2.2.1 e₁ z he21
      have hz2 : z = e₂ := h1.2.2 e₂ z he21
      exact Eq.trans hz1.symm hz2

theorem unique_right_id {M : Type} {comp : M → M → Option M} (E : EhresmannCat comp)
    {e₁ e₂ f : M} (h1 : isPartialId comp e₁) (h2 : isPartialId comp e₂)
    (d1 : (comp f e₁).isSome) (d2 : (comp f e₂).isSome) : e₁ = e₂ := by
  cases he1 : comp f e₁ with
  | none => rw [he1] at d1; cases d1
  | some y =>
    have hy : y = f := h1.2.2 f y he1
    subst hy
    have d12 : (comp e₁ e₂).isSome := E.c2c f e₁ e₂ f he1 d2
    cases he12 : comp e₁ e₂ with
    | none => rw [he12] at d12; cases d12
    | some z =>
      have hz2 : z = e₂ := h1.2.1 e₂ z he12
      have hz1 : z = e₁ := h2.2.2 e₁ z he12
      exact Eq.trans hz1.symm hz2

theorem ehresmann_implies_difunctional {M : Type} {comp : M → M → Option M}
    (E : EhresmannCat comp) : Difunctional comp := by
  intro g₁ f₁ g₂ f₂ h11 h12 h22
  obtain ⟨u, hu, hgu⟩ := E.c1_right g₁
  -- Helper: comp g f defined => comp (dom g) f defined
  have link : ∀ {g f v : M}, isPartialId comp v → (comp g v).isSome → (comp g f).isSome →
      (comp v f).isSome := by
    intro g f v hv hgv hgf
    cases h : comp g v with
    | none => rw [h] at hgv; cases hgv
    | some y =>
      have hy : y = g := hv.2.2 g y h
      subst hy
      exact E.c2c g v f g h hgf
  have huf1 : (comp u f₁).isSome := link hu hgu h11
  have huf2 : (comp u f₂).isSome := link hu hgu h12
  obtain ⟨w, hw, hgw⟩ := E.c1_right g₂
  have hwf2 : (comp w f₂).isSome := link hw hgw h22
  have huw : u = w := unique_left_id E hu hw huf2 hwf2
  subst huw
  cases hg2u : comp g₂ u with
  | none => rw [hg2u] at hgw; cases hgw
  | some y =>
    have hy : y = g₂ := hu.2.2 g₂ y hg2u
    subst hy
    cases huf : comp u f₁ with
    | none => rw [huf] at huf1; cases huf1
    | some z =>
      have hz : z = f₁ := hu.2.1 f₁ z huf
      subst hz
      exact (E.c2a g₂ u f₁ g₂ f₁ hg2u huf).2

-- Non-difunctional zigzag countermodel (CM2: g1=0, g2=1, f1=2, f2=3)
def cmNonDif : Fin 4 → Fin 4 → Option (Fin 4)
  | ⟨0, _⟩, ⟨2, _⟩ => some ⟨2, by decide⟩
  | ⟨0, _⟩, ⟨3, _⟩ => some ⟨3, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => some ⟨3, by decide⟩
  | _, _ => none

theorem cmNonDif_not_dif : ¬ Difunctional cmNonDif := by
  intro h
  have hd := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)
  revert hd; decide

-- Classical recovery of Ob/cod/dom (explicitly marked noncomputable!)
noncomputable def recoveredCod {M : Type} {comp : M → M → Option M} (E : EhresmannCat comp) (f : M) :
    {u : M // isPartialId comp u} :=
  ⟨Classical.choose (E.c1_left f), (Classical.choose_spec (E.c1_left f)).1⟩

noncomputable def recoveredDom {M : Type} {comp : M → M → Option M} (E : EhresmannCat comp) (f : M) :
    {u : M // isPartialId comp u} :=
  ⟨Classical.choose (E.c1_right f), (Classical.choose_spec (E.c1_right f)).1⟩

theorem recovered_composability_iff {M : Type} {comp : M → M → Option M} (E : EhresmannCat comp)
    (g f : M) : recoveredDom E g = recoveredCod E f ↔ (comp g f).isSome := by
  constructor
  · intro heq
    have hgu := (Classical.choose_spec (E.c1_right g)).2
    have huf := (Classical.choose_spec (E.c1_left f)).2
    have hval : (recoveredDom E g).val = (recoveredCod E f).val := congrArg Subtype.val heq
    have hgv : (comp g (recoveredCod E f).val).isSome := by rw [← hval]; exact hgu
    cases hg : comp g (recoveredCod E f).val with
    | none => rw [hg] at hgv; cases hgv
    | some y =>
      cases hf : comp (recoveredCod E f).val f with
      | none => rw [hf] at huf; cases huf
      | some z =>
        have hz : z = f := (recoveredCod E f).property.2.1 f z hf
        subst hz
        exact (E.c2a g (recoveredCod E f).val f y f hg hf).2
  · intro hgf
    apply Subtype.ext
    have hgu := (Classical.choose_spec (E.c1_right g)).2
    have huf := (Classical.choose_spec (E.c1_left f)).2
    cases hg : comp g (recoveredDom E g).val with
    | none => rw [hg] at hgu; cases hgu
    | some y =>
      have hy : y = g := (recoveredDom E g).property.2.2 g y hg
      subst hy
      have hdf : (comp (recoveredDom E g).val f).isSome := E.c2c g (recoveredDom E g).val f g hg hgf
      exact unique_left_id E (recoveredDom E g).property (recoveredCod E f).property hdf huf

/-! ## 4. Theorem 5(3): Single-Embedding Conflict & Asymmetry Impossibility -/

theorem no_conflicting_embedding {α E V : Type} (lt : V → V → Prop) (le : V → V → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans_le_lt : ∀ {a b c}, le a b → lt b c → lt a c)
    (h_trans_lt_le : ∀ {a b c}, lt a b → le b c → lt a c)
    (h_trans_lt    : ∀ {a b c}, lt a b → lt b c → lt a c)
    (φ : α → E) (d : E → E → V) (a b c : α) :
    ¬ ∃ τ₁ τ₂ : V,
      le (d (φ a) (φ b)) τ₁ ∧ lt τ₁ (d (φ a) (φ c)) ∧
      le (d (φ a) (φ c)) τ₂ ∧ lt τ₂ (d (φ a) (φ b)) := by
  intro ⟨τ₁, τ₂, h1, h2, h3, h4⟩
  have hab_ac : lt (d (φ a) (φ b)) (d (φ a) (φ c)) := h_trans_le_lt h1 h2
  have hac_ab : lt (d (φ a) (φ c)) (d (φ a) (φ b)) := h_trans_le_lt h3 h4
  exact h_irrefl _ (h_trans_lt hab_ac hac_ab)

theorem no_symmetric_asymmetric_demand {α E V : Type}
    (φ : α → E) (s : E → E → V) (hsym : ∀ u v, s u v = s v u)
    (pred : V → Prop) (p t : α) (h1 : pred (s (φ p) (φ t))) (h2 : ¬ pred (s (φ t) (φ p))) :
    False := by
  rw [hsym] at h1
  exact h2 h1

/-! ## 5. Theorem 6(1)-(2): Meta-Obstruction & Operator Incompleteness -/

theorem no_policy_on_meta_obstruction {P Q M : Type}
    (I : P → Q) (solves : M → P → Prop) {p p' : P}
    (hCol : I p = I p') (hDisj : ∀ m, ¬ (solves m p ∧ solves m p')) :
    ¬ ∃ π : Q → M, solves (π (I p)) p ∧ solves (π (I p')) p' := by
  intro ⟨π, hp, hp'⟩
  rw [← hCol] at hp'
  exact hDisj (π (I p)) ⟨hp, hp'⟩

theorem no_oracle_when_incomplete {P M : Type}
    (solves : M → P → Prop) {p : P} (hEmpty : ∀ m, ¬ solves m p) :
    ∀ π : P → M, ¬ solves (π p) p := fun π => hEmpty (π p)

end AlephDiscovery001
```

---

## H. Discovery Receipts (All 9 Mandatory Fields per Claimed Discovery)

### Receipt 1 — Asymmetric Two-Map Generalization Index (Exp. 6A)
1. **Initially available:** 9 mini-terms (`p1..p3, t1..t6`), trivial constant index $I_0 \equiv 0$, demand oracle $D(u,v) = \mathbf{1}[u \sqsubset v]$.
2. **Demand imposed:** Exact lookup sufficiency for $D$ on all $9\times 9$ pairs.
3. **Obstruction encountered:** Step 1 collision `('p1','p1','p1','t1')` where $I_0(\text{p1})=I_0(\text{t1})$ yet $D(\text{p1},\text{p1})=0 \ne 1=D(\text{p1},\text{t1})$ (and 5 subsequent witnesses).
4. **Operation performed:** Theorem 1 obstruction-driven binary class splitting using $D$-witness splitters.
5. **Structure acquired:** Two-map quotient $(I_L, I_R)$ of sizes $(4, 4)$ ($16$ table entries vs. $49$ single-map).
6. **Externally supplied:** Terms, $D$-oracle, refinement loop algorithm.
7. **Verified:** `CHECKED` exhaustive $9\times 9$ sufficiency check + 50/50 random $4\times 4$ demands; `PROVED` (Thm. 1).
8. **Costs:** 6 witness splits; $2$ bits/item per role ($16$-entry table vs. $49$-entry single table).
9. **Unproved:** Compressing extensional splitters $D(\cdot,y)$ into compact intensional AST predicates for unseen $x_{\text{new}}\notin X$.

### Receipt 2 — Second-Order `Hom`/`AntiHom` Constructors & Redundancy Pruning (Exp. 2)
1. **Initially available:** 12 literal terms (120 tokens, 20 base symbols, 600b raw), 1st-order & head-variable 2nd-order `lgg`, exact bit accounting.
2. **Demand imposed:** Lossless reconstructive compression transferring to unseen operator pairs while rejecting non-homomorphic decoys.
3. **Obstruction encountered:** Raw DAG hash-consing bloated to 1313b; global 1st-order `lgg` bloated to 623b; Stage 1 `C1..C5` matched `0/3` unseen held-out positives; keeping `C1..C5` + `M1,M2` bloated to 610b.
4. **Operation performed:** Stage 1 clustering + `lgg`, Stage 2 head-variable `lgg` over `C1..C5`, redundancy pruning via exact total bit cost, held-out testing (and testing Stage 3 `OrdHom`).
5. **Structure acquired:** `{M1 = Hom, M2 = AntiHom}` with `C1..C5` pruned; explicit rejection of `OrdHom` (494b > 440b).
6. **Externally supplied:** AST term syntax, 2nd-order head-variable abstraction rule, framing cost constants (`header=8b`, `interp_ext=24b/48b`).
7. **Verified:** `CHECKED` 100% round-trip `apply_schema == term` on 12 train + 30 unseen + 3 held-out positives, decoy `h04_decoy` rejected.
8. **Costs:** 440b total (116b dict + 300b calls + 24b interp) vs. 600b raw ($+26.7\%$); 1650b vs. 2940b on 42-term corpus ($+43.9\%$).
9. **Unproved:** Optimal subset selection of constructors over massive corpora is computationally hard (exact NP-hardness proof for arbitrary DAG corpora not proved here — `OPEN`).

### Receipt 3 — Minimal Intrinsic Typing & Ad-Hoc Polymorphism (Exp. 3A)
1. **Initially available:** 11 untyped tokens ($O_2$), 14 defined partial-application equations, trivial 1-type partition `⊤`.
2. **Demand imposed:** Sound static prediction of definedness & result class for all $11\times 11 = 121$ applications.
3. **Obstruction encountered:** `neg` defined on `{z0,z1}` but undefined on `{0,1,2}` splits merged `Nat+Int`; `succ` / `isZero` / `not` have distinct target behaviors.
4. **Operation performed:** Greatest-fixed-point congruence refinement $\Phi$ (Thm. 4A).
5. **Structure acquired:** 7 minimal intrinsic types (`Nat`, `Int`, `Bool`, `succ`, `isZero`, `not`, `neg`) and ad-hoc polymorphic typing rules `succ: Nat→Nat, Int→Int` and `isZero: Nat→Bool, Int→Bool`.
6. **Externally supplied:** Partial application table $(A, \bullet)$ and GFP refinement operator.
7. **Verified:** `CHECKED` soundness on all 121 pairs + `PROVED` uniqueness/minimality (Thm. 4A).
8. **Costs:** $\le 10$ refinement passes ($O(|A|^3)$ worst-case); 3 bits/token retained type tag.
9. **Unproved:** Scaling $\Phi$ to millions of partial applications with dependent types (functions whose return type depends on term *values*) — `OPEN`.

### Receipt 4 — Object-Free Category Recovery (Exp. 3B)
1. **Initially available:** Opaque 7-element partial magma `(m0..m6, 15 pairs)`, zero `Ob`/`dom`/`cod`/`id` annotations.
2. **Demand imposed:** Determine whether composition factors through a single-object-per-endpoint typing and recover all endpoints.
3. **Obstruction encountered:** Missing explicit `Ob` labels (and zigzag obstruction in `CM2` demonstrating non-recoverability when difunctionality fails).
4. **Operation performed:** Partial-identity detection $\mathcal{U}$ + Ehresmann axiom check `(C1, C2a–c, C3)` (Thm. 4B).
5. **Structure acquired:** `Ob = {m0, m1, m2}`, exact `dom`/`cod` signatures on all 7 morphisms.
6. **Externally supplied:** Partial composition table and Ehresmann axiom checker.
7. **Verified:** `CHECKED` exact match on all $7\times 7 = 49$ pairs + 4 countermodels; `PROVED` (Thm. 4B); Lean 4 proof drafted (uncompiled `OPEN`).
8. **Costs:** $O(|M|^3)$ verification; $\lceil\log_2 3\rceil = 2$ bits per endpoint.
9. **Unproved:** Discovery of *lax/weak* or *higher* categorical structure (2-morphisms, bicategories) when `(C3)` fails only up to witnessable equivalence.

### Receipt 5 — Second-Level Meta-Obstruction & `op_ac_norm` Acquisition (Exp. 5)
1. **Initially available:** 48 train + 24 test unseen-op + 12 OOD Family 3 problems, `I_meta0=(14,6)`, 3 ops `{op_unfold, op_antiuni, op_rewrite}` (costs 2, 5, 18).
2. **Demand imposed:** Minimize verified cost per discovery problem across unseen operators and OOD families.
3. **Obstruction encountered:** (a) 100% collision at `(14,6)` capped policies at 8/24; (b) after 6 structural features solved 24/24, Family 3 collided 12/12 with Family 2 at `(0,0,0,0,0,1.0)` and yielded `0/12` for **all** supplied ops.
4. **Operation performed:** Receipt-trained DecisionTree (5 nodes) + structural feature `single_head_tree` + acquiring `op_ac_norm = sort_comm ∘ flatten_assoc`.
5. **Structure acquired:** 5-node routing policy (202.4 vs. 272.0 fallback, break-even 21q), Family 2/3 separating distinction, and cached operator `op_ac_norm` (0/12 → 12/12, $450.3\times$ search savings at $K=1000$).
6. **Externally supplied:** 6-feature structural extractor, combinator primitives, `single_head_tree` template (*flagged explicitly*).
7. **Verified:** `CHECKED` strict family-split evaluation + exact combinator search arithmetic + `PROVED` (Thm. 6).
8. **Costs:** 60 est. train cost (DT), 4096 prefix-search steps (one-time `op_ac_norm` synthesis), 1 extra operator alphabet slot.
9. **Unproved:** Autonomous synthesis of `single_head_tree`-like predicates for mixed-operator AC tasks without investigator hinting.

---

## I. Catalogue of Reusable Discovery Mechanisms & Invalid Implications

### H. Reusable Discovery Mechanisms Actually Established
1. **Myhill–Nerode Obstruction-Driven Splitter (`Thm. 1`)**: Maintains an active partition/two-map index $(I_L, I_R)$, emits witnessed collisions, splits strictly on $D$-witnesses until zero obstructions remain.
2. **Galois-Tracked Multi-Demand Normalizer Bank (`Thm. 2`)**: Never overwrites a single global NF; stores commuting idempotent normalizers tagged by preserved demand set $\mathrm{Pres}(\ker(n))$, refuses non-commuting compositions unless explicitly ordered.
3. **Staged Anti-Unification + Cost-Gated Pruning (`Thm. 3`, `Exp. 2`)**: Cluster $\to$ 1st-order `lgg` $\to$ 2nd-order head-variable `lgg` $\to$ recursive `iter` detection $\to$ **mandatory pruning** of subsumed lower-order constructors + full-cost check (including interpreter delta!).
4. **GFP Partial-Congruence Type Synthesizer (`Thm. 4A`)**: Derives minimal intrinsic types (including ad-hoc polymorphism) from untyped partial operational traces.
5. **Ehresmann Object-Free Category Detector (`Thm. 4B`)**: Recovers `Ob`, `dom`, `cod`, and flags zigzag non-difunctionality obstructions directly from opaque partial magmas.
6. **Receipt-Driven Policy Gate + Operator-Incompleteness Escalator (`Thm. 5–6`)**: Benchmarks every learned model against deterministic break-even $(Q_I-Q_h)c_V > C_{\text{model}} + Q_I c_{\text{inf}} + (1-r)Pv$, detects meta-collisions and `D_sel(p)=∅` failures, and escalates from policy tuning to feature/operator acquisition.

### I. Catalogue of Invalid Implications & Counterexamples
1. `Cosine similarity = 1.000` $\not\Rightarrow$ mathematical equivalence (`d01` vs. `d03`, `d09` vs. `d10` in Exp. 1).
2. `AST skeleton isomorphism` $\not\Rightarrow$ theorem validity (`d04: a - b = b - a` matches `d01: a + b = b + a` in Exp. 1 yet is false in `Nat`).
3. `Zero-score exact retrieval` $\not\Rightarrow$ fallback correctness (naive `argmax` over all-zero scores fabricates alphabetical false hits).
4. `Hash-consed DAG sharing` $\not\Rightarrow$ corpus compression on small/diverse terms (`L0+DAG` = 1313b vs. 600b raw in Exp. 2!).
5. `Valid generalization (lgg)` $\not\Rightarrow$ economical compression (`G1` = 623b loses $-23$b; unpruned `S1+S2` = 610b loses $-10$b).
6. `Higher-order unification` $\not\Rightarrow$ lower total cost (`OrdHom` 3rd-order = 494b / 1926b **loses** to Stage 2 `M1,M2` = 440b / 1650b!).
7. `Idempotent n₁, n₂` $\not\Rightarrow$ idempotent composition $n_2\circ n_1$ or demand preservation ($|X|=3$ & $|X|=4$ countermodels, Exp. 4B).
8. `Single global normal form` $\not\Rightarrow$ simultaneous preservation of incompatible demands (Thm. 2(2), Exp. 4C).
9. `Unique coarsest sufficient index` $\not\Rightarrow$ exists inside a restricted index class $\mathcal{F}$ (Exp. 6C), nor equal minimal feature subset sizes (Exp. 6B).
10. `Single symmetric embedding` $\not\Rightarrow$ represents conflicting or asymmetric demands in *any* dimension (Thm. 5(3)).
11. `Unverified pair` $\not\Rightarrow$ negative training example; `random split` $\not\Rightarrow$ mathematical transfer.
12. `More parameters` $\not\Rightarrow$ better discovery policy (83-param MLP breaks even at 273q vs. 21q for 5-node DT; *every* policy over `I_meta0` fails 24/24 ceiling, and even an oracle fails 12/12 on Family 3!).
13. `Difunctional + Identities + Associativity` $\not\Rightarrow$ Category (`CM4` violates `(C2)`); `C1`, `C2`, `C3` are pairwise independent.
14. `Extensional collapse under universal interpreter U` $\not\Rightarrow$ equal practical discovery cost (exponential $\Omega(K b^\ell)$ vs. $O(C_{\text{acq}} + K(b+1))$ gap, Thm. 6(3)).

---

## J. What AlephIR Could Actually Discover Using These Results

Without continuous LLM access, deploying these mechanisms on top of AlephIR's existing native Lean exporter, DAGs, and verifier allows it to autonomously:
1. **Maintain demand-relative multi-indexes** (exact/def-norm/subtree/substitution/dependency/asymmetric two-map) with automatic collision logs rather than guessing a monolithic 256-dim vector representation.
2. **Mine 1st-order, 2nd-order, and recursive constructors across operator namespaces** (like `Hom`, `AntiHom`, and `iter`), *automatically prune* subsumed intermediate abstractions, reject over-abstracted tags like `OrdHom` when call overhead dominates, and transfer verified schemas to unseen operators.
3. **Discover minimal intrinsic type partitions and ad-hoc polymorphic signatures** over untyped sub-corpora (revealing where Lean's ambient type annotations exceed demand necessity, and where partiality forces distinct sorts).
4. **Detect hidden small-category structures (and exact non-difunctional obstructions)** inside unlabeled equational/morphism corpora.
5. **Self-route discovery problems using CPU-cheap interpretable policies** trained exclusively on verified/refuted receipts with strict family-split validation, and trigger **operator acquisition** the moment `D_sel(p)=∅` appears — escalating to a quantized local model or external LLM only on verified operator-incomplete obstructions.

---

*Research boundary note: No `lean`/`lake` compiler, PostgreSQL server, or GPU was queried in this sandbox; all finite experiments were executed strictly in Python 3 (`numpy 2.1.3`, `scipy 1.15.2`, `scikit-learn 1.6.1`). All Lean 4 code above is explicitly marked `OPEN (uncompiled)` pending external compilation. Existing AlephIR implementation phases remain untouched.*












## K. The Single Most Important Unresolved Mathematical Obstruction for Round 002

> **The Intensional Generalization of Extensional Obstruction Splitters (Under Simultaneous Joint Cost Accounting)**

Every major positive result in Round 001 terminates at the **exact same boundary**:
- In **Theorem 1 / Exp. 6A**, obstruction-driven refinement *guaranteedly* constructs an exact quotient $q_D$ — **but** its synthesized splitters $s_{y,r}(z) = D(z,y)$ are *extensional oracle lookups*, not compressed structural predicates evaluated directly on unseen expressions $x_{\text{new}}\notin X$.
- In **Exp. 1E**, `eq_arg_pattern` bridged the gap cleanly to held-out `h01..h04`, **yet** synthesizing the relation `(l0==r0, l0==r1, l1==r0, l1==r1)` from the raw AST diff was only prototyped for equality-root shapes.
- In **Exp. 5**, the 5-node `DecisionTree` solved 24/24 unseen-operator problems, **yet** its 6 structural features and the 7th feature `single_head_tree` (resolving Family 2 vs. Family 3) were investigator-supplied templates—not synthesized autonomously from the colliding AST pairs!
- In **Theorem 4A/4B**, minimal typing and category recovery succeeded cleanly on finite **total observation tables**, **yet** real Lean corpora expose only *sparse partial* observations where unseen combinations are `Unk`, not `⊥`.

**Precise mathematical problem for Round 002:**
Given a finite sample $X_0 \subseteq S$, a witnessed obstruction $(x,x',y,y')$ where $I(x)=I(x'), I(y)=I(y')$ yet $D(x,y)\ne D(x',y')$, and a minimal compositional **predicate-synthesis grammar** $\mathcal{G}_{\text{feat}}$ (with explicit charged description cost $|f|$ and evaluation cost $c(f)$):

1. **Formalize the exact minimum-description-length splitter-synthesis problem** (balancing zero training obstruction, low $|f|$, low $c(f)$, and provable transfer bound on held-out mathematical families $X_{\text{hold}}$ under **sparse partial observations** where unqueried pairs are `Unk`).
2. **Prove when an obstruction-repairing *intensional* feature $f\in\mathcal{G}_{\text{feat}}$ exists, when it requires extending $\mathcal{G}_{\text{feat}}$ itself** (closing the loop from *feature selection* to *normal forms for discovery mechanisms*), and **whether the synthesis procedure is itself a demand-relative normal form** over the AST diff space.
3. **Compile and extend the Lean 4 formalization** (`AlephDiscovery001.lean` above) in an environment with `lean`/`lake` to move the draft proofs from `OPEN (uncompiled)` to `CHECKED`.

Until that obstruction is removed, AlephIR can *provably* discover exact quotients over seen corpora, higher-order constructors over term ASTs, intrinsic types over observed partial magmas, and optimal policies over supplied meta-features — **but it cannot autonomously invent the intensional predicates that generalize a witnessed obstruction to unseen mathematics.**
