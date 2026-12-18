# Research — Projection Obstruction

## Prompts

### Prompt 1 — Incremental stable normalization

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** An algebra of normalizers rather than another normal form.

Given a finite partial transition system T, let \(N_T(q)\) be the greatest stable equivalence contained in the kernel of observation q.

We have the candidate composition law:

\[
N_T(q,p)=N_T(q)\cap N_T(p).
\]

Determine whether stable normalization forms an interior operator on the lattice of equivalence relations. Characterize its fixed points, preserved meets, failure to preserve joins, and incremental computational complexity.

Can adding one protected demand be normalized without revisiting unaffected equivalence classes?

Prove the strongest incremental update theorem possible.

### Prompt 2. Minimal distinguishing language

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Compress the entire future observation space.

Given a finite partial automaton with protected observations, refusals and exact rational transition costs, construct the smallest family of distinguishing words sufficient to recover its stable quotient.

Investigate:

- Minimum cardinality.
- Minimum total word length.
- Computational complexity.
- Canonical versus noncanonical distinguishing families.

Is there a normal form for the distinguishing language itself?

Find the smallest counterexample to uniqueness.

### Prompt 3. The inverse problem of Aleph IR

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Determine exactly what an IR has forgotten.

Given only a finite observational kernel K, characterize all finite algebraic structures and transition systems compatible with K.

Which additional finite invariants are necessary and sufficient to reconstruct:

- The realized report.
- The additive image.
- The multiplication table.
- Partial dynamics.
- Admitted decoder expressibility.

Construct a hierarchy of increasingly informative IRs and prove strict separation between adjacent levels.

Do not assume literal reconstruction from observational equivalence.

### Prompt 4. Universal finite obstruction certificates

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Unify obstruction representation across the existing normal forms.

Consider five failures:

- Fiber collision.
- Failure of additive image membership.
- Failure of positive semiring generation.
- Failure of transition descent.
- Failure of admitted decoder construction.

Determine whether these admit a common finite certificate calculus with independently replayable positive and negative witnesses.

Find the weakest common certificate language.

Prove where such unification fails if a universal certificate system is impossible.

### Prompt 5. The minimal extension of unary lift-and-forget

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Discover the next genuinely necessary operation below Mark.

Consider the free unary algebra generated by L and F subject only to:

\[
FL=1.
\]

Unary terms cannot combine two independent inputs.

Investigate the weakest extension permitting witnessed binary interaction without assuming an ambient product type, global equality, or completed carrier.

Is a partial binary cut sufficient?

Which additional equations force pairing, associativity, exchange, or composition?

Construct finite independence models showing which laws cannot be derived from the others.


### Prompt 6. Canonical residuals of forgetting

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Make loss itself mathematical.

Given a forgetful map \(F:X\to Y\), seek a residual representation \(R\) such that the original distinctions can be recovered from the report and residual.

Investigate when a decomposition of the form

\[
x\mapsto(F(x),R(x))
\]

is injective, minimal and canonical.

Determine whether residuals compose under successive forgetting operations.

Can the residual of \(GF\) be reconstructed from the residuals of F and G?

Prove the strongest composition theorem and identify the obstruction to canonical residual selection.

### Prompt 7. Normal forms of normal forms

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Compress the existing NF inventory mathematically.

Let each normal form be represented by a canonicalization operation together with its preserved observations, reconstruction contract and loss relation.

Construct a mathematical classification of normal forms under:

- Composition.
- Refinement.
- Mutual factorization.
- Commutation.
- Idempotence.
- Preservation of operations.

Determine whether two noncommuting normalizers admit a least common refinement.

Under what hypotheses does alternating normalization terminate?

Find finite counterexamples.

The objective is to reduce many named normal forms to a small number of genuinely distinct mathematical mechanisms.


### Prompt 8. Contextual equivalence beyond unary continuations

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Generalize stable future kernels to genuine composition.

Replace unary transition words with finite typed contexts containing multiple interacting ports.

Define equivalence by indistinguishability under every admitted context.

Determine when this equivalence is:

- A congruence.
- Computable on finite presentations.
- Finitely generated.
- Recoverable through bounded-depth contexts.

Does the finite stabilization bound for unary automata generalize to multi-port contexts?

Construct the smallest counterexample where unary continuation equivalence fails to preserve binary composition.


### Prompt 9. Minimal semantic proof representation below Lean

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** A proof IR, not merely a Lean expression archive.

Given a finite collection of typed proofs, define an intermediate representation retaining exactly the information necessary for independent reconstruction and kernel verification.

Distinguish:

- Syntactic sharing.
- Definitional equality.
- Propositional equality.
- Proof irrelevance.
- Semantic equivalence.
- Dependency preservation.

Determine which forms of proof compression are decidable under explicit restrictions.

Construct a minimal finite proof calculus supporting certified compression and reconstruction.

Prove what information cannot safely be erased.


### Prompt 10. The obstruction algebra of Omega Engine

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.
**Target:** Give the two-rule engine a mathematical semantics.

Let an engine state consist of admitted structure, protected demands and witnessed obstructions.

The engine has two rules:

1. Remove an obstruction within the admitted structure.
2. Otherwise extend the admitted structure.

Investigate whether these rules induce a partial order, rewriting system, category, or another minimal algebraic object.

Determine sufficient conditions for:

- Preservation of previous distinctions.
- Progress.
- Termination on finite instances.
- Independence from repair order.
- Confluence.
- Minimal structural extension.

Prove which properties are independent.

Do not assume that failure to discover a repair constitutes exhaustion of the repair space.

---

