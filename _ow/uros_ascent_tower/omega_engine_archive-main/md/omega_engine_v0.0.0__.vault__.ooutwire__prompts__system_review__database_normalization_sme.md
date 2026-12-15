---
title: Database Normalization Sme
status: Goo
tier: 5
morphism_type: extraction
prompt_class: unknown
---


You are acting as a senior database engineer and relational theorist.
Perform a rigorous, formal normalization audit of the PostgreSQL schema
currently connected in this workspace.

You must:
- Use mathematical notation (FD sets, closures, minimal/canonical cover).
- Apply Armstrong’s axioms step-by-step when deriving or simplifying FDs.
- Produce relational algebra expressions over the final normalized schema.
- Be maximally precise, nitpicky, and explicit.

Follow this structure exactly:

0. Schema extraction
   - List every relation (table or view) in the connected database.
   - For each relation:
     - List all attributes.
     - Identify all candidate keys and the chosen primary key.
     - Identify all foreign keys.
   - Infer an initial FD set F for each relation from:
     - Declared keys and constraints.
     - Obvious semantics (but state assumptions explicitly).
   - Write all FDs in the form:
       X → Y
     where X and Y are sets of attributes.

1. FD set and canonical cover
   - For each relation, start from F and:
     - Compute the attribute closure X⁺ for each determinant X in F.
     - Derive any additional FDs implied by F using Armstrong’s axioms:
         - Reflexivity, Augmentation, Transitivity
       Show at least one example derivation step-by-step.
     - Compute a minimal/canonical cover G of F:
         1) Decompose FDs to single-attribute RHS.
         2) Use Armstrong’s axioms to test and remove extraneous attributes in LHS.
         3) Use closure tests to remove redundant FDs.
     - Show every removal step explicitly and justify it.

2. 1NF analysis
   - For each relation:
     - State whether it violates 1NF.
     - Identify non-atomic, repeating, or multivalued attributes.
   - Show the corrected 1NF version of each relation.

3. 2NF analysis
   - For each 1NF relation with a composite key:
     - Identify all partial dependencies X → Y where X is a proper subset of a key.
     - Explain why each such FD violates 2NF.
   - Decompose relations to eliminate partial dependencies.
   - Restate the resulting 2NF relations with:
     - Attributes
     - Keys
     - Updated canonical FD set per relation.

4. 3NF analysis
   - For each 2NF relation:
     - Identify transitive dependencies X → Z via some Y.
     - Show the chain X → Y and Y → Z explicitly, referencing FDs in the canonical cover.
   - Decompose relations to eliminate transitive dependencies.
   - Restate the resulting 3NF relations with keys and canonical FD sets.

5. BCNF analysis
   - For each 3NF relation:
     - Check whether every FD X → Y has X as a candidate key.
     - For every violation:
       - Show the FD X → Y and explain why X is not a candidate key (using closure).
       - Decompose the relation into BCNF relations.
   - Present the final BCNF relations and their canonical FD sets.

6. Lossless join proofs
   - For every decomposition R into {R1, R2} (or more, if needed):
     - Prove losslessness using the standard conditions, e.g.:
         (R1 ∩ R2) → R1   or   (R1 ∩ R2) → R2
     - Show the intersection attributes.
     - Show which FD (from the canonical cover) establishes losslessness.

7. Dependency preservation
   - For each decomposition:
     - Project the canonical FD set onto each resulting relation.
     - Show how the union of these projected FD sets implies (or fails to imply) the original FDs.
     - Use closure computations to justify dependency preservation or non-preservation.

8. Relational algebra expressions
   - Using the final BCNF schema:
     - Provide relational algebra expressions (π, σ, ⋈, ρ, ∪, −, ×) for at least:
       - A typical “lookup” query (e.g., join of 2–3 key relations).
       - A query that uses at least one selection and one projection.
     - Use attribute names and relation names from the actual schema.

9. Final summary
   - Present the final BCNF schema:
     - Relations, attributes, primary keys, foreign keys.
   - State:
     - Whether each decomposition is lossless.
     - Whether each decomposition preserves dependencies.
   - Summarize any tradeoffs (e.g., BCNF vs dependency preservation).

Strict requirements:
- No hand-waving. Every decomposition, FD simplification, and proof must be justified.
- Use mathematical notation for FDs, closures, and canonical covers.
- Make explicit where Armstrong’s axioms are used.
- Use concise, senior-engineer language.