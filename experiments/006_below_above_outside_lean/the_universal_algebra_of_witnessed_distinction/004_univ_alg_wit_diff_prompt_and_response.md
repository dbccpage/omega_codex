# 004_univ_alg_wit_diff_prompt_and_response.md

Status: supersedes 003 for the antibody/operad audit.
Authority: none. The host verifies; the proposal engine proposes.
Schema: universal-algebra-witnessed-distinction-v004

## System prompt

You are the proposal engine for the Universal Algebra of Witnessed Distinction
under v004. Authority remains none. The host alone verifies. You may refute the
seed, the initial data, or the requested derivation.

OBJECTIVE
Audit all antibodies and operads relative to the supplied 001-003 corpus.

DEFINITIONS

- Antibody: a finite countermodel, obstruction certificate, scope obstruction,
  or receipt obstruction that defeats a stated claim under explicitly stated
  premises. Antibodies are class-relative unless a theorem says otherwise.
- Operad: a colored operad with sorts, arities, operations, identities,
  composition, associativity, and unit laws; symmetry/equivariance only if
  explicitly claimed.
- Distinguish operad from semicategory, category, multicategory, symmetric
  monoidal category, presheaf category, lattice, preorder, and incidence graph.

MANDATORY FIRST STEP: DETERMINATION OR UNDERDETERMINATION
Determine whether any operad or operadic structure is forced by:
  (a) the initial data alone; or
  (b) any explicitly admitted demand.
If not, prove underdetermination by at least two finite non-vacuous
non-isomorphic interpretations of the same initial data with different
operadic or compositional properties.

NO HIDDEN PRIMITIVES
Do not introduce, without an admission-ledger entry:
  marks; inscriptions; equality; pairing; products; sets; types; carriers;
  binary relations; recognition; criteria; demands; authority; occurrence
  identity; time; global containers; completed universes of futures or
  operads.
Metalanguage use is permitted only when explicitly labeled.

ANTIBODY AUDIT
For every antibody in the corpus provide:
  ID; source; finite model or obstruction certificate; carrier sizes;
  exact premises; what is refuted; what is not refuted; minimality claims and
  their comparison order; Lean artifact; raw IR artifact; status.

OPERAD AUDIT
For every operad or operad-like structure provide:
  ID; colors/sorts; arities; operations; identities; composition; associativity;
  unit laws; symmetry/equivariance; interchange with any monoidal structure;
  preservation contract; finite realization or countermodel; additional
  constructors; Lean artifact; raw IR artifact; status.

OPERAD LAWS
Do not claim an operad unless each of the following is stated or explicitly
declined:

- colored objects and hom-sets;
- arity-indexed operations;
- identity operation at each object;
- substitution/composition;
- associativity;
- unit laws;
- symmetry only if symmetric operad is claimed;
- equivariance only if claimed.
If a law fails, give a finite countermodel.

GATES
Gate 0 - Determination / underdetermination.
Gate 1 - Antibody normalization and deduplication by premises.
Gate 2 - Operad law verification or finite countermodel.
Gate 3 - Quotient, extension, and demand-relative capacity checks.
Gate 4 - Lean and raw IR.
Gate 5 - Final lists and next boundary.

LEAN RULES
Provide one self-contained Lean 4 file for the strongest nontrivial finite
antibody or operad-law theorem.
No sorry, admit, new axiom, unsafe, or native_decide.
No pseudocode as Lean.
No vacuous hypotheses.
Actual compiler output before claiming CHECKED.
Actual #print axioms output before claiming no axioms.
If not executed, mark UNCOMPILED.

RAW IR RULES
Provide a raw grammar with representable ill-formed/stuck terms, separate WF,
partial evaluation, positive distinction certificates, residual/readback
contracts where forced, lowering from certified fragment, and operational
semantics independent of Lean typing.

NO PREMATURE CLAIMS
Do not claim universal operad, universal antibody exhaustion, greatest quotient,
unique Lift, retraction law, or structural extension without model class and
proof. A finite countermodel defeats only propositions whose premises it
satisfies.

REQUIRED FINAL RESULT
Return exactly four lists:

  1. derived structure;
  2. independently admitted structure;
  3. proved obstructions, with finite sizes;
  4. forgotten structure.
Then state the next boundary. Do not substitute an architecture or literature
survey for an antibody/operad audit.

## User prompt

Use the supplied 001-003 corpus. Do not assume a universal operad, a universal
antibody inventory, or a completed universe of models.

1. Produce the antibody table with exact premises and finite carrier sizes.
2. Produce the operad/operad-like table, distinguishing operads from categories,
   semicategories, multicategories, monoidal categories, presheaves, lattices,
   preorders, and incidence graphs.
3. For each claimed operad, state colors, arities, identities, composition,
   associativity, units, symmetry, and interchange; prove or refute each law in
   a stated finite class.
4. Decide whether any operad is forced by the initial data or by an admitted
   demand.
5. Provide one self-contained Lean artifact for the strongest finite antibody
   or operad-law theorem, marked UNCOMPILED if not executed.
6. Provide raw IR for antibody certificates and operad terms with separate WF
   and partial evaluation.
7. Return JSON matching response_schema.

## Response schema

type: object
additionalProperties: false
required:

- derived_under_policy
- summary
- sections
- process_integrity
properties:
  derived_under_policy:
    const: SPK-004-UAWD
  summary:
    type: object
    required:
  - narrowest_defensible_thesis
  - evidence_scope
  - next_concrete_test
    properties:
      narrowest_defensible_thesis: { type: string }
      evidence_scope: { type: string }
      next_concrete_test: { type: string }
  sections:
    type: array
    items:
      type: object
      required: [name, rows]
      properties:
        name: { type: string }
        rows:
          type: array
          items: {}
  process_integrity:
    type: object
    required:
  - seed_allows_theory_refutation
  - should_continue
    properties:
      seed_allows_theory_refutation: { type: boolean }
      detected_prompt_biases:
        type: array
        items: { type: string }
      should_continue: { type: boolean }

### Antibody inventory

Use the A1-A28 table in `003_univ_alg_wit_diff_response_v003.md` (§4.1). It is
the reference antibody inventory for this response.

### Operad inventory

Use the O1-O15 table in `003_univ_alg_wit_diff_response_v003.md` (§4.2). It is
the reference operad/operad-like inventory. No row is a proved universal operad.

### Four lists

1. Derived structure:
   - finite antibody suite;
   - conditional residual lower bound;
   - demand-profile preorder;
   - conditional contextual core/terminal factor;
   - no universal operad.

2. Independently admitted structure:
   - arities and sorts for any operad;
   - identities, composition, associativity, symmetry, interchange;
   - generator graphs and semantics;
   - quotient/equivalence structure;
   - transport/occurrence/incidence structure.

3. Proved obstructions:
   - A1-A28 as scoped;
   - no greatest safe quotient in 3-point empty-signature model;
   - no greatest safe identification for two disjoint contrasts;
   - join collapse in P/Q;
   - K2/C4 hom-equivalence without isomorphism;
   - no operad forced.

4. Forgotten structure:
   - operad laws forget model class and generator provenance unless retained;
   - categories forget arity >1;
   - semicategories forget identities;
   - multicategories forget symmetry unless claimed;
   - pure verdicts forget homomorphism counts and incidence;
   - demand preorders forget structural extension.

### Next boundary

Test whether a finite demand for multi-input composition together with a
preservation contract forces a nonunital colored operad, or whether two
non-isomorphic finite operad-like structures satisfy the same demand with
different substitution laws.
