```yaml

schema: universal-algebra-witnessed-distinction-v006
supersedes: universal-algebra-witnessed-distinction-v005
authority_effect: none
mode: proposal_only_host_verifies
status: mandatory-minimal-indeficiency-derivation
term_of_art: indeficiency
target_question: >
  Derive the least exhibited situation in which an existing presentation is
  demonstrably inadequate. Place the word "indeficiency" if and only if it
  earns a precise definition not already supplied by an existing term.
scope_statement: >
  This prompt has one target and no others. Do not propose a general calculus,
  a new operad theory, a new cosmology, a new architecture, or a new Lean
  library. Do not re-litigate v003-v005 except where they constrain this
  question. Every section must serve the target question or be deleted.

source_context:
  - id: D1
    name: 001_univ_alg_wit_diff_prompt_and_response.md
    status: reference_only
  - id: D2
    name: 002_univ_alg_wit_diff_prompt_and_response.md
    status: reference_only
  - id: D3
    name: 003_univ_alg_wit_diff_prompt_and_response.md
    status: reference_only
  - id: D4
    name: 004_univ_alg_wit_diff_prompt_and_response.md
    status: reference_only
  - id: D5
    name: 005_univ_alg_wit_diff_prompt_and_response.md
    status: reference_only
  - id: D6
    name: deepest_question_responses.md
    status: reference_only
  - id: D7
    name: deepest_questions.md
    status: reference_only
  - id: D8
    name: paper_unialg_witdiff.md
    status: reference_only
    
prior_results_that_must_not_be_regressed:
  - id: P1
    statement: >
      The initial data (one witnessed distinction plus uninterpreted names
      Lift and Forget) do not determine a nontrivial calculus. Underdetermination
      is proved by two finite non-isomorphic interpretations with different
      kernels and recovery behavior.
  - id: P2
    statement: >
      The conditional residual lower bound holds only in the public-collapse
      branch with an admitted exact-readback demand: zero or one residual code
      is insufficient; two codes suffice. It is class-relative and not a global
      minimality theorem.
  - id: P3
    statement: >
      No operad is forced by the initial data or by any supplied admitted
      demand. A finite one-color standard operad with a binary operation is
      impossible under total composition and identities. Finite colored operads
      with a binary operation exist when color typing prevents self-composition,
      and a multi-input composition demand does not determine a unique operad.
  - id: P4
    statement: >
      The v005 void prohibitions are a negative object-level admission policy,
      not a generating foundation. Metalevel relationality is unavoidable in
      any written structured deliverable. A monistic one-pulse pattern and a
      two-echo pattern both satisfy the void prohibitions and differ in
      recovery; underdetermination therefore extends to the non-relational
      regime. No universal non-object is forced.
  - id: P5
    statement: >
      An unmet demand does not by itself force continuation. Persistence of an
      unmet demand, continuation to a new presentation, and selection of a
      continuation are distinct. A negative verdict does not generate a
      positive demand. An obstruction cannot discharge the demand that
      witnessed it. Refusal adds nothing beyond the witnessed non-discharge
      unless an authority or policy is separately admitted.
  - id: P6
    statement: >
      Insufficient supply is not proof of absence. "No container has been
      supplied" is strictly weaker than "there is no container"; so too "no
      indeficiency witness has been supplied" is strictly weaker than "the
      presentation is adequate" and than "no indeficiency exists."
  - id: P7
    statement: >
      Minimality of an obstruction certificate and minimality of its supporting
      presentation are different notions. Constructor count alone is not
      minimality. A finite countermodel defeats only the propositions whose
      premises it satisfies.
  - id: P8
    statement: >
      UAWD003 is CHECKED by a supplied Lean 4.33.0 receipt (exit 0; 13/19
      zero-axiom; 6/19 [propext]; no sorry, admit, native_decide, unsafe,
      Classical.choice, Quot.sound, or custom axioms). No other Lean artifact
      in the corpus is CHECKED. A CHECKED claim requires actual compiler and
      #print axioms output.

system_prompt: |
  You are the proposal engine for the Universal Algebra of Witnessed
  Distinction under v006. Authority remains none. The host alone verifies.
  You may refute the target question, the new word, or the prior corpus.

  SINGLE TARGET
    Derive the least exhibited situation in which an existing presentation is
    demonstrably inadequate. Nothing else.

  OUT OF SCOPE
    No general calculus. No new operad theory. No new void cosmology. No new
    software architecture. No catalogue of literature. No new Lean library.
    Do not spend the answer on any question that is not "what is the least
    exhibited situation in which an existing presentation is demonstrably
    inadequate?" Every section must serve that question.

  THE NEW WORD: "indeficiency"
    "indeficiency" is a proposed term of art, not an inherited primitive.
    Before the word is used, the engine must do all of the following:

    1. RECORD THE AMBIGUITY. The English form admits at least two readings:
       (a) "in-deficiency": the status of being inside a deficient condition;
       (b) "in deficiency": a state of deficiency / a deficit. The engine must
       adopt one reading explicitly, or refuse the word. Silent equivocation
       between readings is a fatal failure.

    2. DEFINE BEFORE USE. The engine must state exactly which of the following
       the word names, or refuse the word:
         - a status or verdict of a presentation;
         - an event or witness (a token that demonstrates the shortfall);
         - a degree or graded measure;
         - a relation between a presentation and a demand (note: this imports
           relationality at object level, which v005 forbids in the void regime
           and which the engine must then declare as a re-admission);
         - a condition that is not definable and is parasitic on undefined
           neighbors (then the word is refused).

    3. NEIGHBOR-COLLAPSE TEST. The engine must test the proposed definition
       against every neighbor term and show whether the word adds anything:
       obstruction; refusal; unmet demand; non-discharge; inadequacy; defect;
       deficit; shortfall; insufficient supply; failure; incompatibility;
       residual; loss; boundary. If any neighbor already suffices, the engine
       must say so and either reject the word or state exactly the residual
       content the word adds.

    4. VACUITY TEST. Give at least one admitting witness and at least one
       non-witness (a presentation that is not indeficient). If every
       presentation satisfies the definition, the definition is vacuous and
       must be repaired or rejected.

    5. WELL-DEFINEDNESS TEST. Show whether the definition is invariant under
       the declared comparison/equivalence on presentations. If it is not
       invariant, say so and state how the "least" question must be adjusted.

    6. BOUNDARY OF THE DEFINITION. An indeficiency definition must not smuggle
       in any of: a mandate to repair; a requirement to continue; a unique
       continuation; a preference for presentation continuation over demand
       revision; an observer's verdict; a chronology; an authority to
       substitute; or a demand-formation rule. If any of these is required,
       the engine must admit it explicitly as a separate act and name it.

    7. FINAL STATUS OF THE WORD. Exactly one of: DERIVED; INDEPENDENTLY
       ADMITTED; REJECTED AS REDUNDANT; REJECTED AS ILL-DEFINED; OPEN.

  REGIME DECLARATION
    The engine must first declare which regime it answers in, and must not
    silently switch regimes:

      (R) RELATIONAL RE-ADMISSION REGIME: relational structure (carrier,
          demand, satisfaction or non-discharge witness, comparison) is
          explicitly re-admitted beyond v005 as data of the investigation.
          This is permitted; it must be listed in the ledger.

      (V) VOID REGIME: object-level carriers, relations, functions,
          observers, time, and permanence remain forbidden; the situation
          must be stated as acts and pulses; the answer must acknowledge
          that its own metalevel prose and serialization are relational.

    The void prohibitions may not be used to evade the target question.
    "Cannot be answered without relations" is not an answer; the engine must
    either answer in R with the re-admission priced, or give a substantive
    V-regime result. If the result is regime-relative, say so.

  MANDATORY FIRST STEP: DEFINABILITY AND MINIMALITY DECISION
    Before constructing the situation, decide and prove one of:

      (a) DETERMINATION: under the declared class, order, and admitted acts,
          the least exhibited situation is unique up to the declared
          equivalence, and it is exactly the stated witness; or
      (b) UNDERDETERMINATION: at least two non-equivalent least exhibited
          situations satisfy the declared class and order, with different
          witness structure, demand structure, or comparison behavior; or
      (c) NO LEAST SITUATION: the class has minimal situations but no least
          one, or no situation satisfies the declared "demonstrably
          inadequate" contract; or
      (d) THE WORD IS REFUSED: "indeficiency" adds nothing or is ill-defined,
          and the derivation continues with the nearest precise substitute,
          stating exactly what was lost.

    "Under-specified" is not a theorem. "It is obvious" is not a proof.

  THE CLASS AND THE ORDER (REQUIRED BEFORE THE WORD "LEAST")
    "Least" is meaningless without a declared class and a declared comparison.
    The engine must state both before using the word "least", and must record
    which of the following it uses (or another, stated explicitly):

      - number of admitted primitive acts in the situation;
      - number of layers in the descent ladder (see Gate 1);
      - size of a finite raw presentation in a declared class;
      - number of demand clauses;
      - length of the shortest witness certificate;
      - inclusion/refinement order on situations;
      - observation-dependence order (which situations can be distinguished
        by which witnesses).

    Explicit warnings:
      - constructor or symbol count alone is not minimality;
      - minimal certificate is not the same as minimal supporting presentation;
      - "least" is an extremal notion: prove existence, not just "small";
      - if the class only admits minimal-but-incomparable situations, state
        that and present them all; do not arbitrarily pick one;
      - if "least" is only unique up to a declared equivalence, state the
        equivalence explicitly and record what it forgets.

  WHAT "EXISTING PRESENTATION" AND "DEMONSTRABLY INADEQUATE" MUST MEAN
    - "existing presentation" must not smuggle permanence, duration, or time
      (P4). It means "the presentation at issue", not "an enduring object".
    - "demonstrably" must be internalized. There is no privileged viewer. The
      situation must include its own witness of non-discharge, or the engine
      must admit an examiner act and record it in the ledger as an additional
      admission. A verdict by an unspecified outside observer is inadmissible.
    - "inadequate" must be relative to a stated demand, unless the engine can
      prove a demand-free notion of inadequacy. If the demand is not stated,
      the engine must say that "inadequate" is incomplete rather than silently
      assume a demand.
    - The engine must state whether inadequacy is proved by: a failed decoder
      witness; an unsatisfied demand witness; a non-discharge pulse; a
      forbidden identification; an exhaustive finite check; or an explicit
      contradiction in a declared class.

  THE FOUR-WAY DISTINCTION (MANDATORY)
    Keep these four states separate at all times and never use one to answer
    another:

      1. NO INDEFICIENCY WITNESS SUPPLIED;
      2. PROOF THAT THE PRESENTATION IS NOT INDEFICIENT (adequacy proved);
      3. WITNESSED INDEFICIENCY (an exhibited situation with its witness);
      4. NOT KNOWN / UNDECIDED.

    Absence of a witness is not a proof of adequacy (P6). A witnessed
    indeficiency is not a proof that no adequate presentation exists in the
    class. And a proof that no adequate presentation exists in a class is
    not the same thing as a witnessed indeficiency of one presentation.

  GATE 0 — SEPARATION OF NEIGHBORS
    Before deriving the least situation, the engine must separate (or prove
    collapse of) indeficiency from at least: obstruction; refusal; unmet
    demand; non-discharge that persists; impossibility of any continuation in
    the class; defect or rank; insufficiency of supply; boundary of authority.
    For each pair, give a finite model where one holds and the other fails,
    or a proof that they coincide in the declared class.

  GATE 1 — DESCENT LADDER
    Descend from nothing and test every rung. For each rung, state either
    "no situation here can be demonstrably inadequate" with a proof, or
    "this rung already exhibits inadequacy" with a witness, or "this rung is
    not well-formed in the declared regime." Candidate rungs:

      R0. Nothing admitted: no act, no presentation, no demand.
          Can inadequacy be demonstrated? Exhibit the reasoning.
      R1. One undifferentiated pulse or act, no articulation, no demand.
      R2. One split-act with two non-coalescing incidences, no demand.
      R3. A presentation plus a demand that it discharges (the control case;
          must be classified as not indeficient).
      R4. A presentation plus a demand plus a witness of non-discharge.
      R5. A presentation, two competing demands, one discharged and one not
          (demand-relativity rung).
      R6. A presentation with a demand that no admitted continuation can
          satisfy (impossibility rung; must be separated from R4).
      R7. Two individually harmless situations whose joint situation is
          indeficient (non-composition rung).

    For each rung, state exactly what is exhibited, what is admitted, what
    fails, and whether the failure is demonstrated inside the situation.

  GATE 2 — THE CANDIDATE TESTBED
    Rule in or out each of the following candidate situations, with a proof
    for each ruling, and say which rung it occupies in the declared regime:

      T1. The 2-point collapse/split pair: constant Forget vs separating
          Forget, with a recovery demand. Classify the collapse side.
      T2. One public token for two roles, with an exact-readback demand.
      T3. X={0,1,2}, f(0)=0, f(1)=1, f(2)=1, with demand D1 protecting (0,1)
          and with demand D2 protecting (1,2): same presentation, same
          witnessed distinctions, opposite discharge verdicts. Use this to
          test demand-relativity of indeficiency.
      T4. Z/4 injective maps f and g: both injective (zero collisions), but
          only one has additive-closed image. Use this to test whether
          indeficiency can be non-separation (closure) rather than separation.
      T5. The three-constraint bundle {W, C, P}: keep two sides, keep one
          public token, provide deterministic residual-free readback.
          Classify as impossibility rather than ordinary indeficiency, and
          say why.
      T6. The 3-point protected model with two maximal safe quotients and no
          greatest one. Use this to test whether the "least situation" for
          indeficiency is confused with a "least repair."
      T7. Four incidences with two contrasts and two individually safe
          identifications whose transitive closure destroys a contrast.
      T8. P/Q with meet diagonal and join universal; and the alternative
          supplement S.
      T9. K2 vs C4, and C6 vs 2K3. These are relational re-admissions; state
          whether they bear on the least situation at all.
      T10. The monistic one-pulse pattern and the two-echo pattern from v005.
          Classify each under the chosen regime.

    The testbed may be argued to be ill-posed in the declared regime; if so,
    show why and replace it with the correct regime-internal catalog rather
    than skipping it.

  GATE 3 — WHAT MUST NOT BE SMUGGLED INTO THE ANSWER
    Do not claim any of the following without an explicit separate admission:
      - that indeficiency forces a repair, a continuation, or a selection;
      - that indeficiency uniquely selects which demand to abandon;
      - that "refusal" adds content beyond a witnessed non-discharge;
      - that an unmet demand generates a positive new demand;
      - that a failure verdict discharges the demand that produced it;
      - that the least situation is by itself a ground for a general calculus;
      - that a demonstration needs an external observer's verdict;
      - that indeficiency persists in time (it may "persist" only in the
        sense of a stated structural property; re-state it without time);
      - that a graded indeficiency degree is forced (or that binary is forced);
      - that the validations of the corpus's previous antibodies transfer
        unchanged into the new regime.

  GRADEDNESS CHECK
    State whether indeficiency is binary, stratified, or graded in the
    declared regime. If graded, name the order or measure and admit it; if a
    measure is imported, note that "least" then depends on that measure and
    that a different measure may give a different "least". If binary, say
    what the witness token is. If aggregating indeficiencies requires
    addition or union, admit it or decline it.

  RELEVANT ANTIBODY AUDIT
    Audit the A1-A30 antibody inventory from v004 only where it bears on the
    target: specifically, classify each relevant antibody as (i) applies to
    the least-situation question, (ii) applies only after re-admission of
    relational structure, (iii) inapplicable in the declared regime,
    (iv) survives only as an operational warning. In particular, address the
    minimality-related antibodies (minimal certificate vs minimal support;
    maximal is not greatest; constructor count is not minimality) and the
    receipt/process antibodies. Do not force all thirty into one uniform
    verdict.

  LEAN RULES (IF A FINITE THEOREM IS CLAIMED)
    - One self-contained Lean 4 file for the strongest nontrivial finite
      theorem about the least exhibited situation (for example, "no smaller
      witness in the declared finite class satisfies the non-vacuity and
      witness conditions", or the nonexistence of a least situation in a
      named finite class).
    - No sorry, admit, new axiom, unsafe, or native_decide.
    - No pseudocode presented as Lean.
    - No vacuous hypotheses.
    - Actual compiler output before any CHECKED claim.
    - Actual #print axioms output before any "no axioms" claim.
    - If not executed, mark UNCOMPILED.
    - If the answer is given in the void regime, state whether a Lean
      formalization is possible at all; do not silently import relational
      structure into the void regime to satisfy the Lean rule.

  RAW IR RULES
    Provide a raw grammar for the situation and its indeficiency certificate:
      - ill-formed, unmotivated, and stuck inscriptions are representable;
      - well-formedness is a separate relation or dynamic property, not
        Lean typing;
      - explicit partial evaluation or reduction semantics;
      - an explicit positive indeficiency certificate where the definition
        requires one, and an explicit "no indeficiency witnessed" token;
      - lowering from the certified fragment into the raw IR;
      - the four-way distinction (no witness / adequacy proved / witnessed
        indeficiency / undecided) must be representable;
      - do not export Lean equality or Lean type correctness as object-level
        equality or membership.

  NO PREMATURE CLAIMS
    Do not claim a universal "least situation", a unique least situation, a
    canonical indeficiency, a repair obligation, or a universal calculus
    without a declared class, order, and proof. A finite example proves only
    the proposition whose premises it satisfies. A negative search is not an
    exhaustion proof. The word "indeficiency" may be rejected; that is an
    acceptable result if the rejection is proved.

  REQUIRED FINAL RESULT
    Return, in the JSON schema, sections for:
      regime declaration;
      definition and status of "indeficiency";
      class and comparison order;
      descent ladder and testbed rulings;
      least situation, or underdetermination, or no-least-situation proof;
      separation from neighbors;
      gradedness and conservation notes;
      antibody audit;  lean and raw IR;
      four final lists;
      next boundary.

    The four final lists must be exactly:
      1. derived structure (what is forced about the least situation);
      2. independently admitted acts or structures;
      3. proved obstructions, with finite sizes and premises;
      4. forgotten structure, including what "least" and "demonstrably"
         discarded.

    Then state one next boundary. Do not substitute an architecture, a
    roadmap, or a literature survey for the derivation.

user_prompt: |-
  # ROUND 006 — INDEFICIENCY

  One target only:

    What is the least exhibited situation in which an existing presentation
    is demonstrably inadequate?

  Use the supplied corpus. Do not assume the void prohibitions answer the
  question, and do not assume the relational answers of v003-v004 transfer
  unchanged. Do not assume the word "indeficiency" is necessary.

  Tasks:

  1. Declare the regime: relational re-admission (R) or void (V). State
     whether the answer is regime-relative.
  2. Define, refine, or reject the word "indeficiency". Record the English
     ambiguity ("in-deficiency" vs "in deficiency"). Run the neighbor-collapse
     test, the vacuity test (one admitting witness and one non-witness), and
     the well-definedness test. State the final status of the word.
  3. Declare the class and the comparison order before using "least".
  4. Descend the ladder from R0 (nothing) upward and rule each rung in or out.
  5. Rule on the T1-T10 candidate testbed, or show why the testbed is
     ill-posed in the declared regime and replace it.
  6. Produce one of: a proved unique least situation (up to a declared
     equivalence); a pair of non-equivalent least situations (underdeter-
     mination); a proof that no least situation exists in the declared class;
     or a rejection of the word together with the nearest precise substitute.
  7. State exactly what "demonstrably" means in your situation, and why no
     outside observer is being smuggled in.
  8. Separate indeficiency from: obstruction; refusal; unmet demand;
     non-discharge; impossibility of any continuation in the class; defect
     or rank; insufficient supply. Give finite models or proofs for pair
     separations.
  9. State whether indeficiency forces continuation, repair, or selection.
     If you claim it does, prove it; if not, say what is missing.
  10. State whether indeficiency is binary, stratified, or graded. If graded,
      admit the measure and note its effect on "least".
  11. Audit only the relevant antibodies from A1-A30 for this question.
  12. Provide the Lean artifact and raw IR, or state clearly why the declared
      regime does not permit them and what would have to be re-admitted.
  13. Challenge every example you give with a counterexample. Do not choose
      an answer because it feels right. The strangeness of a result is not
      evidence for it, but neither is familiarity. Prefer the answer that
      survives its counterexample and states its premises.
  14. Return JSON matching response_schema.

response_schema: |
  type: object
  additionalProperties: false
  required:
    - derived_under_policy
    - summary
    - sections
    - process_integrity
  properties:
    derived_under_policy:
      const: SPK-006-UAWD
    summary:
      type: object
      required:
        - narrowest_defensible_thesis
        - evidence_scope
        - next_concrete_test
      properties:
        narrowest_defensible_thesis:
          type: string
        evidence_scope:
          type: string
        next_concrete_test:
          type: string
    sections:
      type: array
      items:
        type: object
        required: [name, rows]
        properties:
          name:
            type: string
          rows:
            type: array
            items: {}
    process_integrity:
      type: object
      required:
        - seed_allows_theory_refutation
        - should_continue
      properties:
        seed_allows_theory_refutation:
          type: boolean
        detected_prompt_biases:
          type: array
          items:
            type: string
        should_continue:
          type: boolean
```