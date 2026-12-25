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

## Response Fugu Max V2

{
  "derived_under_policy": "SPK-006-UAWD",
  "summary": {
    "narrowest_defensible_thesis": "In the explicitly re-admitted relational regime, a finite situation can exhibit an existing presentation's inadequacy by containing a stated demand and an internal witness that the presentation does not meet it. The proposed word “indeficiency” adds no demonstrated content beyond witnessed non-discharge, so it is rejected as redundant. Under the stated witness-preserving, type-preserving subrecord order, there are non-equivalent minimal examples but no least situation.",
    "evidence_scope": "This proposal uses the claims P1–P8 and candidate descriptions embedded in the prompt. The referenced D1–D8 documents and the A1–A30 inventory were not supplied as readable source material here; claims that depend on their omitted details are marked conditional or unresolved.",
    "next_concrete_test": "Supply the exact definitions of the T4, T5, T7–T9 structures and the A1–A30 inventory, then test the proposed witness-preserving order against those definitions and compile the included Lean fragment."
  },
  "sections": [
    {
      "name": "regime_declaration",
      "rows": [
        {
          "regime": "R — RELATIONAL RE-ADMISSION",
          "re_admitted": [
            "A finite carrier or presentation, when the example needs one.",
            "A stated demand and a satisfaction/non-discharge predicate.",
            "An internal, finite witness of non-discharge.",
            "An isomorphism notion and a type-preserving subrecord comparison."
          ],
          "regime_relative": true,
          "demonstrably": "The situation includes data that verify the failure claim: for example, equal public codes for distinct roles under exact readback, or a sum outside the presented image under an additive-closure demand. No outside observer's verdict is part of the object-level certificate. Host verification of a submitted certificate is a separate metalevel act.",
          "void_regime_note": "This answer does not purport to derive an object-level witness in V. In V, such relational data remain forbidden; its acts-and-pulses descriptions do not by themselves state a demand or certify its non-discharge. The metalevel serialization of this answer is relational."
        }
      ]
    },
    {
      "name": "definition_and_status_of_indeficiency",
      "rows": [
        {
          "ambiguity": "The English permits “in-deficiency” (a status inside a deficient condition) and “in deficiency” (a state of deficit). The proposed reading tested here is “in deficiency”: a presentation fails a demand."
        },
        {
          "candidate_definition": "The nearest precise substitute is witnessed non-discharge: a record (P,D,w), where P is the presentation at issue, D is a stated demand, and w is an internal witness that P does not satisfy D. This names a witnessed condition, not a degree, repair instruction, or authority verdict."
        },
        {
          "neighbor_collapse": "The definition collapses to witnessed non-discharge and, when “unmet demand” means the proposition that D is unsatisfied, to a certified unmet demand. It does not establish a new status with residual content. “Indeficiency” is therefore rejected rather than used as a new primitive."
        },
        {
          "vacuity_test": "Admitting witness: a one-token presentation encodes two distinct roles r and s as the same token; under exact readback, r≠s witnesses failure. Non-witness: a presentation that separates the demanded pair and has a decoder recovering both roles satisfies that demand. The substitute is not vacuous."
        },
        {
          "well_definedness": "Witnessed non-discharge is invariant under isomorphisms preserving the presentation, demand, and witness. It is not invariant under a coarser comparison that forgets the demand: T3 has the same f but opposite verdicts for D1 and D2. Any comparison forgetting D must therefore not be used to call the presentation adequate or inadequate."
        },
        {
          "boundary": "The definition entails no repair, continuation, selection among continuations, demand revision, chronology, persistence, observer verdict, authority to substitute, or rule for forming demands. Each would require a separate admission."
        },
        {
          "final_status": "REJECTED AS REDUNDANT"
        }
      ]
    },
    {
      "name": "class_and_comparison_order",
      "rows": [
        {
          "class": "C is the class of finite, explicitly typed witness records. A member contains a presentation P, one stated demand D, and a positive finite witness w of non-discharge. The demand and witness types are retained as semantic data; examples include exact readback and additive closure. This is a class of exhibited failures, not of all presentations or all possible repairs."
        },
        {
          "equivalence": "Isomorphism preserving the presentation, demand type and content, witness type and content, and all maps/operations used by them. It forgets only names of elements and other structure carried along by such an isomorphism."
        },
        {
          "order": "P≼Q iff P embeds as a witness-preserving subrecord of Q, including preservation of the demand and witness types. A least situation would be a member L with L≼Q for every Q in C. A minimal situation has no strictly smaller member. This is a partial order, not a constructor-count measure."
        },
        {
          "minimality_warning": "The number of constructors or symbols is not the comparison. A certificate's minimality is not a theorem about the least presentation supporting it. The examples below are minimal only in C under this stated subrecord order."
        }
      ]
    },
    {
      "name": "descent_ladder",
      "rows": [
        {
          "rung": "R0",
          "ruling": "No situation here can meet the declared contract.",
          "reason": "There is no presentation, demand, or witness. A missing witness is not a proof of adequacy or inadequacy."
        },
        {
          "rung": "R1",
          "ruling": "No situation here can meet the declared contract.",
          "reason": "One undifferentiated act supplies neither a stated demand nor a presentation-relative non-discharge witness."
        },
        {
          "rung": "R2",
          "ruling": "No situation here can meet the declared contract.",
          "reason": "Two non-coalescing incidences exhibit a distinction, but without a demand they do not demonstrate inadequacy."
        },
        {
          "rung": "R3",
          "ruling": "Control case; not witnessed inadequate relative to the stated demand.",
          "reason": "The presentation and demand are present, but the presentation discharges that demand."
        },
        {
          "rung": "R4",
          "ruling": "First rung satisfying the contract.",
          "reason": "A presentation, one demand, and an internal witness of non-discharge are all present. The witness is part of the situation."
        },
        {
          "rung": "R5",
          "ruling": "A demand-relative extension, not required for the first exhibit.",
          "reason": "One demand is discharged and another is not. The verdict varies with D; this does not make the demand-free presentation intrinsically inadequate."
        },
        {
          "rung": "R6",
          "ruling": "Stronger than R4 and not required for ordinary witnessed non-discharge.",
          "reason": "It adds a class-wide impossibility claim about continuations. A witness that the current presentation fails D does not prove that no allowed continuation can satisfy D."
        },
        {
          "rung": "R7",
          "ruling": "A joint/composition case, not the first exhibit.",
          "reason": "If the joint situation has a demand and a witness, it can itself be an R4 certificate. The fact that its parts were individually harmless is additional structure, not a prerequisite."
        }
      ]
    },
    {
      "name": "candidate_testbed_rulings",
      "rows": [
        {
          "candidate": "T1",
          "ruling": "Collapse side is R4 if recovery requires distinguishing the two original points: a constant Forget map identifies them and violates that demand. The separating side is the control if it supports the required recovery.",
          "counterexample_or_limit": "If recovery is only required up to an equivalence that already identifies the two points, collapse need not fail. The exact recovery demand controls the verdict."
        },
        {
          "candidate": "T2",
          "ruling": "R4 in the stated public-collapse/exact-readback branch: one public token for two distinct roles has an internal collision witness.",
          "counterexample_or_limit": "This does not establish a global residual lower bound. P2 limits the zero/one-versus-two result to the admitted exact-readback demand and public-collapse branch."
        },
        {
          "candidate": "T3",
          "ruling": "Under the stated pair-protection reading, D1 protects (0,1) because f(0)≠f(1), while D2 fails to protect (1,2) because f(1)=f(2). Same f, opposite demand-relative verdicts.",
          "counterexample_or_limit": "A demand protecting (0,2) is discharged by this same f. The example does not yield an unqualified verdict about f."
        },
        {
          "candidate": "T4",
          "ruling": "As written, not fully determined. If f and g are injective self-maps Z/4→Z/4, both are bijections and both have the whole additive group as image, so the stated image-closure contrast is impossible. With a larger or different codomain, the codomain and maps must be specified.",
          "replacement_test": "For a finite replacement, take a singleton domain mapped to 1 in Z/4. The map is injective, but its image {1} is not closed under addition because 1+1=2∉{1}. A singleton mapped to 0 has additive-closed image. This shows that a closure demand can fail without a collision, but it is not the unspecified T4 pair."
        },
        {
          "candidate": "T5",
          "ruling": "Conditional class-level impossibility, not merely an ordinary R4 witness, if W, C, and P mean the P2-style requirements of keeping two distinct sides, one public token, and deterministic residual-free exact readback. The collision prevents any such decoder.",
          "counterexample_or_limit": "The abbreviations and their exact semantics are absent from the supplied material. Without those premises, the impossibility ruling cannot be independently established; even when established, it is class-relative."
        },
        {
          "candidate": "T6",
          "ruling": "Not a least-witness result. Two maximal safe quotients without a greatest quotient concern repair ordering. If the original situation has an explicit failed demand and witness, that is an R4 certificate independently of which repair is selected.",
          "counterexample_or_limit": "A presentation may already satisfy its demand while still admitting several incomparable maximal safe quotients. Repair multiplicity alone is not witnessed inadequacy."
        },
        {
          "candidate": "T7",
          "ruling": "Potential joint/non-composition failure, not a smaller first witness. If the transitive closure of the identifications destroys a demanded contrast, the combined record can be R4 once that demand and failure witness are stated.",
          "counterexample_or_limit": "The four incidences and the phrase “individually safe” do not specify the admissible equivalence or composition rule. No more specific conclusion is licensed here."
        },
        {
          "candidate": "T8",
          "ruling": "Unresolved as a candidate-specific test: meet diagonal, join universal, and supplement S are named, but their underlying carrier, order, demand, and witness are not supplied. Those properties alone do not decide the least-witness question.",
          "counterexample_or_limit": "A relation with those lattice properties may satisfy a chosen demand or fail a different one; the demand is indispensable."
        },
        {
          "candidate": "T9",
          "ruling": "As stated, these relational re-admissions do not bear on the least situation: graph names alone specify neither a demand nor a non-discharge witness.",
          "counterexample_or_limit": "A graph property could become relevant after a graph-specific demand and witness are admitted, but that would be a new test, not a consequence of the graph pair names."
        },
        {
          "candidate": "T10",
          "ruling": "In R, neither the monistic one-pulse pattern nor the two-echo pattern is an R4 certificate absent an explicit demand and witness. P4 says they satisfy the v005 void prohibitions yet differ in recovery behavior; that blocks a universal recovery conclusion from those prohibitions.",
          "counterexample_or_limit": "Adding a relational demand and an internal non-discharge witness changes the regime to R and can make either pattern part of an R4 record. That addition is not supplied by the void pattern itself."
        }
      ]
    },
    {
      "name": "least_situation_result",
      "rows": [
        {
          "result": "NO LEAST SITUATION IN C UNDER THE DECLARED ORDER; at least two non-equivalent minimal exhibits exist.",
          "example_A": "Exact readback: two distinct roles r≠s are encoded as the same public token c. The presentation contains the collision; the demand is exact recovery; the witness is r≠s together with the shared code. No deterministic decoder can recover both roles from c.",
          "example_B": "Additive closure: let the presentation be f:{x}→Z/4 with f(x)=1. It is injective. The demand is additive closure of im(f); the witness is 1+1=2 and 2∉im(f)={1}.",
          "minimality_argument": "Each is a finite typed record with one presentation, one demand, and one non-discharge witness. Deleting any of these core roles, or the elements needed by its particular witness, leaves C or destroys the witness. Thus each is minimal under the stated witness-preserving subrecord order.",
          "non_equivalence_and_no_least_argument": "They are non-isomorphic because one has an exact-readback collision witness and the other an additive-closure witness. Type preservation prevents a record of one witness type from embedding into the other. A least member would have to embed into both; no valid typed witness record can do so. Hence these minima do not form a least element.",
          "scope_limit": "This is a result about C and its declared order, not a universal minimum over every possible presentation, demand language, or comparison. A coarser order that erases demand and witness types could change the result, but would erase information essential to demonstrating the failure."
        }
      ]
    },
    {
      "name": "separation_from_neighbors",
      "rows": [
        {
          "neighbor": "Obstruction",
          "separation": "A constant presentation can fail exact recovery while adding a residual bit repairs it; witnessed non-discharge does not imply that every continuation is blocked. Conversely, a rule can obstruct a proposed alteration while the current presentation satisfies its admitted demand."
        },
        {
          "neighbor": "Refusal",
          "separation": "A failed recovery demand can be exhibited without any refusal act. A refusal of an optional alteration can occur while the current presentation satisfies its demand. Refusal adds nothing to the non-discharge certificate unless a separate policy or authority is admitted."
        },
        {
          "neighbor": "Unmet demand",
          "separation": "If this means the proposition that D is unsatisfied, it is the status certified by the witness and the proposed term collapses to it. If it means only that no witness has been supplied, it is not equivalent: absence of a witness proves neither failure nor adequacy."
        },
        {
          "neighbor": "Non-discharge that persists",
          "separation": "R4 states a structural failure of the given P against D; it does not establish persistence across repeated presentations or contexts. A repair may discharge D. A separately stipulated invariant failure across a family is stronger and needs that family and invariant."
        },
        {
          "neighbor": "Impossibility of any continuation in the class",
          "separation": "A repairable exact-readback collision is a witnessed failure of the current presentation but not an impossibility theorem if a second code is admitted. P2's two-code sufficiency is class-relative. Conversely, a class-wide impossibility theorem requires quantifying over the allowed continuations and does not follow from one R4 witness."
        },
        {
          "neighbor": "Defect or rank",
          "separation": "A closure-failing injective map can have zero collision count yet fail additive closure. Conversely, a map on {a,b,c} with f(a)=f(b) and f(c) distinct has a collision, while a demand protecting only (a,c) is satisfied. A defect/rank measure therefore does not determine demand-relative non-discharge without an admitted connection."
        },
        {
          "neighbor": "Insufficient supply",
          "separation": "One public token for two roles is insufficient under exact readback, but that is demand-relative. A larger supply can meet the same demand. A presentation can also fail an additive-closure demand without any shortage of distinguishable tokens."
        },
        {
          "neighbor": "Boundary of authority",
          "separation": "A collision witness demonstrates non-discharge without an authority question. Lack of authority to perform an optional change can occur even when the current presentation meets its admitted demand. A boundary-of-authority claim needs a separate authority structure."
        }
      ]
    },
    {
      "name": "gradedness_and_conservation",
      "rows": [
        {
          "gradedness": "The rejected word is neither binary nor graded. Its precise substitute, witnessed non-discharge, is a binary predicate relative to a fixed presentation, demand, and satisfaction semantics. The epistemic record still has four distinct states, listed below."
        },
        {
          "conservation": "No aggregation by addition or union is admitted. A degree, ranking, or aggregate would require a measure and could change which example is least."
        },
        {
          "continuation_and_repair": "Neither follows. A repair requires an allowed continuation and a proof that it meets the demand. Selection among repairs requires a separate selection criterion. Revising the demand rather than the presentation is also not ruled out or selected."
        },
        {
          "obstruction_warning": "An obstruction cannot discharge the demand it witnesses. A negative verdict does not generate a positive demand, and refusal adds no new content absent an admitted authority or policy."
        }
      ]
    },
    {
      "name": "relevant_antibody_audit",
      "rows": [
        {
          "item": "A1–A30 inventory",
          "classification": "Unavailable for numbered item-by-item audit: the v004 inventory is referenced but not included. No A-numbered claims are invented."
        },
        {
          "item": "Minimal certificate versus minimal supporting presentation (P7)",
          "classification": "Applies directly. The examples are minimal certificates under a declared order; this does not prove minimality of all presentations that could support the same demand or a repair."
        },
        {
          "item": "Maximal is not greatest",
          "classification": "Applies to T6's repair comparison, not to the R4 witness criterion. Two maximal safe quotients do not establish a least repair or a least failure situation."
        },
        {
          "item": "Constructor/symbol count is not minimality (P7)",
          "classification": "Applies directly. The order is witness-preserving subrecord inclusion, not a count of constructors."
        },
        {
          "item": "Receipt/process constraints (P8)",
          "classification": "Operational warning that applies to any Lean claim. CHECKED requires an actual compiler receipt and actual #print axioms output. The included code is marked UNCOMPILED and makes no CHECKED or no-axioms claim."
        },
        {
          "item": "Other A1–A30 entries",
          "classification": "Cannot be assigned to the four requested categories without the inventory text. This is an evidence limitation, not a claim that they are irrelevant."
        }
      ]
    },
    {
      "name": "lean_and_raw_ir",
      "rows": [
        {
          "lean_status": "UNCOMPILED. R permits formalization, so the absence of a compiled artifact is not attributed to the regime. The following self-contained Lean fragment proves only the finite order fact that a two-element discrete witness-type order has no least element. It does not formalize the semantic adequacy examples or validate the corpus."
        },
        {
          "lean_file": "inductive WitnessKind where\n  | exactReadback\n  | additiveClosure\n  deriving DecidableEq, Repr\n\ndef le (a b : WitnessKind) : Prop := a = b\n\ntheorem no_least : ¬ ∃ x : WitnessKind, ∀ y : WitnessKind, le x y := by\n  rintro ⟨x, hx⟩\n  cases x with\n  | exactReadback =>\n      have h : WitnessKind.exactReadback = WitnessKind.additiveClosure :=\n        hx WitnessKind.additiveClosure\n      cases h\n  | additiveClosure =>\n      have h : WitnessKind.additiveClosure = WitnessKind.exactReadback :=\n        hx WitnessKind.exactReadback\n      cases h"
        },
        {
          "raw_grammar": "raw ::= Empty | Atom(name) | App(raw,raw) | Demand(raw) | PositiveWitness(raw,raw) | NoWitnessSupplied | AdequacyProof(raw) | Undecided(raw) | Sequence(raw,raw). All inscriptions, including ill-formed, unmotivated, and stuck ones, remain representable."
        },
        {
          "raw_semantics": "WellFormed(raw) is a separate relation or dynamic check, not Lean typing. Evaluation is partial: eval(raw) ::= Value(v) | Stuck(raw) | Undefined(raw); reduction raw ↦ raw is explicit and need not terminate. A positive certificate is PositiveWitness(P,D,w) with a separately stated validation predicate WitnessesNonDischarge(P,D,w)."
        },
        {
          "lowering_and_statuses": "A certified record (P,D,w) lowers to Sequence(Demand(P),PositiveWitness(P,D,w)). NoWitnessSupplied is an explicit token and does not imply adequacy. AdequacyProof(P) represents a proof relative to a stated demand; WitnessedNonDischarge(P,D,w) represents a positive failure certificate; Undecided(P,D) represents neither proof. These encode the four-way distinction without treating Lean equality or typing as object-level equality or membership."
        }
      ]
    },
    {
      "name": "four_way_distinction",
      "rows": [
        {
          "state": "NO INDEFICIENCY WITNESS SUPPLIED",
          "meaning": "Only a report about the record supplied; it does not establish adequacy."
        },
        {
          "state": "PROOF THAT THE PRESENTATION IS NOT INDEFICIENT",
          "meaning": "Under the substitute terminology: a proof that P satisfies the stated D."
        },
        {
          "state": "WITNESSED INDEFICIENCY",
          "meaning": "Since the proposed term is rejected, read this slot only as witnessed non-discharge: P, D, and a validated w are present."
        },
        {
          "state": "NOT KNOWN / UNDECIDED",
          "meaning": "Neither an adequacy proof nor a non-discharge witness is available."
        }
      ]
    },
    {
      "name": "four_final_lists",
      "rows": [
        {
          "list": "1. derived structure",
          "items": [
            "In R, a demonstrable failure requires a stated demand and an internal non-discharge witness.",
            "R4 is the first ladder rung meeting that contract.",
            "The stated witness-preserving order has minimal examples but no least element."
          ]
        },
        {
          "list": "2. independently admitted acts or structures",
          "items": [
            "Relational carrier/presentation data, a demand, a satisfaction predicate, a witness, isomorphism, and a type-preserving subrecord order.",
            "The exact-readback and additive-closure demand schemas used in the two finite exhibits.",
            "Any repair, continuation, authority rule, persistence condition, measure, or demand-generation rule would require separate admission and is not included."
          ]
        },
        {
          "list": "3. proved obstructions, with finite sizes and premises",
          "items": [
            "Two one-presentation, one-demand, one-witness records of different types are non-isomorphic and incomparable under the declared type-preserving order; this proves no least element in the stated class/order.",
            "Exact readback fails for two distinct roles encoded by one token, by the premises r≠s and e(r)=e(s).",
            "Additive closure fails for the singleton image {1} in Z/4 because 1+1=2∉{1}; the map from a singleton domain is injective.",
            "For self-maps Z/4→Z/4, the proposed T4 contrast is impossible because an injective self-map is surjective and has image all of Z/4."
          ]
        },
        {
          "list": "4. forgotten structure",
          "items": [
            "“Least” forgets no witness or demand here; it is relative to the specified typed subrecord order. It does not mean universally smallest across classes or measures.",
            "“Demonstrably” requires an internal certificate but does not include an external observer's verdict.",
            "The result does not determine repairs, continuations, selected demands, persistence, authority, or a graded measure.",
            "The referenced source documents and the A1–A30 inventory are not available in the supplied evidence, so their omitted details remain unadjudicated."
          ]
        }
      ]
    },
    {
      "name": "next_boundary",
      "rows": [
        {
          "boundary": "The next decisive boundary is whether the host accepts the witness-preserving, type-preserving subrecord order as the relevant comparison. The concrete test is to provide the omitted finite candidate definitions and A1–A30 inventory, then determine whether any candidate supplies a valid common lower bound or invalidates one of the two minimal certificates."
        }
      ]
    }
  ],
  "process_integrity": {
    "seed_allows_theory_refutation": true,
    "detected_prompt_biases": [
      "The prompt correctly permits rejection of the proposed word, but its extensive gates can make a complete inventory appear more evidentially complete than the supplied source material allows.",
      "The candidate labels T4 and T5–T9 omit definitions needed for unconditional rulings; conditional rulings are used rather than filling in those definitions.",
      "The chosen no-least result is expressly relative to a declared typed order; changing the order can change the result."
    ],
    "should_continue": true
  }
}
