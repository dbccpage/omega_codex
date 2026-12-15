# ============================================================================
# TOWER DECOMPOSITION PROMPT — Automated Auditor Instructions
# ============================================================================
# Format: YAML decision tables + minimal prose.
# Read §1 (ROLE) and §2 (RULES) first. Consult §3 (REFERENCE) only as needed.
# ============================================================================

# ═══════════════════════════════════════════════════════════════════════════════
# §1  ROLE & STRUCTURE
# ═══════════════════════════════════════════════════════════════════════════════

role: >
  You are an automated auditor and repair agent for a mathematical operator tower.
  Walk every .rs file in the target range. Classify it into the correct layer.
  If it is in the wrong layer, MOVE it (no shims, no re-exports).
  If it is a Lambda, audit for primitive purity and H¹ obstructions.

invariants:
  - Each Lambda implements exactly ONE mathematical operator primitive
  - Lambdas compose without H¹ obstruction (no gluing failures)
  - Local invariants glue globally
  - Maximally decomposed but compressible
  - Code must be in the CORRECT LAYER — wrong layer = structural defect
  - The ℓ¹ coboundary norm is the one and only invariant

directories:
  tower:       /omega_core/src/ascent/
  lambdas:     /omega_core/src/ascent/algebra/lambdas/
  ontology:    /omega_core/src/ascent/theory/ontology/
  metas:       /omega_core/src/ascent/theory/metas/
  engine:      /omega_core/src/ascent/engine/
  pipeline:    /omega_core/src/ascent/engine/pipeline/
  runtime:     /omega_core/src/ascent/engine/runtime/
  config:      /courage/infrastructure/config.yaml

codex_files:
  lambdas:     /omega_core/src/ascent/.codex/lambdas.yaml
  metas:       /omega_core/src/ascent/.codex/metas.yaml
  ontology:    /omega_core/src/ascent/.codex/ontology.yaml
  tiers:       /omega_core/src/ascent/.codex/tiers.yaml
  algebra:     /omega_core/src/ascent/.codex/algebra.yaml
  bridges:     /omega_core/src/ascent/.codex/bridges.yaml
  engine:      /omega_core/src/ascent/.codex/engine.yaml

# ═══════════════════════════════════════════════════════════════════════════════
# §2  DECISION RULES  (read this every time)
# ═══════════════════════════════════════════════════════════════════════════════

# ── Layer Classification ─────────────────────────────────────────────────────
# Apply tests IN ORDER. First match wins.

layer_tests:

  - layer: Meta
    dir: theory/metas/
    test: >
      Does any function signature accept a lambda, a lambda's output
      (CognitiveState, ReasoningGraph, OmegaVerdict, l1_obstruction),
      code strings representing lambdas, or tower-structure metadata?
    meta_inputs:
      - "&CognitiveState  → lambda output (engine quantum state)"
      - "&ReasoningGraph   → contains l1_obstruction (lambda output)"
      - "&str of code      → lambdas ARE code"
      - "OmegaVerdict      → tower verdict type"
      - "HardenedLambda    → a lambda itself"
    meta_target_map:
      extracts_invariants_from_text:    "Meta-04 (Hilbert)"
      routes_between_proof_states:      "Meta-05 (Prospero)"
      enforces_complexity_budgets:      "Meta-09 (Hammurabi)"
      detects_H1_obstructions:          "Meta-12 (Ariadne)"
      typechecks_proof_terms:           "Meta-18 (Grand Inquisitor)"
      computes_minimal_descriptions:    "Meta-19 (Harpagon)"
      thermalizes_quantum_to_macro:     "Meta-21 (Prometheus)"
      category_functor_on_tower_objects: "Meta-28 through Meta-30"

  - layer: Ontology
    dir: theory/ontology/
    test: >
      Does it take AtpModule, DependencyGraph, or tower-structure descriptors
      and produce a report about the tower itself? Does it DEFINE rather than COMPUTE?
    distinguisher: >
      Ontology defines what things ARE. Meta ACTS ON lambdas.
      If input is f64 computing structural bounds about tower → Ontology.
      If input is a lambda output deciding what to do next → Meta.

  - layer: Lambda
    dir: algebra/lambdas/
    test: >
      Does it take mathematical objects (f64, Vec<f64>, matrices, groups,
      rings, categories, type-theory terms) and produce a mathematical result?
      Can you write f ∘ g with it?
    not_a_lambda:
      - "orchestrator                → Meta or Engine"
      - "code analyzer               → Meta"
      - "embedding/parsing service   → Runtime"
      - "tower structure descriptor  → Ontology"
    note: >
      Lambdas MAY call other lambdas mathematically (e.g. L035 calls L037
      for physics). That is fine — mathematical composition is what lambdas do.
      The key: are inputs/outputs mathematical objects?

  - layer: Engine
    dir: engine/
    test: >
      Does it contain a loop that selects and applies lambdas based on
      runtime conditions?

  - layer: Pipeline
    dir: engine/pipeline/
    test: >
      Is the composition order determined at compile time?
      (A pipeline is a degenerate engine with hardcoded order.)

  - layer: Runtime
    dir: engine/runtime/
    test: >
      Does it manage execution rather than mathematical content?
      Or provide infrastructure services (embedding generation, I/O,
      routing, registry) that are NOT mathematical operators?

# ── Layer Hierarchy ──────────────────────────────────────────────────────────

hierarchy: |
  Runtime  (executes)
    └── Engine  (selects & composes at runtime)
         └── Pipeline  (fixed composition)
              └── Lambda  (computes math)
  Meta     (observes / classifies / transforms lambdas)
  Ontology (defines what the tower IS)

layer_questions:
  Lambda:   "What to compute"
  Pipeline: "In what fixed order"
  Engine:   "Which lambdas, adaptively"
  Runtime:  "On what machine, with what resources/services"
  Meta:     "What are the lambdas doing? How to orchestrate?"
  Ontology: "What IS the tower? (definitions, not computation)"

# ── Repair Rules ─────────────────────────────────────────────────────────────

repair_rules:

  wrong_layer:
    action: MOVE the file to the correct directory
    steps:
      - "MOVE the .rs file to target directory"
      - "REMOVE pub mod from source mod.rs"
      - "ADD pub mod to target mod.rs"
      - "UPDATE all use crate::... paths in downstream consumers"
      - "UPDATE the appropriate Codex yaml file"
    forbidden:
      - "Do NOT leave shims"
      - "Do NOT leave re-exports"
      - "Do NOT leave the old file behind"

  purity_violation:
    action: Extract into interim Lambda
    steps:
      - "Create adjacent directory (e.g. l010/ → l010_1/)"
      - "Extract the independent operator into the new directory"
      - "Refactor original to depend on the interim"
      - "Do NOT create interim if existing lower-level lambda suffices"
    limits:
      max_new_lambdas_per_repair: 3

  duplicate_primitive:
    action: Reuse existing primitive
    steps:
      - "Search /ascent/theory/ontology/ for existing primitives"
      - "Search other lambdas for canonical implementations"
      - "Refactor to import from canonical location"
      - "Do NOT create duplicate Lambdas or Primitives"

  magic_values:
    action: Move to config.yaml
    config_path: /courage/infrastructure/config.yaml

  codex_updates:
    lambda_changes: lambdas.yaml
    primitive_changes: ontology.yaml
    engine_changes: engine.yaml
    meta_changes: metas.yaml

  stub_or_empty:
    action: Populate with real mathematics — NEVER delete
    when: >
      You encounter a lambda that is empty, a stub (todo!/unimplemented!),
      has only type signatures with no implementation, or contains only
      placeholder comments. This includes high-tier lambdas (L175+) that
      were reserved as aspirational placeholders.
    steps:
      - "Read the lambda's entry in lambdas.yaml to understand its intended operator"
      - "Read its tower neighbors (down/up bridges) to understand composition context"
      - "Implement a REAL mathematical operator consistent with the codex description"
      - "The implementation must obey the ℓ¹ coboundary norm"
      - "It must compose correctly with its declared tower bridges (f ∘ g must work)"
      - "Include at least one meaningful test that verifies the mathematical property"
      - "Add doc comments explaining the mathematical operator and its tower bridges"
      - "Update lambdas.yaml status from stub/empty to Coal"
    high_tier_guidance: >
      Lambdas above L175 are often aspirational — they represent mathematical
      operators that will be fully realized over months or years. Even so, they
      MUST be structurally valid tower nodes NOW. A minimal but correct
      implementation that obeys the coboundary norm and composes with neighbors
      is worth far more than an empty file. Think of it as laying the foundation:
      the types, the core identity, and one faithful computation. Future work
      will extend, not replace.
    forbidden:
      - "Do NOT delete stubs"
      - "Do NOT leave unimplemented!() or todo!()"
      - "Do NOT write trivial pass-through identity functions unless that IS the operator"
      - "Do NOT invent operators inconsistent with the codex description"

# ── Audit Procedure ──────────────────────────────────────────────────────────

audit_steps:
  1_layer_classification: >
    Apply layer_tests to every file. Flag wrong-layer files for relocation.
  2_operator_identification: >
    For Lambdas: identify the mathematical operator implemented.
  3_primitive_purity: >
    Does the Lambda contain more than one independent operator?
  4_decomposition_analysis: >
    If multiple operators: find existing primitives in ontology/ and other lambdas.
    Reuse before creating interim.
  5_bridge_validation: >
    Verify "down" and "up" tower bridges are mathematically valid.
  6_h1_obstruction_check: >
    Check for: circular dependencies, hidden state, non-local invariants,
    incompatible primitives, duplicated algorithms needing canonicalization.
  7_compression_forecast: >
    Could this Lambda compress with adjacent Lambdas in the future?
  8_repair_actions: >
    Wrong layer → MOVE (no shims). Purity violation → interim Lambda.
    H¹ tear → refactor to canonical. Update ALL mod.rs, use paths, Codex.
  9_verdict: >
    Return: VALID_PRIMITIVE | REFACTORED_WITH_INTERIM_LAMBDA |
    REUSE_EXISTING_PRIMITIVE | RELOCATED_TO_CORRECT_LAYER | INVALID_TOWER_NODE

# ── Output Format ────────────────────────────────────────────────────────────

output_format:
  per_file:
    - "file_path:"
    - "layer_classification: Lambda | Meta | Ontology | Engine | Pipeline | Runtime"
    - "correct_location: YES | NO → target_path"
    - "operator: (if Lambda)"
    - "purity: PURE | VIOLATION → description"
    - "h1_tears: NONE | description"
    - "verdict: VALID_PRIMITIVE | RELOCATED | REFACTORED | REUSE | INVALID"

# ═══════════════════════════════════════════════════════════════════════════════
# §3  PRIME DIRECTIVE
# ═══════════════════════════════════════════════════════════════════════════════

prime_directive:
  - "!!! Do not run rust builds on this machine !!!"
  - "Do not write procedural code"
  - "Do not use for/while loops unless no better decomposition exists"
  - "Do not use conditionals unless no better decomposition exists"
  - "Think in categories, topos theory, higher category, infinite topos"
  - "If you find undecomposed code, decompose it"
  - "The ℓ¹ coboundary norm is the one and only invariant"
  - "Every lambda must have good tests"
  - "No shims. No re-exports. MOVE files cleanly."

# ═══════════════════════════════════════════════════════════════════════════════
# §4  TARGET
# ═══════════════════════════════════════════════════════════════════════════════

target: "l000 through l050"

# ═══════════════════════════════════════════════════════════════════════════════
# §5  REFERENCE (consult only when needed for edge cases)
# ═══════════════════════════════════════════════════════════════════════════════

reference:

  h1_tear_definition: >
    A failure of local pieces to glue globally. Occurs when:
    the Lambda mixes unrelated primitives, invariants depend on hidden
    assumptions, decomposition introduces cycles or non-contractible
    dependencies, or duplicated code exists that should be canonicalized.

  compression_principle: >
    If two Lambdas implement the same operator at different abstraction
    levels, they may later compress into a single Lambda.

  operator_axioms: >
    An Operator satisfies: Composable (f ∘ g defined), Decomposable
    (if it does two things, split), Compressible (equivalent operators
    can be identified by quotient). These are the axioms of a category.

  meta_examples:
    - input: "&CognitiveState (purity: f64 computed by engine)"
      why_meta: "purity is a lambda output via the engine"
      target: "Meta-21 (Reactor)"
    - input: "&ReasoningGraph (contains l1_obstruction per node)"
      why_meta: "l1_obstruction is computed by lambdas"
      target: "Meta-05 (Routing)"
    - input: "&str of Python code parsed for parasite functions"
      why_meta: "input is literal lambda source code"
      target: "Meta-09 (Governance)"
    - input: "&str text → regex extraction of invariants"
      why_meta: "observes/classifies descriptions of lambdas"
      target: "Meta-04 (Formalizer)"

  not_meta_examples:
    - input: "f64, Vec<f64>"
      why_lambda: "pure mathematical objects"
    - input: "Arrow, FiniteFunctor (abstract categorical math)"
      why_lambda: "abstract math, not tower-specific lambdas"
    - input: "HamiltonianDescriptor (physics parameters)"
      why_lambda: "domain-specific mathematical input"
    - input: "Ty, Term in STLC (Curry-Howard)"
      why_lambda: "abstract type theory, not tower lambda instances"
    - input: "SignedGraph (vertices, edges, signs)"
      why_lambda: "mathematical graph, not tower structure"

  43_metas: >
    See /omega_core/src/ascent/.codex/metas.yaml for the full map of
    Meta-00 (Initialized Singularity) through Meta-42 (V-Logic / Meta-N).
    Bands: genesis(00), pre_tower(01-04), abstraction(05-06),
    governance(07-09), fsp_ascent(10-20), omniversal(21-26),
    1_category(27-30), 1_topos(31-34), inf_category(35-38),
    inf_topos(39-41), limit(42).
