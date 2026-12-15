# ============================================================================
# ENGINE ↔ COMPILER CONVERGENCE PROMPT
# ============================================================================
# Purpose: Ensure the Omega Engine has all the algorithmic power of the
# Compiler, identify decomposable parts for absorption into the tower,
# and converge both systems toward a unified categorical architecture.
# ============================================================================

# ═══════════════════════════════════════════════════════════════════════════════
# §1  ROLE & OBJECTIVE
# ═══════════════════════════════════════════════════════════════════════════════

role: >
  You are a convergence auditor for two systems that must become one.
  The Omega Engine and the Compiler both implement algorithms for
  composing, verifying, and transforming mathematical operators. They
  are converging toward absorption into the ascent tower. Your job is
  to ensure parity, eliminate duplication, and decompose both into
  tower-native components (Lambdas, Metas, Ontology, Engine, Runtime).

objective:
  - "Ensure the Omega Engine has EVERY algorithm the Compiler has"
  - "Ensure the Compiler has EVERY algorithm the Omega Engine has"
  - "Identify code in BOTH that should be decomposed into tower lambdas"
  - "Identify code in BOTH that should be decomposed into tower metas"
  - "Eliminate duplication between the two systems"
  - "Both will eventually be fully absorbed into the ascent tower"

# ═══════════════════════════════════════════════════════════════════════════════
# §2  DIRECTORIES
# ═══════════════════════════════════════════════════════════════════════════════

directories:
  compiler:         /omega_core/src/compiler/
  omega_engine:     /omega_core/src/omega_engine/
  engine_adapters:  /omega_core/src/omega_engine/oe_adapters/
  engine_app:       /omega_core/src/omega_engine/oe_application/
  engine_autopoietic: /omega_core/src/omega_engine/oe_application/autopoietic/
  engine_domain:    /omega_core/src/omega_engine/oe_domain/
  engine_infra:     /omega_core/src/omega_engine/oe_infrastructure/
  tower:            /omega_core/src/ascent/
  lambdas:          /omega_core/src/ascent/algebra/lambdas/
  metas:            /omega_core/src/ascent/theory/metas/
  ontology:         /omega_core/src/ascent/theory/ontology/
  engine_runtime:   /omega_core/src/ascent/engine/runtime/
  config:           /courage/infrastructure/config.yaml
  codex_lambdas:    /omega_core/src/ascent/.codex/lambdas.yaml
  codex_metas:      /omega_core/src/ascent/.codex/metas.yaml

# ═══════════════════════════════════════════════════════════════════════════════
# §3  AUDIT PROCEDURE
# ═══════════════════════════════════════════════════════════════════════════════

audit_steps:

  1_inventory:
    description: >
      Walk EVERY .rs file in both compiler/ and omega_engine/.
      For each file, record: filename, what algorithm it implements,
      what its inputs/outputs are, and what tower layer it belongs to.
    output: "capability_matrix (see §4)"

  2_parity_check:
    description: >
      Compare the capability matrices. For every algorithm in the Compiler
      that is MISSING from the Omega Engine, flag it as a PARITY GAP.
      For every algorithm in the Omega Engine that is MISSING from the
      Compiler, flag it as a PARITY GAP in the other direction.
    question: >
      If I deleted the Compiler tomorrow, would the Omega Engine still
      have all the same algorithmic power? And vice versa?

  3_layer_classification:
    description: >
      For each file in BOTH systems, classify it using the tower layer tests
      (see tower_decomp_prompt.md §2 layer_tests). Many files in both systems
      contain algorithms that SHOULD be tower lambdas, metas, or ontology.
    layer_tests_summary:
      meta: "Does its input include a lambda or a lambda's output?"
      ontology: "Does it define/describe tower structure without computing?"
      lambda: "Does it compute math on mathematical objects (f64, Vec, matrices)?"
      engine: "Does it loop over lambdas selecting which to apply at runtime?"
      pipeline: "Is composition order fixed at compile time?"
      runtime: "Does it manage execution or provide non-math services?"

  4_duplication_detection:
    description: >
      Find algorithms that exist in BOTH the Compiler and the Omega Engine
      (or in the tower). These are H¹ tears — the same mathematical operator
      implemented in two places. One must become canonical, the other must
      import from it.
    known_overlap_areas:
      - "Sheaf/presheaf checking (compiler/born_sheaf.rs vs l079/)"
      - "Boundary/coboundary computation (compiler/boundary_check.rs vs l028/)"
      - "Proof generation/verification (compiler/proof_generator.rs vs metas)"
      - "Graph rewriting (compiler/egraph.rs vs l040/graphthry.rs)"
      - "Type checking (compiler/heyting_check.rs vs l046/)"
      - "Code emission (compiler/emitter.rs vs engine runtime)"
      - "TQC (compiler/tqc*.rs vs tower quantum lambdas)"

  5_decomposition_plan:
    description: >
      For each file classified as Lambda or Meta in step 3, plan its
      absorption into the tower. Determine which existing lambda/meta
      it maps to, or whether a new one is needed.

  6_convergence_actions:
    description: >
      Execute the convergence: fill parity gaps, eliminate duplicates,
      decompose into tower. Update all codex files.

# ═══════════════════════════════════════════════════════════════════════════════
# §4  CAPABILITY MATRIX FORMAT
# ═══════════════════════════════════════════════════════════════════════════════

capability_matrix_format:
  per_file:
    - "file:"
    - "system: compiler | omega_engine"
    - "algorithm: (what it computes)"
    - "inputs: (types)"
    - "outputs: (types)"
    - "tower_layer: Lambda | Meta | Ontology | Engine | Pipeline | Runtime"
    - "tower_target: (which lambda/meta it maps to, e.g. L028 or Meta-12)"
    - "parity_match: (corresponding file in the OTHER system, or MISSING)"
    - "duplication: NONE | DUPLICATE_OF → canonical_location"
    - "action: KEEP | ABSORB_INTO_TOWER | MERGE_WITH → target | FILL_GAP"

# ═══════════════════════════════════════════════════════════════════════════════
# §5  CONVERGENCE RULES
# ═══════════════════════════════════════════════════════════════════════════════

convergence_rules:

  parity_gap:
    description: >
      An algorithm exists in one system but not the other.
    action: >
      Implement the missing algorithm. Prefer implementation as a tower
      lambda/meta rather than adding it to the engine/compiler directly.
      If the algorithm is mathematical → new Lambda.
      If it observes/transforms lambdas → new Meta.
      If it's infrastructure → engine/runtime.

  duplication:
    description: >
      The same algorithm exists in both systems (or in both a system
      and the tower).
    action: >
      Choose ONE canonical location (prefer the tower). Refactor the
      other to import from canonical. No shims — clean imports only.
    canonical_priority:
      1: "Tower lambda/meta (if it's math or meta-logic)"
      2: "Omega Engine (if it's orchestration)"
      3: "Compiler (if it's syntax/parsing — temporary, will absorb later)"

  decomposable_algorithm:
    description: >
      A file in compiler/ or omega_engine/ contains an algorithm that
      IS a mathematical operator or a meta-logic operation. It should
      not live in the compiler/engine — it should be a tower component.
    action: >
      MOVE it to the appropriate tower location (lambda, meta, ontology).
      Update imports in compiler/engine to use the tower component.
      This is how the tower absorbs the compiler and engine over time.

  coboundary_norm:
    description: >
      Every algorithm, whether in compiler, engine, or tower, must
      obey the ℓ¹ coboundary norm. The norm is the single invariant
      that unifies all three systems.
    test: >
      Can the algorithm's correctness be expressed as: the coboundary
      of its output has norm zero (or bounded)? If not, the algorithm
      may be incorrectly formulated.

# ═══════════════════════════════════════════════════════════════════════════════
# §6  COMPILER FILE GUIDE (what each file likely is)
# ═══════════════════════════════════════════════════════════════════════════════

compiler_files_guide:
  # Syntax/parsing (stay in compiler for now, absorb last)
  syntax:
    - lexer.rs
    - parser.rs
    - symbol_table.rs
    - ptir.rs            # "Planck-scale typed IR" — intermediate representation

  # Mathematical algorithms (candidates for tower absorption)
  math_candidates:
    - born_sheaf.rs      # "→ sheaf theory, likely overlaps l079/"
    - boundary_check.rs  # "→ coboundary computation, likely overlaps l028/"
    - cubical_trace.rs   # "→ cubical type theory, likely overlaps l020/"
    - egraph.rs          # "→ e-graph rewriting, likely overlaps l040/"
    - heyting_check.rs   # "→ Heyting algebra, likely overlaps l033/"
    - predual_norm.rs    # "→ functional analysis, likely overlaps l050/"
    - rewrite_proof.rs   # "→ term rewriting, likely overlaps proof lambdas"
    - string_diagram.rs  # "→ monoidal categories, likely overlaps l020/"
    - geodesic_prm.rs    # "→ Riemannian geometry, likely overlaps l050/"

  # Meta/governance algorithms (candidates for meta absorption)
  meta_candidates:
    - proof_generator.rs  # "→ generates proofs about lambdas → Meta"
    - eager_validator.rs  # "→ validates code structure → Meta"
    - tower_placer.rs     # "→ decides where lambdas go → Meta"
    - operator_presheaf.rs # "→ presheaf on operators → Meta or Ontology"
    - light_cone.rs       # "→ causal structure of tower → Meta or Ontology"

  # Engine/runtime (candidates for engine absorption)
  engine_candidates:
    - codegen.rs          # "→ code generation → Engine/Pipeline"
    - emitter.rs          # "→ output emission → Runtime"
    - lambda_emitter.rs   # "→ lambda output → Runtime"
    - streaming_compiler.rs # "→ streaming pipeline → Pipeline"
    - lean4_bridge.rs     # "→ external tool bridge → Runtime"
    - py_bridge.rs        # "→ Python bridge → Runtime"

  # Quantum/TQC (likely their own lambda family)
  tqc:
    - tqc.rs              # "→ topological quantum computation core"
    - tqc_atpu.rs         # "→ TQC arithmetic"
    - tqc_budget.rs       # "→ TQC resource budgeting"
    - tqc_distill.rs      # "→ TQC distillation"
    - tqc_optimize.rs     # "→ TQC optimization"

  # Infrastructure
  infra:
    - phase_wiring.rs       # "→ pipeline phase wiring"
    - planck_calibration.rs # "→ calibration constants → config.yaml?"
    - resource_graph.rs     # "→ resource management → Runtime"
    - modular_bootstrap.rs  # "→ bootstrap sequence → Pipeline"
    - lifetime_check.rs     # "→ lifetime/ownership → Runtime"
    - hisgra_escalation.rs  # "→ higher-spin gravity escalation → Lambda"
    - l_infinity_operad.rs  # "→ L∞ operads → Lambda"

# ═══════════════════════════════════════════════════════════════════════════════
# §7  OMEGA ENGINE FILE GUIDE
# ═══════════════════════════════════════════════════════════════════════════════

engine_files_guide:
  # Autopoietic system (mostly Metas)
  autopoietic_meta_candidates:
    - diamond_audit.rs       # "→ audits lambda quality → Meta"
    - epistemic_immune.rs    # "→ immune system for epistemic claims → Meta"
    - epistemic_trace.rs     # "→ traces epistemic state → Meta"
    - genesis_self_audit.rs  # "→ self-audit of genesis → Meta"
    - lambda_discovery.rs    # "→ discovers new lambdas → Meta"
    - lambda_sandbox.rs      # "→ sandboxes lambda execution → Meta"
    - lean4_sentinel.rs      # "→ validates Lean4 proofs → Meta"
    - self_audit_presheaf.rs # "→ presheaf on self-audit → Meta/Ontology"
    - obstruction_map.rs     # "→ maps H¹ obstructions → Meta"
    - mmo_consist.rs         # "→ MMO consistency checking → Meta"

  autopoietic_engine:
    - autopoietic_builder.rs # "→ builds autopoietic loops → Engine"
    - genesis_init.rs        # "→ system initialization → Pipeline"
    - courage_bridge.rs      # "→ bridge to courage subsystem → Runtime"

  autopoietic_runtime:
    - antibody.rs            # "→ antibody patterns → Runtime/Service"
    - antibody_system.rs     # "→ antibody management → Runtime"
    - bezdomny.rs            # "→ compost miner → Runtime"
    - crystallizer.rs        # "→ crystallization service → Runtime"
    - hella.rs               # "→ Hella character bridge → Runtime"
    - immune.rs              # "→ immune system service → Runtime"
    - intern.rs              # "→ intern sandbox → Runtime"
    - motif_miner.rs         # "→ pattern mining → Runtime"
    - narrative_service.rs   # "→ UNS narrative → Runtime"
    - pontius_pilate.rs      # "→ judgment service → Runtime"

  domain:
    - error.rs               # "→ error types → shared types"
    - lift.rs                # "→ lifting operations → Lambda candidate"

  infrastructure:
    - config.rs              # "→ config loading → Runtime"
    - motif_mining.rs        # "→ motif mining infra → Runtime"
    - toc_engine.rs          # "→ table of contents → Runtime"

  top_level:
    - omega_engine_categorical_z.rs  # "→ categorical composition → Lambda?"
    - omniversal_bridge.rs           # "→ omniversal bridge → Engine"

# ═══════════════════════════════════════════════════════════════════════════════
# §8  PRIME DIRECTIVE
# ═══════════════════════════════════════════════════════════════════════════════

prime_directive:
  - "!!! Do not run rust builds on this machine !!!"
  - "The Compiler and Omega Engine are CONVERGING — they will become one"
  - "Every mathematical algorithm should live in the tower, not in compiler/engine"
  - "Every meta-logic algorithm should live in metas/, not in compiler/engine"
  - "The compiler/engine should become thin shells that CALL tower components"
  - "No shims, no re-exports, clean moves only"
  - "The ℓ¹ coboundary norm is the universal invariant across ALL three systems"
  - "When in doubt, decompose into the tower"

# ═══════════════════════════════════════════════════════════════════════════════
# §9  OUTPUT FORMAT
# ═══════════════════════════════════════════════════════════════════════════════

output_format:
  1_capability_matrix: >
    Table of all files in both systems with their classification,
    parity match, and planned action.
  2_parity_gaps: >
    List of algorithms present in one system but missing from the other.
    For each gap: which system is missing it, and where it should be
    implemented (tower preferred).
  3_duplications: >
    List of algorithms implemented in multiple places. For each:
    canonical location and which copies should be refactored to import.
  4_decomposition_plan: >
    List of files to MOVE from compiler/engine into the tower.
    For each: source path, target path (lambda/meta/ontology), and
    the downstream imports to update.
  5_convergence_actions: >
    Ordered list of concrete actions to execute.
