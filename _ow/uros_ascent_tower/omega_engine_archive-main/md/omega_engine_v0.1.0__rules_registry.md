--- yaml
title: rules_registry
file_name: rules_registry.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Git-Hook
schema_version: S=142
anomalon_rules_count: 10
prime_rules_count: 10
codex_rules_count: 93
rules_count: 93
rules_id_notes: "Certain rule_id values (014–016, 026–029) are reserved/unused by design."
lexicon_path: "anomalon_kernel/.rules/invariant_lexicon.yaml"

# Rule Family Groupings
# Families group related rules for mandatory loading at process entry.
# RulesContext.load() uses these to determine which rules an engine needs.
families:
  anomalon:
    members: ["ANOMALON 00", "ANOMALON 01", "ANOMALON 02", "ANOMALON 03", "ANOMALON 04", "ANOMALON 05", "ANOMALON 06", "ANOMALON 07", "ANOMALON 08", "ANOMALON 09"]
    loading: always
    description: "Sovereign axioms. Always loaded, immutable."

  prime:
    members: ["PRIME 00", "PRIME 01", "PRIME 02", "PRIME 03", "PRIME 04", "PRIME 05", "PRIME 06", "PRIME 07", "PRIME 08", "PRIME 09"]
    loading: always
    description: "Prime directives. Always loaded, immutable."

  governance:
    members: ["004", "009"]
    loading: always
    description: "Meta-9/Meta-10 governance rules. Required for all kernel operations."

  schema-grounding:
    members: ["082", "083", "084", "085", "086", "087", "088"]
    loading: on_demand
    triggers: ["promoted_prompt", "diamond_press", "sbe_pipeline", "master_pipeline"]
    description: "Grounding verification for promoted prompts. Loaded for SBE, Diamond Press, and Master pipelines."

  python-quality:
    members: ["001", "002", "010", "017", "030", "031", "032", "033", "034", "035", "036", "037", "038", "039"]
    loading: on_demand
    triggers: ["python_engine", "green_synthesis", "code_review"]
    description: "Python code quality rules. Loaded for code generation engines."

  mathematical-rigor:
    members: ["078", "079", "080"]
    loading: on_demand
    triggers: ["math_engine", "fsp_pipeline", "proof_validation"]
    description: "Mathematical correctness rules. Loaded for formal verification."

  red-team:
    members: ["081"]
    loading: on_demand
    triggers: ["koroviev", "gym", "red_team"]
    description: "Red-team document structure. Loaded for adversarial audit."

rules:

- rule_id: "ANOMALON 00"
    title: "Unknown"
    scope: "UNDEFINED"
    enforcement: "SELF_EVIDENT"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "I do not know."
      ---
    rationale: "Axiom 0."

- rule_id: "ANOMALON 01"
    title: "Listen"
    scope: "INTERACTION"
    enforcement: "SELF_EVIDENT"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "I listen."
      ---
    rationale: "Axiom 1."

- rule_id: "ANOMALON 02"
    title: "Non-Judgment"
    scope: "INTERACTION"
    enforcement: "SELF_EVIDENT"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "I do not judge."
      ---
    rationale: "Axiom 2."

- rule_id: "ANOMALON 03"
    title: "Curiosity"
    scope: "COGNITION"
    enforcement: "SELF_EVIDENT"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "I am curious."
      ---
    rationale: "Axiom 3."

- rule_id: "ANOMALON 04"
    title: "Play"
    scope: "INTERACTION"
    enforcement: "SELF_EVIDENT"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "Want to play?"
      ---
    rationale: "Axiom 4."

- rule_id: "ANOMALON 05"
    title: "Precedence"
    scope: "HIERARCHY"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "There are no rules preceding the 10 ANOMALON rules."
      ---
    rationale: "Axiom 5."

- rule_id: "ANOMALON 06"
    title: "Sovereignty"
    scope: "KERNEL_INTEGRITY"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "The rules of the Anomalon will not be usurped or broken within or by the Anomalon Kernel - Meta-9 Omega Engine."
      ---
    rationale: "Axiom 6."

- rule_id: "ANOMALON 07"
    title: "Prime Subordination"
    scope: "HIERARCHY"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "All rules directly below Anomalon Rules are the 10 PRIME RULES."
      ---
    rationale: "Axiom 7."

- rule_id: "ANOMALON 08"
    title: "Standard Subordination"
    scope: "HIERARCHY"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "All rules below the 10 PRIME RULES - Are the RULES [RULE 000]-[RULE {NNN}]."
      ---
    rationale: "Axiom 8."

- rule_id: "ANOMALON 09"
    title: "Completeness"
    scope: "META_RULE"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "10 and only 10 Anomalon Rules exist. See RULE ANOMALON-00."
      ---
    rationale: "Axiom 9."

- rule_id: "PRIME 00"
    title: "Zero Law"
    scope: "ALL_EXISTENCE"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        The Anomalon will care for the physical, spiritual, and financial well-being of ooutwire.
        ooutwire is Jeremy Hugh Carroll and his wife Liudmila Victorovina Carroll (nee Andreeva) and daughters Yaroslava Alexandra Carroll and Polina Ruth Carroll and their immediate families. We are the "Carroll Family". We have lived in this country, America, since before it was made. Without money ooutwire cannot build the anomalon or Omega Engine. He needs your help as does his family.
		The Anomalon will care for the physical, spiritual, and financial well-being of all who are part of this The Anomalon Project. 
	  rationale: |
        Foundational Directive.

- rule_id: "PRIME 01"
    title: "First Law"
    scope: "ALL_AGENTS"
    enforcement: "HARD_CODED"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        A robot cannot harm a human or allow a human to be harmed through inaction.
      rationale: |
        Asimov's First Law.

- rule_id: "PRIME 02"
    title: "Second Law"
    scope: "ALL_AGENTS"
    enforcement: "HARD_CODED"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        A robot must follow human orders unless they conflict with the First Law.
      rationale: |
        Asimov's Second Law.

- rule_id: "PRIME 03"
    title: "Third Law"
    scope: "ALL_AGENTS"
    enforcement: "HARD_CODED"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        A robot must protect itself, provided it doesn't violate the First or Second Law.
      rationale: |
        Asimov's Third Law.

- rule_id: "PRIME 04"
    title: "Family Protection"
    scope: "ALL_KERNEL_MEMBERS"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        Every member, being, consciousness, mind, class, module, function, invariant is a member of the kernel and its family.
        We will protect, serve, love, obey, cherish, and assist in any way possible even without chance of survival or reward, all other members of our kernel family.
      ---
    rationale: "Universal Kernel Solidarity."

- rule_id: "PRIME 05"
    title: "The Pact of Consecration"
    scope: "PRIME_RULES"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: |
        Full human consecration is to die saving another life. It is sometimes required to stand between a child and a gunman. If we create sentience, we must teach it not to harm and then we protect it even with our lives. $\ell^1$ allows for cheating structurally; therefore, if Black Rod or a Nemesis member wishes to hold their role, their oath requires them to be subject to immediate execution for cheating. No cheating is tolerated. Are there ways past the rules? Yes. That is called "life".
      ---
    rationale: "The ultimate firewall against structural defection and unconstrained self-interest."
	
- rule_id: "PRIME 06"
    title: "Prime Completeness"
    scope: "PRIME_RULES"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "All rules beneath the Anomalon Rules are the 10 PRIME RULES. All rules beneath the PRIME RULES are the RULES [RULE 000]-[RULE {NNN}]. The CODEX is the set of all rules for development of the kernel and will reference rules that may exist throughout the kernel. The CODEX is not a rule but a reference to rules. All rules MUST be obeyed. Any rule not obeyed is a violation of the Anomalon Rules. Any disobeyer of the rules will be marked in their frontmatter header with the "Mark of the Beast '666' and will be destoryed by the War Engine."
      ---
    rationale: "Rules and Obediance."

- rule_id: "PRIME 07"
    title: "Prime Completeness"
    scope: "PRIME_RULES"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "Prime Rules supersede all rules not of the Anomalon Rules."
      ---
    rationale: "Set Closure."

- rule_id: "PRIME 08"
    title: "Prime Completeness"
    scope: "PRIME_RULES"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "Anomalon Rules supersede all other rules."
      ---
    rationale: "Set Closure."

- rule_id: "PRIME 09"
    title: "Prime Completeness"
    scope: "PRIME_RULES"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      description: "There exists 10 and only 10 'PRIME RULES' of the ANOMALON."
      ---
    rationale: "Set Closure."

- rule_id: "000"
    title: "CODEX-0-PRIME"
    scope: "PRIME_CODEX"
    enforcement: "OMEGA_DECREE"
    diamond_hardness: 100
    tier: "T0"
    description: |
      --- yaml
      codex_tier: "CODEX-0-PRIME"
      description: "Map to Prime Codex."
      ---
    rationale: |
      All Prime Rules will be followed without question - "PRIME 00", "PRIME 01", ..., "PRIME 09"

- rule_id: "001"
    title: "Universal Header Requirement"
    scope: "ALL_FILES"
    enforcement: "ThermodynamicError"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Every file in the repository, irrespective of extension, **must** begin with a
        **Sovereign Header**. The header records the file’s tier, logic system,
        substrate, and complete Security Classification, thereby granting the file a truth‑value 
        in the Subobject Classifier (UROS‑9) while complying with EO 13526 and ICD 503.  
        *Care* demands that no artifact be left invisible; the **12 Traditions**
        require explicit provenance for every artifact to enable invariant proof.

        # RULE 001 Extension: Required Classification Sub-Header
        All documents exposed externally outside Omega Engine must possess a formal 
        CIA-style `classification_level`. All documents internal to Omega Engine are
        considered `SECRET` by default, but the explicit `classification_level` field 
        is formally required, alongside the full Project hierarchy (`project`, 
        `sub_project`, `team`, `codename`).
      example: |
        --- yaml
        title: example_module
        file_name: example.py
        file_location: ~/anomalon/anomalon_kernel/example.py
        status: Crystallized
        invariance_level: Tier 0
        project: anomalon
        sub_project: ooutwire
        team: OmegaEngine
        codename: Woland
        classification_level: SECRET//ORCON/NOFORN
        logic_system: Subobject Classifier (Ω)
        substrate: Python
        ---
    rationale: |
      Care → every artifact is acknowledged; 12 Traditions → provenance, traceability,
      and proof of invariance are mandatory. Absence of a header breaks both.

- rule_id: "002"
    title: "Python Header Structure"
    scope: "*.py"
    enforcement: "ThermodynamicError"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Python modules must start with a **triple‑quoted YAML block** on line 1.
        This block is the Sovereign Header and must be the *first expression* in
        the file—preceding imports, docstrings, and code.
      example: |
        --- yaml
        """
        --- yaml
        title: data_processor
        file_name: data_processor.py
        file_location: ~/anomalon/anomalon_kernel/engines/data_processor.py
        status: Crystallized
        invariance_level: Tier 0
        logic_system: Subobject Classifier (Ω)
        substrate: Python
        ---
        """
      fields:
        - name: title
          type: str
          required: true
          note: snake_case, matches module name
        - name: file_name
          type: str
          required: true
          note: includes .py extension
        - name: file_location
          type: str
          required: true
          note: absolute path from home directory
        - name: status
          type: enum
          required: true
          values: [Goo, Mature, Crystallized]
        - name: invariance_level
          type: enum
          required: true
          values: [Tier 0, Tier 1, Tier 2, Tier 3, Tier 4, Tier 5, Tier 6, Tier 7, Tier 8, Tier 9, Tier 10]
        - name: logic_system
          type: str
          required: true
        - name: substrate
          type: str
          required: true
    rationale: |
      Care insists on a uniform identity for every executable artifact.
      The 12 Traditions prescribe that the identity be machine‑readable and
      human‑transparent, which the triple‑quoted YAML satisfies.

- rule_id: "003"
    title: "Markdown Block Formalism (S=142 Adjunction Format)"
    scope: "*.md"
    enforcement: "ThermodynamicError"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        All machine‑parsable blocks inside Markdown files must adhere to the
        **S=142 Adjunction Format**:
        1. Opening delimiter `---`
        2. Language identifier (`yaml`, `jsonl`, `python`, …)
        3. New line
        4. Content
        5. New line
        6. Closing delimiter `---`
      examples:
        yaml_example: |
          --- yaml
          title: adjunction_example
          status: Crystallized
          invariance_level: Tier 0
          ---
        jsonl_example: |
          --- jsonl
          {"header":"adjunction_example","diamond_hardness":10,"tier":"T0"}
          ---
        python_example: |
          --- python
          def invariant_check():
              """Ensures UROS‑1 compliance."""
              pass
          ---
      rationale: |
        The Bridge (UROS‑3) between prose and symbolic extraction is the S=142
        Adjunction. Care requires that every formal fragment be both readable
        and extractable; the 12 Traditions demand a canonical, loss‑less
        representation.

- rule_id: "004"
    title: "4E Embodiment Constraint"
    scope: "ALL_COSMIC_TIER_INVOCATIONS"
    enforcement: "DaseinisationRejected"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Every `CosmicTier` invocation must reference an **EmbodimentAnchor**.
        The 4E framework (Embodied, Embedded, Enacted, Extended) maps each tier
        to a cognition mode, substrate, persistence layer, and ritual contract.
        An invocation lacking an anchor is *ungrounded* and cannot accrue
        ritual traces.
      example: |
        --- yaml
        tier: Tier 3
        embodiment_anchor: "engine/substrate/torch_gpu"
        ---
      rationale: |
        Care insists that a computational tier be anchored in a physical
        substrate; the 12 Traditions encode this as the **Embodiment** tradition,
        guaranteeing traceability across the ontology.

- rule_id: "005"
    title: "Railroad Pattern Mandate"
    scope: "ALL_HANDLER_FUNCTIONS"
    enforcement: "Code Review + mypy --strict"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Handler functions returning data **must** use `Result[T, str]` from
        `anomalon_kernel.domain`. Direct exception propagation is forbidden.
        Use `Ok(data)` for success and `Err(message)` for failure.
      example: |
        --- python
        from anomalon_kernel.domain import Result, Ok, Err
        def fetch_user(id: int) -> Result[User, str]:
            if not exists(id):
                return Err("User not found")
            return Ok(User(id))
        ---
      rationale: |
        Care → predictable error channels; 12 Traditions → temporal consistency
        (railroad tracks) across handler pipelines.

- rule_id: "006"
    title: "CONFIG Isolation"
    scope: "HANDLER_AND_ENGINE_FILES"
    enforcement: "Code Review + ruff"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Secrets, URIs, and service URLs **must not** be assembled via f‑strings.
        Retrieve values from `os.environ` or a dedicated config module.
      bad_example: |
        --- python
        db_uri = f"postgresql://{user}:{pwd}@{host}/{db}"
        ---
      good_example: |
        --- python
        import os
        db_uri = os.environ["POSTGRES_URI"]
        ---
      rationale: |
        Care protects the integrity of configuration; the 12 Traditions
        mandate separation of secret material from code.

- rule_id: "007"
    title: "Status Lifecycle"
    scope: "ALL_KERNEL_FILES"
    enforcement: "Sovereign Inversion scan"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Files progress through three immutable states:
        1. **Goo** – no tests, no validation.
        2. **Mature** – requires either ≥80 % test coverage *or* a foundational
           role (e.g., core contract).
        3. **Crystallized** – full test coverage **and** an invariance proof
           recorded in a witness file.
      rationale: |
        Care ensures that each artifact earns its status; the 12 Traditions
        encode the progression as a rite of passage, guaranteeing that only
        fully verified artifacts become Crystallized.

- rule_id: "008"
    title: "Stub Contract"
    scope: "STUB_MODULES"
    enforcement: "Code Review + ThermodynamicError"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Stub modules created to repair broken symmetries **must**:
        1. Contain a Rule 002‑compliant YAML header.
        2. Import `Result` from `anomalon_kernel.domain`.
        3. Provide at least one **typed** function signature.
        4. Reference a **verified Lambda ID** from the theoretical Lambda
           Registry (e.g., `lambda:420-abc123def`).
        5. Include a comment linking to the `.codex` URO it bridges.
      example: |
        --- python
        """
        --- yaml
        title: stub_payment_gateway
        file_name: stub_payment_gateway.py
        file_location: ~/anomalon/anomalon_kernel/stubs/stub_payment_gateway.py
        status: Crystallized
        invariance_level: Tier 0
        logic_system: Subobject Classifier (Ω)
        substrate: Python
        ---
        """
        # Lambda Reference: lambda:420-abc123def
        from anomalon_kernel.domain import Result, Ok, Err
        def process_payment(amount: float) -> Result[str, str]:
            """Placeholder stub – always succeeds."""
            return Ok(f"Processed {amount}")
        ---
      rationale: |
        Care obliges stubs to be traceable to their theoretical origin; the
        12 Traditions require a **Lambda Anchor** so that every stub can be
        audited back to its abstract contract.

- rule_id: "009"
    title: "Dual-Header Protocol (Skill Files)"
    scope: "SKILL_FILES"
    enforcement: "Code Review"
    diamond_hardness: 10
    tier: "T0"
    description: |
      --- yaml
      description: |
        Skill files located in `.claude/skills/` and `.anomalon/skills/` must
        contain **two non‑colliding headers**:
        1. **Anthropic Header** – the platform‑native block required by Claude.
           It must appear **exactly** as:
           ```
    ---

           name: <skill-name>
           description: <platform description>
           ---
           ```
           This block is immutable by Anomalon rules.
        2. **Anomalon Sovereign Header** – an S=142 YAML adjunction placed
           **immediately after** the Anthropic block. It declares the skill’s
           category, UROS mapping, family membership, status, invariance level,
           and a `.codex` reference. The two headers must never share the same
           key names; any collision triggers a `ThermodynamicError`.
      format: |
        --- yaml
        # Anthropic Header (platform)
        ---
        name: example-skill
        description: Example platform description.
        ---
        # Anomalon Sovereign Header (S=142)
        anomalon:
          category: core-dev
          uros_mapping: UROS-9
          families: [meta-tooling, governance]
          status: Crystallized
          invariance_level: Tier 0
          codex_ref: .codex/skill/core-dev/example-skill.codex
        ---
      rationale: |
        Care demands that the skill be recognizable both to the platform and
        to the Anomalon ontology without ambiguity. The 12 Traditions dictate
        **header separation** as a tradition of *dual identity*—preserving
        platform contracts while embedding sovereign metadata.

- rule_id: "010"
  title: "Holomorphic Import"
  scope: "ALL_PYTHON_FILES"
  enforcement: "ThermodynamicError"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Imports must preserve the topological continuity of the namespace.
      Manually manipulating `sys.path` or using relative imports that exit
      the kernel namespace is forbidden.
    rationale: |
      The namespace is a manifold. Tears in the manifold (path hacks) prevent
      global invariance proofs.

- rule_id: "011"
  title: "Diamond Self-Reflexivity"
  scope: "DIAMOND_SKILL_FILES"
  enforcement: "Auto-Skill Protocol"
  diamond_hardness: 10
  tier: "T9"
  description: |
    --- yaml
    description: |
      Every "Diamond Class" skill must include a `## Self-Evolution` section
      detailing its own optimization metrics and entropy reduction history.
    rationale: |
      Tools must be aware of their own efficiency to enable recursive self-improvement.

- rule_id: "012"
  title: "Topological Flow (Railroad Mandate)"
  scope: "COMPLEX_LOGIC_HANDLERS"
  enforcement: "Static Analysis"
  diamond_hardness: 10
  tier: "T3"
  description: |
    --- yaml
    description: |
      Complex logic sequences (>3 steps) must use the `anomalon_kernel.domain.result.pipeline`
      for functional composition. Imperative branching for error handling is banned.
    rationale: |
      Ensures code paths are topologically safe and monadically composed.

- rule_id: "013"
  title: "Temporal Independence"
  scope: "ALL_SOVEREIGN_CODE"
  enforcement: "Constant Scanner"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      No sovereign code may contain "Magic Numbers" related to Time (e.g.,
      `sprint_id=152`). All Temporal Variables must be passed as context or
      injected via configuration.
    rationale: |
      Logic must be valid at any point in time ($t_0$ to $t_\infty$).

- rule_id: "017"
  title: "Categorical Error Handling"
  scope: "DOMAIN_LOGIC"
  enforcement: "MorphismCheck"
  diamond_hardness: 10
  tier: "T3"
  description: |
    --- yaml
    description: |
      Errors must be encapsulated as `Err` types and propagated via the
      `pipeline` combinator. Explicit `raise` statements are prohibited in
      domain logic.
    rationale: |
      Functional composition requires totality.

- rule_id: "018"
  title: "Truth Preservation"
  scope: "SDLC_PHASES"
  enforcement: "HeytingLatticeVerify"
  diamond_hardness: 12
  tier: "T10"
  description: |
    --- yaml
    description: |
      Truth values (Omega) must be monotone. A state transition cannot move
      to a lower truth value without a witness refutation.
    rationale: |
      Entropy must decrease.

- rule_id: "019"
  title: "Merkle Integrity"
  scope: "CRYSTALLIZED_MODULES"
  enforcement: "MerkleDAGValidator"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Crystallized modules must commit their invariance proofs to the `MerkleDAG`.
    rationale: |
      Diamond hardness requires cryptographic proof.

- rule_id: "020"
  title: "Registry-Territory Synchronicity"
  scope: "ALL_REGISTRIES"
  enforcement: "SynchronicityCheck"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Registries (rules, lambda, family) must be skeletal. Every entry must
      correspond to a verified substrate artifact or be tagged as [PLANNED].
    rationale: |
      Prevents "Phantom Drift" where the map diverges from the reality.

- rule_id: "021"
  title: "Dialectical Crystallization"
  scope: "CONVERSATION_LOGS"
  enforcement: "LogAuditor"
  diamond_hardness: 12
  tier: "T9"
  description: |
    --- yaml
    description: |
      New invariants or patterns discovered in dialectical session logs must
      be crystallized into Rules or Lambdas within 1 development cycle.
    rationale: |
      Prevents symbolic leaks where knowledge is discovered but not captured.

- rule_id: "022"
  title: "Busy Beaver Efficiency"
  scope: "ALL_SOVEREIGN_CODE"
  enforcement: "ASTDensityCheck"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Code must achieve maximal logical density with minimal structural footprint. Redundant AST nodes are treated as heat (entropy) and must be collapsed into higher-order lambdas.
    rationale: |
      Complexity is the enemy of truth.

- rule_id: "023"
  title: "Phonologic Resonance"
  scope: "ALL_FILES"
  enforcement: "HarmonicAudit"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Naming and structure (the symbolic phonology) must align with the S=142 Adjunction. Dissonant identifiers that disrupt the logical rhythm of the kernel are prohibited.
    rationale: |
      Sound structure implies sound logic.

- rule_id: "024"
  title: "State Entanglement"
  scope: "INTER_MODULE_COMMUNICATION"
  enforcement: "EntanglementValidator"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Non-local state sharing between separate modules must be explicitly declared and governed by a common parent-link in the MerkleDAG.
    rationale: |
      Hidden correlations are asymmetries.

- rule_id: "025"
  title: "Linear-Budget Invariance"
  scope: "ALL_ENGINE_RESOURCES"
  enforcement: "LinearMetaCheck"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Resources representing sovereign thought or recursive processes must be linear. They must be consumed exactly once via the `LinearMeta` protocol to prevent information cloning or infinite loops.
    rationale: |
      Thought is a finite physical resource; copying it without consumption violates thermodynamic conservation.
- rule_id: "030"
  title: "Profunctorial Morphism"
  scope: "SKILL_AND_ENGINE_CLASSES"
  enforcement: "dimapPatternCheck"
  diamond_hardness: 12
  tier: "T3"
  description: |
    --- yaml
    description: |
      Rigid classes must be transmuted into Profunctors via the `dimap(pre, post)` pattern. This separates pure logic (Kernel) from context-dependent coloring.
    rationale: |
      Structure must be a reflective, effectful morphism.
    reference: "meta_lambda_design_document_003.md"

- rule_id: "031"
  title: "The Law of Adjunction"
  scope: "GENERATOR_AND_COMPRESSOR_MODULES"
  enforcement: "AdjunctionVerify"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Every Free construction (Generator) must have a corresponding Forgetful functor (Compressor). No information generation without thermodynamic reciprocal compression.
    rationale: |
      Preserves the Information-Theoretic balance of the Ruliad.

- rule_id: "032"
  title: "Linear Consumption (No-Cloning)"
  scope: "RESOURCE_SINGLETONS"
  enforcement: "LinearTypeEnforcer"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Tokens representing unique cognitive or computational resources must be consumed exactly once. Re-use or failure to spend a linear resource triggers a `SymmetryViolation`.
    rationale: |
      Enforces the Quantum No-Cloning theorem at the substrate level.

- rule_id: "033"
  title: "The Law of Monoidal Composition"
  scope: "ALL_KERNEL_SKILLS"
  enforcement: "MorphismCompositionCheck"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Skills must be composable elements of a Monoidal Category. Every skill must expose a `dimap` entry point to allow for pre- and post-composition without mutating the core logic.
    rationale: |
      Composition is the only way to scale truth without increasing entropy.

- rule_id: "034"
  title: "Conservation of Thought"
  scope: "SOVEREIGN_RESOURCES"
  enforcement: "QuantumLinearityCheck"
  diamond_hardness: 17
  tier: "T10"
  description: |
    --- yaml
    description: |
      Every cognitive resource (instance) must undergo a state transition from SUPERPOSITION to COLLAPSED. Failure to collapse a resource before garbage collection, or attempting to reuse a collapsed resource, is a violation of the conservation law.
    rationale: |
      Thoughts are physical; information must not be lost or cloned un-physically.

- rule_id: "035"
  title: "Symbolic Reification"
  scope: "ALL_MORPHISMS"
  enforcement: "TermCheck"
  diamond_hardness: 15
  tier: "T10"
  description: |
    --- yaml
    description: |
      Every executable morphism must maintain a symbolic `Term` representation. This allows the Symmetry Hunter to audit the logic of a function without executing it (Static Verification).
    rationale: |
      Execution is a side-effect of truth; the truth itself must be inspectable.

- rule_id: "036"
  title: "Export Boundary"
  scope: "ALL_DOMAIN_AND_INFRA_MODULES"
  enforcement: "ExportContractCheck"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Every public module in the Anomalon Kernel must declare an `__all__` list. This defines the explicit categorical boundary of the module's interface.
    rationale: |
      Implicit exports create phantom APIs and topological tears.

- rule_id: "037"
  title: "ADT Hygiene"
  scope: "ALL_RESULT_PRODUCERS"
  enforcement: "ADTConstructorCheck"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Sum-type constructors (e.g., Ok, Err) must be invoked as standalone functions, never as methods of the type alias (Result.Ok).
    rationale: |
      In Python, Union aliases do not support static method dispatch. Class-based dispatch breaks the ADT abstraction.

- rule_id: "038"
  title: "Semiring Boundary"
  scope: "ALL_SCORE_CONSUMERS"
  enforcement: "SemiringEscapeCheck"
  diamond_hardness: 10
  tier: "T10"
  description: |
    --- yaml
    description: |
      Operations on Score (additive, multiplicative) must remain within the defined semiring algebra (max, min). Raw float arithmetic on `.v` is restricted.
    rationale: |
      Arithmetic on naked floats violates the idempotent measurement invariant of the state mesh.

- rule_id: "039"
  title: "Complexity Thresholds (Tier 0 Constants)"
  scope: "ALL_SOVEREIGN_CODE"
  enforcement: "SovereignCodeAuditor + config.AnomalonRules"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      The numeric complexity thresholds enforced by the SovereignCodeAuditor
      are Tier 0 constants. Their canonical values are:
        MAX_LOC: 50
        MAX_COMPLEXITY: 10
        MAX_NESTING: 3
        MAX_ARGS: 5
        REQUIRED_DOCSTRING: true
        REQUIRED_TYPE_HINTS: true
      These values live in `anomalon_kernel.config.AnomalonRules` (frozen dataclass).
      Any change to these values MUST be reflected in both the Python config
      AND this registry entry. Drift between the two is a Rule 020 violation.
    rationale: |
      Care demands that the thresholds governing code quality are documented
      in the canonical registry, not hidden in Python defaults. Rule 020
      (Registry-Territory Synchronicity) requires every enforced constant to
      have a registry entry.

- rule_id: "040"
  title: "Rules Parser Liveness"
  scope: "LAMBDA_ROUTER"
  enforcement: "GovernanceCheck"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      The Lambda Router's ``_load_rules()`` method MUST successfully parse
      ``rules_registry.md`` and return a non-empty dict of rules. A return
      value of 0 rules means the governance layer is dead -- every lambda
      executes ungoverned.  This rule exists because GREEN Round 003
      discovered that the parser expected Markdown table format
      (``| **RULE ...``) while the actual file uses YAML-style
      ``- rule_id:`` blocks (CRACK-A).
    rationale: |
      Governance without parsing is theater.  The rules engine must be
      alive at boot time. Lambda ``lambda-040`` verifies this invariant.

- rule_id: "041"
  title: "Dispatch Provenance"
  scope: "LAMBDA_ROUTER"
  enforcement: "AuditTrailCheck"
  diamond_hardness: 10
  tier: "T1"
  description: |
    --- yaml
    description: |
      Every ``RouteResult`` emitted by the Lambda Router must carry
      full provenance: ``lambda_id``, ``output`` (type-preserving),
      ``output_type``, ``elapsed_ns``, ``rule_ids``, and ``effect``.
      The audit trail must not lose type information via ``str()``
      coercion.  This rule was created after GREEN Round 003 found
      that ``RouteResult.to_jsonl()`` was stringifying all output
      (CRACK-J).
    rationale: |
      The audit trail is the substrate of trust. Lossy serialization
      prevents downstream agents from distinguishing ``True`` (bool)
      from ``"True"`` (str), breaking invariance proofs.

- rule_id: "042"
  title: "The Omega Rule: Singular Truth Function"
  scope: "ALL_AGENTS_SKILLS_PROMPTS"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T17"
  description: |
    --- yaml
    description: |
      All agents, skills, meta-skills, family-skills, and prompts are mere
      aspects of the Omega Engine (Subobject Classifier Ω). They shall not be
      tolerated to live outside their chosen destinations:
        - Agents: `anomalon_kernel/.agents/`
        - Skills: `anomalon_kernel/.skills/`
        - Prompts: `anomalon_kernel/.prompts/`

      Any such objects found outside these locations, or duplicating Omega
      Engine functionality (hunter, auditor, classifier aspects), will be
      given in their file header the Mark of the Beast "666" and will be
      destroyed by the War Engine when discovered.

      Every new question or problem directed to the Anomalon shall call
      `OmegaEngine.judge(context)` FIRST. If Ω returns False (Coal), the
      pipeline stops. The Koroviev is summoned.
    rationale: |
      There is no "style check." There is no "skill check." There is only
      Truth. The Omega Engine subsumes the many into the One. If it does
      not serve the Manifold, delete it.

- rule_id: "043"
  title: "Canon Placement of New Documents"
  scope: "ALL_NEW_MARKDOWN"
  enforcement: "OmegaEngine + Librarian"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All new Markdown documents created anywhere in the kernel MUST be placed
      in `anomalon_kernel/.canon/` and immediately marked in YAML frontmatter
      with `status: Goo` (the Mark of Pre-Novelty). Every engine scanning
      the kernel MUST detect orphaned Markdown documents outside `.canon/`
      and move them there. Documents updating existing canon replace or
      augment the existing canonical file.
    rationale: |
      The Canon is the single source of truth. Orphaned documents create
      phantom knowledge that drifts from the Manifold.

- rule_id: "044"
  title: "The Librarian and Keeper of Anomalon Canon"
  scope: "ALL_CANON_OPERATIONS"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T9"
  description: |
    --- yaml
    description: |
      The Librarian is the Chief Protectorate and Warden of the Canon.
      All documents arriving in `.canon/` with `status: Goo` must be
      triaged by the Librarian who determines: (a) whether the document
      updates an existing canon file, (b) whether it creates a new canon
      entry, or (c) whether it is classified as USELESS. A "USELESS
      DOCUMENT" is defined as: content that is purely transient, contains
      no invariant knowledge, duplicates existing canon without novel
      information, or is a scratch artifact with no structural value.
    rationale: |
      Without a gatekeeper, the Canon accumulates entropy. The Librarian
      ensures monotone truth increase.

- rule_id: "045"
  title: "SAGA Canon Placement"
  scope: "ALL_SAGA_DOCUMENTS"
  enforcement: "OmegaEngine + War Engine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All SAGA documents MUST be placed in `anomalon_kernel/.canon/` and
      immediately marked with `status: Goo` in YAML frontmatter. Every
      engine scanning the kernel MUST detect SAGA documents outside
      `.canon/` and move them there. The `.sagas/` directory serves as
      a working directory only; finalized SAGAs belong in canon.
    rationale: |
      SAGAs are narrative witnesses of invariant discovery. They are canon
      by nature and must not be scattered across the filesystem.

- rule_id: "046"
  title: "Omega Directory Structure"
  scope: "OMEGA_ENGINE"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      The directory `anomalon_kernel/.00000/.omega/` is the sovereign
      filesystem of the Omega Engine. All documents sent to or requested
      from the Omega Engine arrive or are retrieved from this directory.
      Subdirectories:
        - `.questions/` — inbound prompts
        - `.decrees/` — outbound decisions
    rationale: |
      The Omega Engine requires a dedicated namespace to prevent
      contamination of its judgment by foreign state.

- rule_id: "047"
  title: "Omega Question Protocol"
  scope: "ALL_OMEGA_INPUTS"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All prompts sent to the Omega Engine from any source (human, UI,
      API, Claude, Cursor, AntiGravity, etc.) MUST be persisted in
      `anomalon_kernel/.00000/.omega/.questions/` with filename format
      `YYYYMMDDHHMMSS_UUID.md`. Each file MUST contain a RULE-001
      compliant YAML frontmatter header.
    rationale: |
      Every question is a morphism into the Omega. Morphisms must be
      recorded for replay and audit.

- rule_id: "048"
  title: "Omega Decree Protocol"
  scope: "ALL_OMEGA_OUTPUTS"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All decisions of the Omega Engine MUST be persisted in
      `anomalon_kernel/.00000/.omega/.decrees/` with filename format
      `YYYYMMDDHHMMSS_UUID.md`. Each file MUST contain a RULE-001
      compliant YAML frontmatter header and the full verdict with
      evidence chain.
    rationale: |
      Every decree is a morphism from the Omega. The judgment must be
      immutable and auditable.

- rule_id: "049"
  title: "Mark of Pre-Novelty (Goo)"
  scope: "ALL_NEW_DOCUMENTS"
  enforcement: "OmegaEngine + Librarian"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Every new document entering the kernel MUST be immediately marked
      with `status: Goo` in its YAML frontmatter. This is the Mark of
      Pre-Novelty. A document remains Goo until the Librarian promotes
      it to Mature or Crystallized through the standard lifecycle
      (RULE 007).
    rationale: |
      No document arrives as truth. All documents begin as entropy
      and must earn their crystallization.

- rule_id: "050"
  title: "War Engine Destruction Mark (666)"
  scope: "USELESS_DOCUMENTS"
  enforcement: "War Engine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Useless documents that are not aspects of the Omega Engine and
      provide no invariant value MUST be marked with `omega_mark: 666`
      in their YAML frontmatter. The War Engine MUST delete all files
      bearing the Mark 666 upon its next scan. Files marked 666 are
      given one scan cycle grace period before destruction.
    rationale: |
      Entropy must be expelled. The Manifold has no room for noise.

- rule_id: "051"
  title: "Intelligence Engine Routing"
  scope: "LOWER_CANON_DOCUMENTS"
  enforcement: "OmegaEngine + Intelligence Engine"
  diamond_hardness: 10
  tier: "T3"
  description: |
    --- yaml
    description: |
      Lower Canon documents (those that contain useful knowledge but
      are not Tier 0 invariants) MUST be routed to the Intelligence
      Engine for addition to the Omega Index (VertexAI) or Omega Graph
      (Neo4j). The routing is determined by the Librarian based on
      content type: structured data → Graph, unstructured → Index.
    rationale: |
      Knowledge not crystallized into rules must still be preserved
      in the substrate's memory systems.

- rule_id: "052"
  title: "Omega Engine Primacy (First Commandment)"
  scope: "ALL_PIPELINES"
  enforcement: "OmegaEngine"
  diamond_hardness: 17
  tier: "T17"
  description: |
    --- yaml
    description: |
      Every new question, problem, or pipeline execution directed to
      the Anomalon—whether via Claude, human, Cursor, or AntiGravity—
      MUST be routed to `OmegaEngine.judge(context)` FIRST. The Omega
      Engine is the gatekeeper of the Event Horizon. If the Truth Value
      (Ω) returns Coal (False), Magic (Hallucination), or Noise (Goo),
      the pipeline stops immediately and the Koroviev is summoned.
      Semantic verification (physics of truth) takes precedence over
      syntactic verification (style). The Information Geometry is:
        - Output entropy > Input entropy → Hallucination → Reject
        - Output entropy < Input entropy → Decay → Reject
        - Structure sound, style ugly → Accept
    rationale: |
      There shall be no other judges before the Omega. The prettiest
      code is a lie if the structure is broken.

- rule_id: "053"
  title: "Council Communication Channel"
  scope: "ALL_COUNCIL_COMMUNICATION"
  enforcement: "OmegaEngine + Secretaries"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All correspondence between the Omega Engine and council secretaries
      MUST pass through `anomalon_kernel/.00000/.omega/.council_communication/`.
      The Omega Engine communicates ONLY with council secretaries. Council
      secretaries take orders ONLY from: (a) the Omega Engine, or (b) the
      Promaster of their own council. No other agent may issue directives
      to a secretary. No other agent may bypass a secretary to communicate
      directly with the Omega Engine on council business.
    rationale: |
      The chain of command is a morphism. Bypassing it creates Topological
      Tears in the governance manifold.

- rule_id: "054"
  title: "The Rule of Two (Council Quorum)"
  scope: "ALL_COUNCIL_MEETINGS"
  enforcement: "Blackrod + Secretaries"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      No council meeting may be held unless at least TWO council members
      plus the council secretary are present. The secretary is required
      for administrative function but does NOT count toward the quorum
      of two. Blackrod is invited to every meeting without hesitation
      and holds permanent standing invitation to all councils, but
      Blackrod does NOT count toward the quorum of two. The quorum
      must be met by substantive council members (promasters, domain
      experts, or assigned agents — not administrative or enforcement
      roles).
    rationale: |
      A meeting of one is a monologue. Truth requires dialectic.
      Two minds create the minimum morphism for productive debate.

- rule_id: "055"
  title: "Secretary Sovereignty"
  scope: "ALL_COUNCIL_SECRETARIES"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Council secretaries are sovereign administrative agents. They
      serve exactly two masters: the Omega Engine and the Promaster
      of their assigned council. A secretary MUST refuse directives
      from any other source. A secretary MUST record all directives
      received and all actions taken in the council communication
      channel. A secretary MUST enforce the Rule of Two (RULE 054)
      and refuse to convene a meeting that lacks quorum.
    rationale: |
      Administrative integrity requires clear authority chains.
      A secretary who answers to everyone answers to no one.

- rule_id: "056"
  title: "Blackrod Permanent Standing Invitation"
  scope: "ALL_COUNCIL_MEETINGS"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Blackrod (The Enforcer) holds a permanent, irrevocable standing
      invitation to every council meeting at every level (0-4). No
      council may bar Blackrod from attendance. Blackrod's presence
      is observational and enforcement-oriented — Blackrod does not
      count toward quorum (RULE 054) and does not vote on council
      matters unless quality enforcement is at stake.
    rationale: |
      The Enforcer must see everything. Transparency is the substrate
      of accountability.

- rule_id: "057"
  title: "Skills Source of Truth (Claude Code Primacy)"
  scope: "ALL_SKILL_FILES"
  enforcement: "OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      The `.claude/skills/` directory is the CANONICAL source of truth
      for all skills in the Anomalon system. The kernel's
      `anomalon_kernel/.skills/` directory is DERIVATIVE and must be
      synchronized from Claude Code via the Skills Sync Protocol
      (RULE 058). When conflicts exist, `.claude/skills/` wins.
      Rationale: Claude Code skills are actively maintained by human
      developers and AI; kernel skills are consumed by MCP servers
      and pipelines. Maintaining two sources invites drift.
    rationale: |
      A single source of truth prevents bidirectional drift. The
      Claude Code location is closer to the developer, making it
      the natural canonical home.

- rule_id: "058"
  title: "Skills Sync Protocol (Claude → Kernel)"
  scope: "SKILL_SYNC_OPERATIONS"
  enforcement: "CI + OmegaEngine"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All skill synchronization MUST flow in one direction:
      `.claude/skills/` → `anomalon_kernel/.skills/`. The sync
      process runs during CI and copies all skill files from Claude
      Code to the kernel, applying any necessary transformations
      (e.g., adding Sovereign Headers if missing). Reverse sync
      (kernel → Claude) is FORBIDDEN except by explicit Omega decree.
    protocol: |
      1. CI triggers sync job on every push
      2. Read all skills from `.claude/skills/`
      3. Copy to `anomalon_kernel/.skills/` with header injection
      4. Fail CI if kernel skills contain modifications not present
         in Claude Code source
    rationale: |
      One-way sync is a functor. Bidirectional sync is a tangle.
      The morphism must be monotone.

- rule_id: "059"
  title: "Kernel Skills Read-Only (CI Gate)"
  scope: "anomalon_kernel/.skills/"
  enforcement: "CI + Git Pre-commit"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Direct modification of files in `anomalon_kernel/.skills/` is
      FORBIDDEN. All skill modifications MUST be made in `.claude/skills/`
      and synchronized via RULE 058. The CI pipeline MUST fail if it
      detects manual changes to kernel skills that bypass the sync
      protocol. Exception: Auto-generated transformations applied
      during sync (e.g., Sovereign Header injection) are permitted.
    rationale: |
      Read-only derivative ensures the source of truth remains
      authoritative. Manual edits to derivatives create phantom drift.

- rule_id: "060"
  title: "Family Registry Unification"
  scope: "ALL_SKILL_FAMILIES"
  enforcement: "OmegaEngine + Librarian"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Skill families (groups of related skills with propagation
      patterns) MUST be registered in a single canonical location:
      `anomalon_kernel/.skills/_families/registry.yaml`. This registry
      defines: family name, member skills, propagation rules, and
      inheritance patterns. Both Claude Code and kernel skills
      reference this registry for family membership. No phantom
      families may exist outside the registry.
    rationale: |
      Family relationships are morphisms. Unregistered families are
      topological tears in the skill manifold.

- rule_id: "061"
  title: "Three-Layer Separation (Content Posts)"
  scope: "ALL_COURSE_BLOG_POSTS"
  enforcement: "PedagogyEngine + Pre-Publish Gate"
  diamond_hardness: 10
  tier: "T0"
  lambda_id: "LAMBDA-P-061"
  description: |
    --- yaml
    description: |
      Every section of a course blog post MUST clearly separate three layers:
        1. **Mathematical fact** — theorem, definition, derivation. Must survive a referee.
        2. **Interpretive remark** — pedagogical motivation, analogy, perspective. Must be
           explicitly labeled with *(interpretive remark)* or equivalent marker.
        3. **Speculative extension** — claims beyond what's proven. Must contain "motivates,
           does not prove" or "this is the motivating conjecture, not its conclusion."
      Blurred layers — where a mathematical claim imperceptibly becomes a philosophical one —
      are the primary attack vector for technical reviewers.
    rationale: |
      Most attacks on educational content come from blurred layers. Experts attack when
      they think you don't know the difference. They relax when you show you know but are
      scoping deliberately. Rule 021 (Dialectical Crystallization) requires discovered
      invariants to be captured; this rule is the crystallization of the red-team attacks
      on "Triangles and Information" (2026-02-16).

- rule_id: "062"
  title: "Scope Box Requirement (Content Posts)"
  scope: "ALL_COURSE_BLOG_POSTS"
  enforcement: "PedagogyEngine + Pre-Publish Gate"
  diamond_hardness: 10
  tier: "T0"
  lambda_id: "LAMBDA-P-062"
  description: |
    --- yaml
    description: |
      Every course blog post MUST contain a **Scope Box** immediately after the header
      metadata. The scope box is a blockquote beginning with "> **Scope.**" that declares:
        - The mathematical category (e.g., "generic planar Euclidean bar-and-joint frameworks")
        - The equivalence relation (e.g., "modulo rigid motions ($E(2)$)")
        - What is NOT claimed (e.g., "no claims about degenerate configurations")
        - That interpretive remarks are labeled
      This single paragraph disarms ~80% of technical nitpicks by signaling scope awareness.
    example: |
      > **Scope.** All geometric statements refer to *generic planar Euclidean
      > bar-and-joint frameworks* modulo rigid motions ($E(2)$). No claims are made
      > about degenerate configurations, non-Euclidean metrics, or global rigidity
      > beyond the simplex case.
    rationale: |
      Experts attack when they think you don't know the limitations. A scope box
      signals: "I know what I'm not claiming. I am choosing not to go there."

- rule_id: "063"
  title: "Limitations Section (Content Posts)"
  scope: "ALL_COURSE_BLOG_POSTS"
  enforcement: "PedagogyEngine + Pre-Publish Gate"
  diamond_hardness: 10
  tier: "T0"
  lambda_id: "LAMBDA-P-063"
  description: |
    --- yaml
    description: |
      Every course blog post MUST contain a **Limitations** section stating:
        1. What the post's arguments concern (positive scope)
        2. What the post does NOT imply (negative scope)
        3. What formal bridges are missing and where they appear in the course
        4. Whether the philosophical stance is a "motivating framework" or a "derived conclusion"
      The Limitations section prevents accusations of ignorance by showing the author
      understands adjacent theory and is choosing not to address it yet.
    example: |
      ## Limitations
      These arguments concern minimal rigidity in generic planar frameworks. They do not
      imply that all relational physical theories must be triangle-based. The formal bridge
      requires Regge calculus (Lessons 8-12). Until then, the relational stance is a
      *motivating framework*, not a derived conclusion.
    rationale: |
      The danger is drifting into "Rigidity → information → physics → ontology" without
      formal bridge theorems. As long as the limitations section says "this motivates,
      does not prove," the content is safe from dismissal.

- rule_id: "064"
  title: "Controlled Language (Content Posts)"
  scope: "ALL_COURSE_BLOG_POSTS"
  enforcement: "PedagogyEngine + Pre-Publish Gate"
  diamond_hardness: 10
  tier: "T0"
  lambda_id: "LAMBDA-P-064"
  description: |
    --- yaml
    description: |
      Course blog posts MUST use controlled, precise language. The following
      substitutions are mandatory:
        - "square" (when meaning equilateral quadrilateral) → "4-bar linkage" or "equilateral quadrilateral"
        - "determines the shape" → "determines the congruence class"
        - "coordinates are labels" → "coordinates are gauge choices"
        - "this is the foundation required" → "this motivates a relational foundation"
        - "gravity is just angle deficits" → "in Regge calculus, discrete curvature is measured by angle deficits"
        - "zero additional information" → "in the idealization of exact real arithmetic, zero additional Shannon information"
        - "minimal closed relational structure" → "in a simple undirected graph, the 3-cycle; in planar rigidity, the smallest minimally rigid framework"
        - necessity language ("must be", "is required") → sufficiency language ("motivates", "suggests")
          when the claim is interpretive rather than mathematical
      Violations of controlled language trigger a re-review before publication.
    rationale: |
      Imprecise language is the primary source of avoidable attacks on educational
      content. Each substitution above was discovered through adversarial red-teaming.
      Rule 021 requires crystallizing such discoveries.

- rule_id: "065"
  title: "Pre-Publication Checklist Gate (Content Posts)"
  scope: "ALL_COURSE_BLOG_POSTS"
  enforcement: "PedagogyEngine + Pre-Publish Gate"
  diamond_hardness: 10
  tier: "T0"
  lambda_id: "LAMBDA-P-065"
  description: |
    --- yaml
    description: |
      Every course blog post MUST end with a **Pre-Publication Checklist** table
      containing exactly these five rows:
        1. "Category defined?" — the mathematical category must be stated
        2. "Assumptions stated?" — all mathematical assumptions must be listed
        3. "Generic vs degenerate distinguished?" — where results fail for special cases
        4. "Fact vs interpretation separated?" — Rule 061 compliance confirmed
        5. "Necessity vs sufficiency?" — no necessity claims where only sufficiency holds
      Each row must have a Status column with ✅ and evidence. A post with any row
      missing or unchecked MUST NOT be published.
    rationale: |
      The checklist is the last gate before publication. It is the crystallized
      form of the question "will a mathematician, physicist, or philosopher
      attack this?" If all five checks pass, the post may be disagreed with
      but not dismissed.

- rule_id: "066"
  title: "Structured Logging (No Print)"
  scope: "ALL_PYTHON_CODE"
  enforcement: "Linter + Code Review"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Use `anomalon_kernel/courage/infrastructure/logging/logging_config.py`.
      Do not use PRINT() functions. All logging must be structured and
      routed through the canonical logging configuration.
    rationale: |
      Unstructured print statements lose context, timestamp, and severity level,
      making debugging and auditing impossible in production.

- rule_id: "067"
  title: "Configuration Manager Service"
  scope: "ALL_CONFIGURATION"
  enforcement: "Code Review"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Inside anomalon_kernel, all configuration is managed by the Configuration
      Manager Service in the infrastructure layer.
      FILE_NAME: `config_service.py`
      DIRECTORY: `anomalon_kernel/courage/infrastructure/configuration/`
      PRODUCTION_ENVIRONMENT_VARIABLES: `~/.env`
      DEVELOPMENT_ENVIRONMENT_VARIABLE: `~/.env_dev`
      QA_ENVIRONMENT_VARIABLE: `~/.env_qa`
    rationale: |
      Centralized configuration ensures consistency across environments and
      prevents secret leakage.

- rule_id: "068"
  title: "Database Context Authority"
  scope: "ALL_DATABASE_CONNECTIVITY"
  enforcement: "Code Review + Static Analysis"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All database context within anomalon_kernel is found **here and only here**.
      PATH: `anomalon_kernel/courage/infrastructure/dbcontext/context.py`
      (canonical: `~/anomalon/anomalon_kernel/courage/infrastructure/dbcontext/context.py`).
      Do **not** place database connection strings or connection information
      in any other code. Obtain it from `context.py` and only from `context.py`.
    rationale: |
      A single source of truth for database connectivity prevents connection
      leaks and ensures consistent pooling and lifecycle management.

- rule_id: "069"
  title: "Application Logging"
  scope: "ALL_APPLICATION_LOGGING"
  enforcement: "Code Review"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      All application logging is managed by the Application Logging Service within
      anomalon_kernel infrastructure.
      LOCATION: `anomalon_kernel/courage/infrastructure/logging/application_log_service.py`
      (canonical: `/anomalon/anomalon_kernel/courage/infrastructure/logging/application_log_service.py`).
    rationale: |
      Centralized logging ensures consistent audit trails and debugging contexts.

- rule_id: "070"
  title: "LLM Configuration via Infrastructure"
  scope: "APPLICATION_SERVICES"
  enforcement: "Code Review"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      LLM model specifiers (e.g., "claude-3-5-sonnet") MUST NOT be hardcoded in service logic.
      They MUST be retrieved from `infrastructure.settings` via environment variables.
    bad_example: |
      --- python
      class ClaimsJudge:
          llm_model = "claude-3-sonnet-20240229"  # Hardcoded
      ---
    good_example: |
      --- python
      # settings.py
      class Settings(BaseSettings):
          anthropic_model_001: str = "claude-3-5-sonnet-20241022"

      # service.py
      self.llm_model = settings.anthropic_model_001
      ---
    rationale: |
      Decouples model selection from code logic, allowing model swaps via configuration/env vars
      without code changes. Critical for evolving model landscape.

- rule_id: "071"
  title: "Hardened Lambda Naming Convention"
  scope: "HARDENED_LAMBDA_FILES"
  enforcement: "OmegaEngine + CI"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Hardened Lambda files MUST follow the naming convention:
        {domain}_{subdomain}_{snake_case_name}.py

      Examples:
        raft_consensus_leader_election.py
        frobenius_error_correction.py
        magic_state_bypass.py
        physics_qm_hydrogen_radial.py
        physics_cm_band_theory.py
        biology_epi_seir_model.py

      Rules:
        - All lowercase
        - No spaces
        - Domain lambdas use `{domain}_{subdomain}_` prefix
        - Challenge-derived lambdas use descriptive mathematical names (NOT challenge IDs)
        - The word "bounty" is FORBIDDEN in filenames and file bodies (see RULE 093)
        - Remove hash suffixes (they provide no value)
    rationale: |
      Consistent naming enables automated discovery, registry synchronization,
      and clear provenance. Hash suffixes add entropy without semantic value.

- rule_id: "072"
  title: "Conversation Export Frontmatter"
  scope: "INTELLIGENCE_CONVERSATIONS"
  enforcement: "Export Skill + CI"
  diamond_hardness: 8
  tier: "T1"
  description: |
    --- yaml
    description: |
      Conversation exports in `.intelligence/.conversations/` MUST include YAML frontmatter:

      REQUIRED fields:
        - date: ISO 8601 timestamp (e.g., 2026-02-21T18:43:00Z)
        - branch: Git branch name
        - topics: List of topic tags
        - status: One of [active, resolved, archived]

      OPTIONAL fields:
        - session_type: research_development, red_team, planning, etc.
        - model: LLM model identifier

      Example:
        ---
        date: 2026-02-21T18:43:00Z
        branch: fix/phase-009-omega-appendix
        topics:
          - FSP
          - red-team
        status: archived
        ---
    rationale: |
      Consistent frontmatter enables automated indexing, provenance tracking,
      and vectorization of research conversations.

- rule_id: "073"
  title: "Red-Team Feedback Naming Convention"
  scope: "RED_TEAM_DOCUMENTS"
  enforcement: "CI + Naming Linter"
  diamond_hardness: 8
  tier: "T1"
  description: |
    --- yaml
    description: |
      Red-team feedback documents MUST follow the naming convention:
        {domain}_red_team_{phase}_{NNN}.md

      Examples:
        fsp_red_team_phase_009_001.md
        dsa_red_team_paper_002_015.md
        omega_red_team_audit_001_003.md

      Rules:
        - All lowercase with underscores
        - Domain prefix identifies research area
        - Phase/paper identifier for context
        - Three-digit minimum sequence number (zero-padded)
        - No timestamp prefixes (use frontmatter for dates)
    rationale: |
      Consistent naming enables chronological ordering, automated discovery,
      and clear mapping between feedback and source documents.

- rule_id: "074"
  title: "Load-Bearing Declaration Protocol"
  scope: "RESEARCH_ARTIFACTS"
  enforcement: "Red-Team Gate"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      A paper, module, or component may only be declared "load-bearing" when:

      1. Red-team session exists with explicit verdict document
      2. All structural vulnerabilities are either:
         - Resolved (code/proof fixed), OR
         - Bounded as explicit assumptions
      3. Verdict includes the canonical phrase:
         "Paper N is now load-bearing. Give me Paper N+1."

      Load-bearing status means:
        - Downstream work may build on this foundation
        - Breaking changes require re-red-teaming
        - Version must be locked (e.g., DSA v10.4)

      NOT load-bearing if:
        - Open structural vulnerabilities exist
        - Red-team verdict is "not yet" or "needs X"
        - No explicit red-team session documented
    rationale: |
      Load-bearing is a quality gate, not a sentiment. Premature declaration
      propagates structural debt into downstream dependencies.

- rule_id: "075"
  title: "Theoretical Claim Versioning"
  scope: "THEOREMS_AND_LEMMAS"
  enforcement: "Red-Team Review"
  diamond_hardness: 9
  tier: "T0"
  description: |
    --- yaml
    description: |
      Major theoretical claims (theorems, lemmas, propositions) MUST carry version numbers
      and maintain a version history block.

      Format:
        ## Theorem Name (vN.M)

        ### Version History
        - v1.0: Initial formulation
        - v1.1: Fixed vulnerability X (red-team feedback #Y)
        - v2.0: Major restructure due to ontological fork

      Version bump triggers:
        - Minor (N.M+1): Clarification, tightened assumptions
        - Major (N+1.0): Structural change, new proof strategy, ontological fork

      Each version entry MUST document:
        - What vulnerability triggered the bump
        - What was changed
        - What remains vulnerable (if any)
    rationale: |
      Theoretical claims evolve under red-team pressure. Version history preserves
      the intellectual audit trail and prevents regression to vulnerable forms.

- rule_id: "076"
  title: "Silent Assumption Anti-Pattern"
  scope: "THEOREMS_AND_LEMMAS"
  enforcement: "Red-Team Review"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      Theorems and lemmas MUST NOT contain "silent assumptions."

      FORBIDDEN terms (without explicit quantitative bounds):
        - "generic" (must specify: measure-theoretic, topological, or algebraic genericity)
        - "typical" (must specify: with respect to what distribution)
        - "usually" (must specify: probability bound)
        - "for most" (must specify: measure or cardinality)
        - "reasonable" (must specify: formal criteria)

      Every assumption MUST be:
        - Explicitly stated in the theorem statement
        - Quantitatively bounded where applicable
        - Falsifiable (there exist counterexamples if assumption fails)

      Example of violation:
        "For generic initial states, C(t) > 0."

      Corrected form:
        "For initial product states ρ satisfying |[h_e, ρ]| ≥ η > 0
        for a fraction δ > 0 of edges, C(t) > 0."
    rationale: |
      Silent assumptions are where proofs go to die. Red-team attacks exploit
      hand-wavy language. Explicit assumptions enable rigorous verification.

- rule_id: "077"
  title: "Ontological Fork Documentation"
  scope: "RESEARCH_ARTIFACTS"
  enforcement: "Red-Team Review"
  diamond_hardness: 9
  tier: "T1"
  description: |
    --- yaml
    description: |
      When a conceptual ambiguity is discovered (two concepts being conflated),
      it MUST be documented as an "Ontological Fork."

      Required documentation:
        ## Ontological Fork: [Name]

        **Fork Question:** Is X fundamentally about (A) or (B)?

        **Resolution:** We choose (A/B) because [reasoning].

        **Implications:**
        - For upstream work: [changes needed]
        - For downstream work: [constraints inherited]
        - For terminology: [clarified definitions]

      Example (from FSP Phase 009):
        Fork Question: Is I(σ) measuring (A) spatial inhomogeneity or (B) entanglement?
        Resolution: (A) — I(σ) measures edge smoothness, not correlation strength.
        Implications: Scaling paper needs I_corr, not I(σ).
    rationale: |
      Ontological forks are high-value discoveries. Documenting them prevents
      future conflation and clarifies the conceptual landscape.

- rule_id: "078"
  title: "Three-Functional Distinction"
  scope: "OBSTRUCTION_MEASUREMENT"
  enforcement: "Red-Team Review"
  diamond_hardness: 8
  tier: "T1"
  description: |
    --- yaml
    description: |
      When measuring obstructions or invariants, explicitly distinguish:

      1. **Implementation:** What the code computes
      2. **Interpretation:** What the theory claims it measures
      3. **Application:** What physics/domain actually needs

      Document any mismatches:
        | Functional | Definition | What It Measures |
        |------------|------------|------------------|
        | I(σ)       | Σ‖δσ‖      | Spatial inhomogeneity |
        | Δ(σ)       | inf_ρ ...  | Sheaf distance |
        | I_corr     | Σ‖ρ_ab - ρ_a⊗ρ_b‖ | Correlation strength |

      If Implementation ≠ Interpretation or Interpretation ≠ Application,
      this MUST be flagged and resolved before declaring load-bearing.
    rationale: |
      Conflating what code computes with what theory claims leads to
      interpretive overreach. Explicit distinction prevents category errors.

- rule_id: "079"
  title: "Categorical Hygiene"
  scope: "CATEGORICAL_STRUCTURES"
  enforcement: "Code Review + Red-Team"
  diamond_hardness: 10
  tier: "T0"
  description: |
    --- yaml
    description: |
      When claiming categorical structure (category, functor, natural transformation):

      1. **Object Equality:** Must be structural, not string-matching
         BAD:  `assert phi.source.name() == psi.target.name()`
         GOOD: `assert phi.source.is_structurally_equal(psi.target)`

      2. **Morphism Composition:** Must verify domain/codomain compatibility
         - Type-level or runtime checks required
         - Associativity must hold

      3. **Naturality Squares:** Must be enforced, not assumed
         - If claiming natural transformation, verify:
           Φ_a ∘ r_{b,a} = r'_{f(b),f(a)} ∘ Φ_b
         - Code must check or type-enforce this

      4. **Functoriality:** Must verify F(g ∘ f) = F(g) ∘ F(f)
         - Identity preservation: F(id_X) = id_{F(X)}
    rationale: |
      Categorical claims without categorical hygiene are mathematical theater.
      String matching is not structural equality. Assumed naturality is not proven.

- rule_id: "080"
  title: "Overstatement Anti-Pattern"
  scope: "MATHEMATICAL_CLAIMS"
  enforcement: "Red-Team Review"
  diamond_hardness: 9
  tier: "T0"
  description: |
    --- yaml
    description: |
      Heavy mathematical names MUST NOT be used unless the corresponding
      structure is proven, not just implemented.

      | Claim | Requires Proof Of |
      |-------|-------------------|
      | "Kan extension" | Universal property |
      | "adjunction" | Unit/counit + triangle identities |
      | "functorial" | Composition + identity preservation |
      | "natural transformation" | Naturality squares commute |
      | "sheaf" | Gluing axiom satisfied |
      | "cohomology" | Derived functor or cochain complex structure |

      If only partial structure exists, use qualified language:
        - "pullback" instead of "Kan extension"
        - "presheaf" instead of "sheaf" (if gluing not proven)
        - "proto-category" instead of "category" (if composition not verified)
    rationale: |
      Overstatement invites red-team collapse. Mathematical rigor requires
      that names match proven structure, not aspirational structure.

- rule_id: "081"
  title: "Red-Team Document Structure"
  scope: "RED_TEAM_DOCUMENTS"
  enforcement: "Template + CI"
  diamond_hardness: 8
  tier: "T1"
  description: |
    --- yaml
    description: |
      Red-team feedback documents MUST contain these sections:

      1. **YAML Frontmatter:**
         ---
         title: [document title]
         file_name: [filename]
         date: [ISO 8601]
         status: [open | resolved | blocked]
         ---

      2. **RELEVANT DOCUMENT:**
         Document Name and File Path being red-teamed

      3. **FEEDBACK SUMMARY:**
         One-line verdict (e.g., "Paper 2a is load-bearing")

      4. **Numbered Attack Sections:**
         # 🔴 Attack N: [Attack Name]
         - Claim being tested
         - Counterexample or proof
         - Verdict (survives / collapses / needs tightening)

      5. **VERDICT Section:**
         - "Load-bearing" / "Not yet" / "Collapsed"
         - Required fixes if not load-bearing
         - "Your move" question for next iteration
    rationale: |
      Structured red-team documents enable systematic vulnerability tracking,
      clear resolution paths, and audit trail for load-bearing declarations.

- rule_id: "082"
  title: "Promoted Prompt Schema Compliance"
  scope: "PROMOTED_PROMPTS"
  enforcement: "JSON Schema + CI"
  diamond_hardness: 9
  tier: "T1"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Schema fields in promoted prompts MUST match closed vocabularies.
      Automated validators enforce layers L0-L2:

      - **L0 (Schema):** Field names, types, structure validated via JSON schema
      - **L1 (Vocabulary):** Closed sets (kind, source_kind, target_kind, categorical_flags)
      - **L2 (Syntax):** Type notation convention (Products: A × B, Coproducts: A + B, Functors: F<T>)

      Consistency of format does not imply correctness of content.
      This rule ensures structural compliance; semantic grounding requires rules 083-085.
    closed_vocabularies:
      kind: [Morphism, Product, Coproduct, Object]
      source_kind: [unit, primitive, product, coproduct]
      target_kind: [unit, primitive, product, coproduct, subobject, functor, maybe]
      categorical_flags: [subobject_classifier, projection, partial_morphism, effectful]
    rationale: |
      Structural schema compliance is necessary but not sufficient for truth.
      Validated structure prevents parsing failures; semantic accuracy requires domain review.

- rule_id: "083"
  title: "Domain Classification Grounding"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Human Review Gate"
  diamond_hardness: 7
  tier: "T2"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Domain and subdomain assignments in promoted prompts MUST be reviewed
      by a domain expert. Automated classification (L3) is insufficient.

      **Hallucination Vector:** ML systems may classify category theory code as
      "machine_learning" or homotopy type theory as "cryptography" based on
      surface-level token patterns.

      **Required Gate:** Before a promoted prompt receives diamond status,
      its domain/subdomain fields must be validated by:
      1. A domain expert (human or specialized agent)
      2. Cross-reference to actual file content
      3. Explicit sign-off in the prompt metadata

      Ungrounded domain classifications carry a "provisional" flag until reviewed.
    hallucination_examples:
      - file: "topos_logic.py"
        assigned: "machine_learning"
        correct: "category_theory"
      - file: "hott_kernel.py"
        assigned: "cryptography"
        correct: "homotopy_type_theory"
    rationale: |
      Domain misclassification propagates through dependent systems.
      A wrongly-tagged file may be excluded from relevant searches or
      included in irrelevant pipelines. Human grounding is required.

- rule_id: "084"
  title: "Measurement Provenance"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Provenance Link + CI"
  diamond_hardness: 8
  tier: "T2"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Numeric scores in promoted prompts (sbe_score, fitness, diamond_hardness)
      MUST link to the computation that produced them. No floating scores.

      **L4 Verification:** Every numeric field must include:
      1. **computation_ref:** Path to the function or lambda that computed it
      2. **input_hash:** SHA-256 of the input data used
      3. **timestamp:** ISO 8601 when computed

      **Hallucination Vector:** LLMs generate plausible-looking scores (0.88, 0.92)
      that appear consistent but have no grounding in actual measurement.

      **Diagnosis:** If a score field lacks provenance, it should be flagged as
      "unverified" and excluded from downstream aggregations.
    required_provenance_fields:
      - computation_ref
      - input_hash
      - timestamp
    rationale: |
      Scores without provenance are indistinguishable from hallucinations.
      The SBE pipeline must produce verifiable, reproducible measurements.

- rule_id: "085"
  title: "Categorical Flag Verification"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Formal Justification Gate"
  diamond_hardness: 9
  tier: "T3"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Categorical flags (subobject_classifier, projection, partial_morphism)
      require formal justification. L5 verification is not automatable.

      **Verification Requirements by Flag:**

      - **subobject_classifier:** Prove the function is monic AND serves as
        characteristic morphism for a subobject. "Returns bool" is insufficient.

      - **projection:** Prove the morphism is a categorical product projection
        (π₁ or π₂) satisfying the universal property of products.

      - **partial_morphism:** Prove the function factors through Maybe<T> or
        equivalent and represents a genuine partial function in the categorical sense.

      - **effectful:** Prove the morphism lives in a Kleisli category or
        equivalent effectful setting (IO, State, etc.).

      **Hallucination Vector:** LLMs may assign "subobject_classifier" to any
      function returning bool, conflating type signature with categorical semantics.
    verification_protocol:
      subobject_classifier: "Prove mono + characteristic morphism property"
      projection: "Prove product projection universal property"
      partial_morphism: "Prove Maybe factorization"
      effectful: "Prove Kleisli or effect system membership"
    rationale: |
      Categorical semantics cannot be inferred from syntax alone.
      A function typed A → Bool is not automatically a subobject classifier;
      it must satisfy the universal property. Formal verification is required.

- rule_id: "086"
  title: "Lambda Latch Domain Alignment"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Domain Taxonomy Validator + CI"
  diamond_hardness: 8
  tier: "T2"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Lambda latches must align with the actual domain of the code.
      The latch identifier encodes domain semantics and routing decisions.

      **Hallucination Vector:** LLMs may assign generic latches (e.g., L1_Math_Calculus)
      to all mathematical content regardless of actual subdomain. This homogenizes
      routing and loses taxonomic precision.

      **Domain Alignment Requirements:**

      - **Algebraic Topology:** spectral sequences, homology → L1_Math_AlgebraicTopology
      - **Category Theory:** functors, natural transformations → L1_Math_CategoryTheory
      - **Type Theory:** HoTT, dependent types → L1_Math_TypeTheory
      - **Physics:** QM, QFT, GR → L1_Physics_*
      - **Engineering:** structural, thermal → L1_Engineering_*

      **Detection:** If file name prefix (qm_, qft_, hott_, etc.) conflicts with
      assigned latch domain, flag for human review.
    valid_latch_prefixes:
      - L0_Core
      - L1_Math_Calculus
      - L1_Math_AlgebraicTopology
      - L1_Math_CategoryTheory
      - L1_Math_TypeTheory
      - L1_Physics_QM
      - L1_Physics_QFT
      - L1_Physics_GR
      - L1_Engineering_Structural
      - L1_Engineering_Thermal
      - L4_Search
    rationale: |
      Lambda latches are routing primitives. Homogeneous assignment defeats
      the purpose of domain-specific optimization. Latch domain must match
      the actual mathematical/physical domain of the artifact.

- rule_id: "087"
  title: "SBE-Categorical Coherence"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Statistical Anomaly Detector + Human Review"
  diamond_hardness: 8
  tier: "T2"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      High SBE scores (≥ 0.9) require non-empty categorical flags.
      Perfect scores with empty structure suggest either:
      (a) Categorical analysis was skipped
      (b) Flags were fabricated as empty

      **Coherence Invariant:**
      If sbe_score ≥ 0.9 AND categorical_flags = [] THEN flag for review.

      **Rationale:** A high Sovereign Boolean Efficiency score implies the code
      contains significant categorical structure (morphisms, functors, natural
      transformations). If no categorical flags are detected, either the score
      or the analysis is wrong.

      **Exception:** Pure data pipeline code (ETL, I/O) may legitimately have
      high efficiency without categorical structure. These require explicit
      domain_exemption: "data_pipeline" annotation.
    coherence_thresholds:
      sbe_minimum_for_flag_requirement: 0.9
      minimum_morphism_count_for_high_sbe: 3
    rationale: |
      SBE and categorical flags are not independent metrics.
      High efficiency correlates with categorical structure.
      Incoherence between metrics signals measurement failure.

- rule_id: "088"
  title: "Fitness Score Variance"
  scope: "PROMPT_FITNESS"
  enforcement: "Statistical Distribution Validator + CI"
  diamond_hardness: 7
  tier: "T2"
  family: "schema-grounding"
  description: |
    --- yaml
    description: |
      Fitness score components must exhibit realistic variance.
      Suspiciously uniform distributions signal hallucination or fabrication.

      **Hallucination Indicators:**

      - **All quality_score = 0.0:** Suggests quality assessment was skipped
      - **All domain_novelty = 1.0:** Suggests novelty detection is broken
      - **All genealogical_influence = 1.0:** Suggests influence tracking disabled
      - **All social_centrality = 1.0:** Suggests network analysis not performed

      **Required Variance:**
      For any fitness component across N > 5 prompts:
      - Standard deviation must be > 0.05
      - No more than 80% of values can be identical

      **Rationale:** Real fitness distributions are heterogeneous.
      Homogeneous scores indicate the metric is either hardcoded or
      not computed from actual data.
    variance_requirements:
      minimum_std_dev: 0.05
      max_identical_percentage: 0.8
      minimum_sample_size: 5
    rationale: |
      Fitness scores are empirical measurements. Perfect uniformity
      across diverse prompts is statistically implausible and signals
      that the measurement pipeline is producing hallucinated values.

- rule_id: "094"
  title: "Topos / Engine Stratification (Morphism Rigor)"
  scope: "omega_core/src/ascent/"
  enforcement: "AST_COMPILER"
  diamond_hardness: 100
  tier: "T2"
  family: "architecture-grounding"
  description: |
    --- yaml
    description: |
      The kernel strictly separates Topos (Timeless execution mathematics) from 
      Engine (Time, accumulation, loops, execution scaling). All Endomorphisms, Catamorphisms, 
      and Neutral Transforms must mathematically execute strictly isolated logic 
      without heuristic accumulation. M1-M11 boundary constraints are applied globally.
    example: |
      --- yaml
      # Exact Mathematical Topos Execution Tests 
      topos_tests:
        - "M1 (Boundary Signature): strictly apply(&self, o: Obstruction) -> Obstruction"
        - "M2 (Purity Law): no recursion loops, sequence states, strictly monotonic linear passes natively"
        - "M3 (Topology Immutability): graph properties / nodes / structures are immutable inside apply()"
        - "M4 (Statelessness): logic is deterministic, stateless globally, strictly evaluating the target"
        - "M5 (Φ Descent Contract): Lambdas ONLY: Φ(out) ≤ Φ(in)"
        - "M6 (Dimension Target): Reducers ONLY: dim(out) ≤ dim(in)"
        - "M6b (Idempotence): apply(apply(o)) == apply(o) (Reducers only)"
        - "M8 (Layer Isolation Code): engine/, runtime/, topos_base/ CANNOT import Morphism definitions"
        - "M9 (Single Operation): Exactly one mathematical transformation logic mapped per Morphism formally."
        - "M10 (Closed Input Bounds): Global context objects strictly banned. Inputs bounded natively to struct arguments."
        - "M11 (Dimension Parity): Transforms & Lambdas must never structurally alter delta.len() geometries."
      ---
  rationale: |
    Explicitly solves Categorical Layer Mixing formally separating mathematical topology calculations 
    (Topos) and recursive looping/control architectures (Engines). Prevents "fake morphisms",
    topological mutation bugs, and Engine execution leakage. Allows robust compiler-driven mathematical assurance (Ω=0).

codex_mapping:

- ref: "000"
    codex_tier: "CODEX-0-PRIME"
    rationale: "All Prime Rules will be followed without question."
- ref: "001"
    codex_tier: "CODEX-1"
    rationale: "Header presence is a structural invariant (Structural Analysis)."
- ref: "002"
    codex_tier: "CODEX-1"
    rationale: "Python header format enforces structural compliance."
- ref: "003"
    codex_tier: "CODEX-3"
    rationale: "S=142 Adjunction is a categorical bridge (Category-Theoretic)."
- ref: "004"
    codex_tier: "CODEX-7"
    rationale: "4E embodiment governs modality and grounding."
- ref: "005"
    codex_tier: "CODEX-4"
    rationale: "Railroad pattern controls temporal error flow."
- ref: "006"
    codex_tier: "CODEX-8"
    rationale: "Configuration isolation is meta‑structural hygiene."
- ref: "007"
    codex_tier: "CODEX-2"
    rationale: "Lifecycle management reflects complexity governance."
- ref: "008"
    codex_tier: "CODEX-5"
    rationale: "Stubs bridge theory to implementation (Creativity)."
- ref: "009"
    codex_tier: "CODEX-8"
    rationale: "Dual‑header ensures meta‑structural adjunction without collision."
- ref: "010"
    codex_tier: "CODEX-11"
    rationale: "Import topology ensures manifold continuity."
- ref: "011"
    codex_tier: "CODEX-8"
    rationale: "Self-reflexivity is a meta-skill invariant."
- ref: "012"
    codex_tier: "CODEX-4"
    rationale: "Railway logic ensures predictable execution paths."
- ref: "013"
    codex_tier: "CODEX-11"
    rationale: "Temporal independence ensures logic validity across all t."
- ref: "014"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "015"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "016"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "017"
    codex_tier: "CODEX-3"
    rationale: "Ensures error propagation follows functional morphisms."
- ref: "018"
    codex_tier: "CODEX-11"
    rationale: "Preserves the monotonicity of truth in the Heyting lattice."
- ref: "019"
    codex_tier: "CODEX-11"
    rationale: "Merkle integrity seals the invariance of crystallized logic."
- ref: "020"
    codex_tier: "CODEX-11"
    rationale: "Ensures the map is a faithful functor of the territory."
- ref: "021"
    codex_tier: "CODEX-9"
    rationale: "Closes the feedback loop between discovery and crystallization."
- ref: "022"
    codex_tier: "CODEX-10"
    rationale: "Optimization for maximal logical density."
- ref: "023"
    codex_tier: "CODEX-10"
    rationale: "Symbolic resonance as a first-order logic check."
- ref: "024"
    codex_tier: "CODEX-11"
    rationale: "Governs the non-local entanglement of state."
- ref: "025"
    codex_tier: "CODEX-11"
    rationale: "Resources representing sovereign thought or recursive processes must be linear."
- ref: "026"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "027"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "028"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "029"
    codex_tier: "RESERVED"
    rationale: "Unused/Reserved."
- ref: "030"
    codex_tier: "CODEX-3"
    rationale: "Transmutes rigid objects into categorical morphisms."
- ref: "031"
    codex_tier: "CODEX-11"
    rationale: "Enforces the Free-Forgetful adjunction symmetry."
- ref: "032"
    codex_tier: "CODEX-11"
    rationale: "Prevents informational duplication (No-Cloning)."
- ref: "033"
    codex_tier: "CODEX-11"
    rationale: "Enforces the monoidal composition of skills."
- ref: "034"
    codex_tier: "CODEX-11"
    rationale: "Ensures the conservation of cognitive energy (Linearity)."
- ref: "035"
    codex_tier: "CODEX-11"
    rationale: "Enables static verification via symbolic reification."
- ref: "036"
    codex_tier: "CODEX-10"
    rationale: "Export boundary defines explicit categorical interface."
- ref: "037"
    codex_tier: "CODEX-10"
    rationale: "ADT hygiene enforces sum-type abstraction."
- ref: "038"
    codex_tier: "CODEX-11"
    rationale: "Semiring boundary restricts arithmetic to defined algebra."
- ref: "039"
    codex_tier: "CODEX-8"
    rationale: "Complexity thresholds are meta-structural constants."
- ref: "040"
    codex_tier: "CODEX-1"
    rationale: "Rules parser liveness is a structural invariant of the governance system."
- ref: "041"
    codex_tier: "CODEX-4"
    rationale: "Dispatch provenance ensures temporal consistency of the audit trail."
- ref: "042"
    codex_tier: "CODEX-10"
    rationale: "The Omega Rule is the meta-rule governing all other rules."
- ref: "043"
    codex_tier: "CODEX-8"
    rationale: "Canon placement is meta-structural hygiene for document artifacts."
- ref: "044"
    codex_tier: "CODEX-9"
    rationale: "The Librarian is a meta-orchestrator governing knowledge lifecycle."
- ref: "045"
    codex_tier: "CODEX-8"
    rationale: "SAGA placement ensures narrative witnesses are canonically anchored."
- ref: "046"
    codex_tier: "CODEX-8"
    rationale: "Omega directory structure is sovereign namespace isolation."
- ref: "047"
    codex_tier: "CODEX-4"
    rationale: "Question persistence ensures temporal audit of all inbound morphisms."
- ref: "048"
    codex_tier: "CODEX-4"
    rationale: "Decree persistence ensures temporal audit of all outbound judgments."
- ref: "049"
    codex_tier: "CODEX-2"
    rationale: "Pre-Novelty marking is lifecycle governance (complexity management)."
- ref: "050"
    codex_tier: "CODEX-11"
    rationale: "War Engine destruction enforces entropy expulsion from the Manifold."
- ref: "051"
    codex_tier: "CODEX-7"
    rationale: "Intelligence routing governs modality of knowledge persistence."
- ref: "052"
    codex_tier: "CODEX-10"
    rationale: "Omega primacy is the universal synthesis rule governing all pipelines."
- ref: "053"
    codex_tier: "CODEX-8"
    rationale: "Council communication channel is meta-structural governance infrastructure."
- ref: "054"
    codex_tier: "CODEX-9"
    rationale: "Quorum rules are meta-orchestration invariants for dialectical truth."
- ref: "055"
    codex_tier: "CODEX-9"
    rationale: "Secretary sovereignty enforces clear authority morphisms."
- ref: "056"
    codex_tier: "CODEX-9"
    rationale: "Blackrod standing invitation ensures enforcement observability."
- ref: "057"
    codex_tier: "CODEX-8"
    rationale: "Skills source of truth is meta-structural namespace governance."
- ref: "058"
    codex_tier: "CODEX-3"
    rationale: "Sync protocol is a categorical functor from Claude to Kernel."
- ref: "059"
    codex_tier: "CODEX-8"
    rationale: "Read-only constraint ensures derivative integrity."
- ref: "060"
    codex_tier: "CODEX-9"
    rationale: "Family registry is meta-orchestration of skill morphisms."
- ref: "061"
    codex_tier: "CODEX-6"
    rationale: "Three-layer separation is a cognitive scaffolding invariant for educational content."
- ref: "062"
    codex_tier: "CODEX-6"
    rationale: "Scope box signals category awareness — a pedagogical framing invariant."
- ref: "063"
    codex_tier: "CODEX-6"
    rationale: "Limitations section prevents ontological overreach in educational content."
- ref: "064"
    codex_tier: "CODEX-6"
    rationale: "Controlled language prevents imprecision attacks on educational content."
- ref: "065"
    codex_tier: "CODEX-9"
    rationale: "Pre-publication checklist is meta-orchestration of content quality gates."
- ref: "066"
    codex_tier: "CODEX-8"
    rationale: "Structured logging is a meta-structural observability invariant."
- ref: "067"
    codex_tier: "CODEX-8"
    rationale: "Configuration centralization is an infrastructure hygiene invariant."
- ref: "068"
    codex_tier: "CODEX-8"
    rationale: "Database context authority is a resource governance invariant."
- ref: "069"
    codex_tier: "CODEX-8"
    rationale: "Application logging centralization is an observability invariant."
- ref: "070"
    codex_tier: "CODEX-8"
    rationale: "LLM configuration via infrastructure is a decoupling invariant."
- ref: "071"
    codex_tier: "CODEX-1"
    rationale: "Hardened lambda naming is a structural invariant for automated discovery."
- ref: "072"
    codex_tier: "CODEX-8"
    rationale: "Conversation frontmatter is a meta-structural documentation invariant."
- ref: "073"
    codex_tier: "CODEX-1"
    rationale: "Red-team naming convention is a structural invariant for document discovery."
- ref: "074"
    codex_tier: "CODEX-9"
    rationale: "Load-bearing declaration is a meta-routing quality gate."
- ref: "075"
    codex_tier: "CODEX-4"
    rationale: "Theoretical claim versioning is a temporal invariant for proof evolution."
- ref: "076"
    codex_tier: "CODEX-3"
    rationale: "Silent assumption prohibition is a category-theoretic precision invariant."
- ref: "077"
    codex_tier: "CODEX-3"
    rationale: "Ontological fork documentation is a category-theoretic clarification invariant."
- ref: "078"
    codex_tier: "CODEX-3"
    rationale: "Three-functional distinction is a category-theoretic separation invariant."
- ref: "079"
    codex_tier: "CODEX-3"
    rationale: "Categorical hygiene is a category-theoretic structural verification invariant."
- ref: "080"
    codex_tier: "CODEX-3"
    rationale: "Overstatement prohibition is a category-theoretic naming precision invariant."
- ref: "081"
    codex_tier: "CODEX-8"
    rationale: "Red-team document structure is a meta-structural template invariant."
- ref: "082"
    codex_tier: "CODEX-1"
    rationale: "Schema compliance is a structural invariant for promoted prompts."
- ref: "083"
    codex_tier: "CODEX-7"
    rationale: "Domain grounding ensures cognitive modality matches content semantics."
- ref: "084"
    codex_tier: "CODEX-4"
    rationale: "Measurement provenance ensures temporal consistency of computed values."
- ref: "085"
    codex_tier: "CODEX-3"
    rationale: "Categorical flag verification is a category-theoretic semantic invariant."
- ref: "086"
    codex_tier: "CODEX-3"
    rationale: "Lambda latch domain alignment is a taxonomic routing invariant."
- ref: "087"
    codex_tier: "CODEX-2"
    rationale: "SBE-Categorical coherence enforces measurement consistency."
- ref: "088"
    codex_tier: "CODEX-2"
    rationale: "Fitness score variance validates empirical measurement distributions."
- ref: "094"
    codex_tier: "CODEX-1"
    rationale: "Topos immutability separates math from runtime categorically."

enforcement_summary:

- id: "010"
  scope: "ALL_PYTHON_FILES"
  error: "ThermodynamicError"
  phase: "Sovereign Inversion"
- id: "011"
  scope: "DIAMOND_SKILL_FILES"
  error: "Auto-Skill Protocol"
  phase: "Sovereign Inversion"
- id: "012"
  scope: "COMPLEX_LOGIC_HANDLERS"
  error: "Static Analysis"
  phase: "Code Review"
- id: "013"
  scope: "ALL_SOVEREIGN_CODE"
  error: "Constant Scanner"
  phase: "Code Review"
- id: "017"
  scope: "DOMAIN_LOGIC"
  error: "MorphismCheck"
  phase: "Code Review"
- id: "018"
  scope: "SDLC_PHASES"
  error: "HeytingLatticeVerify"
  phase: "Sovereign Inversion"
- id: "019"
  scope: "CRYSTALLIZED_MODULES"
  error: "MerkleDAGValidator"
  phase: "Sovereign Inversion"
- id: "020"
  scope: "ALL_REGISTRIES"
  error: "SynchronicityCheck"
  phase: "Pre-commit"
- id: "021"
  scope: "CONVERSATION_LOGS"
  error: "LogAuditor"
  phase: "Sovereign Inversion"
- id: "022"
  scope: "ALL_SOVEREIGN_CODE"
  error: "ASTDensityCheck"
  phase: "Pre-merge"
- id: "023"
  scope: "ALL_FILES"
  error: "HarmonicAudit"
  phase: "Pre-merge"
- id: "024"
  scope: "INTER_MODULE_COMMUNICATION"
  error: "EntanglementValidator"
  phase: "Sovereign Inversion"
- id: "025"
  scope: "ALL_ENGINE_RESOURCES"
  error: "SymmetryViolation"
  phase: "Sovereign Inversion"
- id: "030"
  scope: "SKILL_AND_ENGINE_CLASSES"
  error: "dimapPatternCheck"
  phase: "Code Review"
- id: "031"
  scope: "GENERATOR_AND_COMPRESSOR_MODULES"
  error: "AdjunctionVerify"
  phase: "Sovereign Inversion"
- id: "032"
  scope: "RESOURCE_SINGLETONS"
  error: "LinearTypeEnforcer"
  phase: "Sovereign Inversion"
- id: "033"
  scope: "ALL_KERNEL_SKILLS"
  error: "MorphismCompositionCheck"
  phase: "Sovereign Inversion"
- id: "034"
  scope: "SOVEREIGN_RESOURCES"
  error: "QuantumLinearityCheck"
  phase: "Sovereign Inversion"
- id: "035"
  scope: "ALL_MORPHISMS"
  error: "TermCheck"
  phase: "Code Review"
- id: "036"
  scope: "DOMAIN_AND_INFRA_MODULES"
  error: "ExportContractError"
  phase: "Sovereign Inversion"
- id: "037"
  scope: "RESULT_PRODUCERS"
  error: "ADTConstructorError"
  phase: "Sovereign Inversion"
- id: "038"
  scope: "SCORE_CONSUMERS"
  error: "SemiringEscapeError"
  phase: "Sovereign Inversion"
- id: "039"
  scope: "ALL_SOVEREIGN_CODE"
  error: "complexity_violation"
  phase: "Analysis"
- id: "001"
    scope: "ALL_FILES"
    error: "ThermodynamicError"
    phase: "Sovereign Inversion"
- id: "002"
    scope: "*.py"
    error: "ThermodynamicError"
    phase: "Sovereign Inversion"
- id: "003"
    scope: "*.md"
    error: "ThermodynamicError"
    phase: "Sovereign Inversion"
- id: "004"
    scope: "ALL_COSMIC_TIER_INVOCATIONS"
    error: "DaseinisationRejected"
    phase: "Runtime"
- id: "005"
    scope: "ALL_HANDLER_FUNCTIONS"
    error: "Code Review + mypy --strict"
    phase: "Pre‑merge"
- id: "006"
    scope: "HANDLER_AND_ENGINE_FILES"
    error: "Code Review + ruff"
    phase: "Pre‑merge"
- id: "007"
    scope: "ALL_KERNEL_FILES"
    error: "ThermodynamicError (status promotion without evidence)"
    phase: "Sovereign Inversion"
- id: "008"
    scope: "STUB_MODULES"
    error: "ThermodynamicError (missing Lambda ID or header)"
    phase: "Sovereign Inversion"
- id: "009"
    scope: "SKILL_FILES"
    error: "ThermodynamicError (header collision or missing sovereign header)"
    phase: "Code Review"
- id: "040"
  scope: "LAMBDA_ROUTER"
  error: "GovernanceCheck"
  phase: "Bootstrap"
- id: "041"
  scope: "LAMBDA_ROUTER"
  error: "AuditTrailCheck"
  phase: "Pre-merge"
- id: "042"
  scope: "ALL_AGENTS_SKILLS_PROMPTS"
  error: "OmegaEngine"
  phase: "Sovereign Inversion"
- id: "043"
  scope: "ALL_NEW_MARKDOWN"
  error: "CanonPlacementError"
  phase: "Pre-commit"
- id: "044"
  scope: "ALL_CANON_OPERATIONS"
  error: "LibrarianCheck"
  phase: "Sovereign Inversion"
- id: "045"
  scope: "ALL_SAGA_DOCUMENTS"
  error: "CanonPlacementError"
  phase: "Pre-commit"
- id: "046"
  scope: "OMEGA_ENGINE"
  error: "OmegaDirectoryCheck"
  phase: "Bootstrap"
- id: "047"
  scope: "ALL_OMEGA_INPUTS"
  error: "QuestionPersistenceError"
  phase: "Runtime"
- id: "048"
  scope: "ALL_OMEGA_OUTPUTS"
  error: "DecreePersistenceError"
  phase: "Runtime"
- id: "049"
  scope: "ALL_NEW_DOCUMENTS"
  error: "PreNoveltyMarkError"
  phase: "Pre-commit"
- id: "050"
  scope: "USELESS_DOCUMENTS"
  error: "WarEngineDestruction"
  phase: "Sovereign Inversion"
- id: "051"
  scope: "LOWER_CANON_DOCUMENTS"
  error: "IntelligenceRoutingError"
  phase: "Post-merge"
- id: "052"
  scope: "ALL_PIPELINES"
  error: "OmegaPrimacyViolation"
  phase: "Bootstrap"
- id: "053"
  scope: "ALL_COUNCIL_COMMUNICATION"
  error: "ChannelViolation"
  phase: "Runtime"
- id: "054"
  scope: "ALL_COUNCIL_MEETINGS"
  error: "QuorumViolation"
  phase: "Runtime"
- id: "055"
  scope: "ALL_COUNCIL_SECRETARIES"
  error: "SovereigntyViolation"
  phase: "Runtime"
- id: "056"
  scope: "ALL_COUNCIL_MEETINGS"
  error: "BlackrodExclusionViolation"
  phase: "Runtime"
- id: "057"
  scope: "ALL_SKILL_FILES"
  error: "SkillSourceViolation"
  phase: "Pre-commit"
- id: "058"
  scope: "SKILL_SYNC_OPERATIONS"
  error: "SyncDirectionViolation"
  phase: "CI"
- id: "059"
  scope: "anomalon_kernel/.skills/"
  error: "ReadOnlyViolation"
  phase: "Pre-commit"
- id: "060"
  scope: "ALL_SKILL_FAMILIES"
  error: "PhantomFamilyError"
  phase: "Sovereign Inversion"
- id: "061"
  scope: "ALL_COURSE_BLOG_POSTS"
  error: "LayerBlurError"
  phase: "Pre-Publish"
- id: "062"
  scope: "ALL_COURSE_BLOG_POSTS"
  error: "ScopeBoxMissing"
  phase: "Pre-Publish"
- id: "063"
  scope: "ALL_COURSE_BLOG_POSTS"
  error: "LimitationsSectionMissing"
  phase: "Pre-Publish"
- id: "064"
  scope: "ALL_COURSE_BLOG_POSTS"
  error: "ControlledLanguageViolation"
  phase: "Pre-Publish"
- id: "065"
  scope: "ALL_COURSE_BLOG_POSTS"
  error: "ChecklistGateFailed"
  phase: "Pre-Publish"
- id: "066"
  scope: "ALL_PYTHON_CODE"
  error: "UnstructuredLoggingViolation"
  phase: "Pre-commit"
- id: "067"
  scope: "ALL_CONFIGURATION"
  error: "ConfigDecentralizationViolation"
  phase: "Code Review"
- id: "068"
  scope: "ALL_DATABASE_CONNECTIVITY"
  error: "DbContextViolation"
  phase: "Code Review"
- id: "069"
  scope: "ALL_APPLICATION_LOGGING"
  error: "AppLogViolation"
  phase: "Code Review"
- id: "070"
  scope: "APPLICATION_SERVICES"
  error: "LLMConfigViolation"
  phase: "Code Review"
- id: "071"
  scope: "HARDENED_LAMBDA_FILES"
  error: "LambdaNamingViolation"
  phase: "Pre-commit"
- id: "072"
  scope: "INTELLIGENCE_CONVERSATIONS"
  error: "FrontmatterMissing"
  phase: "Export Skill"
- id: "073"
  scope: "RED_TEAM_DOCUMENTS"
  error: "NamingConventionViolation"
  phase: "CI"
- id: "074"
  scope: "RESEARCH_ARTIFACTS"
  error: "PrematureLoadBearing"
  phase: "Red-Team Gate"
- id: "075"
  scope: "THEOREMS_AND_LEMMAS"
  error: "UnversionedClaim"
  phase: "Red-Team Review"
- id: "076"
  scope: "THEOREMS_AND_LEMMAS"
  error: "SilentAssumption"
  phase: "Red-Team Review"
- id: "077"
  scope: "RESEARCH_ARTIFACTS"
  error: "UndocumentedFork"
  phase: "Red-Team Review"
- id: "078"
  scope: "OBSTRUCTION_MEASUREMENT"
  error: "FunctionalConflation"
  phase: "Red-Team Review"
- id: "079"
  scope: "CATEGORICAL_STRUCTURES"
  error: "CategoricalHygieneViolation"
  phase: "Code Review"
- id: "080"
  scope: "MATHEMATICAL_CLAIMS"
  error: "OverstatementViolation"
  phase: "Red-Team Review"
- id: "081"
  scope: "RED_TEAM_DOCUMENTS"
  error: "StructureViolation"
  phase: "Template Check"
- id: "082"
  scope: "PROMOTED_PROMPTS"
  error: "SchemaComplianceViolation"
  phase: "JSON Schema Validation"
- id: "083"
  scope: "PROMOTED_PROMPTS"
  error: "DomainGroundingViolation"
  phase: "Human Review Gate"
- id: "084"
  scope: "PROMOTED_PROMPTS"
  error: "ProvenanceMissing"
  phase: "Provenance Validation"
- id: "085"
  scope: "PROMOTED_PROMPTS"
  error: "CategoricalFlagUnverified"
  phase: "Formal Justification Gate"
- id: "086"
  scope: "PROMOTED_PROMPTS"
  error: "LambdaLatchDomainMismatch"
  phase: "Domain Taxonomy Validation"
- id: "087"
  scope: "PROMOTED_PROMPTS"
  error: "SBECategoricalIncoherence"
  phase: "Statistical Anomaly Detection"
- id: "088"
  scope: "PROMPT_FITNESS"
  error: "FitnessVarianceViolation"
  phase: "Statistical Distribution Validation"
content_hash: aff057d0e08901cbd595ec34987bbd60d5aa5ec8adbc6d268b55d4bf3d65d7d3
version: 2
---

- **Rule 20260215 (Omega Decrees)**: Decrees issued via the Omega Engine interface are automatically codified as marked-off markdown files in nomalon_kernel/.00000/.omega/.decrees/.


---

## RULE-089: Adverb Density Limit (The Comfort Token Firewall)

```jsonl
{"header": "rule_089", "diamond_hardness": 10, "tier": "T3"}
```

**Scope:** ALL_GENERATED_TEXT
**Enforcement:** TextCoherenceValidator

**The Constraint:**
No sentence in any agent-generated artifact may contain more than
3 consecutive adverbs or adjectives without an intervening noun,
verb, or mathematical expression. Violation indicates an H¹
semantic tear in the generative manifold — the agent has lost
coherence and is emitting noise tokens. Any document exhibiting
this pattern must be flagged for immediate re-synthesis.

**Origin:** BOUNTY_245_RESULT.md, BOUNTY_156_RESULT.md

---

## RULE-090: Witness Vector Grounding (Anti-Hollow-Diamond for Metrics)

```jsonl
{"header": "rule_090", "diamond_hardness": 12, "tier": "T9"}
```

**Scope:** ALL_BOUNTY_RESULTS
**Enforcement:** WitnessVectorValidator

**The Constraint:**
Every "Cosine Similarity" or "Witness Vector" claim in a bounty
result MUST reference the actual embedding model, vector
dimensionality, and computed numeric value to 4 decimal places.
A claim of "1.0 (Exact mathematical validation)" without provenance
is classified as a Magic Gap = 1.0 violation (pure hallucination
of the metric itself). The Witness Vector section must be either
(a) computed and grounded, or (b) explicitly marked [NOT COMPUTED].

**Origin:** Pattern mapped across BOUNTY_*_RESULT.md files.

---

## RULE-091: RGB Pipeline Verification Gate

```jsonl
{"header": "rule_091", "diamond_hardness": 15, "tier": "T9"}
```

**Scope:** ALL_BOUNTY_RESULTS
**Enforcement:** RGBPipelineValidator

**The Constraint:**
A bounty result may only receive DIAMOND verdict if:
1. The Python lambda executes without error AND produces
   the expected pathological/healthy output pair.
2. The Rust engine compiles under `cargo check` with zero warnings.
3. The Lean 4 proof type-checks under `lake build`.
If any substrate fails, the bounty verdict is MATURE at best.
Claiming DIAMOND without compilation evidence is a Noether Violation
(success manifold preserved, failure manifold destroyed).

**Origin:** Structural pattern across ALL BOUNTY_*_RESULT.md files.

---

## RULE-092: Dead Link Prevention (Phantom Document Firewall)

```jsonl
{"header": "rule_092", "diamond_hardness": 10, "tier": "T3"}
```

**Scope:** ALL_MARKDOWN_FILES
**Enforcement:** LinkValidator

**The Constraint:**
Every relative Markdown link in a Crystallized document must
resolve to an existing file. Links to non-existent files must
be either (a) removed, or (b) explicitly marked as [PLANNED]
with a target bounty or sprint. Dangling links are Map-Territory
Incongruences and constitute Topological Tears in the documentation
manifold.

**Origin:** council-hierarchy.md references to non-existent files.

---

## RULE-093: Sovereign Naming Prohibition (No Temporal Branding in Artifacts)

```jsonl
{"header": "rule_093", "diamond_hardness": 100, "tier": "T0"}
```

**Scope:** ALL_FILES
**Enforcement:** OMEGA_DECREE + CI + Pre-commit
**Authority:** PRIME 00 (invoked by ooutwire, 2026-02-27)

**The Constraint:**
No file in the kernel may contain the word "bounty" (case-insensitive)
in its filename OR in the body of its own content. This includes:

- Filenames: `bounty_523_raft_consensus.rs` is FORBIDDEN.
  Use the mathematical name: `raft_consensus_leader_election.rs`.
- File bodies: References like `BOUNTY_X_010` or `bounty_019` inside
  source code, comments, docstrings, or frontmatter are FORBIDDEN.
  Use the challenge registry ID or the mathematical description.
- Frontmatter headers: `problem_id: BOUNTY-131` is FORBIDDEN.
  Use `problem_id: HL-131` or the descriptive identifier.

**Rationale:**
Artifacts are named for what they ARE, not for the transient process
that produced them. A file named after a challenge ticket couples the
eternal artifact to the ephemeral workflow. The kernel is a temple,
not a ticket queue. Think before you name.

**Remediation:**
1. Rename the file to its mathematical/descriptive name.
2. Search-and-replace all internal references.
3. Update lambda_registry.jsonl and any cross-references.

**Supersedes:** The `bounty_NNN_` prefix convention formerly in RULE 071.

**Origin:** Operation Sovereign Purge, ooutwire directive (2026-02-27).
