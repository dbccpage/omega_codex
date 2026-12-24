--- yaml
title: lambda_analyst_cognped_blending_memory_reference
file_name: lambda_analyst_cognped_blending_memory_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_analyst_cognped_blending_memory_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Analyst: Conceptual Blending, Analogy & Memory Systems Reference

**Lambda Kernels:** Lambda_blend, Lambda_analogy, Lambda_schema, Lambda_conceptchange, Lambda_embodied, Lambda_wm, Lambda_ltm, Lambda_retrieval, Lambda_dualcode, Lambda_cogload
**Role:** Classify conceptual blending operations, analogical reasoning mechanisms, schema induction processes, conceptual change dynamics, embodied cognition patterns, working memory constraints, long-term memory encoding, retrieval practice strategies, dual coding systems, and cognitive load management.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** The Hundredfold Engine (Lambdas 76-100)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## I. CONCEPTUAL BLENDING (Lambda 76)

Conceptual blending (also called conceptual integration) is a fundamental cognitive operation that constructs new meaning by selectively projecting structure from multiple input mental spaces into a novel blended space.

### 1.1 Input Spaces (76A)

**Definition:** An input space is a partial cognitive structure containing elements, frames, roles, relations, and values derived from a particular domain or scenario.

\[
\text{InputSpace}_i = \langle E_i, F_i, R_i, V_i \rangle
\]

where:
- \(E_i\) = set of elements (entities, objects, actors)
- \(F_i\) = frames (schematic structures organizing elements)
- \(R_i\) = relations (connections between elements)
- \(V_i\) = values (properties and attributes)

**Fauconnier & Turner's Conceptual Integration Network (CIN):**

```
CONCEPTUAL INTEGRATION NETWORK STRUCTURE:

              GENERIC SPACE
                   /\
                  /  \
                 /    \
                /      \
    INPUT SPACE 1    INPUT SPACE 2
         \              /
          \            /
           \          /
            \        /
           BLENDED SPACE
```

**Input Space Properties:**
- **Partiality:** Input spaces are incomplete representations; they do not contain all knowledge about a domain
- **On-line construction:** Spaces are built dynamically during discourse/cognition
- **Structured by frames:** Each input organizes elements according to schematic structures
- **Evoked by language/context:** Linguistic cues and context activate relevant spaces

**Input Space Identification Procedure:**

```
INPUT_SPACE_IDENTIFICATION:
  INPUT: A conceptual scenario or linguistic expression S

  STEP 1: IDENTIFY DISTINCT DOMAINS
    Parse S for references to different conceptual domains
    Domain_1 = {entities, actions, relations from domain A}
    Domain_2 = {entities, actions, relations from domain B}

  STEP 2: EXTRACT FRAME STRUCTURE
    For each domain:
      Identify the organizing frame (e.g., JOURNEY, CONTAINER, COMPETITION)
      List roles within the frame (e.g., traveler, path, destination)
      Map elements to roles

  STEP 3: ENUMERATE RELATIONS
    For each domain:
      List internal relations (X causes Y, X is part of Y, etc.)
      Note temporal, spatial, causal, and logical relations

  STEP 4: ASSIGN VALUES
    For each element:
      Extract relevant properties (size, color, intensity, valence, etc.)
      Note any scalar or graded attributes

  STEP 5: VERIFY SPACE COHERENCE
    Check: Do elements form a coherent partial structure?
    Check: Is frame assignment consistent?
    Check: Are there ambiguous elements requiring clarification?

  OUTPUT: InputSpace_1, InputSpace_2, ..., InputSpace_n
           Each with (Elements, Frame, Relations, Values)
```

**Feature Structure Notation:**

```
FEATURE STRUCTURE EXAMPLE (JOURNEY frame):
  [JOURNEY
    traveler: PERSON
    source: LOCATION
    path: ROUTE
    destination: LOCATION
    motion: MOVEMENT
    purpose: GOAL
    obstacles: {IMPEDIMENT*}
    progress: SCALAR[0,1]
  ]
```

**Common Input Space Types:**

| Space Type | Description | Example |
|------------|-------------|---------|
| Source Domain | Concrete, embodied, familiar | Physical journey, container, building |
| Target Domain | Abstract, less familiar | Life, argument, theory |
| Counterfactual | Alternative to reality | "If I were you...", "Had I known..." |
| Hypothetical | Imagined scenarios | "Suppose we...", "Imagine that..." |
| Temporal | Time-shifted perspectives | Past self, future projections |
| Perspectival | Different viewpoint | "From her perspective...", role reversal |

---

### 1.2 Cross-Space Mappings (76B)

**Definition:** Cross-space mappings are correspondences established between elements in different input spaces, typically based on vital relations.

\[
\text{Mapping}: E_1 \times E_2 \to \{(e_i, e_j) : e_i \in E_1, e_j \in E_2, \text{correspondence}(e_i, e_j)\}
\]

**Vital Relations (Fauconnier & Turner):**

| Vital Relation | Description | Blend Compression |
|----------------|-------------|-------------------|
| **Identity** | Same entity across spaces | Fused into single element |
| **Analogy** | Similar role/function | Merged on shared structure |
| **Disanalogy** | Contrastive differences | Highlighted clash in blend |
| **Cause-Effect** | Causal connection | Compressed to single event |
| **Time** | Temporal sequence/separation | Compressed to simultaneity |
| **Space** | Spatial separation | Compressed to co-location |
| **Change** | Transformation over time | Compressed to single state |
| **Part-Whole** | Composition relation | Synecdoche compression |
| **Role-Value** | Role vs. filler distinction | Role and filler fused |
| **Representation** | Sign-referent relation | Icon/index compression |
| **Property** | Attribute relation | Property becomes element |
| **Category** | Taxonomic membership | Category made tangible |
| **Intentionality** | Mental state relation | Intention as visible |
| **Uniqueness** | Individuation | Multiple instances fused |

**Compression Operations:**

Compression transforms outer-space relations (between inputs) into inner-space relations (within the blend).

```
COMPRESSION FORMULA:
  Given: Vital relation V connecting e_1 in I_1 to e_2 in I_2
  Compress: V(e_1, e_2) -> V'(e_blend)

  where V' is an intensified or tighter relation within the blend

EXAMPLES:
  Time compression:
    I_1: Lincoln in 1860
    I_2: Clinton in 1990
    Outer: 130-year separation
    Blend: "Lincoln and Clinton debate" (simultaneous)

  Cause-Effect compression:
    I_1: Smoking behavior
    I_2: Lung cancer outcome
    Outer: Years of delay, probabilistic
    Blend: "Cigarettes are time bombs" (immediate, certain)

  Role-Value compression:
    I_1: Role of "traitor" (abstract)
    I_2: Specific person Judas
    Blend: "He is a Judas" (role and value fused)
```

**Alignment Constraints:**

1. **Structural Consistency:** Mapped elements must have compatible relational structure
2. **One-to-One Mapping:** Each element in one space maps to at most one element in another
3. **Parallel Connectivity:** If relations connect elements in one space, corresponding relations should connect mapped elements
4. **Role Compatibility:** Mapped elements should fill analogous roles in their respective frames

**Formal Mapping Notation:**

\[
\mu: I_1 \to I_2 \quad \text{such that} \quad \forall r \in R_1: r(e_1, e_2) \Rightarrow r'(\mu(e_1), \mu(e_2)) \in R_2
\]

where \(r'\) is the corresponding relation in Input Space 2.

**Mapping Quality Assessment:**

```
MAPPING_QUALITY_SCORE:
  INPUT: Proposed mapping M between Input_1 and Input_2

  STEP 1: COUNT MATCHED ELEMENTS
    n_matched = |{(e_1, e_2) in M}|

  STEP 2: COUNT PRESERVED RELATIONS
    For each relation r(a, b) in Input_1:
      If r'(M(a), M(b)) exists in Input_2: relation_preserved++
    preservation_ratio = relation_preserved / total_relations

  STEP 3: CHECK CONSISTENCY
    violations = 0
    For each (e_1, e_2) in M:
      If role(e_1) incompatible with role(e_2): violations++
      If multiple mappings from same element: violations++

  STEP 4: COMPUTE OVERALL SCORE
    quality = (n_matched * preservation_ratio) / (1 + violations)

  OUTPUT: quality score in [0, infinity)
          quality > 1.0 indicates good mapping
```

---

### 1.3 Blended Space (76C)

**Definition:** The blended space is a new mental space that inherits partial structure from each input but also develops emergent structure that exists in neither input alone.

\[
\text{BlendedSpace} = \text{Composition}(I_1, I_2) \cup \text{Completion} \cup \text{Elaboration}
\]

**Three Operations Producing Emergent Structure:**

**1. Composition:**
Projecting content from inputs into the blend creates new relations.

```
COMPOSITION OPERATION:
  Project elements from I_1: {a, b, c} -> blend
  Project elements from I_2: {x, y, z} -> blend

  Result: Elements that never co-occur in either input
          now share a space, enabling new relations

  Example: "Computer virus"
    I_1 (biology): virus, infection, spreading, host
    I_2 (computing): program, copying, network, computer
    Composition: "computer" + "virus" creates entity with
                 properties from both domains
```

**2. Completion:**
Pattern completion recruits background knowledge to fill in the blend.

```
COMPLETION OPERATION:
  Given: Partial structure in blend
  Recruit: Background frames, scripts, schemas

  Result: Blend "makes sense" by inheriting default structure

  Example: "Computer virus"
    Complete with biological frame knowledge:
      - Viruses have "symptoms" -> system slowdowns
      - Viruses can be "cured" -> antivirus software
      - Hosts develop "immunity" -> security patches
```

**3. Elaboration:**
Mental simulation runs the blend, generating novel inferences.

```
ELABORATION OPERATION:
  Given: Composed and completed blend
  Run: Mental simulation ("running the blend")

  Result: Novel inferences, emergent properties, new scenarios

  Example: "Computer virus"
    Elaborate: What happens if virus "mutates"?
              -> Polymorphic malware
    Elaborate: Can viruses be "weaponized"?
              -> Cyberwarfare concepts
    Elaborate: What is "herd immunity" for computers?
              -> Network-wide security measures
```

**Emergent Structure:**

Emergent structure is content in the blend that is:
- Not projected from any input space
- Not predictable from simple combination
- Novel and potentially creative
- Often the "point" of the blend

**Optimality Principles for Blends:**

| Principle | Description | Violation Indicator |
|-----------|-------------|---------------------|
| **Integration** | Blend should form coherent, unified scene | Blend feels fragmented, incoherent |
| **Topology** | Preserve topological structure of inputs | Spatial/relational distortions |
| **Web** | Maintain connections to input spaces | Can't trace blend back to inputs |
| **Unpacking** | Enable reconstruction of inputs from blend | Blend is opaque, untraceable |
| **Relevance** | Blend should serve a purpose | "So what?" response |
| **Good Reason** | Elements in blend should have motivation | Arbitrary, unmotivated elements |

**Blend Quality Assessment Procedure:**

```
BLEND_QUALITY_ASSESSMENT:
  INPUT: A candidate blended space B derived from inputs I_1, I_2

  STEP 1: INTEGRATION CHECK
    Question: Does B form a single coherent scenario?
    Test: Can you describe B as one unified scene?
    Score: 0 (fragmented) to 5 (perfectly integrated)

  STEP 2: TOPOLOGY CHECK
    Question: Are key structural relations preserved?
    Test: Map relations in B back to inputs
    Score: 0 (severe distortion) to 5 (topology preserved)

  STEP 3: WEB CHECK
    Question: Are connections to inputs maintained?
    Test: Can you identify what comes from which input?
    Score: 0 (inputs lost) to 5 (clear web)

  STEP 4: UNPACKING CHECK
    Question: Can you reconstruct inputs from blend?
    Test: Given only B, recover I_1 and I_2
    Score: 0 (opaque) to 5 (fully unpackable)

  STEP 5: RELEVANCE CHECK
    Question: Does blend serve communicative/cognitive purpose?
    Test: What new insight or effect does B provide?
    Score: 0 (pointless) to 5 (highly relevant)

  STEP 6: COMPUTE OVERALL
    quality = mean(integration, topology, web, unpacking, relevance)

    IF quality >= 4.0: EXCELLENT BLEND
    IF quality >= 3.0: GOOD BLEND
    IF quality >= 2.0: ACCEPTABLE BLEND
    IF quality < 2.0: POOR BLEND (revise or abandon)

  OUTPUT: (quality_score, dimension_scores, recommendations)
```

**Classic Blending Examples:**

| Blend | Input 1 | Input 2 | Emergent Structure |
|-------|---------|---------|-------------------|
| "Digging your own grave" | Grave digging (literal) | Self-destructive behavior | Agent = victim, action = self-harm |
| "Time is money" | Time passage | Financial transactions | Budgeting time, spending time |
| "Computer desktop" | Office desk | Computer interface | Files, folders, trash can metaphor |
| "Genetic engineering" | Engineering design | Biological organisms | Organisms as designed artifacts |
| "Iron Lady" (Thatcher) | Lady (person) | Iron (material) | Strength + femininity unified |

### 1.4 Decision Procedure: Conceptual Blending Router

```
CONCEPTUAL_BLENDING_DECISION_PROCEDURE:
  INPUT: A conceptual integration task or expression E

  STEP 1: DETECT BLEND TRIGGERS
    Does E combine elements from distinct domains?
      YES -> Proceed to STEP 2
      NO  -> Not a blending task; route elsewhere

    Trigger indicators:
      - Metaphorical language
      - Counterfactual scenarios
      - Analogical comparisons
      - Novel compound concepts
      - Hypothetical constructions

  STEP 2: IDENTIFY INPUT SPACES (route to 76A)
    Apply INPUT_SPACE_IDENTIFICATION procedure
    IF fewer than 2 input spaces identified:
      FAIL: Blending requires at least 2 inputs
    Extract: Frame structures, elements, relations, values

  STEP 3: ESTABLISH MAPPINGS (route to 76B)
    Identify vital relations connecting inputs
    Apply alignment constraints
    Score mapping quality
    IF quality < 1.0:
      WARN: Weak mapping may produce poor blend
      Consider: Alternative mappings or different inputs

  STEP 4: CONSTRUCT BLEND (route to 76C)
    Apply composition: Project from inputs
    Apply completion: Recruit background knowledge
    Apply elaboration: Run the blend

  STEP 5: ASSESS BLEND QUALITY
    Apply BLEND_QUALITY_ASSESSMENT
    IF quality < 2.0:
      ITERATE: Modify mappings, add/remove projections
      Return to STEP 3 with adjustments

  STEP 6: EXTRACT EMERGENT STRUCTURE
    Identify: What is new in the blend?
    Verify: Emergent content is productive/insightful
    Document: Novel inferences, creative extensions

  OUTPUT:
    {
      input_spaces: [I_1, I_2, ...],
      mappings: M,
      blended_space: B,
      emergent_structure: E_new,
      quality_assessment: Q,
      optimality_profile: [integration, topology, web, unpacking, relevance]
    }
```

---

## II. ANALOGY (Lambda 77)

Analogy is the cognitive process of identifying relational similarity between different domains, enabling knowledge transfer, inference generation, and conceptual understanding.

### 2.1 Gentner's Structure Mapping Theory (77A)

**Core Insight:** Analogical mapping is based on shared relational structure, not surface features.

**Representational Elements:**

| Level | Description | Example (Rutherford atom analogy) |
|-------|-------------|----------------------------------|
| **Objects** | Individual entities | Sun, planets, nucleus, electrons |
| **Attributes** | Properties of objects | Yellow(sun), massive(sun), small(electron) |
| **First-order relations** | Relations between objects | Revolves-around(planet, sun), attracts(nucleus, electron) |
| **Higher-order relations** | Relations between relations | CAUSES(attracts(X,Y), revolves-around(Y,X)) |

**Formal Definition of Analogical Mapping:**

An analogy consists of:
- **Base domain (B):** The familiar, well-understood source
- **Target domain (T):** The less familiar domain to be understood
- **Mapping (M):** A partial function from B to T

\[
M: B \to T \quad \text{such that} \quad \text{Struct}(B) \approx \text{Struct}(M(B))
\]

**Structure-Preserving Mapping (Partial Homomorphism):**

\[
\text{For relation } R(a_1, a_2, \ldots, a_n) \text{ in Base:}
\]
\[
R'(M(a_1), M(a_2), \ldots, M(a_n)) \text{ holds in Target}
\]

where \(R'\) is the corresponding relation in the target domain.

**Structure Mapping Engine (SME) Algorithm Sketch:**

```
SME_ALGORITHM:
  INPUT: Base representation B, Target representation T

  PHASE 1: LOCAL MATCH (find potential correspondences)
    match_hypotheses = []
    For each predicate p_B in B:
      For each predicate p_T in T:
        IF type(p_B) == type(p_T) AND arity(p_B) == arity(p_T):
          match_hypotheses.append((p_B, p_T, score=1))

  PHASE 2: STRUCTURAL CONSISTENCY
    For each pair of match hypotheses (m1, m2):
      IF m1 and m2 share an argument:
        IF same object maps to same object in both:
          Increment scores, create structural evidence
        ELSE:
          Flag inconsistency

  PHASE 3: MERGE (build global interpretations)
    interpretations = []
    Use greedy or exhaustive search to find maximal
    consistent sets of match hypotheses
    For each interpretation:
      Compute systematicity score (see 77B)

  PHASE 4: CANDIDATE INFERENCE (see 77C)
    For best interpretation:
      Identify base predicates not yet matched
      Project to target as candidate inferences

  OUTPUT: Ranked interpretations with mappings and inferences
```

**Object-Level vs. Relational Matches:**

| Match Type | What Aligns | Analogical Value | Example |
|------------|-------------|------------------|---------|
| Attribute match | Object properties | Low (mere appearance) | Both are yellow |
| First-order relational | Object relations | Medium | Both involve orbiting |
| Higher-order relational | Relations of relations | High (systematic) | Both have "X causes Y" structure |

**Alignment Constraints in SME:**

1. **Structural Consistency:** Arguments of matched predicates must also match
2. **One-to-One Mapping:** Each base element maps to at most one target element
3. **Parallel Connectivity:** If predicates share arguments in base, corresponding predicates share corresponding arguments in target
4. **Tiered Identicality:** Prefer identical predicate matches over similar ones

---

### 2.2 Systematicity Principle (77B)

**Definition:** Analogical mappings that preserve connected systems of relations are preferred over those that preserve isolated relations.

\[
\text{Systematicity}(M) = \sum_{r \in \text{Relations}} \text{depth}(r) \times \text{connectivity}(r) \times \text{preserved}(r, M)
\]

**Depth Preference:**

Higher-order relations (relations between relations) are weighted more heavily than first-order relations, which are weighted more heavily than attributes.

```
DEPTH WEIGHTING:
  Attribute:                 weight = 0.1
  First-order relation:      weight = 1.0
  Second-order relation:     weight = 2.0
  Third-order relation:      weight = 3.0
  ... (and so on)

RATIONALE: Deep relational structure captures causal, explanatory
           connections that transfer most productively.
```

**Connectivity Bonus:**

Relations that connect to other preserved relations receive bonus weight.

```
CONNECTIVITY SCORING:
  For relation R mapped as R -> R':
    base_score = depth_weight(R)
    connections = count relations sharing arguments with R
                  that are also mapped
    connectivity_bonus = connections * 0.5
    total_score = base_score + connectivity_bonus
```

**One-to-One Constraint:**

Each element in the base maps to at most one element in the target, and vice versa.

```
ONE_TO_ONE_ENFORCEMENT:
  mapping = {}
  For each proposed pair (b, t):
    IF b in mapping.keys():
      CONFLICT: b already maps to mapping[b]
      Resolution: Keep higher-systematicity mapping
    IF t in mapping.values():
      CONFLICT: t already mapped from another base element
      Resolution: Keep higher-systematicity mapping
    ELSE:
      mapping[b] = t
```

**Parallel Connectivity:**

If \(R(a, b)\) maps to \(R'(a', b')\), then any other relation involving \(a\) and \(b\) should map to a relation involving \(a'\) and \(b'\).

```
PARALLEL_CONNECTIVITY_CHECK:
  Given: R(a, b) -> R'(a', b')
  For each S(a, c) in base:
    IF S maps to S'(x, y) in target:
      REQUIRE: x = a' (parallel on shared argument)
  For each T(b, d) in base:
    IF T maps to T'(x, y) in target:
      REQUIRE: x = b' (parallel on shared argument)
```

**Systematicity Score Computation:**

```
SYSTEMATICITY_SCORE:
  INPUT: Mapping M from Base to Target

  STEP 1: ENUMERATE MAPPED RELATIONS
    mapped_relations = {(R, R') : R in Base, R' = M(R) in Target}

  STEP 2: COMPUTE DEPTH SCORES
    depth_score = 0
    For each (R, R') in mapped_relations:
      depth_score += depth_weight(R)

  STEP 3: COMPUTE CONNECTIVITY SCORES
    connectivity_score = 0
    For each (R, R') in mapped_relations:
      neighbors = relations sharing arguments with R
      mapped_neighbors = neighbors intersect keys(mapped_relations)
      connectivity_score += 0.5 * |mapped_neighbors|

  STEP 4: SUBTRACT VIOLATIONS
    violations = 0
    violations += count_one_to_one_violations(M)
    violations += count_parallel_connectivity_violations(M)
    penalty = violations * 2.0

  STEP 5: COMPUTE FINAL SCORE
    systematicity = depth_score + connectivity_score - penalty

  OUTPUT: systematicity (higher = better mapping)
```

**Comparative Example:**

```
ATOM-SOLAR SYSTEM ANALOGY:

Base (Solar System):
  massive(sun)
  attracts(sun, planet)
  revolves-around(planet, sun)
  CAUSES(attracts(sun, planet), revolves-around(planet, sun))

Target (Atom):
  massive(nucleus) [not well-matched, nucleus isn't very massive]
  attracts(nucleus, electron)
  revolves-around(electron, nucleus)
  CAUSES(attracts(nucleus, electron), revolves-around(electron, nucleus))

SYSTEMATICITY ANALYSIS:
  Attribute match: massive(sun) -> massive(nucleus)
    Score: 0.1 (attributes low value)

  First-order matches:
    attracts(sun, planet) -> attracts(nucleus, electron)
    Score: 1.0

    revolves-around(planet, sun) -> revolves-around(electron, nucleus)
    Score: 1.0

  Higher-order match:
    CAUSES(...) -> CAUSES(...)
    Score: 2.0
    Connectivity bonus: Both lower relations connected, +1.0

  TOTAL: 0.1 + 1.0 + 1.0 + 2.0 + 1.0 = 5.1

This is a HIGH-SYSTEMATICITY analogy because of the preserved
higher-order causal structure.
```

---

### 2.3 Candidate Inference Generation (77C)

**Definition:** Analogical inference projects unmapped predicates from the base domain to the target domain, generating new hypotheses about the target.

\[
\text{CandidateInference}: \text{UnmappedBase} \times M \to \text{TargetHypothesis}
\]

**Inference Generation Procedure:**

```
CANDIDATE_INFERENCE_GENERATION:
  INPUT: Base B, Target T, Mapping M

  STEP 1: IDENTIFY UNMAPPED PREDICATES
    mapped_base = {R : (R, R') in M for some R'}
    unmapped_base = all_predicates(B) - mapped_base

  STEP 2: FILTER FOR PROJECTABILITY
    projectable = []
    For each U in unmapped_base:
      arguments = args(U)
      IF all arguments have mappings in M:
        projectable.append(U)
      ELSE:
        # Some arguments don't map; inference blocked or requires extension
        IF extend_mapping_possible(arguments, T):
          projectable.append(U) with new mappings

  STEP 3: PROJECT TO TARGET
    candidate_inferences = []
    For each U in projectable:
      U_target = substitute_arguments(U, M)
      candidate_inferences.append(U_target)

  STEP 4: STRUCTURAL CONSISTENCY CHECK
    valid_inferences = []
    For each C in candidate_inferences:
      IF C consistent with known Target facts:
        IF C does not contradict Target:
          valid_inferences.append(C)
      ELSE:
        Flag as "possibly false but testable"

  OUTPUT: valid_inferences with confidence scores
```

**Inference Filtering Criteria:**

| Criterion | Check | Action if Violated |
|-----------|-------|-------------------|
| Argument mappability | All arguments have target correspondences | Block inference or extend mapping |
| Type compatibility | Inferred predicate type fits target | Reject or adapt |
| Non-contradiction | Does not conflict with known target facts | Reject |
| Plausibility | Consistent with target domain constraints | Lower confidence |
| Testability | Can be verified or falsified | Flag for empirical check |

**Confidence Scoring for Analogical Inferences:**

```
INFERENCE_CONFIDENCE:
  INPUT: Candidate inference C, Mapping M, Base B, Target T

  FACTORS:
    systematicity_of_source:
      How systematic is the relation system that C belongs to in Base?
      Score: 0 (isolated) to 1 (deeply connected)

    mapping_quality:
      Overall quality of M (from systematicity score)
      Score: normalized 0 to 1

    target_compatibility:
      How well does C fit with known Target structure?
      Score: 0 (contradicts) to 1 (perfectly fits)

    base_reliability:
      How certain is C in the Base domain?
      Score: 0 (uncertain in base) to 1 (well-established)

  FORMULA:
    confidence = 0.3 * systematicity_of_source
               + 0.3 * mapping_quality
               + 0.2 * target_compatibility
               + 0.2 * base_reliability

  INTERPRETATION:
    confidence > 0.8: Strong inference, likely to hold
    confidence 0.5-0.8: Moderate inference, worth testing
    confidence 0.3-0.5: Weak inference, speculative
    confidence < 0.3: Very weak, likely to fail

  OUTPUT: (C, confidence, justification)
```

**Example: Inference from Solar System to Atom:**

```
ANALOGY: Solar System -> Atom

MAPPED:
  sun -> nucleus
  planet -> electron
  attracts -> attracts
  revolves-around -> revolves-around
  CAUSES(attracts, revolves-around) -> CAUSES(attracts, revolves-around)

UNMAPPED BASE PREDICATES:
  1. elliptical-orbit(planet)
  2. has-moons(planet)
  3. Kepler-law-3(planet, sun) [period^2 proportional to distance^3]

INFERENCE GENERATION:
  1. elliptical-orbit(electron)?
     Arguments mapped: planet -> electron [CHECK]
     Project: elliptical-orbit(electron)
     Confidence: 0.6 (systematic source, but quantum mechanics may differ)
     ACTUAL STATUS: Partially true (Bohr orbits, but QM says otherwise)

  2. has-moons(electron)?
     Arguments mapped: planet -> electron [CHECK]
     Project: has-moons(electron)
     Confidence: 0.3 (isolated predicate, not part of core system)
     ACTUAL STATUS: False (electrons don't have sub-particles orbiting them)

  3. Kepler-law-3(electron, nucleus)?
     Arguments mapped: planet -> electron, sun -> nucleus [CHECK]
     Project: Kepler-law-3(electron, nucleus)
     Confidence: 0.7 (connected to core orbital dynamics)
     ACTUAL STATUS: Partially true (energy levels follow patterns,
                    but not classical Kepler law)
```

### 2.4 Decision Procedure: Analogy Router

```
ANALOGY_DECISION_PROCEDURE:
  INPUT: A reasoning task involving cross-domain comparison

  STEP 1: IDENTIFY BASE AND TARGET
    Base (source) = well-understood, familiar domain
    Target = domain to be understood or reasoned about
    IF base and target are same domain:
      NOT analogy; route to within-domain reasoning

  STEP 2: CONSTRUCT REPRESENTATIONS
    Represent Base as set of predicates:
      Objects, attributes, first-order relations, higher-order relations
    Represent Target similarly (may be partial/incomplete)

  STEP 3: RUN STRUCTURE MAPPING (route to 77A)
    Apply SME algorithm or similar
    Generate match hypotheses
    Enforce structural consistency
    Build interpretation(s)

  STEP 4: EVALUATE SYSTEMATICITY (route to 77B)
    Score each interpretation
    Apply depth weighting
    Compute connectivity bonus
    Subtract violation penalties
    RANK interpretations by systematicity

  STEP 5: GENERATE INFERENCES (route to 77C)
    For top-ranked interpretation:
      Identify unmapped base predicates
      Project to target
      Filter for consistency
      Score confidence

  STEP 6: VALIDATE AND REFINE
    For each candidate inference:
      IF confidence > threshold (e.g., 0.5):
        Mark as "worth testing"
      IF inference contradicts known target facts:
        EITHER reject inference
        OR reconsider mapping
        OR note as disanalogy

  OUTPUT:
    {
      base_domain: B,
      target_domain: T,
      best_mapping: M,
      systematicity_score: S,
      candidate_inferences: [(C, confidence), ...],
      disanalogies: [noted differences],
      analogical_quality: overall_assessment
    }
```

---

## III. SCHEMA INDUCTION (Lambda 78)

Schema induction is the cognitive process of extracting generalized knowledge structures from multiple exemplars, enabling categorization, prediction, and efficient memory organization.

### 3.1 Prototype Extraction (78A)

**Definition:** A prototype is the central tendency of a category, representing the "average" or most typical member.

\[
\mu_C = \frac{1}{|C|} \sum_{x \in C} \phi(x)
\]

where \(\phi(x)\) is the feature vector representation of exemplar \(x\).

**Prototype vs. Exemplar Models:**

| Aspect | Prototype Model | Exemplar Model |
|--------|-----------------|----------------|
| Representation | Single summary | Stored instances |
| Categorization | Compare to prototype | Compare to all stored exemplars |
| Memory load | Low (one per category) | High (all instances) |
| Handles typicality | Natural (distance from prototype) | By averaging exemplar similarities |
| Handles atypical members | Poorly (far from center) | Well (may store unusual cases) |
| Learning | Compute running average | Store each instance |

**Statistical Regularity Detection:**

```
PROTOTYPE_EXTRACTION:
  INPUT: Set of exemplars E = {x_1, x_2, ..., x_n} for category C

  STEP 1: FEATURE REPRESENTATION
    For each exemplar x_i:
      Represent as feature vector phi(x_i) = [f_1, f_2, ..., f_d]
      Features may be binary, categorical, or continuous

  STEP 2: COMPUTE CENTRAL TENDENCY
    For continuous features:
      prototype_f = mean({phi_f(x_i) : x_i in E})
    For categorical features:
      prototype_f = mode({phi_f(x_i) : x_i in E})
    For binary features:
      prototype_f = 1 if proportion >= 0.5 else 0
      (or: probability = proportion)

  STEP 3: COMPUTE FEATURE VARIABILITY
    For each feature f:
      variance_f = var({phi_f(x_i) : x_i in E})
      IF variance_f high: f is variable (less diagnostic)
      IF variance_f low: f is stable (more diagnostic)

  STEP 4: WEIGHT FEATURES BY DIAGNOSTICITY
    For each feature f:
      between_category_variance = var({mean(C_j, f) : C_j in categories})
      within_category_variance = mean({var(C_j, f) : C_j in categories})
      diagnosticity_f = between / (within + epsilon)

  STEP 5: CONSTRUCT WEIGHTED PROTOTYPE
    prototype_C = weighted_mean(features, weights=diagnosticity)

  OUTPUT: prototype_C with feature weights
```

**Typicality Gradient:**

\[
\text{typicality}(x, C) = \text{sim}(x, \mu_C) = \exp\left(-\frac{d(x, \mu_C)^2}{2\sigma^2}\right)
\]

**Properties of Prototypes:**

- **Central tendency:** Average feature values across exemplars
- **Never observed:** The prototype itself may not be an actual category member
- **Graded membership:** Typicality decreases with distance from prototype
- **Context sensitivity:** Prototypes shift based on comparison context
- **Expertise effects:** Experts have more differentiated, precise prototypes

---

### 3.2 Feature Abstraction (78B)

**Definition:** Feature abstraction identifies invariant properties across instances while discarding instance-specific details.

\[
\text{AbstractFeatures}(C) = \{ f : \text{frequency}(f, C) > \theta \land \text{variance}(f, C) < \epsilon \}
\]

**Invariant Feature Identification:**

```
FEATURE_ABSTRACTION:
  INPUT: Category exemplars E, threshold parameters

  STEP 1: COMPUTE FEATURE FREQUENCIES
    For each feature f:
      freq(f) = count(x in E : has_feature(x, f)) / |E|

  STEP 2: IDENTIFY NECESSARY FEATURES
    necessary = {f : freq(f) >= necessity_threshold}
    (typically necessity_threshold = 0.9 or higher)

  STEP 3: IDENTIFY CHARACTERISTIC FEATURES
    characteristic = {f : freq(f) >= characteristic_threshold}
    (typically characteristic_threshold = 0.5)

  STEP 4: COMPUTE DISTINCTIVENESS
    For each feature f:
      p(f|C) = freq(f, C)
      p(f|not C) = freq(f, all_other_categories)
      distinctiveness(f) = p(f|C) / (p(f|not C) + epsilon)

  STEP 5: ABSTRACT FEATURE SET
    abstract_features = necessary UNION
                       {f in characteristic : distinctiveness(f) > 2.0}

  OUTPUT: (necessary_features, characteristic_features, abstract_feature_set)
```

**Dimensionality Reduction as Cognitive Process:**

Abstraction can be viewed as projecting high-dimensional representations onto lower-dimensional subspaces that capture essential structure.

\[
\text{Abstract}(x) = \text{Proj}_V(x) \text{ where } V = \text{span}(\text{principal components})
\]

**Concrete to Abstract Transformation:**

| Concrete Level | Abstraction Operation | Abstract Level |
|----------------|----------------------|----------------|
| "This red apple" | Drop instance markers | "Apples (in general)" |
| Specific measurements | Range/distribution | Typical ranges |
| Individual episodes | Extract pattern | General script |
| Surface features | Relational structure | Structural description |

**Feature Relevance Weighting:**

```
FEATURE_RELEVANCE:
  INPUT: Feature f, Category C, Contrast categories {C_1, ..., C_k}

  Cue validity = P(C | f) = P(f | C) * P(C) / P(f)

  Category validity = P(f | C)

  Combined relevance = sqrt(cue_validity * category_validity)

  OUTPUT: relevance score for feature f in classifying C
```

---

### 3.3 Schema Consolidation (78C)

**Definition:** Schema consolidation is the process by which initially fragile memory traces are transformed into stable, abstract knowledge structures, often through sleep-dependent processes.

**Complementary Learning Systems (McClelland et al.):**

```
DUAL LEARNING SYSTEMS:

HIPPOCAMPUS (Fast Learning):
  - Rapid encoding of individual episodes
  - Pattern separation: keep similar experiences distinct
  - Sparse, conjunctive representations
  - Temporary storage

NEOCORTEX (Slow Learning):
  - Gradual extraction of statistical regularities
  - Pattern completion: generalize from partial cues
  - Distributed, overlapping representations
  - Long-term storage

CONSOLIDATION PROCESS:
  1. Hippocampus rapidly encodes new experience
  2. During offline periods (sleep, rest):
     - Hippocampus "replays" stored episodes
     - Neocortex slowly integrates replayed content
     - Repeated replay strengthens common patterns
     - Instance-specific details fade
  3. Schema emerges in neocortex as stable abstraction
```

**Sleep-Dependent Consolidation:**

| Sleep Stage | Memory Process | Schema Effect |
|-------------|---------------|---------------|
| SWS (Slow-Wave Sleep) | Hippocampal-neocortical dialogue | Schema strengthening, gist extraction |
| REM Sleep | Cortical reorganization, emotional processing | Schema integration, creative connections |
| Wake after learning | Initial encoding, tagging for consolidation | Mark what needs consolidating |

**Schema Competition and Integration:**

```
SCHEMA_CONSOLIDATION_DYNAMICS:
  INPUT: New experience E, Existing schemas {S_1, ..., S_n}

  STEP 1: SCHEMA ACTIVATION
    For each schema S_i:
      activation(S_i, E) = similarity(S_i, E)
    winner = argmax activation

  STEP 2: COMPETITION
    IF activation(winner) > assimilation_threshold:
      # E fits existing schema
      ASSIMILATE: Update winner to incorporate E
      S_winner_new = (1 - alpha) * S_winner + alpha * E
    ELSE IF activation(winner) > accommodation_threshold:
      # E partially fits; modify schema
      ACCOMMODATE: Adjust schema structure
      Identify discrepancies
      Modify schema to reduce discrepancies
    ELSE:
      # E doesn't fit any schema
      CREATE: Initialize new schema from E
      S_new = initialize_schema(E)
      schemas.append(S_new)

  STEP 3: CONSOLIDATION (offline)
    For each schema S_i:
      Replay associated episodes
      Strengthen common features
      Weaken variable features
      Merge if two schemas become too similar
      Prune if schema has too few instances

  OUTPUT: Updated schema set
```

**Gist Extraction vs. Detail Preservation:**

\[
\text{Memory}(E, t) = \alpha(t) \cdot \text{Gist}(E) + (1 - \alpha(t)) \cdot \text{Detail}(E)
\]

where \(\alpha(t)\) increases with time, shifting from detail to gist.

**Consolidation Decision Procedure:**

```
CONSOLIDATION_STABILITY_CHECK:
  INPUT: Candidate schema S, Instance count n, Variance profile V

  STEP 1: MINIMUM INSTANCE CHECK
    IF n < min_instances (typically 3-5):
      STATUS: UNSTABLE (too few exemplars)

  STEP 2: VARIANCE CHECK
    IF mean(V) > max_variance_threshold:
      STATUS: UNSTABLE (too much variability)

  STEP 3: DISTINCTIVENESS CHECK
    overlap = max({similarity(S, S_i) : S_i in other_schemas})
    IF overlap > merge_threshold:
      STATUS: REDUNDANT (consider merging)

  STEP 4: PREDICTIVE VALIDITY CHECK
    For held-out exemplars:
      accuracy = proportion correctly classified by S
    IF accuracy < min_accuracy:
      STATUS: UNSTABLE (poor generalization)

  STEP 5: FINAL ASSESSMENT
    IF all checks pass:
      STATUS: STABLE (ready for long-term storage)
    ELSE:
      STATUS: NEEDS MORE CONSOLIDATION

  OUTPUT: (stability_status, recommendations)
```

### 3.4 Decision Procedure: Schema Induction Router

```
SCHEMA_INDUCTION_DECISION_PROCEDURE:
  INPUT: Learning task involving category or pattern acquisition

  STEP 1: DETERMINE REPRESENTATION NEEDS
    Is learner storing individual instances or abstractions?
    Are there enough instances for generalization? (n >= 3)

    IF n < 3: Use exemplar storage (insufficient for schema)
    IF n >= 3: Proceed with schema induction

  STEP 2: EXTRACT PROTOTYPE (route to 78A)
    Compute central tendency across instances
    Weight features by diagnosticity
    Generate prototype representation

  STEP 3: ABSTRACT FEATURES (route to 78B)
    Identify invariant vs. variable features
    Compute distinctiveness scores
    Build abstract feature set

  STEP 4: ASSESS CONSOLIDATION STATUS (route to 78C)
    Check stability criteria
    IF unstable: Flag for further examples or reorganization
    IF stable: Proceed to long-term integration

  STEP 5: INTEGRATE WITH EXISTING KNOWLEDGE
    Find related existing schemas
    Establish hierarchical relationships (superordinate, subordinate)
    Note cross-schema connections

  OUTPUT:
    {
      prototype: P,
      abstract_features: F_abstract,
      stability_status: status,
      schema_hierarchy_position: (parent, siblings, children),
      consolidation_needs: [if any]
    }
```

---

## IV. CONCEPTUAL CHANGE (Lambda 79)

Conceptual change is the process by which learners revise, replace, or restructure their existing conceptual frameworks when confronted with anomalous data or new theoretical perspectives.

### 4.1 Cognitive Conflict (79A)

**Definition:** Cognitive conflict arises when new information contradicts existing beliefs or expectations, creating a state of disequilibrium that motivates conceptual revision.

**Posner et al.'s Conditions for Conceptual Change:**

| Condition | Description | Assessment |
|-----------|-------------|------------|
| **Dissatisfaction** | Existing conception fails to explain phenomena | Does current model produce anomalies? |
| **Intelligibility** | New conception can be understood | Can learner grasp the alternative? |
| **Plausibility** | New conception seems reasonable | Does new model fit broader knowledge? |
| **Fruitfulness** | New conception solves problems | Does new model explain more? |

**Anomalous Data Classification:**

```
ANOMALY_CLASSIFICATION:
  INPUT: Observation O, Existing model M

  STEP 1: PREDICTION
    expected = M.predict(context)

  STEP 2: COMPARISON
    discrepancy = distance(O, expected)

  STEP 3: CLASSIFICATION
    IF discrepancy < noise_threshold:
      TYPE: CONFIRMING (fits model)
    ELSE IF discrepancy can be absorbed by parameter adjustment:
      TYPE: ASSIMILABLE ANOMALY (minor model update)
    ELSE IF discrepancy requires structural change:
      TYPE: ACCOMMODATING ANOMALY (major revision needed)
    ELSE IF discrepancy contradicts model foundations:
      TYPE: REVOLUTIONARY ANOMALY (model replacement)

  OUTPUT: anomaly_type, discrepancy_magnitude
```

**Degree of Conflict Measurement:**

\[
\text{Conflict}(O, M) = \sum_{f \in \text{features}} w_f \cdot |O_f - M_{\text{expected}, f}|
\]

weighted by feature centrality to the model.

**Responses to Cognitive Conflict:**

| Response | Description | Learning Outcome |
|----------|-------------|-----------------|
| **Ignore** | Fail to notice anomaly | No change (missed opportunity) |
| **Reject** | Dismiss anomaly as invalid | No change (defensive) |
| **Exclude** | Anomaly held separate | Compartmentalized (fragmented) |
| **Abeyance** | Defer judgment | Waiting for more information |
| **Reinterpret** | Make anomaly fit | Assimilation (minor change) |
| **Peripheral change** | Modify auxiliary beliefs | Surface change |
| **Core change** | Revise central beliefs | Genuine conceptual change |

**Productive Conflict Conditions:**

```
PRODUCTIVE_CONFLICT_CHECK:
  INPUT: Anomaly A, Learner state L, Alternative model M_new

  STEP 1: ENGAGEMENT CHECK
    Does learner notice A? (attention)
    Does learner care about A? (motivation)
    IF NO to either: Conflict will not be productive

  STEP 2: DISSATISFACTION DEPTH
    dissatisfaction = count(anomalies explained poorly by M_old)
                    + weight(central_beliefs_violated)
    IF dissatisfaction < threshold: Likely to assimilate, not accommodate

  STEP 3: ALTERNATIVE AVAILABILITY
    Is M_new intelligible? (Can learner understand it?)
    Is M_new plausible? (Does it fit other knowledge?)
    Is M_new superior? (Does it explain A and more?)
    IF NO to any: Conflict may not resolve toward M_new

  STEP 4: METACOGNITIVE AWARENESS
    Is learner aware of own beliefs as beliefs?
    Can learner consider alternatives?
    IF NO: Conflict may trigger defensive responses

  OUTPUT: (productivity_potential, barriers, recommendations)
```

---

### 4.2 Model Replacement (79B)

**Piaget's Accommodation vs. Assimilation:**

| Process | Description | Structural Change |
|---------|-------------|-------------------|
| **Assimilation** | Fit new data to existing schema | None (schema unchanged) |
| **Accommodation** | Modify schema to fit new data | Schema restructured |

**Types of Conceptual Change (Chi):**

```
CHI'S ONTOLOGICAL CATEGORY FRAMEWORK:

ONTOLOGICAL CATEGORIES (top-level):
  MATTER (substances, objects)
  PROCESSES (events, procedures)
  MENTAL STATES (beliefs, intentions)

CONCEPTUAL CHANGE TYPES:
  1. BELIEF REVISION
     - Change in specific beliefs within a category
     - Example: "The sun is smaller than the earth" -> "The sun is larger"
     - Difficulty: LOW

  2. MENTAL MODEL REVISION
     - Change in the structure of understanding
     - Example: Sequential -> simultaneous processing model
     - Difficulty: MEDIUM

  3. ONTOLOGICAL CATEGORY SHIFT
     - Entity reassigned to different ontological category
     - Example: Heat as substance (caloric) -> heat as process (kinetic energy)
     - Difficulty: HIGH (requires fundamental reconceptualization)
```

**Vosniadou's Framework Theory Change:**

```
FRAMEWORK THEORY STRUCTURE:

FRAMEWORK THEORY:
  - Deep, implicit, entrenched presuppositions
  - Example: "Heavier objects fall faster"
  - Acquired early, through everyday experience
  - Resistant to change

SPECIFIC THEORIES:
  - Built on framework theory
  - More explicit, more easily revised
  - Example: Specific beliefs about falling objects

CHANGE PROCESS:
  1. Initial model based on framework theory
  2. Instruction presents scientific model
  3. Learner constructs SYNTHETIC MODEL
     (blend of framework + scientific, often misconceived)
  4. With sustained effort: Genuine framework revision
  5. Old framework may persist alongside new (coexistence)
```

**Conceptual Change Process Model:**

```
CONCEPTUAL_CHANGE_PROCESS:
  INPUT: Old model M_old, New model M_new, Evidence E

  PHASE 1: AWARENESS
    Recognize that M_old and M_new differ
    Articulate key differences
    IF differences not recognized: No change possible

  PHASE 2: COMPARISON
    Evaluate M_old against E
    Evaluate M_new against E
    Identify where each succeeds and fails

  PHASE 3: CONFLICT RESOLUTION
    IF M_old explains E adequately:
      Keep M_old (no pressure to change)
    IF M_new explains E better:
      IF intelligible AND plausible AND fruitful:
        Initiate shift toward M_new
      ELSE:
        Identify barrier (intelligibility? plausibility? fruitfulness?)
        Address barrier before proceeding

  PHASE 4: RESTRUCTURING
    OPTION A: Gradual revision
      - Progressive modification of M_old toward M_new
      - Intermediate models constructed
      - May take weeks to years

    OPTION B: Revolutionary replacement
      - M_old abandoned, M_new adopted
      - Often preceded by accumulation of anomalies
      - May feel like "sudden insight"

  PHASE 5: CONSOLIDATION
    Practice using M_new
    Apply to varied contexts
    Address residual M_old intrusions

  OUTPUT: (change_type, change_completeness, residual_issues)
```

**Replacement Conditions and Criteria:**

```
REPLACEMENT_READINESS:
  INPUT: Old model M_old, Candidate replacement M_new, Learner L

  CONDITION 1: DISSATISFACTION (necessary)
    Must have: Accumulated failures of M_old
    Check: Count anomalies, weigh by importance
    Score: 0 (fully satisfied) to 10 (deeply dissatisfied)
    REQUIRED: Score >= 5

  CONDITION 2: INTELLIGIBILITY (necessary)
    Must have: Ability to understand M_new
    Check: Can L describe M_new? Apply it? Explain it?
    Score: 0 (unintelligible) to 10 (fully clear)
    REQUIRED: Score >= 6

  CONDITION 3: PLAUSIBILITY (necessary)
    Must have: M_new fits broader belief system
    Check: Does M_new conflict with other held beliefs?
    Score: 0 (contradicts everything) to 10 (perfect fit)
    REQUIRED: Score >= 5

  CONDITION 4: FRUITFULNESS (facilitating)
    Nice to have: M_new opens new possibilities
    Check: Does M_new explain more? Predict better? Enable more?
    Score: 0 (barren) to 10 (highly generative)
    PREFERRED: Score >= 5

  OVERALL:
    IF conditions 1-3 met with sufficient scores:
      Replacement is POSSIBLE
    IF condition 4 also met:
      Replacement is LIKELY
    IF any of 1-3 fail:
      Address the failing condition before replacement

  OUTPUT: (readiness_status, condition_scores, blocking_factors)
```

---

### 4.3 Reconciliation and Integration (79C)

**Definition:** Reconciliation involves building connections between old and new conceptual frameworks, enabling coherent knowledge structures rather than fragmented compartments.

**Bridge Concepts:**

```
BRIDGE_CONCEPT_CONSTRUCTION:
  INPUT: Old model M_old, New model M_new

  STEP 1: IDENTIFY COMMON GROUND
    shared_elements = intersection(M_old.concepts, M_new.concepts)
    shared_relations = intersection(M_old.relations, M_new.relations)

  STEP 2: IDENTIFY KEY DIFFERENCES
    divergent_elements = symmetric_difference(M_old.concepts, M_new.concepts)
    divergent_relations = symmetric_difference(M_old.relations, M_new.relations)

  STEP 3: CONSTRUCT BRIDGES
    For each key divergence:
      Find intermediate concept that:
        - Is intelligible from M_old perspective
        - Leads toward M_new understanding
        - Preserves valid insights from both

  EXAMPLE: Heat (caloric -> kinetic)
    Bridge: "Temperature measures average motion"
    - From caloric: Temperature as amount of heat substance
    - Bridge: Temperature as intensity, not amount
    - To kinetic: Temperature as average kinetic energy

  OUTPUT: bridge_concepts with justifications
```

**Metaconceptual Awareness:**

The recognition that one's beliefs are beliefs (not simply "the way things are") and that alternative conceptualizations exist.

```
METACOGNITIVE_DIMENSIONS:
  1. AWARENESS OF OWN BELIEFS
     Can learner articulate what they currently believe?
     Can they distinguish belief from certain knowledge?

  2. AWARENESS OF ALTERNATIVES
     Does learner know other views exist?
     Can they describe alternative perspectives?

  3. AWARENESS OF GROUNDS
     Does learner know why they believe what they believe?
     Can they evaluate evidence for and against?

  4. AWARENESS OF CHANGE
     Does learner recognize their beliefs have changed?
     Can they trace the history of their understanding?

METACOGNITIVE SUPPORT STRATEGIES:
  - Explicit discussion of epistemology
  - Comparison of multiple viewpoints
  - Reflection on learning history
  - "What did you used to think? What do you think now?"
```

**diSessa's P-Prims (Knowledge in Pieces):**

```
P-PRIM FRAMEWORK:

P-PRIM (Phenomenological Primitive):
  - Small knowledge element abstracted from experience
  - Example: "Closer means stronger" (radiator, stove, sun)
  - Example: "Pushing harder makes things go faster"
  - Example: "Running out of force" (things stop moving)

PROPERTIES:
  - Many p-prims, loosely organized
  - Context-dependent activation
  - Not inherently wrong, but may be misapplied
  - Learning involves reorganization, not replacement

CONCEPTUAL CHANGE VIA P-PRIMS:
  1. Novice: P-prims activated by surface features
     "Heavy things fall faster" (more oomph -> faster)
  2. Learning: Reorganize which p-prims apply where
     "Oomph" applies to force, not mass
  3. Expert: P-prims organized by deeper principles
     "Oomph" = force in F=ma framework

TEACHING IMPLICATIONS:
  - Don't try to "remove" p-prims
  - Help learner reorganize activation patterns
  - Connect p-prims to formal concepts appropriately
```

**Integration Completeness Assessment:**

```
INTEGRATION_COMPLETENESS:
  INPUT: Old model M_old, New model M_new, Learner's current state L

  DIMENSION 1: COVERAGE
    What proportion of M_new is understood?
    Score: 0 (none) to 1 (complete)

  DIMENSION 2: COHERENCE
    Is understanding internally consistent?
    Are there contradictions or gaps?
    Score: 0 (fragmented) to 1 (fully coherent)

  DIMENSION 3: CONNECTION
    Is M_new connected to other knowledge?
    Are bridge concepts in place?
    Score: 0 (isolated) to 1 (richly connected)

  DIMENSION 4: DISPLACEMENT
    Has M_old been appropriately updated/displaced?
    Does M_old still intrude inappropriately?
    Score: 0 (M_old dominant) to 1 (M_old appropriate)

  DIMENSION 5: APPLICATION
    Can learner apply M_new in novel contexts?
    Is transfer successful?
    Score: 0 (no transfer) to 1 (flexible transfer)

  OVERALL_INTEGRATION = mean(coverage, coherence, connection,
                              displacement, application)

  IF integration < 0.5: INCOMPLETE (synthetic or fragmented)
  IF integration 0.5-0.8: PARTIAL (still developing)
  IF integration > 0.8: SUBSTANTIAL (near complete)

  OUTPUT: (integration_score, dimension_scores, gaps)
```

### 4.4 Decision Procedure: Conceptual Change Router

```
CONCEPTUAL_CHANGE_DECISION_PROCEDURE:
  INPUT: Learning situation involving potential belief revision

  STEP 1: DETECT CHANGE OPPORTUNITY
    Is there a discrepancy between learner's model and target model?
    Is there anomalous data challenging current beliefs?
    IF NO: No conceptual change needed
    IF YES: Proceed

  STEP 2: ASSESS CONFLICT TYPE (route to 79A)
    Classify the anomaly (confirming, assimilable, accommodating, revolutionary)
    Measure degree of conflict
    Check productive conflict conditions

  STEP 3: DETERMINE CHANGE TYPE NEEDED
    Chi's categories:
      Belief revision? (within-category, low difficulty)
      Mental model revision? (structural, medium difficulty)
      Ontological shift? (between-category, high difficulty)

  STEP 4: EVALUATE CHANGE READINESS (route to 79B)
    Check Posner conditions:
      Dissatisfaction (is M_old failing?)
      Intelligibility (is M_new understandable?)
      Plausibility (is M_new believable?)
      Fruitfulness (is M_new productive?)
    Identify blocking conditions

  STEP 5: PLAN CHANGE PROCESS
    IF readiness HIGH:
      Proceed with instruction/evidence presentation
    IF readiness MEDIUM:
      Address specific condition gaps first
    IF readiness LOW:
      Build preconditions before conceptual change attempt

  STEP 6: SUPPORT RECONCILIATION (route to 79C)
    Develop bridge concepts
    Foster metacognitive awareness
    Address p-prim reorganization
    Monitor integration completeness

  OUTPUT:
    {
      change_type: (belief | model | ontological),
      readiness_status: (low | medium | high),
      blocking_factors: [...],
      bridge_concepts: [...],
      integration_status: score,
      intervention_recommendations: [...]
    }
```

---

## V. EMBODIED COGNITION (Lambda 80)

Embodied cognition holds that cognitive processes are deeply shaped by the body's physical interactions with the environment, grounding abstract thought in sensorimotor experience.

### 5.1 Image Schemas (80A)

**Definition:** Image schemas are pre-conceptual, embodied patterns that emerge from recurring sensorimotor experiences and structure abstract thought.

**Core Image Schemas (Lakoff & Johnson):**

| Schema | Sensorimotor Origin | Structure | Abstract Extensions |
|--------|---------------------|-----------|---------------------|
| **CONTAINER** | Body as container, objects in containers | Interior, boundary, exterior | Categories, states ("in love," "in trouble") |
| **PATH** | Moving through space | Source, path, destination | Goals, life course, arguments |
| **FORCE** | Physical force experience | Agent, direction, intensity | Causation, social pressure, compulsion |
| **BALANCE** | Body equilibrium | Center, periphery, equilibrium | Justice, psychological balance |
| **LINK** | Physical connections | Entities, connection | Relationships, causation |
| **CENTER-PERIPHERY** | Body center, outward | Center, margin | Importance, marginalization |
| **PART-WHOLE** | Body parts, object parts | Parts, whole, configuration | Membership, composition |
| **UP-DOWN** | Vertical bodily experience | Above, below | Good/bad, more/less, status |
| **FRONT-BACK** | Facing direction | Front, back | Future/past, important/unimportant |
| **NEAR-FAR** | Proximity to body | Close, distant | Accessibility, relevance |
| **SCALE** | Size perception | Larger, smaller | Importance, magnitude |
| **CYCLE** | Repeated motions | Start, process, return | Routines, seasons, life cycles |

**Image Schema Identification Procedure:**

```
IMAGE_SCHEMA_IDENTIFICATION:
  INPUT: Abstract concept or expression C

  STEP 1: IDENTIFY SPATIAL/PHYSICAL LANGUAGE
    Scan for words implying:
      - Spatial relations (in, out, up, down, through)
      - Motion (move, rise, fall, approach)
      - Force (push, pull, pressure, resistance)
      - Containment (inside, within, bounded)

  STEP 2: TRACE TO BODILY EXPERIENCE
    For each spatial/physical term:
      What bodily experience underlies this usage?
      Example: "falling in love" -> falling (loss of control, rapid descent)
      Example: "building an argument" -> building (construction, foundation, structure)

  STEP 3: IDENTIFY CORE SCHEMA
    Match traced experience to schema catalog
    May involve multiple schemas (schema combination)

  STEP 4: ANALYZE SCHEMA STRUCTURE
    Source domain: The embodied experience
    Target domain: The abstract concept
    Mapping: How source structures target

  STEP 5: CHECK FOR SCHEMA TRANSFORMATIONS
    Rotation (changing perspective)
    Scaling (enlarging/shrinking)
    Superimposition (combining schemas)

  OUTPUT: (identified_schemas, structural_mappings, transformations)
```

**Kinesthetic Origins of Abstract Thought:**

```
GROUNDING CHAIN:

  LEVEL 1: SENSORIMOTOR EXPERIENCE
    Example: Physically putting objects into containers

  LEVEL 2: IMAGE SCHEMA FORMATION
    Pattern extracted: CONTAINER schema
    (interior, boundary, exterior; things go in/out)

  LEVEL 3: METAPHORICAL EXTENSION
    CONTAINER schema applied to abstract domains:
    - Categories as containers ("in the category")
    - States as containers ("in love," "in trouble")
    - Events as containers ("in the meeting")
    - Visual fields as containers ("in sight")

  LEVEL 4: ABSTRACT REASONING
    Logical operations grounded in container logic:
    - Set membership (x in A)
    - Transitivity of containment (A in B, B in C -> A in C)
    - Exclusion (outside the category)
```

**Catalog of Primary Image Schemas with Examples:**

```
CONTAINER SCHEMA:
  Structure: [IN] <---- BOUNDARY ----> [OUT]
  Physical: Food in mouth, body in room, object in box
  Abstract: "in trouble," "in the group," "contain your anger"
  Logic: If X is in Y and Y is in Z, then X is in Z

PATH SCHEMA:
  Structure: SOURCE ---> PATH ---> DESTINATION
  Physical: Walking from home to work
  Abstract: "on track," "going nowhere," "life is a journey"
  Logic: To reach destination, must traverse path from source

FORCE SCHEMA:
  Structure: [AGENT] --FORCE--> [PATIENT] --> [EFFECT]
  Physical: Pushing, pulling, lifting, throwing
  Abstract: "pressure to conform," "social forces," "compelled"
  Logic: Stronger force overcomes weaker; forces have direction

BALANCE SCHEMA:
  Structure: [LEFT] <-- FULCRUM --> [RIGHT] = EQUILIBRIUM
  Physical: Standing upright, scales, seesaws
  Abstract: "balanced argument," "tip the scales," "unstable situation"
  Logic: Disturbing balance creates pressure toward restoration

UP-DOWN SCHEMA:
  Structure: UP (positive) <---> DOWN (negative)
  Physical: Upright healthy, lying down sick; pile higher = more
  Abstract: "high status," "feeling down," "things are looking up"
  Logic: More is up, good is up, control is up
```

---

### 5.2 Spatial Metaphors (80B)

**Definition:** Spatial metaphors are systematic mappings from spatial/physical source domains to abstract target domains, structured by image schemas.

**Conceptual Metaphor Theory (Lakoff & Johnson):**

\[
\text{ABSTRACT CONCEPT IS PHYSICAL DOMAIN}
\]

**Major Conceptual Metaphors:**

| Metaphor | Source Domain | Target Domain | Example Expressions |
|----------|---------------|---------------|---------------------|
| UNDERSTANDING IS SEEING | Visual perception | Comprehension | "I see what you mean," "clear idea" |
| ARGUMENTS ARE BUILDINGS | Construction | Argumentation | "solid foundation," "construct an argument" |
| TIME IS MONEY | Financial transactions | Time use | "spend time," "invest time," "waste time" |
| LIFE IS A JOURNEY | Physical travel | Life course | "at a crossroads," "gone astray" |
| IDEAS ARE OBJECTS | Physical manipulation | Thinking | "grasp an idea," "hold that thought" |
| MIND IS A CONTAINER | Containment | Mental states | "in mind," "full of ideas," "empty-headed" |
| GOOD IS UP | Vertical orientation | Evaluation | "high quality," "things are looking up" |
| KNOWING IS SEEING | Vision | Knowledge | "I see," "point of view," "blind to facts" |
| LOVE IS A JOURNEY | Travel | Romantic relationship | "long way to go," "at a crossroads" |
| ANGER IS HEATED FLUID IN CONTAINER | Thermodynamics | Emotion | "boiling mad," "blow off steam" |

**Systematic Metaphor Mapping:**

```
METAPHOR_MAPPING_ANALYSIS:
  INPUT: Conceptual metaphor M: TARGET IS SOURCE

  STEP 1: IDENTIFY SOURCE DOMAIN STRUCTURE
    Entities in source domain
    Relations in source domain
    Properties in source domain
    Scenarios/scripts in source domain

  STEP 2: IDENTIFY TARGET DOMAIN STRUCTURE
    Entities in target domain (may be less clear)
    Relations in target domain
    Properties in target domain
    Scenarios in target domain

  STEP 3: ESTABLISH CORRESPONDENCES
    Map source entities -> target entities
    Map source relations -> target relations
    Map source properties -> target properties

  STEP 4: IDENTIFY ENTAILMENTS
    What inferences carry over from source to target?
    Example: ARGUMENTS ARE BUILDINGS
      Building has foundation -> Argument has foundation
      Building can collapse -> Argument can collapse
      Foundation supports structure -> Premises support conclusion

  STEP 5: IDENTIFY LIMITATIONS (hiding)
    What aspects of source don't map?
    What aspects of target are hidden by metaphor?

  EXAMPLE: ARGUMENT IS WAR
    Maps: Attack, defend, win, lose, strategy
    Hides: Collaboration, joint truth-seeking, mutual understanding

  OUTPUT: (correspondences, entailments, limitations)
```

**Cultural Variation in Spatial Metaphors:**

| Dimension | Western (e.g., English) | Other Cultures |
|-----------|-------------------------|----------------|
| Time orientation | Future is ahead, past is behind | Aymara: Future is behind (unseen) |
| Vertical good/bad | Up is good | Generally consistent cross-culturally |
| Left/right valence | Right often positive | Variable (left sacred in some cultures) |
| Number line | Left to right | Right to left (Arabic), vertical (Chinese) |

---

### 5.3 Kinesthetic Analogies (80C)

**Definition:** Kinesthetic analogies leverage bodily experience and motor simulation to understand abstract concepts, with gesture serving as a cognitive tool.

**Gesture as Cognitive Tool:**

```
GESTURE_FUNCTIONS:

1. REPRESENTATIONAL FUNCTION
   Gesture depicts spatial relations, movements, shapes
   Example: Hands showing "rising trajectory" while explaining growth

2. COGNITIVE OFFLOADING
   Gesture externalizes cognitive processing
   Reduces working memory load
   Enables manipulation of imagined objects

3. LEXICAL ACCESS
   Gesture helps retrieve words (tip-of-tongue)
   Motor system activated in word finding

4. COMMUNICATION GROUNDING
   Gesture grounds abstract talk in shared space
   Creates mutual understanding

5. LEARNING ENHANCEMENT
   Producing appropriate gestures enhances learning
   Gestures can lead conceptual understanding
```

**Embodied Simulation:**

```
EMBODIED_SIMULATION_MECHANISM:

When understanding:
  "The cat climbed the tree"

SIMULATION PROCESS:
  1. Motor cortex partially activates climbing-related schemas
  2. Viewer mentally simulates climbing action
  3. Understanding involves vicarious motor experience
  4. Deeper simulation = better comprehension and memory

EVIDENCE:
  - Compatibility effects: responses faster when action matches sentence
  - Mirror neuron activation during action language
  - Motor impairment affects action verb processing
  - Action experience enhances language comprehension
```

**Motor Grounding of Abstract Concepts:**

```
ABSTRACT_CONCEPT_GROUNDING:

CONCEPT: Understanding
GROUNDING: Grasping, holding, manipulating
EXPRESSIONS: "I grasp the concept," "hold that thought," "handle the idea"
MOTOR BASE: Hand-object interaction schemas

CONCEPT: Control
GROUNDING: Physical manipulation, exerting force
EXPRESSIONS: "get a grip on," "tight control," "hands-on management"
MOTOR BASE: Skilled object manipulation

CONCEPT: Rejection
GROUNDING: Pushing away, removing
EXPRESSIONS: "push back," "throw out," "kick the idea"
MOTOR BASE: Defensive physical actions

CONCEPT: Agreement
GROUNDING: Moving together, alignment
EXPRESSIONS: "in step," "on the same page," "parallel thinking"
MOTOR BASE: Coordinated movement, joint action
```

**Decision Procedure: When to Use Embodied Approach:**

```
EMBODIED_APPROACH_DECISION:
  INPUT: Concept C to be taught, Learner profile L

  STEP 1: ASSESS CONCEPT ABSTRACTNESS
    Is C highly abstract (numbers, logic, time)?
    Does C have natural physical analogues?

  STEP 2: IDENTIFY EMBODIED RESOURCES
    Are there image schemas that structure C?
    Are there spatial metaphors that illuminate C?
    Can C be physically demonstrated or simulated?

  STEP 3: ASSESS LEARNER CHARACTERISTICS
    Kinesthetic learning preference?
    Motor experience relevant to C?
    Gesture use patterns?

  STEP 4: CHOOSE APPROACH
    IF C has clear embodied grounding AND L is kinesthetic:
      USE: Full embodied approach (gesture, movement, simulation)
    IF C has partial embodied grounding:
      USE: Hybrid approach (embodied scaffolding + abstraction)
    IF C is purely formal with no embodied resources:
      USE: Minimal embodied approach (abstract only)

  STEP 5: DESIGN EMBODIED ACTIVITIES
    Identify relevant gestures
    Design physical analogies
    Plan motor engagement activities
    Scaffold from concrete to abstract

  OUTPUT: (approach_type, embodied_resources, activity_design)
```

### 5.4 Decision Procedure: Embodied Cognition Router

```
EMBODIED_COGNITION_DECISION_PROCEDURE:
  INPUT: Cognitive or pedagogical task involving conceptual understanding

  STEP 1: IDENTIFY EMBODIED STRUCTURE (route to 80A)
    Scan for image schema involvement
    Identify primary schema(s) structuring the concept
    Note schema transformations and combinations

  STEP 2: ANALYZE METAPHORICAL MAPPINGS (route to 80B)
    Identify conceptual metaphors in play
    Trace source-to-target correspondences
    Note metaphor entailments and limitations

  STEP 3: ASSESS KINESTHETIC RESOURCES (route to 80C)
    Determine gesture potential
    Identify relevant motor simulations
    Consider embodied activity designs

  STEP 4: DESIGN EMBODIED INTERVENTION
    IF teaching:
      Incorporate relevant gestures in instruction
      Design physical analogies and manipulatives
      Use spatial language strategically
    IF analyzing:
      Identify embodied grounding of arguments
      Trace image-schematic structure
      Evaluate metaphorical framing

  STEP 5: MONITOR GROUNDING EFFECTIVENESS
    Are learners connecting to embodied experience?
    Are gestures being produced appropriately?
    Is transfer to abstract contexts occurring?

  OUTPUT:
    {
      image_schemas: [...],
      conceptual_metaphors: [...],
      kinesthetic_resources: [...],
      embodied_intervention_plan: {...},
      grounding_effectiveness: assessment
    }
```

---

## VI. WORKING MEMORY (Lambda 81)

Working memory is the cognitive system responsible for temporarily holding and manipulating information during complex cognitive tasks.

### 6.1 Capacity Constraints (81A)

**Historical Progression of Capacity Estimates:**

| Researcher | Era | Estimate | Basis |
|------------|-----|----------|-------|
| Miller | 1956 | 7 +/- 2 items | Short-term memory span |
| Baddeley | 1974 | Multiple components | Dual-task interference |
| Cowan | 2001 | 4 +/- 1 items | Pure capacity without rehearsal |
| Oberauer | 2002 | 1 focus + 3-4 accessible | Hierarchical access model |

**Baddeley's Working Memory Model:**

```
BADDELEY'S MULTICOMPONENT MODEL:

                     CENTRAL EXECUTIVE
                    (attention, coordination)
                           |
    +----------------------+----------------------+
    |                      |                      |
PHONOLOGICAL      EPISODIC BUFFER       VISUOSPATIAL
   LOOP           (integration)         SKETCHPAD
    |                      |                      |
Articulatory    Binds information      Visual cache
rehearsal       from multiple          (spatial/visual)
                sources + LTM          Spatial rehearsal
```

**Component Characteristics:**

| Component | Function | Capacity | Duration | Coding |
|-----------|----------|----------|----------|--------|
| Phonological Loop | Verbal/acoustic storage | ~2 sec speech | ~2 sec without rehearsal | Acoustic |
| Visuospatial Sketchpad | Visual/spatial storage | 3-4 objects | ~4 sec | Visual/spatial |
| Central Executive | Attention, coordination | 1 focus (+ switching) | N/A | Amodal |
| Episodic Buffer | Multimodal integration | 4 chunks | Bound by attention | Multimodal |

**Capacity Limits as Information-Theoretic Constraints:**

```
CAPACITY CONSTRAINT FORMALIZATION:

Working memory capacity (WMC) limits:
  - Number of distinct elements: ~4 items
  - Information content: ~4-7 bits per item (debate)
  - Temporal decay: ~2-18 seconds without rehearsal
  - Interference: Similarity between items degrades performance

INSTRUCTIONAL IMPLICATIONS:
  1. Maximum simultaneous elements: 4-5
  2. Chunk to reduce element count
  3. Sequence to avoid overload
  4. Reduce extraneous processing
```

**Implications for Instruction:**

```
WORKING_MEMORY_AWARE_INSTRUCTION:

PRINCIPLE 1: LIMIT SIMULTANEOUS ELEMENTS
  Present at most 4 new elements at once
  IF more needed: Sequence into phases
  Allow consolidation before adding more

PRINCIPLE 2: REDUCE COGNITIVE LOAD
  Eliminate extraneous information
  Integrate rather than split attention
  Use familiar schemas to chunk

PRINCIPLE 3: LEVERAGE MODALITIES
  Use verbal + visual together (dual-channel)
  Avoid redundancy (same info in both channels)
  Match modality to content type

PRINCIPLE 4: SUPPORT REHEARSAL
  Provide time for processing
  Encourage verbal rehearsal for verbal content
  Use spatial rehearsal for spatial content
```

---

### 6.2 Chunking (81B)

**Definition (Miller):** Chunking is the process of grouping individual elements into larger meaningful units, effectively increasing the amount of information that can be held in working memory.

\[
\text{Effective capacity} = \text{Chunk count} \times \text{Bits per chunk}
\]

**Chunking as Compression:**

```
CHUNKING_MECHANISM:

Without chunking:
  Elements: F, B, I, C, I, A, N, B, C
  Count: 9 elements (exceeds capacity)

With chunking:
  Chunks: [FBI], [CIA], [NBC]
  Count: 3 chunks (within capacity)
  Effective compression: 9:3 = 3:1

CHUNK FORMATION REQUIREMENTS:
  1. Pattern recognition: Elements form meaningful unit
  2. Prior knowledge: Chunking relies on existing schemas
  3. Association strength: Elements strongly connected
```

**Expert vs. Novice Chunk Sizes:**

| Domain | Novice | Expert | Expert Advantage |
|--------|--------|--------|------------------|
| Chess | 2-3 pieces | 5-7 pieces | 2.5x |
| Music | 3-4 notes | 10+ notes (phrase) | 3x |
| Programming | 1-2 lines | Functions/patterns | Variable |
| Medical diagnosis | Individual symptoms | Syndrome patterns | Variable |

**Hierarchical Chunking:**

```
HIERARCHICAL_CHUNKING:

LEVEL 0: Raw elements
  1, 7, 7, 6, 1, 4, 9, 2

LEVEL 1: Basic chunks
  [1776] [1492]

LEVEL 2: Higher-order chunks
  [[1776, 1492]] = "Discovery dates"

LEVEL 3: Schema integration
  "American history timeline" schema contains multiple level-2 chunks

BENEFIT: Recursive chunking enables massive information compression
         Limited only by schema availability, not raw WM capacity
```

**Formal: Chunk as Compressed Representation:**

\[
\text{Compression ratio} = \frac{|\text{raw elements}|}{|\text{chunks}|}
\]

\[
\text{Chunk quality} = \frac{\text{information preserved}}{\text{retrieval effort}}
\]

---

### 6.3 Interference and Load (81C)

**Types of Interference:**

| Type | Direction | Description | Example |
|------|-----------|-------------|---------|
| **Proactive** | Old -> New | Prior learning interferes with new | Old password blocks new password |
| **Retroactive** | New -> Old | New learning interferes with old | New phone number blocks old number |
| **Similarity-based** | Similar items | Similar items confuse each other | Similar vocabulary items |
| **Output interference** | During recall | Recalling some items impairs others | Serial recall position effects |

**Time-Based Decay vs. Interference Models:**

```
DEBATE: WHY DO WE FORGET IN WM?

DECAY MODEL:
  Memory trace fades with time
  Formula: strength(t) = strength(0) * exp(-t/tau)
  Prediction: Longer delays = worse performance

INTERFERENCE MODEL:
  Memory trace displaced by new processing
  Formula: strength(t) = strength(0) * (1 - interference_count * k)
  Prediction: More intervening items = worse performance

HYBRID VIEW:
  Both decay and interference contribute
  Decay sets baseline rate
  Interference accelerates forgetting
  Rehearsal counteracts both
```

**Task Switching Costs:**

```
SWITCH_COST_MODEL:

COMPONENTS OF SWITCH COST:
  1. Task-set reconfiguration
     Time to load new task rules
     ~200-500 ms

  2. Residual interference
     Old task set intrudes on new
     Persists even after preparation

  3. Restart cost
     First trial after switch is slow
     Independent of preparation time

MINIMIZING SWITCH COSTS:
  - Reduce task complexity
  - Increase preparation time
  - Use predictable switches
  - Practice task combinations
```

**Decision Procedure: Identify WM Bottleneck Type:**

```
WM_BOTTLENECK_DIAGNOSIS:
  INPUT: Learning situation with apparent WM failure

  STEP 1: CHECK CAPACITY OVERLOAD
    Count simultaneous elements required
    IF count > 4-5: CAPACITY OVERLOAD
    SOLUTION: Chunk, sequence, or simplify

  STEP 2: CHECK INTERFERENCE
    Are similar items being processed?
    Is old knowledge blocking new?
    IF YES: INTERFERENCE
    SOLUTION: Increase distinctiveness, spread practice

  STEP 3: CHECK DECAY
    Is there long delay without rehearsal?
    IF YES: DECAY
    SOLUTION: Reduce delays, enable rehearsal

  STEP 4: CHECK ATTENTION
    Is attention divided?
    Are there switch costs?
    IF YES: ATTENTION OVERLOAD
    SOLUTION: Reduce multitasking, simplify task

  STEP 5: CHECK PROCESSING COMPLEXITY
    Is integration or manipulation required?
    IF YES: CENTRAL EXECUTIVE OVERLOAD
    SOLUTION: Reduce complexity, provide scaffolds

  OUTPUT: (bottleneck_type, recommended_interventions)
```

### 6.4 Decision Procedure: Working Memory Router

```
WORKING_MEMORY_DECISION_PROCEDURE:
  INPUT: Cognitive task or learning situation

  STEP 1: ESTIMATE LOAD (route to 81A)
    Count distinct elements
    Assess intrinsic complexity
    Compare to capacity constraints

  STEP 2: IDENTIFY CHUNKING OPPORTUNITIES (route to 81B)
    What prior knowledge enables chunking?
    Can material be reorganized for chunking?
    What hierarchical structure exists?

  STEP 3: ANALYZE INTERFERENCE/LOAD SOURCES (route to 81C)
    Proactive interference from prior learning?
    Retroactive interference from new material?
    Task switching requirements?

  STEP 4: DESIGN WM-OPTIMAL PRESENTATION
    Limit simultaneous elements (4-5 max)
    Pre-teach chunks before complex material
    Sequence to minimize interference
    Provide processing time

  STEP 5: MONITOR FOR OVERLOAD SIGNS
    Forgetting during processing
    Errors on complex tasks
    Confusion about steps

  OUTPUT:
    {
      estimated_load: (elements, complexity),
      chunking_plan: [...],
      interference_risks: [...],
      sequencing_recommendations: [...],
      overload_indicators: [...],
      intervention_design: {...}
    }
```

---

## VII. LONG-TERM MEMORY (Lambda 82)

Long-term memory is the cognitive system for storing information over extended periods, from hours to a lifetime, with effectively unlimited capacity.

### 7.1 Encoding Strategies (82A)

**Levels of Processing (Craik & Lockhart):**

```
LEVELS_OF_PROCESSING_FRAMEWORK:

SHALLOW PROCESSING:
  - Structural/sensory features
  - Example: "Does the word contain the letter 'e'?"
  - Retention: Poor

INTERMEDIATE PROCESSING:
  - Phonological features
  - Example: "Does the word rhyme with 'train'?"
  - Retention: Moderate

DEEP PROCESSING:
  - Semantic features
  - Example: "Does the word fit in the sentence 'The _____ was tasty'?"
  - Retention: Excellent

PRINCIPLE: Deeper (more meaningful) processing -> better retention
```

**Elaborative Encoding:**

```
ELABORATIVE_ENCODING:

DEFINITION:
  Connecting new information to existing knowledge structures

MECHANISMS:
  1. SELF-REFERENCE: Relate to personal experience
     "How does this concept apply to my life?"

  2. ORGANIZATIONAL: Impose structure on material
     Categorize, outline, create hierarchies

  3. IMAGERY: Create visual representations
     Mental pictures, method of loci

  4. EXPLANATION: Generate causal/logical connections
     "Why does this make sense?"

  5. ANALOGY: Connect to similar known concepts
     "This is like..."

ENCODING QUALITY:
  quality = integration_depth * distinctiveness * retrieval_routes
```

**Generation Effect:**

```
GENERATION_EFFECT:

PRINCIPLE:
  Self-generated information is better remembered than passively received

EXAMPLES:
  - Solving a problem > reading the solution
  - Generating a word from a cue > reading the word
  - Creating examples > reading examples

MECHANISM:
  - Generation requires deeper processing
  - Creates more retrieval routes
  - Involves personal investment

INSTRUCTIONAL IMPLICATION:
  Have learners generate content whenever possible
  Avoid passive presentation of information
```

**Encoding Specificity Principle:**

```
ENCODING_SPECIFICITY:

PRINCIPLE:
  Memory is best when retrieval conditions match encoding conditions

COMPONENTS:
  - Context: Physical environment, emotional state, internal state
  - Cues: What was associated with the information at encoding

EXAMPLES:
  - Study underwater, test underwater: better performance
  - Same room for study and test: better performance
  - Same mood at encoding and retrieval: better performance

INSTRUCTIONAL IMPLICATION:
  - Study in conditions similar to performance conditions
  - OR: Study in varied conditions for flexible retrieval
```

---

### 7.2 Consolidation Cycles (82B)

**Synaptic vs. Systems Consolidation:**

| Type | Timescale | Mechanism | Location |
|------|-----------|-----------|----------|
| **Synaptic** | Minutes to hours | LTP, protein synthesis | Local synapses |
| **Systems** | Days to years | Hippocampal-neocortical transfer | Distributed circuits |

**Complementary Learning Systems:**

```
COMPLEMENTARY_LEARNING_SYSTEMS:

HIPPOCAMPUS (Fast Learning):
  - Rapid encoding of episodes
  - Sparse representations (pattern separation)
  - Context-specific, detailed
  - Temporary storage

NEOCORTEX (Slow Learning):
  - Gradual extraction of regularities
  - Distributed representations (overlap)
  - Generalized, schematic
  - Permanent storage

TRANSFER PROCESS:
  1. Hippocampus encodes experience rapidly
  2. During offline periods (sleep), hippocampus replays
  3. Replay drives gradual neocortical learning
  4. Over time, neocortex can retrieve without hippocampus
  5. Hippocampal trace may weaken or persist (debate)
```

**Sleep Stages and Memory Consolidation:**

| Sleep Stage | Memory Type | Process |
|-------------|-------------|---------|
| **SWS (N3)** | Declarative | Hippocampal replay, cortical integration |
| **REM** | Procedural, emotional | Motor consolidation, emotional processing |
| **N2 (spindles)** | Declarative | Thalamocortical transfer |

```
SLEEP_CONSOLIDATION_TIMELINE:

PRE-SLEEP:
  - Initial encoding (hippocampus-dependent)
  - Tagging for consolidation

EARLY NIGHT (SWS-rich):
  - Sharp-wave ripples in hippocampus
  - Replay of recent experiences
  - Slow oscillations coordinate transfer

LATE NIGHT (REM-rich):
  - Cortical reorganization
  - Schema integration
  - Emotional memory processing

POST-SLEEP:
  - Enhanced recall
  - Reduced interference
  - Insight/problem-solving gains
```

**Reconsolidation:**

```
RECONSOLIDATION:

PRINCIPLE:
  Retrieving a memory makes it temporarily labile again
  Memory can be modified during reconsolidation window

PROCESS:
  1. Memory retrieved (reactivation)
  2. Memory enters labile state (~6 hours)
  3. Memory is re-stabilized (reconsolidation)
  4. Memory may be updated during labile period

IMPLICATIONS:
  - Memories are not fixed; retrieval opens modification window
  - New information during reconsolidation can alter memory
  - Potential for therapeutic interventions (trauma, addiction)
  - Potential for memory distortion (misinformation)
```

---

### 7.3 Retrieval Strength vs. Storage Strength (82C)

**Bjork's New Theory of Disuse:**

```
BJORK'S TWO-STRENGTH MODEL:

STORAGE STRENGTH (SS):
  - How well-learned something is
  - How deeply encoded
  - Cannot decrease (only increase)
  - Reflects total learning history

RETRIEVAL STRENGTH (RS):
  - How accessible the memory is NOW
  - Current activation level
  - CAN decrease (disuse, interference)
  - Reflects recency, context match

KEY INSIGHT:
  SS and RS are independent
  High SS + Low RS = "Forgotten" but well-learned
  Low SS + High RS = Easily recalled but fragile
```

**Desirable Difficulties:**

```
DESIRABLE_DIFFICULTIES:

PRINCIPLE:
  Conditions that make learning harder in the short-term
  often enhance long-term retention and transfer

EXAMPLES:
  1. SPACING (vs. massing)
     Harder in the moment, better retention

  2. INTERLEAVING (vs. blocking)
     Harder during practice, better discrimination

  3. GENERATION (vs. reading)
     More effortful, better encoding

  4. REDUCED FEEDBACK
     Harder to judge, better learning

  5. VARIED PRACTICE
     Less fluent, more flexible

MECHANISM:
  Difficulty lowers RS temporarily
  Successful retrieval despite low RS -> large SS boost
  Formula: delta_SS proportional to (1/RS) when retrieval succeeds
```

**The Forgetting-Learning Paradox:**

```
FORGETTING_LEARNING_RELATIONSHIP:

PARADOX:
  Greater forgetting -> Greater learning (when followed by retrieval)

EXPLANATION:
  When RS is low (partially forgotten):
  - Retrieval is effortful
  - Successful retrieval provides strong learning signal
  - SS increases more than if RS were high

  When RS is high (easily retrieved):
  - Retrieval is easy
  - Little learning signal
  - SS increases minimally

IMPLICATION:
  Optimal learning involves controlled forgetting + retrieval
  Study -> Delay -> Test -> Repeat
  Not: Study -> Test -> Study -> Test (no forgetting)
```

### 7.4 Decision Procedure: Long-Term Memory Router

```
LONG_TERM_MEMORY_DECISION_PROCEDURE:
  INPUT: Learning or retention task

  STEP 1: OPTIMIZE ENCODING (route to 82A)
    Ensure deep, semantic processing
    Incorporate elaboration strategies
    Leverage generation effect
    Consider encoding specificity

  STEP 2: SUPPORT CONSOLIDATION (route to 82B)
    Allow time for consolidation
    Recommend sleep after learning
    Avoid interference during consolidation window
    Consider reconsolidation for updating

  STEP 3: MANAGE RETRIEVAL-STORAGE DYNAMICS (route to 82C)
    Design for desirable difficulties
    Schedule spaced practice
    Allow partial forgetting before retrieval
    Build storage strength through effortful retrieval

  STEP 4: DESIGN RETENTION SCHEDULE
    Based on target retention interval
    Incorporate expanding spacing
    Balance SS building with RS maintenance

  OUTPUT:
    {
      encoding_strategy: {...},
      consolidation_support: {...},
      retrieval_schedule: [...],
      difficulty_calibration: {...},
      predicted_retention: estimate
    }
```

---

## VIII. RETRIEVAL PRACTICE (Lambda 83)

Retrieval practice is the learning strategy of deliberately recalling information from memory, which strengthens retention more than re-studying.

### 8.1 Spaced Repetition (83A)

**Ebbinghaus Forgetting Curve:**

\[
R(t) = R_0 \cdot e^{-t/S}
\]

where:
- \(R(t)\) = retention at time \(t\)
- \(R_0\) = initial retention (typically 1.0)
- \(S\) = stability (higher = slower forgetting)
- \(t\) = time since last review

**Spacing Effect:**

```
SPACING_EFFECT:

PRINCIPLE:
  Distributed practice > massed practice for retention

EXAMPLE:
  Option A: Study 1 hour, then test (massed)
  Option B: Study 20 min, wait 2 days, study 20 min, wait 2 days, study 20 min, test

  Result: Option B (spaced) shows much better retention

MECHANISMS:
  1. Forgetting between sessions creates desirable difficulty
  2. Re-encoding in different contexts creates varied retrieval routes
  3. Spacing allows consolidation between sessions
```

**Optimal Spacing Algorithms:**

| Algorithm | Description | Formula |
|-----------|-------------|---------|
| **Leitner** | Box system, move up on correct, down on wrong | interval = base * (box_number - 1) |
| **SM-2** | Pimsleur-based, EaseFactor adjusted | interval = prior_interval * EF |
| **FSRS** | ML-based, individual parameters | stability = f(difficulty, repetitions, lapses) |

```
SM-2_ALGORITHM:
  INPUT: Item I, current EaseFactor EF, current interval INT, grade G

  STEP 1: UPDATE EASEFACTOR
    EF_new = EF + (0.1 - (5 - G) * (0.08 + (5 - G) * 0.02))
    EF_new = max(1.3, EF_new)

  STEP 2: COMPUTE NEW INTERVAL
    IF G < 3:
      Reset: INT = 1 day
    ELSE:
      INT = INT * EF_new

  STEP 3: SCHEDULE NEXT REVIEW
    next_review = now + INT

  OUTPUT: (next_review, EF_new, INT)
```

**Formal Spacing Function and Retention Prediction:**

```
OPTIMAL_SPACING_MODEL:

For item with stability S:
  Optimal interval = S * ln(1 / target_retention)

Example:
  S = 10 days, target_retention = 0.9
  Optimal interval = 10 * ln(1/0.9) = 10 * 0.105 = 1.05 days

  S = 10 days, target_retention = 0.7
  Optimal interval = 10 * ln(1/0.7) = 10 * 0.357 = 3.57 days

RETENTION PREDICTION:
  P(recall at time t) = exp(-t / S)

  With retrieval at time t:
    S_new = S * (1 + d * t / S)^c
    where d = difficulty factor, c = consolidation factor
```

---

### 8.2 Retrieval Cues (83B)

**Encoding Specificity Principle (Tulving):**

```
ENCODING_SPECIFICITY:

PRINCIPLE:
  Retrieval success depends on overlap between encoding context and retrieval cues

FORMULA:
  P(retrieval) = f(match(encoding_context, retrieval_cue))

IMPLICATION:
  - Best retrieval: Cue matches what was encoded
  - Cue overload: Cue associated with too many items weakens each
  - Novel cues: May fail even if target is well-encoded
```

**Context-Dependent Memory:**

| Context Type | Effect | Example |
|--------------|--------|---------|
| Physical environment | Same room advantage | Study and test in same classroom |
| Internal state | State-dependent learning | Same caffeine level, mood |
| Mental context | Reinstatement aids recall | "Mentally return to study context" |
| Language context | Better recall in encoding language | Bilingual memory effects |

**Cue Overload:**

```
CUE_OVERLOAD:

PRINCIPLE:
  A cue associated with many items is less effective for any single item

FORMULA:
  P(retrieve A given cue C) = strength(A, C) / sum(strength(X, C) for all X)

IMPLICATION:
  - Distinctive cues work better (fewer associations)
  - Adding associations weakens existing associations (fan effect)
  - Too-general cues retrieve too much

REMEDY:
  - Use specific, distinctive cues
  - Create unique associations
  - Avoid overloading single cue with too many items
```

**Elaborative Interrogation and Self-Explanation:**

```
ELABORATIVE_INTERROGATION:

TECHNIQUE:
  Ask "why" and "how" questions during study
  Generate explanations connecting new to known

EXAMPLE:
  Fact: "The capital of Australia is Canberra"
  Elaboration: "Why might that be? Neither Sydney nor Melbourne to avoid rivalry..."

EFFECT:
  - Creates additional retrieval routes
  - Deepens encoding
  - Builds causal understanding

SELF-EXPLANATION:

TECHNIQUE:
  Explain the material to yourself as you study
  Verbalize reasoning, fill in gaps

PROCESS:
  1. Read/observe segment
  2. Pause and explain in own words
  3. Identify gaps in understanding
  4. Seek clarification
  5. Re-explain with gaps filled

EFFECT:
  - Reveals comprehension failures
  - Integrates with prior knowledge
  - Generates elaborative connections
```

---

### 8.3 Interleaving (83C)

**Interleaved vs. Blocked Practice:**

| Practice Type | Structure | Short-term Performance | Long-term Retention | Transfer |
|---------------|-----------|----------------------|---------------------|----------|
| **Blocked** | AAABBBCCC | High (easier during practice) | Lower | Lower |
| **Interleaved** | ABCABCABC | Lower (harder during practice) | Higher | Higher |

**Discrimination Hypothesis:**

```
DISCRIMINATION_HYPOTHESIS:

PRINCIPLE:
  Interleaving forces learners to discriminate between categories/types

BLOCKED PRACTICE:
  - Within block, learner can apply same strategy
  - No need to notice what makes each type unique
  - Strategy selection not practiced

INTERLEAVED PRACTICE:
  - Each trial, learner must identify type
  - Must notice distinguishing features
  - Strategy selection is practiced

EFFECT:
  - Better ability to identify correct category
  - Better selection of appropriate strategy
  - More flexible, discriminative knowledge
```

**When Interleaving Helps vs. Hurts:**

```
INTERLEAVING_DECISION:

INTERLEAVING HELPS WHEN:
  - Task involves discriminating between similar categories
  - Multiple strategies must be selected
  - Transfer to novel problems is important
  - Learner has basic competence with individual types

INTERLEAVING MAY HURT WHEN:
  - Learner is novice (hasn't mastered basics)
  - Categories are very dissimilar (discrimination not needed)
  - Task is purely procedural with no selection
  - Practice time is very limited

HYBRID APPROACH:
  1. Initial blocked practice: build basic competence
  2. Transition to interleaved: build discrimination
  3. Final mixed practice: prepare for transfer
```

**Decision Procedure: Interleave or Block?**

```
INTERLEAVE_BLOCK_DECISION:
  INPUT: Learning task, learner skill level, learning goals

  STEP 1: ASSESS LEARNER LEVEL
    IF novice (error rate > 40% on single type):
      RECOMMEND: Blocked practice first
    IF intermediate (error rate < 40%):
      RECOMMEND: Transition to interleaving
    IF advanced:
      RECOMMEND: Full interleaving

  STEP 2: ASSESS TASK CHARACTERISTICS
    Similar categories requiring discrimination?
      YES -> Interleaving valuable
    Multiple strategies to select among?
      YES -> Interleaving valuable
    Transfer to novel contexts important?
      YES -> Interleaving valuable

  STEP 3: DESIGN SCHEDULE
    IF blocked recommended:
      Practice Type A until 80% mastery
      Then practice Type B until 80% mastery
      Then mix
    IF interleaved recommended:
      Ensure each type appears in varied sequence
      Avoid predictable patterns
      Include review of all types in each session

  OUTPUT: (practice_type, schedule_design, rationale)
```

### 8.4 Decision Procedure: Retrieval Practice Router

```
RETRIEVAL_PRACTICE_DECISION_PROCEDURE:
  INPUT: Learning task requiring retention

  STEP 1: DESIGN SPACED SCHEDULE (route to 83A)
    Estimate initial stability
    Set target retention
    Calculate spacing intervals
    Select or design algorithm

  STEP 2: CRAFT RETRIEVAL CUES (route to 83B)
    Align cues with encoding context
    Ensure cue specificity (avoid overload)
    Build multiple retrieval routes
    Incorporate elaborative interrogation

  STEP 3: DETERMINE PRACTICE STRUCTURE (route to 83C)
    Assess similarity among items
    Assess learner skill level
    Choose blocked/interleaved/hybrid
    Design practice sequence

  STEP 4: IMPLEMENT AND MONITOR
    Begin practice regimen
    Track success rates
    Adjust spacing based on performance
    Modify interleaving ratio as skill develops

  OUTPUT:
    {
      spacing_schedule: [...],
      retrieval_cues: [...],
      practice_structure: (blocked | interleaved | hybrid),
      sequence_design: [...],
      monitoring_criteria: [...],
      adaptation_rules: {...}
    }
```

---

## IX. DUAL CODING (Lambda 84)

Dual coding theory posits that cognition involves two separate systems for processing verbal and visual information, and that engaging both systems enhances learning and retention.

### 9.1 Verbal Representations (84A)

**Paivio's Logogens:**

```
LOGOGEN SYSTEM:

DEFINITION:
  Logogens are units in the verbal system specialized for language processing

CHARACTERISTICS:
  - Sequential processing: words in order
  - Propositional encoding: subject-predicate-object structures
  - Arbitrary symbols: no resemblance between word and meaning
  - Abstract concept support: can encode non-imageable ideas

ACTIVATION:
  - Words (written/spoken) activate logogens
  - Reading/hearing "cat" activates CAT logogen
  - Logogen connects to semantic network
  - Can activate corresponding imagen (visual representation)
```

**Propositional Encoding:**

```
PROPOSITIONAL_REPRESENTATION:

STRUCTURE:
  PREDICATE(ARGUMENT_1, ARGUMENT_2, ...)

EXAMPLES:
  "The cat sat on the mat"
    -> ON(CAT, MAT)
    -> SAT(CAT)

  "If it rains, the picnic is cancelled"
    -> IMPLIES(RAIN, CANCELLED(PICNIC))

PROPERTIES:
  - Amodal (not tied to visual/verbal surface form)
  - Explicit relations
  - Compositional (complex from simple)
  - Supports logical inference
```

**Verbal Sequential Processing:**

```
SEQUENTIAL_PROCESSING:

CHARACTERISTICS:
  - Information processed in linear order
  - Temporal sequence preserved
  - Natural for narratives, procedures, arguments

STRENGTHS:
  - Complex logical relations
  - Abstract concepts without visual form
  - Precise definitional content
  - Sequential procedures

LIMITATIONS:
  - Slower than parallel visual processing
  - Serial bottleneck for complex structures
  - Harder to represent spatial relations
```

---

### 9.2 Visual Representations (84B)

**Paivio's Imagens:**

```
IMAGEN SYSTEM:

DEFINITION:
  Imagens are units in the visual system for nonverbal, imagery-based cognition

CHARACTERISTICS:
  - Parallel processing: whole scene at once
  - Analog encoding: preserves spatial/metric properties
  - Iconic representation: resembles what it represents
  - Concrete concept support: best for imageable things

ACTIVATION:
  - Pictures, scenes, objects activate imagens
  - Mental imagery can activate imagens internally
  - Imagens connect to semantic network
  - Can activate corresponding logogen
```

**Spatial, Holistic, Parallel Processing:**

```
VISUAL_PROCESSING_CHARACTERISTICS:

SPATIAL:
  - Preserves spatial relations
  - Encodes "where" and "how arranged"
  - Metric information retained (size, distance)

HOLISTIC:
  - Processes whole patterns
  - Gestalt principles apply
  - Pattern recognition fast

PARALLEL:
  - Multiple features processed simultaneously
  - High bandwidth
  - Rapid for comparison tasks
```

**Visual Imagery Benefits (Concreteness Effect):**

```
CONCRETENESS_EFFECT:

PRINCIPLE:
  Concrete, imageable words are better remembered than abstract words

EVIDENCE:
  - Recall: Concrete > Abstract by ~2:1
  - Recognition: Concrete > Abstract
  - Learning paired associates: Concrete pairs easier

EXPLANATION (Dual Coding):
  Concrete word -> Logogen + Imagen (two codes)
  Abstract word -> Logogen only (one code)
  Two codes > one code for retrieval routes
```

**Limitations of Visual Representations:**

```
VISUAL_LIMITATIONS:

COMPLEX ABSTRACT RELATIONS:
  Hard to image "justice" or "democracy" directly
  Metaphorical images may help but are indirect

LINEAR STRUCTURE:
  Verbal sequence (first, then, next) harder in imagery
  Images show simultaneous state, not temporal order

PRECISION:
  Verbal definitions more precise
  Images can be vague or ambiguous

INTEGRATION:
  Multiple images harder to integrate than sentences
```

---

### 9.3 Integration for Robust Recall (84C)

**Referential Connections:**

```
REFERENTIAL_CONNECTIONS:

DEFINITION:
  Links between verbal and visual systems

MECHANISM:
  Word "cat" activates CAT logogen
  CAT logogen has referential link to CAT imagen
  Both systems active -> dual retrieval routes

BUILDING REFERENTIAL CONNECTIONS:
  1. Present word and image together
  2. Have learner generate image for word
  3. Have learner name/describe image
  4. Practice alternating between modalities
```

**Mayer's Multimedia Learning Principles:**

| Principle | Description | Application |
|-----------|-------------|-------------|
| **Multimedia** | Words + pictures > words alone | Use graphics with text |
| **Spatial Contiguity** | Nearby > far apart | Place text near relevant graphic |
| **Temporal Contiguity** | Simultaneous > sequential | Present narration with animation |
| **Coherence** | Exclude extraneous material | Remove decorative graphics |
| **Modality** | Narration + graphics > text + graphics | Use spoken words with visuals |
| **Redundancy** | Narration + graphics > narration + text + graphics | Don't duplicate narration as on-screen text |
| **Segmenting** | Learner-paced segments > continuous | Break into chunks with pauses |
| **Pre-training** | Know key concepts first | Teach components before combined |
| **Personalization** | Conversational > formal | Use "you" and conversational style |

```
MAYER'S COGNITIVE THEORY OF MULTIMEDIA LEARNING:

CHANNELS:
  Auditory/Verbal -> Verbal Working Memory -> Verbal Model
  Visual/Pictorial -> Visual Working Memory -> Pictorial Model

PROCESSES:
  1. SELECTING: Attend to relevant words/images
  2. ORGANIZING: Build verbal and pictorial models
  3. INTEGRATING: Connect models to each other and prior knowledge

DESIGN PRINCIPLE:
  Support all three processes
  Don't overload either channel
  Facilitate integration between channels
```

**Decision Procedure: When to Use Dual Coding:**

```
DUAL_CODING_DECISION:
  INPUT: Content to be learned, learner characteristics

  STEP 1: ASSESS IMAGEABILITY
    Is content concrete and imageable?
      High imageability: Dual coding highly effective
      Low imageability: May need metaphorical images or verbal focus

  STEP 2: ASSESS RELATIONAL STRUCTURE
    Are spatial relations important?
      YES: Visual representation essential
    Are logical/temporal relations important?
      YES: Verbal representation essential

  STEP 3: CHECK FOR INTEGRATION OPPORTUNITY
    Can verbal and visual be meaningfully connected?
      YES: Design for referential connections
      NO: May be better to use single modality well

  STEP 4: APPLY MAYER'S PRINCIPLES
    Contiguity: Place related elements together
    Coherence: Remove extraneous elements
    Modality: Match channel to content type
    Segmenting: Break into learner-paced chunks

  OUTPUT: (representation_type, design_principles, integration_strategy)
```

### 9.4 Decision Procedure: Dual Coding Router

```
DUAL_CODING_DECISION_PROCEDURE:
  INPUT: Learning content and presentation context

  STEP 1: ANALYZE VERBAL REQUIREMENTS (route to 84A)
    Identify abstract concepts requiring verbal encoding
    Note logical and sequential structures
    Assess propositional complexity

  STEP 2: ANALYZE VISUAL REQUIREMENTS (route to 84B)
    Identify imageable content
    Note spatial relationships
    Assess visual complexity

  STEP 3: DESIGN INTEGRATION (route to 84C)
    Establish referential connections
    Apply multimedia principles
    Balance channel load

  STEP 4: PROTOTYPE AND TEST
    Create dual-coded materials
    Assess comprehension and retention
    Refine based on feedback

  OUTPUT:
    {
      verbal_components: [...],
      visual_components: [...],
      referential_connections: [...],
      multimedia_design: {...},
      channel_load_balance: assessment,
      integration_quality: rating
    }
```

---

## X. COGNITIVE LOAD (Lambda 85)

Cognitive load theory describes how instructional design affects the mental effort required for learning, with implications for optimizing instruction.

### 10.1 Intrinsic Load (85A)

**Definition:** Intrinsic cognitive load is the inherent complexity of the material being learned, determined by element interactivity.

**Element Interactivity:**

```
ELEMENT_INTERACTIVITY:

DEFINITION:
  Number of elements that must be processed simultaneously in working memory

LOW INTERACTIVITY:
  Elements can be learned independently
  Example: Vocabulary words (each word separate)
  Load: Low intrinsic load

HIGH INTERACTIVITY:
  Elements must be related to be understood
  Example: Solving an equation (all terms interact)
  Load: High intrinsic load

FORMULA:
  Intrinsic load proportional to number of interacting elements
  If n elements with i interactions: load ~ n + i
```

**Cannot Be Reduced Without Changing the Task:**

```
INTRINSIC_LOAD_CONSTRAINTS:

PRINCIPLE:
  Intrinsic load is inherent to the learning goal
  Cannot be reduced without changing what is learned

OPTIONS:
  1. SEQUENCE: Present elements progressively
     Build from low-interactivity to high-interactivity

  2. SIMPLIFY INITIALLY: Use simpler versions first
     Full complexity introduced later

  3. PRE-TRAIN: Learn components before integration
     Reduces interactive elements during main task

  4. ACCEPT: Some material is inherently complex
     Support with scaffolds, worked examples
```

**Sequencing to Manage Intrinsic Load:**

```
INTRINSIC_LOAD_SEQUENCING:

SIMPLE-TO-COMPLEX:
  Start with cases having fewer interacting elements
  Gradually introduce more complexity

PART-WHOLE:
  Teach component skills separately
  Then combine into integrated whole

SCAFFOLDED:
  Provide support that reduces element count
  Gradually withdraw support (fading)

WORKED-TO-PRACTICE:
  Show worked examples (low load)
  Transition to practice problems (higher load)
```

**Measurement Approaches:**

```
INTRINSIC_LOAD_ESTIMATION:

TASK ANALYSIS:
  1. Identify all elements in the learning objective
  2. Map dependencies between elements
  3. Count maximum simultaneous elements

EMPIRICAL:
  1. Measure performance at different complexity levels
  2. Identify ceiling effects (load too high)
  3. Use secondary task to assess remaining capacity

SUBJECTIVE:
  1. Learner ratings of difficulty
  2. Mental effort scales
  3. Frustration indicators
```

---

### 10.2 Extraneous Load Reduction (85B)

**Definition:** Extraneous cognitive load is mental effort wasted on poor instructional design, not contributing to learning.

**Common Extraneous Load Sources:**

| Effect | Cause | Remedy |
|--------|-------|--------|
| **Split Attention** | Related info separated in space/time | Integrate, contiguity |
| **Redundancy** | Same info in multiple forms unnecessarily | Eliminate redundant form |
| **Modality** | Using one channel when two would help | Add complementary channel |
| **Seductive Details** | Interesting but irrelevant additions | Remove extraneous content |
| **Coherence violation** | Unrelated music, graphics, animations | Eliminate non-essential extras |

**Signaling and Segmenting:**

```
SIGNALING:
  Use cues to direct attention to essential information
  Examples: Arrows, highlights, headings, bold text
  Effect: Reduces search, guides processing

SEGMENTING:
  Break continuous presentation into learner-paced segments
  Allow processing time between segments
  Effect: Prevents overload from continuous stream
```

**Weeding (Coherence Principle):**

```
WEEDING_PROCEDURE:

STEP 1: LIST ALL ELEMENTS
  Graphics, text, audio, animations, interactions

STEP 2: CLASSIFY EACH ELEMENT
  Essential: Directly supports learning objective
  Helpful: Supports but not critical
  Decorative: Adds interest but not learning
  Distracting: Could impair learning

STEP 3: REMOVE OR MINIMIZE
  Decorative: Remove unless motivational value critical
  Distracting: Remove entirely
  Helpful: Keep if not overloading
  Essential: Optimize presentation
```

**Common Violations in Instructional Materials:**

```
EXTRANEOUS_LOAD_VIOLATIONS:

1. SPLIT ATTENTION
   Violation: Diagram on page 1, explanation on page 2
   Fix: Integrate text into diagram

2. REDUNDANCY
   Violation: Narrator reads on-screen text verbatim
   Fix: Use narration OR text, not both

3. SEDUCTIVE DETAILS
   Violation: Fun anecdote unrelated to learning objective
   Fix: Remove or clearly separate

4. EXCESSIVE INTERACTIVITY
   Violation: Complex navigation required to access content
   Fix: Simplify interface

5. DECORATIVE GRAPHICS
   Violation: Clipart that doesn't inform
   Fix: Remove or replace with informative graphics
```

---

### 10.3 Germane Load Optimization (85C)

**Definition:** Germane cognitive load is mental effort directed toward schema construction and automation, contributing to learning.

**Load That Contributes to Schema Formation:**

```
GERMANE_LOAD_ACTIVITIES:

SCHEMA CONSTRUCTION:
  - Comparing examples to extract common pattern
  - Explaining why a solution works
  - Generating self-explanations

AUTOMATION:
  - Practicing to build fluency
  - Repeated retrieval to strengthen schemas
  - Varied practice for flexible application

KEY INSIGHT:
  Goal is not to minimize ALL load
  Goal is to minimize EXTRANEOUS load to free capacity for GERMANE processing
```

**Variability Effect:**

```
VARIABILITY_EFFECT:

PRINCIPLE:
  Varied examples lead to more flexible, transferable schemas

MECHANISM:
  Variable practice -> extract invariant structure
  Surface features vary, deep structure constant
  Learner induced to focus on deep structure

IMPLEMENTATION:
  - Vary surface features (numbers, names, context)
  - Keep structural features constant
  - Explicitly compare examples

CAUTION:
  Variability increases load
  Only use when extraneous load is low and intrinsic is manageable
```

**Self-Explanation Effect:**

```
SELF_EXPLANATION_EFFECT:

PRINCIPLE:
  Prompting learners to explain material to themselves enhances learning

MECHANISM:
  - Reveals comprehension gaps
  - Forces integration with prior knowledge
  - Generates elaborations that support retrieval

PROMPTS:
  "Why does this step follow from the previous one?"
  "How is this example similar to the last one?"
  "What principle is being applied here?"

CAUTION:
  Self-explanation is effortful
  Works best when learner has some prior knowledge
```

**Worked Example to Problem Pair Transitions:**

```
FADING_WORKED_EXAMPLES:

SEQUENCE:
  1. Complete worked example (full solution provided)
  2. Completion problem (partial solution, fill in rest)
  3. Practice problem (no solution provided)

RATIONALE:
  - Worked examples reduce extraneous search
  - Completion problems transition responsibility
  - Practice problems build independence

TIMING:
  Fade as learner gains schema
  Too early: overload
  Too late: boredom, lack of challenge

EXPERTISE REVERSAL:
  As expertise grows, worked examples become redundant
  Shift to practice problems for advanced learners
```

**Decision Procedure: Classify Load Type and Intervene:**

```
LOAD_CLASSIFICATION_AND_INTERVENTION:
  INPUT: Learning situation with suspected cognitive load issues

  STEP 1: IDENTIFY SYMPTOMS
    Symptom: Confusion, forgetting steps -> likely capacity overload
    Symptom: Distraction, off-task behavior -> likely extraneous load
    Symptom: Shallow processing, no transfer -> likely insufficient germane

  STEP 2: ANALYZE SOURCES
    INTRINSIC sources:
      Is material inherently complex?
      Are many elements interacting?

    EXTRANEOUS sources:
      Is attention split?
      Is there redundancy?
      Are there seductive details?

    GERMANE opportunities:
      Are learners explaining to selves?
      Is practice varied?
      Are schemas being constructed?

  STEP 3: INTERVENE
    IF intrinsic too high:
      Sequence, pre-train, simplify initially

    IF extraneous too high:
      Integrate, remove redundancy, weed

    IF germane too low:
      Add self-explanation, vary examples, compare

  STEP 4: REBALANCE
    Goal: Minimize extraneous, manage intrinsic, maximize germane
    Total load should not exceed capacity

  OUTPUT: (load_diagnosis, intervention_plan)
```

### 10.4 Decision Procedure: Cognitive Load Router

```
COGNITIVE_LOAD_DECISION_PROCEDURE:
  INPUT: Instructional design or learning situation

  STEP 1: ESTIMATE INTRINSIC LOAD (route to 85A)
    Count interacting elements
    Assess inherent complexity
    Plan sequencing strategy

  STEP 2: IDENTIFY EXTRANEOUS LOAD SOURCES (route to 85B)
    Check for split attention
    Check for redundancy
    Check for seductive details
    Apply weeding procedure

  STEP 3: OPTIMIZE GERMANE LOAD (route to 85C)
    Incorporate self-explanation
    Design varied practice
    Plan worked-to-practice transition

  STEP 4: VERIFY TOTAL LOAD
    Estimate: intrinsic + extraneous + germane <= capacity
    IF exceeds: Reduce extraneous first, then manage intrinsic
    IF room remains: Add germane activities

  OUTPUT:
    {
      intrinsic_load: estimate,
      extraneous_sources: [...],
      extraneous_reduction_plan: {...},
      germane_activities: [...],
      total_load_estimate: value,
      capacity_margin: value,
      design_recommendations: [...]
    }
```

---

## XI. CROSS-KERNEL COMPOSITION

### 11.1 Blending + Analogy (Lambda 76 + Lambda 77)

```
COMPOSITION: Lambda_blend + Lambda_analogy

Both involve cross-domain mapping, but differ in product:
  Analogy: Maps structure to understand target via base
  Blending: Creates new space with emergent structure

INTEGRATION:
  Analogy provides the mapping (77A, 77B)
  Blending runs the mapping to create emergent content (76C)

EXAMPLE: "Computer virus"
  Analogy maps: virus -> malware, infection -> spreading, etc.
  Blend creates: new entity with properties from both domains
  Emergent: Concepts like "vaccine," "mutation" in digital domain
```

### 11.2 Schema + Memory (Lambda 78 + Lambda 82)

```
COMPOSITION: Lambda_schema + Lambda_ltm

Schema induction (78) feeds into long-term memory (82):
  Prototypes (78A) become stored knowledge structures
  Abstraction (78B) reduces memory load
  Consolidation (78C) integrates schemas into LTM (82B)

INTEGRATION:
  Encoding strategies (82A) build richer schemas
  Schema consolidation (78C) IS LTM consolidation (82B)
  Retrieval strength (82C) applies to schema access
```

### 11.3 WM + Cognitive Load (Lambda 81 + Lambda 85)

```
COMPOSITION: Lambda_wm + Lambda_cogload

Working memory constraints (81) directly motivate cognitive load theory (85):
  Capacity limits (81A) set ceiling for total load
  Chunking (81B) is a strategy for managing intrinsic load
  Interference (81C) is one source of extraneous load

INTEGRATION:
  Cognitive load types (85) map to WM components
  Intrinsic load ~ central executive demand
  Extraneous load ~ wasted WM resources
  Germane load ~ productive WM use for learning
```

### 11.4 Retrieval Practice + Dual Coding (Lambda 83 + Lambda 84)

```
COMPOSITION: Lambda_retrieval + Lambda_dualcode

Retrieval practice (83) is enhanced by dual coding (84):
  Spaced repetition (83A) can use dual-coded materials
  Retrieval cues (83B) can be verbal or visual
  Dual coding creates multiple retrieval routes

INTEGRATION:
  Design retrieval cues in both modalities
  Interleave verbal and visual retrieval
  Use dual-coded flashcards for spaced practice
```

### 11.5 Conceptual Change + Embodied (Lambda 79 + Lambda 80)

```
COMPOSITION: Lambda_conceptchange + Lambda_embodied

Conceptual change (79) often requires embodied re-grounding (80):
  Old model may be grounded in misleading image schemas
  New model requires new embodied intuitions
  Bridge concepts often use new metaphors

INTEGRATION:
  Identify image schemas underlying misconceptions
  Provide new embodied experiences for new model
  Use gesture and simulation to support new understanding
```

---

## XII. WORKED EXAMPLES

### Example A: Teaching the Concept of "Recursion"

**Blending (Lambda 76):**
- Input 1: Matryoshka dolls (physical nesting)
- Input 2: Mathematical self-reference
- Blend: "A function that contains itself"
- Emergent: Base case as "smallest doll," stack unwinding

**Schema Induction (Lambda 78):**
- Exemplars: factorial, Fibonacci, tree traversal
- Prototype: function that calls itself with simpler input
- Abstract features: base case, recursive call, progress toward base

**Cognitive Load (Lambda 85):**
- High intrinsic: self-reference is counter-intuitive
- Reduce extraneous: use visualizations, step-by-step traces
- Increase germane: compare examples, trace execution

### Example B: Correcting the Misconception "Heavier Objects Fall Faster"

**Cognitive Conflict (Lambda 79A):**
- Present Galileo's thought experiment
- Show video of hammer and feather on moon
- Measure degree of conflict with prediction

**Model Replacement (Lambda 79B):**
- Chi's ontological shift: objects as "pushers of air"
- Bridge concept: "Air resistance, not weight, causes difference"
- Posner conditions: dissatisfaction (video), intelligibility (air resistance), plausibility (vacuum demo)

**Embodied Cognition (Lambda 80):**
- Existing image schema: "more oomph = faster"
- New grounding: Demonstration with same-weight different shapes
- Kinesthetic: Feel air resistance with paper vs. crumpled paper

### Example C: Designing a Spaced Repetition System for Vocabulary

**Spaced Repetition (Lambda 83A):**
- Initial spacing: 1 day, 3 days, 7 days, 14 days, 30 days
- Adjust based on performance
- Use SM-2 or FSRS algorithm

**Retrieval Cues (Lambda 83B):**
- Provide sentence context
- Include visual illustration
- Practice both directions: word -> meaning, meaning -> word

**Dual Coding (Lambda 84):**
- Word (logogen) + image (imagen)
- Referential connections strengthen retrieval
- Use picture dictionaries, illustrated flashcards

**Interleaving (Lambda 83C):**
- Mix vocabulary from different topics
- Interleave parts of speech
- Force discrimination between similar words

---

## XIII. QUICK REFERENCE CARD

```
CONCEPTUAL BLENDING (Lambda 76):
  Input spaces: Partial structures from distinct domains
  Cross-space mappings: Vital relations connect inputs
  Blended space: Emergent structure from composition + completion + elaboration
  Optimality: Integration, topology, web, unpacking, relevance

ANALOGY (Lambda 77):
  Structure Mapping: Preserve relational structure base -> target
  Systematicity: Prefer connected relation systems, depth weighting
  Inference: Project unmapped base predicates to target

SCHEMA INDUCTION (Lambda 78):
  Prototype: Central tendency of category
  Abstraction: Invariant features across instances
  Consolidation: Slow neocortical integration via hippocampal replay

CONCEPTUAL CHANGE (Lambda 79):
  Conflict: Anomalous data vs. existing model
  Posner conditions: Dissatisfaction, intelligibility, plausibility, fruitfulness
  Reconciliation: Bridge concepts, metacognition, p-prim reorganization

EMBODIED COGNITION (Lambda 80):
  Image schemas: CONTAINER, PATH, FORCE, BALANCE, UP-DOWN...
  Conceptual metaphors: ABSTRACT IS PHYSICAL
  Kinesthetic: Gesture, simulation, motor grounding

WORKING MEMORY (Lambda 81):
  Capacity: 4 +/- 1 chunks
  Chunking: Group elements into meaningful units
  Bottlenecks: Capacity, interference, decay, attention

LONG-TERM MEMORY (Lambda 82):
  Encoding: Deep processing, elaboration, generation
  Consolidation: Synaptic (hours) + systems (days-years), sleep-dependent
  Bjork: Storage strength (well-learned) vs. retrieval strength (accessible)

RETRIEVAL PRACTICE (Lambda 83):
  Spacing: Distributed > massed, use algorithms
  Cues: Encoding specificity, avoid overload, elaborate
  Interleaving: Discrimination > blocked for similar categories

DUAL CODING (Lambda 84):
  Verbal: Logogens, sequential, propositional, abstract-capable
  Visual: Imagens, parallel, spatial, concrete-preferring
  Integration: Referential connections, multimedia principles

COGNITIVE LOAD (Lambda 85):
  Intrinsic: Element interactivity (inherent complexity)
  Extraneous: Poor design (split attention, redundancy)
  Germane: Schema construction (self-explanation, variability)
```

---

## XIV. MASTER ROUTING PROCEDURE

```
MASTER_ROUTING_PROCEDURE:
  INPUT: Cognitive, memory, or blending problem P

  STEP 1: CLASSIFY PROBLEM TYPE

    A. CONCEPTUAL COMBINATION / CROSS-DOMAIN
       "Creating new meaning from distinct domains"
       "Understanding metaphor or analogy"
       -> Route to CONCEPTUAL BLENDING (76) or ANALOGY (77)

       Sub-classification:
         Creating new blended concept -> Lambda 76
         Mapping for understanding/inference -> Lambda 77

    B. CATEGORY / PATTERN LEARNING
       "Learning what X is" / "Forming a concept"
       -> Route to SCHEMA INDUCTION (78)

    C. BELIEF REVISION / MISCONCEPTION
       "Changing what learner believes"
       "Overcoming misconception"
       -> Route to CONCEPTUAL CHANGE (79)

    D. GROUNDING / EMBODIMENT
       "Connecting abstract to concrete"
       "Using bodily experience for understanding"
       -> Route to EMBODIED COGNITION (80)

    E. IMMEDIATE PROCESSING
       "Too much to handle at once"
       "Forgetting during processing"
       -> Route to WORKING MEMORY (81)

    F. LONG-TERM RETENTION
       "Remembering over time"
       "Encoding for durability"
       -> Route to LONG-TERM MEMORY (82)

    G. PRACTICE / RETENTION SCHEDULE
       "How to study for retention"
       "Spacing, testing, interleaving"
       -> Route to RETRIEVAL PRACTICE (83)

    H. REPRESENTATION MODALITY
       "How to present information"
       "Verbal vs. visual vs. both"
       -> Route to DUAL CODING (84)

    I. INSTRUCTIONAL DESIGN
       "How to structure learning"
       "Reducing difficulty without reducing learning"
       -> Route to COGNITIVE LOAD (85)

  STEP 2: APPLY DOMAIN-SPECIFIC PROCEDURE
    Each Lambda has its own decision procedure (see sections above)

  STEP 3: CROSS-REFERENCE AS NEEDED
    Many problems involve multiple Lambdas
    Common combinations:
      Schema + Memory (learning categories)
      Analogy + Embodied (grounded understanding)
      WM + CogLoad (instructional design)
      Retrieval + Dual (study strategies)
      Conceptual Change + Blending (model revision)

  STEP 4: INTEGRATE RECOMMENDATIONS
    Combine outputs from multiple Lambdas
    Resolve conflicts (e.g., load vs. germane demands)
    Produce unified intervention plan

  OUTPUT:
    {
      primary_lambda: identified Lambda,
      secondary_lambdas: [supporting Lambdas],
      diagnosis: problem analysis,
      intervention: recommended actions,
      expected_outcomes: predictions,
      monitoring_criteria: how to assess success
    }
```

---

## XV. APPENDICES

### Appendix A: Key Researchers and Their Contributions

| Researcher | Contribution | Lambda |
|------------|--------------|--------|
| Fauconnier & Turner | Conceptual Integration Networks | 76 |
| Gentner | Structure Mapping Theory | 77 |
| Rosch | Prototype Theory | 78 |
| Posner et al. | Conceptual Change Conditions | 79 |
| Lakoff & Johnson | Conceptual Metaphor Theory | 80 |
| Baddeley | Working Memory Model | 81 |
| Craik & Lockhart | Levels of Processing | 82 |
| Bjork & Bjork | Desirable Difficulties | 82, 83 |
| Ebbinghaus | Forgetting Curve | 83 |
| Paivio | Dual Coding Theory | 84 |
| Sweller | Cognitive Load Theory | 85 |
| Mayer | Multimedia Learning | 84, 85 |

### Appendix B: Mathematical Formalism Summary

**Blending (76):**
\[
\text{Blend} = \pi_1(I_1) \cup \pi_2(I_2) \cup \text{Emergent}
\]

**Analogy (77):**
\[
\text{Systematicity}(M) = \sum_r \text{depth}(r) \cdot \text{preserved}(r, M)
\]

**Prototype (78):**
\[
\mu_C = \frac{1}{|C|} \sum_{x \in C} \phi(x)
\]

**Forgetting (82, 83):**
\[
R(t) = e^{-t/S}
\]

**Cognitive Load (85):**
\[
\text{Total Load} = L_{\text{intrinsic}} + L_{\text{extraneous}} + L_{\text{germane}} \leq \text{Capacity}
\]

### Appendix C: Decision Tree Summary

```
START: What is the cognitive task?

[Creating new meaning from domains?] --> BLENDING (76) or ANALOGY (77)
[Learning categories/patterns?] --> SCHEMA INDUCTION (78)
[Revising beliefs/misconceptions?] --> CONCEPTUAL CHANGE (79)
[Grounding abstract in embodied?] --> EMBODIED COGNITION (80)
[Processing capacity issues?] --> WORKING MEMORY (81)
[Long-term retention needed?] --> LONG-TERM MEMORY (82)
[Designing practice/study?] --> RETRIEVAL PRACTICE (83)
[Choosing representation mode?] --> DUAL CODING (84)
[Designing instruction?] --> COGNITIVE LOAD (85)
```

---

*Document generated by The Analyst (Lambda_blend, Lambda_analogy, Lambda_schema, Lambda_conceptchange, Lambda_embodied, Lambda_wm, Lambda_ltm, Lambda_retrieval, Lambda_dualcode, Lambda_cogload).*
*Part of The Hundredfold Engine, Lambdas 76-85, Panepistimion Council.*
