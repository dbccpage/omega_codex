--- yaml
title: lambda_analyst_pedagogy_linguistics_reference
file_name: lambda_analyst_pedagogy_linguistics_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_analyst_pedagogy_linguistics_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Analyst: Pedagogy & Linguistics Kernel Reference

**Lambda Kernels:** Lambda_concept, Lambda_scaffold, Lambda_multilingual, Lambda_russian, Lambda_typology
**Kernel–Lambda mapping:** Lambda_concept = Lambda 61
**Role:** Classify concept formation strategies, scaffolding sequences, cross-linguistic transfer mechanisms, Russian-specific intuition patterns, and typological universals.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** The SeventyFivefold Engine Expansion (Lambdas 61-75)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## I. CONCEPT FORMATION (Lambda 61)

### 1.1 Schema Formation (61A)

A schema is a compressed cognitive representation formed by:

```
CHUNKING PIPELINE:
  Raw percepts -> Feature detection -> Pattern grouping -> Schema extraction

FORMAL:
  Given exemplars {x_1, ..., x_n} in feature space F,
  schema S = abstract(cluster({x_i}))
  where cluster identifies recurrent feature co-occurrences
  and abstract strips instance-specific detail.
```

**Key properties:**
- Schemas are lossy: they discard irrelevant variation
- Schemas are generative: they predict features of unseen instances
- Schemas compose: schema(schema(x)) produces higher-order abstractions

### 1.2 Prototype Theory (61B)

Category membership is graded, not binary.

\[
\text{typicality}(x, C) = \text{sim}(x, \mu_C) = 1 - \frac{d(x, \mu_C)}{\max_y d(y, \mu_C)}
\]

where \(\mu_C\) is the prototype (central tendency) of category \(C\).

**Properties:**
- Typicality gradient: robin > penguin for BIRD
- Family resemblance: no single feature necessary or sufficient
- Prototype shift: prototypes update with new exemplars
- Cultural variation: prototypes are context-dependent

**Contrast with Classical (Aristotelian) Categories:**

| Feature | Classical | Prototype |
|---------|-----------|-----------|
| Membership | Binary | Graded |
| Boundaries | Sharp | Fuzzy |
| Definition | Necessary + sufficient | Family resemblance |
| Representation | Feature list | Central tendency |

### 1.3 Concept Refinement (61C)

Iterative differentiation process:

```
REFINEMENT PROCEDURE:
  INPUT: Initial concept C_0 with feature set F_0
  LOOP:
    1. Encounter new exemplar x
    2. IF x in C_n but violates feature f:
         Split: C_n -> {C_{n+1}^a, C_{n+1}^b} along f
    3. IF x not in C_n but shares features:
         Generalize: expand C_n to C_{n+1} = C_n union {x}
    4. IF exemplars cluster along new dimension:
         Differentiate: add dimension d to feature space
  UNTIL convergence (no further splits/generalizations needed)
  OUTPUT: Refined concept C_final
```

**Piaget's operations:**
- Assimilation: fit new data to existing schema
- Accommodation: modify schema to fit new data
- Equilibration: balance between the two

### 1.4 Decision Procedure: Concept Type Classification

```
INPUT: A concept C to be taught

STEP 1: Count defining features
    Finite necessary+sufficient set exists -> CLASSICAL concept
    No such set -> PROTOTYPE concept

STEP 2: Check compositionality
    C = f(C_1, C_2, ...) for known concepts -> COMPOSITIONAL
    C is atomic (not decomposable) -> PRIMITIVE

STEP 3: Check abstraction level
    C applies to concrete objects -> CONCRETE
    C applies to relations/patterns -> ABSTRACT
    C applies to other concepts -> META

OUTPUT: (type, compositionality, abstraction_level)
    Routes to: 61A (schema) for compositional
               61B (prototype) for fuzzy/graded
               61C (refinement) for needs iterative build-up
```

---

## II. COGNITIVE SCAFFOLDING (Lambda 62)

### 2.1 Zone of Proximal Development (62A)

\[
\text{ZPD}(L) = \{ t \in \text{Tasks} : t \notin \text{Solo}(L) \land t \in \text{Assisted}(L) \}
\]

where \(\text{Solo}(L)\) = tasks learner \(L\) can do alone, \(\text{Assisted}(L)\) = tasks \(L\) can do with guidance.

**Properties:**
- ZPD is a band, not a point: it has width
- ZPD shifts upward as Solo(L) expands
- Tasks below Solo(L) are boring; tasks above Assisted(L) are frustrating
- Optimal learning happens inside the ZPD

**Measuring ZPD width:**
- Narrow ZPD: learner close to ceiling, needs minimal support
- Wide ZPD: large gap between solo and assisted performance
- ZPD collapse: frustration or cognitive overload (task beyond Assisted)

### 2.2 Gradual Release of Responsibility (62B)

```
GRADUAL RELEASE PROTOCOL:
  PHASE 1 (Modeling):      Teacher does, learner observes
    -> Explicit think-aloud, worked examples
    -> Cognitive load on teacher

  PHASE 2 (Guided):        Teacher + learner together
    -> Prompts, hints, partial solutions
    -> Shared cognitive load

  PHASE 3 (Collaborative): Learners together, teacher monitors
    -> Peer discussion, group problem-solving
    -> Cognitive load on peer group

  PHASE 4 (Independent):   Learner does alone
    -> Full transfer of responsibility
    -> Cognitive load on learner

TRANSITION CRITERION: Move to next phase when error rate < 20%
                       on current-phase tasks.
REGRESSION RULE: If error rate > 40% at any phase, regress one phase.
```

### 2.3 Transfer Mechanisms (62C)

**Near transfer:** Apply skill to similar context (same domain, slightly different problem).
**Far transfer:** Apply skill to different domain (requires explicit analogy mapping).

```
TRANSFER DECISION TREE:
  INPUT: Skill S learned in context A, target context B

  STEP 1: Surface similarity(A, B)
    High -> Near transfer likely automatic
    Low  -> Go to STEP 2

  STEP 2: Structural similarity(A, B)
    High -> Far transfer possible with explicit mapping
    Low  -> Go to STEP 3

  STEP 3: Abstract principle shared?
    YES -> Transfer via principle extraction + re-instantiation
    NO  -> Transfer unlikely; teach B independently

  OUTPUT: (transfer_type, required_scaffolding)
```

**Conditions for far transfer (Perkins & Salomon):**
1. Explicit abstraction of underlying principle
2. Practice in multiple contexts
3. Metacognitive awareness of when principle applies
4. Active search for analogies (hugging + bridging)

### 2.4 Scaffolding Taxonomy

| Scaffold Type | Mechanism | Example | When to Use |
|---------------|-----------|---------|-------------|
| Procedural | Step-by-step algorithm | "First do X, then Y" | Novel procedures |
| Conceptual | Analogy/metaphor | "Think of it as..." | Abstract concepts |
| Strategic | Metacognitive prompts | "What strategy fits?" | Problem solving |
| Affective | Encouragement/modeling | "This is normal to find hard" | Frustration points |

---

## III. MULTILINGUAL PEDAGOGY (Lambda 63)

### 3.1 Conceptual Anchors (63A)

Map new concepts to structures the learner already possesses.

```
ANCHORING PROTOCOL:
  INPUT: Target concept T in L2, learner's L1

  STEP 1: Identify closest L1 equivalent
    Exact match exists -> Direct anchor
    Partial match -> Partial anchor + differentiation
    No match -> Build from primitives (most expensive)

  STEP 2: Build anchor chain
    L1 concept C_1 -> Bridge explanation -> L2 concept T
    Use L1 as scaffold, then fade L1 references

  STEP 3: Verify anchor fidelity
    Test: Can learner use T without L1 reference?
    YES -> Anchor established, proceed
    NO  -> Strengthen anchor or find better one
```

**Anchor types:**
- **Cognates:** Words with shared etymology (e.g., En "telephone" / Ru "телефон")
- **Structural parallels:** Shared grammatical patterns
- **Conceptual universals:** Concepts that exist in all languages (agent, action, patient)
- **False friends:** Surface similarity masks different meaning (danger zone)

### 3.2 Cross-Linguistic Transfer (63B)

\[
\text{Transfer}(L_1 \to L_2) = \sum_i w_i \cdot \text{overlap}(F_i^{L_1}, F_i^{L_2})
\]

where \(F_i\) are linguistic features and \(w_i\) are salience weights.

**Positive transfer (L1 helps L2):**
- Shared phonemes accelerate pronunciation
- Shared word order reduces processing load
- Shared case systems transfer declension intuition

**Negative transfer (L1 interferes with L2):**
- False cognates create meaning errors
- L1 word order imposed on L2
- L1 phonological categories mask L2 distinctions

**Transfer matrix (key pairs):**

| L1 -> L2 | Positive | Negative |
|-----------|----------|----------|
| En -> Ru | Latin loanwords, SVO base order | No articles -> article omission, no aspect -> aspect confusion |
| Ru -> En | Rich morphology -> grammar awareness | Case interference, aspect overmarking |
| En -> Ja | -- | SVO vs SOV, no article -> article errors |
| Zh -> En | Analytical structure | No tense marking, tone interference |

### 3.3 Cognitive Economy (63C)

**Principle:** Minimize the number of new symbols per concept introduced.

```
ECONOMY METRIC:
  For concept C with n new symbols needed:
    Economy(C) = information_gained(C) / n

  OPTIMIZATION RULE:
    1. Reuse existing symbols where possible
    2. Introduce at most 3 new symbols per lesson
    3. New symbol must be used >= 5 times before next symbol introduced
    4. Prefer iconic/motivated symbols over arbitrary ones
```

**Zipf's Principle of Least Effort applied to pedagogy:**
- High-frequency items first (covers more communication)
- Regular patterns before exceptions
- Productive rules before idiosyncratic ones

### 3.4 Decision Procedure: Language Pair Difficulty

```
INPUT: Source language L1, target language L2

STEP 1: Typological distance
    Same family, same branch -> Easy (e.g., Es -> Pt)
    Same family, different branch -> Medium (e.g., En -> Ru)
    Different family -> Hard (e.g., En -> Ja)

STEP 2: Feature overlap
    Count shared features in:
      Phonology, morphology, syntax, semantics, pragmatics
    Overlap > 60% -> Mild
    Overlap 30-60% -> Moderate
    Overlap < 30% -> Severe

STEP 3: Script overlap
    Same script -> No barrier
    Related script -> Minor barrier (e.g., Latin -> Cyrillic)
    Unrelated script -> Major barrier (e.g., Latin -> Hanzi)

OUTPUT: (difficulty_class, primary_transfer_zones, danger_zones)
```

---

## IV. RUSSIAN PEDAGOGY (Lambda 64)

### 4.1 Aspect Intuition (64A)

Russian verbal aspect is the hardest feature for English speakers. Two views:

**Perfective (PF):** The event as a bounded whole.
- "One complete action, start to finish, in a single frame"
- Metaphor: a photograph (captures the whole event)
- Default for: completed actions, sequences, single occurrences

**Imperfective (IPF):** Inside the event, unbounded.
- "You are standing inside the action, looking around"
- Metaphor: a video (shows the process unfolding)
- Default for: ongoing actions, habitual actions, background, named activities

```
ASPECT SELECTION PROCEDURE:
  INPUT: Russian verb choice situation

  STEP 1: Is the action completed as a whole (bounded)?
    YES -> Perfective candidate
    NO  -> Imperfective candidate

  STEP 2: Check context overrides:
    Habitual/repeated? -> IPF (even if each instance is complete)
    Background for narrative? -> IPF
    Sequential actions? -> PF (each one bounded)
    Named activity (without result focus)? -> IPF
    Negated attempt? -> IPF
    Request/invitation? -> IPF (polite) or PF (urgent)

  STEP 3: Aspect pair check:
    Does the verb have both PF and IPF forms?
    YES -> Apply STEP 1-2
    NO  -> Use available form; context disambiguates

  OUTPUT: PF or IPF with justification
```

**Critical aspect pairs and their logic:**

| IPF | PF | Core distinction |
|-----|----|--------------------|
| делать | сделать | doing (process) vs. having done (result) |
| читать | прочитать | reading (activity) vs. having read through |
| писать | написать | writing (process) vs. having written (product) |
| открывать | открыть | opening (repeated/process) vs. opened (single complete) |

### 4.2 Case Intuition (64B)

Six cases, taught via spatial/relational metaphor:

| Case | Metaphor | Core Question | Spatial Image |
|------|----------|---------------|---------------|
| Nominative | The actor on stage | Who/what? | Standing upright, doing |
| Accusative | The target of action | Whom/what (direct)? | Arrow hitting target |
| Genitive | Belonging/source | Of whom? From where? | Pulling away from, part-of |
| Dative | Direction toward | To whom? For whom? | Arrow pointing toward |
| Instrumental | The tool/companion | With what? By means of? | Hand holding tool |
| Prepositional | The location/topic | About what? Where (static)? | Standing on a platform |

```
CASE SELECTION PROCEDURE:
  INPUT: Noun phrase in Russian sentence

  STEP 1: Identify the noun's role
    Subject -> NOM
    Direct object -> ACC (animate: ACC = GEN form)
    Indirect object / recipient -> DAT
    Possession / negation / quantity -> GEN
    Instrument / accompaniment -> INST
    Location (static) / topic -> PREP

  STEP 2: Check preposition governance
    Preposition present? -> Preposition dictates case
    Key: в + ACC (motion into), в + PREP (location at)
         на + ACC (motion onto), на + PREP (location on)
         с + GEN (from), с + INST (with)
         к + DAT (toward), от + GEN (away from)

  STEP 3: Verb governance
    Some verbs require specific cases:
      помогать + DAT (help someone)
      управлять + INST (manage something)
      бояться + GEN (fear something)
      интересоваться + INST (be interested in)

  OUTPUT: Case assignment with declension pattern
```

### 4.3 Word Order Intuition (64C)

Russian word order is "free" but information-structured.

**Theme-Rheme (Topic-Comment) principle:**

\[
\text{Sentence} = \underbrace{\text{Theme (known)}}_{\text{first}} + \underbrace{\text{Rheme (new)}}_{\text{last, stressed}}
\]

```
WORD ORDER RULES:
  1. THEME first, RHEME last (information structure)
  2. Default: SVO (but any order grammatical)
  3. New/important information -> sentence-final position
  4. Contrastive focus -> moved to emphatic position (often initial)
  5. Question word -> typically initial

EXAMPLES:
  Neutral:    Мама мыла раму.         (SVO, theme=Mama, rheme=frame)
  OS focus:   Раму мыла мама.         (OVS, theme=frame, rheme=Mama)
  Verb focus: Мама раму МЫЛА.         (SOV, emphasis on washing)
  Existential: На столе лежит книга.  (Loc-V-S, introducing new entity)
```

### 4.4 Pedagogical Sequencing for Russian

```
RECOMMENDED TEACHING ORDER:
  Phase 1: NOM + ACC (subject + direct object)
  Phase 2: Add PREP (static location, "about")
  Phase 3: Add GEN (possession, negation, quantities)
  Phase 4: Add DAT (indirect object, age expressions)
  Phase 5: Add INST (with/by, professions with быть)
  Phase 6: Aspect (IPF/PF distinction with motion verbs last)
  Phase 7: Word order (theme-rheme) + discourse particles

RATIONALE: Cases are introduced by frequency and cognitive load.
NOM/ACC cover ~60% of noun usage. PREP adds location.
GEN is high-frequency but morphologically complex.
DAT/INST are lower frequency, introduced after core cases stable.
```

---

## V. LINGUISTIC ABSTRACTION (Lambda 65)

### 5.1 Grammatical Features (65A)

Universal feature inventory (cross-linguistic):

```
FEATURES TAXONOMY:
  VERBAL:
    Tense: past, present, future (+ remote past, near future, etc.)
    Aspect: perfective, imperfective, habitual, progressive, etc.
    Mood: indicative, subjunctive, imperative, conditional
    Voice: active, passive, middle, antipassive, causative
    Evidentiality: direct, reported, inferred (e.g., Turkish, Quechua)

  NOMINAL:
    Number: singular, dual, trial, paucal, plural
    Case: NOM, ACC, GEN, DAT, ... (up to 18+ in Hungarian/Finnish)
    Gender: masc, fem, neut (+ animate/inanimate, noun class systems)
    Definiteness: definite, indefinite, specific

  AGREEMENT:
    Subject-verb: person, number, gender
    Noun-adjective: case, number, gender
    Noun-determiner: case, number, gender, definiteness
```

### 5.2 Typological Classification (65B)

**Word order typology:**

| Type | Examples | Frequency |
|------|----------|-----------|
| SVO | English, Russian, French, Mandarin | ~42% |
| SOV | Japanese, Korean, Hindi, Turkish | ~45% |
| VSO | Irish, Welsh, Arabic (classical) | ~9% |
| VOS | Malagasy, Tzotzil | ~3% |
| OVS | Hixkaryana | <1% |
| OSV | (rare, no dominant examples) | <1% |

**Morphological typology:**

| Type | Description | Examples |
|------|-------------|----------|
| Isolating | One morpheme per word | Mandarin, Vietnamese |
| Agglutinative | Clear morpheme boundaries | Turkish, Finnish, Japanese |
| Fusional | Morphemes blend together | Russian, Latin, Spanish |
| Polysynthetic | Whole sentences as single words | Mohawk, Yupik |

**Typological alignment:**

| System | S | A | P | Examples |
|--------|---|---|---|----------|
| Nominative-Accusative | S=A | | P | English, Russian |
| Ergative-Absolutive | S=P | A | | Basque, Dyirbal |
| Active-Stative | S_a=A, S_p=P | | | Georgian, Lakhota |
| Tripartite | S | A | P (all different) | Nez Perce |

(S = intransitive subject, A = transitive agent, P = transitive patient)

### 5.3 Greenberg Universals (65C)

Selected universals with reliability:

```
IMPLICATIONAL UNIVERSALS (sample):

  U1:  Dominant SOV => postpositions (with few exceptions)
  U2:  Dominant VSO => prepositions
  U3:  Prepositions => NG (Noun-Genitive) order tends to follow
  U4:  SOV => GN (Genitive-Noun) order tends to follow
  U5:  If question particles exist, they are sentence-initial or final
  U17: VSO => adjective follows noun
  U20: If any objects follow the verb, the direct object is closest

ABSOLUTE UNIVERSALS:
  - All languages have vowels and consonants
  - All languages have nouns and verbs (debated for some)
  - All languages can express negation
  - All languages have recursion capacity (debated: Piraha)

NEAR-UNIVERSALS:
  - Almost all languages distinguish singular vs. plural
  - Almost all languages have some form of subordination
  - Vowel systems almost always include /a/, /i/, /u/
```

### 5.4 Decision Procedure: Typological Classification

```
INPUT: A language L to classify

STEP 1: Word order
    Determine dominant order of S, V, O in declarative main clauses
    Check: adposition type (pre/post), head-initial vs. head-final

STEP 2: Morphological type
    Words have few morphemes? -> Isolating
    Clear morpheme boundaries, one meaning each? -> Agglutinative
    Morphemes fuse (portmanteau)? -> Fusional
    Sentence = one complex word? -> Polysynthetic

STEP 3: Alignment
    How are S, A, P marked?
    S=A marked same -> Nominative-Accusative
    S=P marked same -> Ergative-Absolutive
    Split by tense/aspect/animacy -> Split system

STEP 4: Check Greenberg correlations
    Does the language follow expected universal patterns?
    Violations -> Note as typologically unusual

OUTPUT: (word_order, morphological_type, alignment, notable_features)
```

---

## VI. CROSS-KERNEL COMPOSITION

### 6.1 Concept + Scaffold

Lambda 61 classifies the concept type; Lambda 62 selects the scaffolding strategy.

```
COMPOSITION: Lambda_concept -> Lambda_scaffold
  Classical concept -> Procedural scaffold (define, practice, apply)
  Prototype concept -> Conceptual scaffold (exemplars, contrast, refine)
  Meta concept -> Strategic scaffold (metacognitive prompts)
```

### 6.2 Multilingual + Russian

Lambda 63 provides the transfer framework; Lambda 64 supplies Russian-specific targets.

```
COMPOSITION: Lambda_multilingual -> Lambda_russian
  Identify L1-Ru transfer opportunities per 63B
  Map to aspect (64A), case (64B), word order (64C)
  Sequence per cognitive economy (63C) and Russian ordering (64.4)
```

### 6.3 Typology + Multilingual

Lambda 65 provides structural features; Lambda 63 uses them for transfer prediction.

```
COMPOSITION: Lambda_typology -> Lambda_multilingual
  Compute feature overlap via 65A
  Classify L1-L2 pair via 65B (morphological + order)
  Predict transfer via 63B using overlap data
```

---

## VII. WORKED EXAMPLES

### Example A: Teaching "Recursion" to a Novice

**Lambda 61 (Concept Formation):**
- Type: COMPOSITIONAL (built from: function, self-reference, base case)
- Abstraction: ABSTRACT (applies to processes, not objects)
- Strategy: Schema formation via exemplars

**Lambda 62 (Scaffolding):**
- ZPD probe: Can student write a loop? (Yes -> in ZPD for recursion)
- Gradual release: Model factorial -> guided Fibonacci -> independent tree traversal
- Transfer type: Near (loop -> recursion within programming)

### Example B: Teaching Russian Aspect to English Speakers

**Lambda 63 (Multilingual):**
- L1 = English, L2 = Russian
- Anchor: English progressive ("I am reading") ~ IPF; English simple past ("I read it") ~ PF
- Danger zone: English has no direct equivalent of habitual IPF past

**Lambda 64 (Russian):**
- Aspect procedure: "Was the action completed as a whole?"
- Phase: Introduce with concrete action pairs (делать/сделать) before abstract verbs
- Cognitive economy: one aspect pair per lesson, 5+ practice sentences each

### Example C: Classifying Turkish for an English Speaker

**Lambda 65 (Typology):**
- Word order: SOV (head-final)
- Morphology: Agglutinative (ev-ler-den = house-PLURAL-from)
- Alignment: Nominative-Accusative
- Greenberg: SOV correctly predicts postpositions, GN order

**Lambda 63 (Transfer prediction):**
- Typological distance: Different family (Turkic vs. Germanic) -> Hard
- Feature overlap: ~25% (NOM-ACC alignment shared, little else)
- Script: Latin (shared after Ataturk reform) -> No barrier
- Primary challenge: SOV order, agglutination, vowel harmony

### Example D: Designing a Multilingual Math Curriculum

**Lambda 61 (Concepts):** Mathematical concepts are largely language-independent (universals)
**Lambda 63 (Economy):** Notation is the cross-linguistic anchor (symbols transfer)
**Lambda 62 (Scaffold):** ZPD varies by educational system, not language
**Lambda 65 (Typology):** Number word structure affects early numeracy (regular: Chinese > irregular: English)

---

## VIII. QUICK REFERENCE CARD

```
CONCEPT TYPE CLASSIFIER (Lambda 61):
  Classical -> necessary + sufficient features
  Prototype -> graded membership, central tendency
  Compositional -> built from sub-concepts
  Primitive -> atomic, teach directly

SCAFFOLDING SELECTOR (Lambda 62):
  Model -> Guide -> Collaborate -> Independent
  Stay in ZPD: not too easy, not too hard
  Near transfer: same domain, slight variation
  Far transfer: explicit principle + multiple contexts

MULTILINGUAL STRATEGY (Lambda 63):
  Find L1 anchor -> Build bridge -> Fade L1
  Cognitive economy: <= 3 new symbols per lesson
  Watch for false friends

RUSSIAN ASPECT (Lambda 64):
  Bounded whole event -> PF (photograph)
  Inside/ongoing/habitual -> IPF (video)
  Habitual overrides completion -> IPF

RUSSIAN CASES (Lambda 64):
  NOM: who/what (subject)
  ACC: whom/what (direct object)
  GEN: of/from (possession, negation)
  DAT: to/for (indirect object)
  INST: with/by (instrument, companion)
  PREP: about/at (location, topic)

TYPOLOGICAL QUICK CHECK (Lambda 65):
  Word order: SVO/SOV/VSO?
  Morphology: isolating/agglutinative/fusional/polysynthetic?
  Alignment: NOM-ACC / ERG-ABS / other?
  Check Greenberg correlations for consistency
```

---

*Document generated by The Analyst (Lambda_concept, Lambda_scaffold, Lambda_multilingual, Lambda_russian, Lambda_typology).*
*Part of The SeventyFivefold Engine Expansion, Panepistimion Council.*
