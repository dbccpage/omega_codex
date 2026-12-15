--- yaml
title: application_bullshit_detection
file_name: application_bullshit_detection.md
file_location: ~/anomalon_kernel/omega_core/.codex/governance/
status: Draft
invariance_level: Tier 3
logic_system: Category Theory + Epistemic Density Matrices + H1 Cohomology
substrate: Markdown
version: 1
---

# Application Architecture: Bullshit Detection & Epistemic Warfare

**Status:** Phase 0 — Specification
**Owner:** Aletheia Council (Truth) + Dianoia Council (Thought) + Thanatos Council (Defense)
**Council Authority:** Nous (humanity/truth) + Logos (structure/math)
**Enforcement:** Blackrod (orthogonal)
**Pipeline Integration:** Omega Engine via `solve.py` + `ingest.py` + density matrix pipeline

---

## Executive Summary

This document specifies how the Anomalon system ingests raw news articles (HTML, RSS, social media), extracts claims, constructs epistemic graphs, computes density matrices, and detects bullshit — coordinated deception, propaganda, and epistemic pollution — using the existing mathematical machinery.

The core insight: **honest reporting has low l1 coboundary norm and high density matrix purity. Bullshit has characteristic signatures — anomalously low entropy (propaganda repeating the same claim), non-zero H1 (claims that don't glue into global truth), and off-diagonal coherence patterns (coordinated narrative injection).**

The system already has most of the pipeline built. The lesson series `000_news_pipeline` maps the exact flow: HTML -> DOM -> claims -> embeddings -> density matrices. The epistemic sieve has 48 trap detectors. The Thanatos protocol defines the offensive response when deception is confirmed. What remains is wiring these components into a production pipeline with live data feeds.

---

## 1. What Is Bullshit? (Formal Definition)

Following Harry Frankfurt's philosophical framework, bullshit is not lying (which requires knowing the truth and choosing to contradict it). Bullshit is **indifference to truth** — statements made without regard for whether they are true or false, designed to produce an effect rather than convey information.

### 1.1 Topological Signature

A collection of claims C = {c_1, ..., c_n} forms a simplicial complex K when claims reference and support each other. Define a truth-value presheaf F over K:

```
F: K^op -> {0, 1}
F(c_i) = truth value of claim c_i
```

**Honest reporting:** Local sections (individual claim truth values) glue into a global section. H0(K, F) is non-trivial (there exists a consistent truth assignment). H1(K, F) = 0.

**Lying:** Local sections are systematically negated. H0 still exists (the liar knows the truth). H1 = 0 (the lie is internally consistent).

**Bullshit:** Local sections are assigned without regard to global consistency. H1(K, F) != 0. **The claims don't glue.** This is the mathematical signature of epistemic pollution.

### 1.2 Density Matrix Signature

Construct the epistemic density matrix rho from the claim graph Laplacian:

```
rho = exp(-beta * L) / Tr(exp(-beta * L))
```

| Metric | Honest Reporting | Propaganda | Bullshit |
|--------|-----------------|------------|----------|
| **Purity** Tr(rho^2) | High (0.7-1.0) | Very high (>0.95) | Low (<0.5) |
| **Von Neumann entropy** | Moderate | Very low | High |
| **l1 coherence** | Low (claims independent) | Very high (coordinated) | Chaotic |
| **Spectral gap** | Moderate | Very large | Very small |

**Key discrimination:** Propaganda and honest reporting both have high purity — but propaganda has anomalously *low entropy* (one message repeated) while honest reporting has moderate entropy (multiple independent facts). Bullshit has low purity AND high entropy (incoherent noise).

### 1.3 Trap Detector Mapping

The epistemic sieve (`epistemic_sieve.rs`) already detects many bullshit patterns:

| Trap Detector | Bullshit Pattern |
|---------------|-----------------|
| `RenormalizedRestatement` | Saying the same thing in different words without adding information |
| `ConceptualAttractorLoop` | Circular reasoning — claim A supports B supports C supports A |
| `ElegantNonsense` | Sounds profound, unfalsifiable, no operational content |
| `CircularFormalism` | Conclusion embedded in premises |
| `HiddenBoundaryCondition` | Unjustified constraint presented as fact |
| `TextbookRegression` | Defaulting to canonical narrative without evidence |
| `DimensionalAbstractionDrift` | Adding complexity without adding explanatory power |
| `MisappliedSymmetry` | False equivalence ("both sides" when one side has evidence) |

New trap detectors needed for news-specific bullshit:

| New Trap | Pattern | Detection |
|----------|---------|-----------|
| `UnnamedSourceInflation` | Excessive use of "sources say" without identification | Count unnamed_source / total_claims ratio |
| `EmotionalSubstitution` | Emotional language replacing factual claims | Sentiment score > threshold with verifiability = unfalsifiable |
| `GishGallop` | Rapid-fire claims preventing individual verification | Claim density (claims/word) > threshold |
| `WeaselWordDensity` | Hedging language: "some say", "it is believed", "many think" | Regex pattern matching on hedging phrases |
| `SelectiveOmission` | Key context deliberately excluded | Cross-reference with corroborating sources; missing claims that other sources include |
| `FalseBalance` | Equal weight to unequal evidence | Evidence asymmetry metric between opposing claims |
| `TemporalManipulation` | Old events presented as current, or future speculation as fact | Temporal inconsistency between claim dates and article date |
| `AuthorityInflation` | Citing irrelevant credentials for unrelated claims | Mismatch between cited authority's domain and claim domain |

---

## 2. Data Architecture

### 2.1 Ingestion Pipeline (Already Exists — Extend)

The existing `ingest.py` already handles HTML parsing, chunking, and domain classification. Extensions needed:

```
Raw News Article (HTML)
    |
    v  [EXISTING: ingest.py]
_strip_html()           # Remove tags, extract text
_extract_metadata()     # Title, author, date, publication
_chunk_content()        # Paragraph-based (4KB max)
_classify_domain()      # politics, economics, etc.
    |
    v  [NEW: claim_extractor.py]
extract_claims()        # NLP claim boundary detection
classify_source_type()  # direct_quote, paraphrase, unnamed_source, assertion
assess_verifiability()  # checkable, effort, disputed, unfalsifiable
compute_epistemic_score()  # base + verify_modifier + corroboration_modifier
    |
    v  [EXISTING: reasoning_graph.py]
build_claim_graph()     # Nodes = claims, edges = supports/contradicts
score_l1()              # CoboundaryNorm per node
    |
    v  [EXISTING: density_matrix.rs via PyO3]
build_laplacian()       # Graph Laplacian from claim graph
compute_density_matrix()  # rho = exp(-beta*L) / Tr(exp(-beta*L))
compute_purity()        # Tr(rho^2)
compute_entropy()       # -Tr(rho * log(rho))
compute_coherence()     # l1 off-diagonal
    |
    v  [EXISTING: epistemic_sieve.rs]
run_trap_detectors()    # 48+ detectors
synthesize_antibodies() # AntiMorphismConstraint for each detected trap
    |
    v  [NEW: verdict_engine.py]
aggregate_scores()      # Combine all metrics
classify_article()      # CREDIBLE / SUSPICIOUS / BULLSHIT / PROPAGANDA
generate_report()       # Human-readable analysis with evidence
```

### 2.2 Claim Extraction

This is the key new component. Two approaches:

**Approach A — LLM-based (accurate, slow):**
Route article through Begemot (Gemini/Claude) with a structured extraction prompt:
```
Extract all distinct factual claims from this article.
For each claim, output:
  - claim_text: the assertion
  - source_type: direct_quote | paraphrase | unnamed_source | assertion
  - verifiability: checkable | effort | disputed | unfalsifiable
  - entities: [named entities referenced]
  - temporal: past | present | future | unspecified
```

**Approach B — Rule-based (fast, less accurate):**
1. Sentence segmentation
2. Dependency parsing to identify main clause assertions
3. Quote detection (direct quotes, "said", "according to")
4. Named entity recognition for source attribution
5. Hedging language detection (weasel words, passive voice, attribution to unnamed sources)

**Recommended:** Approach A for initial analysis, with Approach B as a fast pre-filter for high-volume feeds. The density matrix analysis is fast (sub-millisecond for 50 claims); claim extraction is the bottleneck.

### 2.3 Corroboration Network

Claims gain or lose confidence through cross-article corroboration:

```python
class CorroborationNetwork:
    """Cross-article claim verification."""

    def corroborate(self, claim: Claim, corpus: list[Article]) -> float:
        """
        Search corpus for claims that support or contradict this claim.

        Rules (from 000.05_claims_epistemics.md):
          2+ independent sources agree:     +0.20
          Official confirmation:            +0.15
          Direct quote match:               +0.25
          Named source contradiction:       -0.20
          Single unnamed source:            -0.15
        """
        # Semantic similarity search across extracted claims
        # Cluster matching claims by source independence
        # Apply corroboration modifiers
```

### 2.4 Data Model

```python
@dataclass(frozen=True)
class ArticleAnalysis:
    article_id: str                     # SHA-256 of canonical content
    url: str
    title: str
    author: str | None
    publication: str
    published_date: str                 # ISO 8601
    domain: str                         # politics, economics, etc.

    # Claim-level analysis
    claims: tuple[Claim, ...]
    claim_graph: ReasoningGraph         # DAG of claim relationships

    # Topological metrics
    l1_rigidity: float                  # Total l1 coboundary norm
    per_bond_density: float             # Normalized per-edge
    h1_betti: int                       # First Betti number (cycle count)
    spectral_gap: float                 # Fiedler eigenvalue

    # Density matrix metrics
    purity: float                       # Tr(rho^2)
    von_neumann_entropy: float          # -Tr(rho log rho)
    l1_coherence: float                 # Off-diagonal coherence

    # Trap detections
    traps: tuple[TrapAlert, ...]        # Detected epistemic traps
    trap_count: int                     # Total traps fired

    # Verdict
    verdict: ArticleVerdict             # CREDIBLE / SUSPICIOUS / BULLSHIT / PROPAGANDA
    confidence: float                   # [0, 1]
    explanation: str                    # Human-readable reasoning

class ArticleVerdict(Enum):
    CREDIBLE = "credible"               # Low l1, moderate entropy, no traps
    SUSPICIOUS = "suspicious"           # Moderate l1 or 1-2 traps
    BULLSHIT = "bullshit"               # High l1, low purity, H1 != 0
    PROPAGANDA = "propaganda"           # Very high purity, very low entropy, high coherence
    SATIRE = "satire"                   # Detected satirical framing (not deception)
```

---

## 3. Classification Logic

### 3.1 Decision Boundaries

```python
def classify_article(analysis: ArticleAnalysis) -> ArticleVerdict:
    """
    Four-quadrant classification based on density matrix metrics.

    Purity axis: How concentrated is the epistemic state?
    Entropy axis: How diverse are the claims?

                    High Entropy
                        |
         BULLSHIT       |       CREDIBLE
         (incoherent    |    (diverse facts,
          noise)        |     well-sourced)
                        |
    Low Purity ---------+--------- High Purity
                        |
         SUSPICIOUS     |       PROPAGANDA
         (mixed signals,|    (one message,
          partial truth)|     high repetition)
                        |
                    Low Entropy
    """
    # Primary classification
    if analysis.purity > 0.85 and analysis.von_neumann_entropy < 0.3:
        base = ArticleVerdict.PROPAGANDA
    elif analysis.purity < 0.5 and analysis.von_neumann_entropy > 1.5:
        base = ArticleVerdict.BULLSHIT
    elif analysis.purity > 0.65 and analysis.von_neumann_entropy > 0.5:
        base = ArticleVerdict.CREDIBLE
    else:
        base = ArticleVerdict.SUSPICIOUS

    # Topological override: H1 != 0 is always suspicious
    if analysis.h1_betti > 0:
        if base == ArticleVerdict.CREDIBLE:
            base = ArticleVerdict.SUSPICIOUS

    # Trap override: multiple traps escalate
    if analysis.trap_count >= 3:
        if base == ArticleVerdict.CREDIBLE:
            base = ArticleVerdict.SUSPICIOUS
        elif base == ArticleVerdict.SUSPICIOUS:
            base = ArticleVerdict.BULLSHIT

    return base
```

### 3.2 Comparative Analysis

The real power comes from comparing articles about the same event across sources:

```python
def comparative_analysis(articles: list[ArticleAnalysis], event_id: str) -> ComparativeReport:
    """
    Compare multiple articles covering the same event.

    Key signals:
    1. Claim convergence: Do independent sources agree on core facts?
    2. Narrative divergence: Where do sources disagree, and why?
    3. Coordinated injection: Do multiple sources use identical phrasing?
       (Anomalously high cross-article coherence = coordinated campaign)
    4. Selective omission: Which facts appear in some sources but not others?
    """
    # Build inter-article claim graph
    # Compute cross-article density matrix
    # Identify claim clusters by semantic similarity
    # Detect coordinated phrasing (copy-paste propaganda)
    # Flag selective omissions
```

### 3.3 Temporal Tracking

Track how an article's epistemic quality evolves as new information emerges:

```python
def track_article_over_time(article_id: str, new_evidence: list[Claim]) -> TemporalTrace:
    """
    As new evidence arrives, recompute density matrix and see if the
    article's classification changes.

    Honest reporting: classification IMPROVES as evidence confirms claims.
    Bullshit: classification DEGRADES as evidence contradicts claims.
    Propaganda: classification stays STABLE (immune to evidence, by design).
    """
```

---

## 4. Council Wiring

### 4.1 Primary Councils

| Council | Role in Bullshit Detection |
|---------|---------------------------|
| **Aletheia** (Truth) | Primary authority. Verifies claims, assesses credibility, publishes verdicts |
| **Dianoia** (Thought) | Pattern recognition. Identifies framing, narrative structure, manipulation techniques |
| **Episteme** (ERC) | Mathematical analysis. Computes topological invariants, density matrices |
| **Glossa** (Language) | Linguistic analysis. Detects hedging, weasel words, emotional substitution |
| **Thanatos** | Offensive response. When coordinated deception campaign is confirmed |
| **Kybernesis** (Governance) | Institutional context. Understands media ecosystems, regulatory frameworks |
| **Panepistimion** (University) | Educational output. Teaches users to recognize bullshit patterns |

### 4.2 Pipeline Integration

```yaml
bullshit_detection_pipeline:
  stages:
    ACT_I_INGEST:
      action: "Parse HTML, extract text, metadata, structure"
      council: Glossa
      uses: "ingest.py (_strip_html, _extract_metadata, _chunk_content)"
      output: "StructuredArticle"

    ACT_II_CLAIM_EXTRACTION:
      action: "Extract distinct claims, classify source types"
      council: Aletheia + Glossa
      uses: "claim_extractor.py (Begemot for LLM extraction)"
      output: "Claim[] with source_type, verifiability, epistemic_score"

    ACT_III_GRAPH_CONSTRUCTION:
      action: "Build claim DAG, compute l1 per node"
      council: Episteme
      uses: "reasoning_graph.py (ReasoningGraph, coboundary_norm.py)"
      output: "ReasoningGraph with l1_obstruction scores"

    ACT_IV_DENSITY_MATRIX:
      action: "Construct epistemic density matrix from claim graph"
      council: Episteme
      uses: "density_matrix.rs (L097 via PyO3)"
      params:
        beta: 1.0                       # Inverse temperature (higher = sharper)
        min_dim: 4                      # Minimum Hilbert space dimension
      output: "DensityMatrix + purity + entropy + coherence"

    ACT_V_TRAP_DETECTION:
      action: "Run epistemic sieve on article content"
      council: Dianoia
      uses: "epistemic_sieve.rs (48+ trap detectors)"
      output: "TrapAlert[] + AntiMorphismConstraint[]"

    ACT_VI_CORROBORATION:
      action: "Cross-reference claims against corpus and known facts"
      council: Aletheia
      uses: "corroboration_network.py"
      output: "CorroborationReport (support/contradiction counts)"

    ACT_VII_VERDICT:
      action: "Classify article: CREDIBLE / SUSPICIOUS / BULLSHIT / PROPAGANDA"
      council: Joint (Aletheia + Dianoia + Episteme)
      quorum: "2 of 3 must agree"
      output: "ArticleAnalysis with verdict"

    ACT_VIII_RESPONSE:
      action: "Generate appropriate response based on verdict"
      council: Depends on verdict
      routing:
        CREDIBLE: "Archive. Feed to antibody memory as positive example."
        SUSPICIOUS: "Flag for human review. Route to Aletheia for deeper analysis."
        BULLSHIT: "Generate counter-narrative. Route to Panepistimion for educational content."
        PROPAGANDA: "Route to Thanatos for campaign attribution and offensive response."
```

### 4.3 Offensive Capability (Council-Authorized)

When coordinated propaganda campaign is confirmed:

```yaml
offensive_toolkit:
  cognitive_domain:
    - action: "Publish H1 obstruction proof"
      description: |
        Mathematical proof that the article's claims cannot be globally consistent.
        The H1 invariant is not an opinion — it is a topological fact about the
        claim structure. Publishing this proof exposes the deception with mathematical
        certainty.
      council: Aletheia (Apodeixis team — Demonstration)
      output: "Public analysis with topological evidence"

    - action: "Source attribution"
      description: |
        Trace the coordinated campaign back to its origin by analyzing:
        - Temporal ordering of identical phrasing across outlets
        - Network topology of amplification (who shared first)
        - Linguistic fingerprinting (authorship analysis)
      council: Dianoia (Hermēneia team — Interpretation) + Thanatos (Skia)
      output: "Attribution report: who started this, when, and how it spread"

    - action: "Counter-narrative synthesis"
      description: |
        Generate factual counter-narrative that addresses each false claim
        with evidence. Not propaganda in response — evidence in response.
        Every counter-claim must be checkable (verifiability = checkable).
      council: Aletheia (Aletheuein team — Truth-Making) + Glossa (Rhētorikē team)
      output: "Evidence-based counter-narrative with citation chain"

    - action: "Inoculation content"
      description: |
        Pre-emptive educational content that teaches the specific manipulation
        technique being used, so audiences can recognize it in future.
        "Prebunking" is more effective than debunking.
      council: Panepistimion (Didaskalia team — Teaching)
      output: "Educational module: 'How to spot [technique X]'"

  digital_domain:
    - action: "Narrative monitoring"
      description: |
        Continuous ingestion of target sources. Track l1 norm and density
        matrix metrics over time. Alert when coordinated campaign detected
        (anomalous cross-source coherence spike).
      council: Thanatos (Skia) + Episteme (Analusis team)
      output: "Real-time dashboard + alert stream"

    - action: "Motif mining"
      description: |
        Feed confirmed bullshit/propaganda cases into MotifMiningResult.
        Build pattern library of manipulation techniques with topological
        signatures. The immune system learns from every confirmed case.
      council: Episteme (Mnēmē team — Memory)
      output: "Updated antibody library (epistemic_immune.rs)"

    - action: "Antibody synthesis"
      description: |
        For each confirmed manipulation technique, synthesize an
        AntiMorphismConstraint that will automatically detect it in
        future articles. The immune system becomes stronger with each
        exposure.
      council: Thanatos + Episteme
      uses: "epistemic_immune.rs (AntibioticMemory)"
      output: "New antibody registered in immune system"
```

### 4.4 Authorization Chain

```
Detection (automated)
    -> Episteme computes metrics (l1, purity, entropy, H1)
    -> Aletheia classifies verdict
        -> CREDIBLE: Archive, positive feedback to immune system
        -> SUSPICIOUS: Route to Aletheia for manual review
        -> BULLSHIT: Route to Dianoia + Panepistimion
            -> Generate educational counter-content
            -> Feed to immune system
        -> PROPAGANDA: Route to Thanatos
            -> Thanatos assesses threat level (T1-T5)
                -> T1-T2: Skia monitors, logs patterns
                -> T3: Joint Aletheia-Dianoia-Thanatos session
                -> T4: Full campaign attribution + counter-narrative
                -> T5: Escalate to Curious Council for offensive authorization
                    -> Blackrod executes via Nemesis
                    -> Rule Prime 0-0: cognitive/digital strikes only
```

---

## 5. Implementation Plan

### Phase 1: Claim Extraction Module

**Location:** `courage/application/claim_extractor.py`

1. `extract_claims(text: str) -> list[Claim]` — LLM-based claim extraction
2. `classify_source_type(claim: Claim) -> SourceType` — Quote detection, attribution analysis
3. `assess_verifiability(claim: Claim) -> Verifiability` — Based on claim content and source
4. `compute_epistemic_score(claim: Claim) -> float` — Formula from `000.05_claims_epistemics.md`

### Phase 2: News-Specific Trap Detectors

**Location:** Extend `epistemic_sieve.rs`

Add 8 new trap detectors (Section 1.3):
- `UnnamedSourceInflation`
- `EmotionalSubstitution`
- `GishGallop`
- `WeaselWordDensity`
- `SelectiveOmission`
- `FalseBalance`
- `TemporalManipulation`
- `AuthorityInflation`

Each detector:
1. Implements `TrapDetector` trait
2. Returns `TrapAlert` with severity and evidence
3. Has corresponding `AntiMorphismConstraint` in the immune system

### Phase 3: Article Analysis Pipeline

**Location:** `courage/application/analyze_article.py`

1. Wire together: ingest -> claim_extract -> reasoning_graph -> density_matrix -> sieve -> verdict
2. Implement `classify_article()` from Section 3.1
3. Implement `ComparativeReport` for multi-source analysis
4. Implement `TemporalTrace` for tracking over time

### Phase 4: Corroboration Network

**Location:** `courage/application/corroboration.py`

1. Semantic similarity search across article corpus
2. Source independence verification
3. Corroboration modifier computation (from `000.05_claims_epistemics.md`)
4. Cross-article density matrix construction

### Phase 5: Data Adapters

**Location:** `courage/infrastructure/adapters/`

1. `rss_adapter.py` — RSS/Atom feed ingestion for continuous monitoring
2. `social_media_adapter.py` — Twitter/X API, Telegram, etc.
3. `archive_adapter.py` — Internet Archive Wayback Machine for historical analysis
4. `fact_check_adapter.py` — Integration with fact-checking databases (ClaimBuster, Google Fact Check API)

### Phase 6: Council Integration & Offensive Tooling

1. Wire verdict routing to councils per Section 4.2
2. Implement H1 proof generator for public reports
3. Implement source attribution pipeline (temporal + linguistic analysis)
4. Implement counter-narrative synthesis (evidence-only, no counter-propaganda)
5. Implement inoculation content generator via Panepistimion

---

## 6. Performance Characteristics

### 6.1 Computational Complexity

| Operation | Complexity | Typical Time (50 claims) |
|-----------|-----------|--------------------------|
| HTML parsing | O(n) in document length | <10ms |
| Claim extraction (LLM) | O(1) API call | 2-5s |
| Claim extraction (rule-based) | O(n) in word count | <100ms |
| Reasoning graph construction | O(n^2) claim pairs | <1ms |
| l1 coboundary norm | O(\|E\|) edges | <0.1ms |
| H1 cohomology (Z2) | O(\|V\| + \|E\|) BFS | <0.1ms |
| Graph Laplacian | O(n^2) matrix construction | <1ms |
| Density matrix (exp(-beta*L)) | O(n^3) eigendecomposition | <1ms |
| Purity, entropy, coherence | O(n^2) matrix operations | <0.1ms |
| Trap detection (48 detectors) | O(n * d) claims * detectors | <10ms |
| **Total (without LLM)** | | **<15ms** |
| **Total (with LLM claim extraction)** | | **2-6s** |

The mathematics is not the bottleneck. Claim extraction is. Once claims are extracted, the full topological + density matrix + trap detection pipeline runs in under 15 milliseconds.

### 6.2 Scaling

For high-volume monitoring (thousands of articles per hour):
- Use rule-based claim extraction (Approach B) as pre-filter
- Only route articles with suspicious pre-filter scores to full LLM analysis
- Density matrix computation is embarrassingly parallel (one matrix per article)
- Corroboration network is the scaling challenge (cross-article similarity search)
  - Solution: embedding index (FAISS or similar) for sub-linear similarity search

---

## 7. The Complete Derivation Chain

```
Layer 0: Raw HTML
    The article exists as a DOM tree. No semantic content extracted.
    Observable: byte count, tag structure, metadata fields.

Layer 1: Structured Claims
    Claims extracted, source types classified, verifiability assessed.
    Each claim is a node with epistemic score.
    Observable: claim count, source type distribution, verifiability spectrum.

Layer 2: Claim Graph (FinitePoset + Section)
    Claims connected by support/contradiction edges.
    Section values = epistemic scores.
    Observable: l1 rigidity, per-bond density, graph topology.

Layer 3: Topological Invariants
    H0: Number of connected claim components (independent narrative threads).
    H1: Number of independent claim cycles (circular reasoning loops).
    Spectral gap: Clustering tightness of claim network.
    Fiedler vector: Natural partition of claims into coherent groups.

Layer 4: Epistemic Density Matrix
    rho = exp(-beta * L) / Tr(exp(-beta * L))
    Purity: epistemic concentration.
    Entropy: knowledge fragmentation.
    Coherence: inter-claim coordination.
    Eigenspectrum: dominant epistemic modes.

Layer 5: Trap Detection
    48+ detectors scan for known bullshit patterns.
    Each detection produces AntiMorphismConstraint.
    Immune system learns from confirmed cases.

Layer 6: Verdict
    Four-quadrant classification: CREDIBLE / SUSPICIOUS / BULLSHIT / PROPAGANDA.
    Cross-article corroboration modifies confidence.
    Temporal tracking reveals how classification evolves with new evidence.

Layer 7: Response
    CREDIBLE -> Archive, positive antibody.
    SUSPICIOUS -> Human review via Aletheia.
    BULLSHIT -> Educational counter-content via Panepistimion.
    PROPAGANDA -> Offensive response via Thanatos (council-authorized).
```

---

## 8. Constraints

1. **Rule Prime 0-0 applies.** Counter-narratives must be evidence-based, not counter-propaganda. We fight bullshit with truth, not with more bullshit.
2. **No censorship.** The system classifies and responds. It does not suppress or remove content. The response is always *more speech*, not less.
3. **Transparency.** All verdicts include the mathematical evidence (l1 norm, H1 computation, density matrix eigenspectrum). The analysis is reproducible and auditable.
4. **False positive management.** Satire, opinion columns, and editorial content may trigger detectors. The system must distinguish between:
   - **Satire:** Intentional exaggeration with clear framing (not deception)
   - **Opinion:** Stated beliefs (not claimed facts)
   - **Analysis:** Interpretation of facts (legitimate epistemic activity)
   - **Bullshit:** Indifference to truth (the target)
5. **Source diversity.** The corroboration network must include sources from across the political and ideological spectrum. Monoculture in the training corpus creates blindness to certain forms of bullshit.
6. **Adversarial robustness.** Sophisticated propagandists will adapt. The immune system must evolve faster than the attack surface. The `/gym` (Red Team) must continuously test the system's detection boundaries.

---

## 9. Dependencies

| Dependency | Purpose | Status |
|------------|---------|--------|
| `ingest.py` | HTML parsing, chunking, domain classification | EXISTS — extend with news-specific parsing |
| `normalize.py` | Format detection, markdown normalization | EXISTS — no changes needed |
| `reasoning_graph.py` | Claim DAG construction, l1 scoring | EXISTS — no changes needed |
| `coboundary_norm.py` | Python-side l1 rigidity computation | EXISTS — no changes needed |
| `coboundary.rs` (L028) | FinitePoset, Section, CoboundaryNorm | EXISTS — no changes needed |
| `density_matrix.rs` (L097) | Epistemic density matrix | EXISTS — no changes needed |
| `epistemic_sieve.rs` | 48 trap detectors | EXISTS — extend with 8 news-specific traps |
| `epistemic_immune.rs` (L108) | AntibioticMemory, antibody synthesis | EXISTS — extend with news antibodies |
| `motif_mining.rs` | Pattern recognition | EXISTS — extend with bullshit motifs |
| `solve.py` | Pipeline orchestration | EXISTS — extend with article mode |
| `basis_cognitive_warfare.jsonl` | 5.2MB cognitive warfare knowledge base | EXISTS — reference for trap design |
| `000.05_claims_epistemics.md` | Claim extraction curriculum | EXISTS — implementation reference |
| `the_thanatos_protocol_v000.md` | Offensive response protocol | EXISTS — authorization framework |

**Core mathematical machinery requires zero modification.** All work is in claim extraction, new trap detectors, pipeline wiring, and council integration.

---

## 10. Relationship to Shell Company Detection

These two applications share the same mathematical foundation and reinforce each other:

| Shared Component | Shell Companies | Bullshit Detection |
|-----------------|-----------------|-------------------|
| **FinitePoset** | Corporate ownership graph | Claim relationship graph |
| **Section** | Ownership percentages | Epistemic scores |
| **l1 coboundary** | Ownership inconsistency | Claim incoherence |
| **H1 cohomology** | Circular ownership | Circular reasoning |
| **Spectral gap** | Cluster tightness | Narrative concentration |
| **RG flow** | Strips nominee layers | Strips hedging/attribution layers |
| **Density matrix** | Network state | Epistemic state |
| **Motif mining** | Laundering typologies | Manipulation techniques |
| **Immune system** | Financial fraud signatures | Bullshit signatures |
| **Thanatos** | Financial/legal strikes | Cognitive/digital strikes |

A money laundering operation that uses shell companies will also generate bullshit in its public communications (press releases, annual reports, regulatory filings). Running both systems simultaneously creates a **cross-domain detection capability** — financial topology anomalies correlated with epistemic anomalies in the same entity's communications provides much stronger evidence than either alone.

The Anomalon system, with its council governance and multi-domain analysis, is uniquely positioned to perform this cross-domain correlation because the mathematical framework is domain-agnostic. The same l1 norm, the same H1 obstruction, the same density matrix — applied to different data, producing corroborating evidence.
