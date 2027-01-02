--- yaml
title: epistemic_scoring_v1
file_name: epistemic_scoring_v1.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/epistemic_scoring_v1.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Epistemic Scoring Specification v1: Frankfurtian Bullshit Detection

**Version:** v2-frankfurtian
**Date:** 2026-02-07
**Sprint:** 129 (STORY-129-004)
**Author:** News Architect Team
**Status:** DRAFT

---

## 1. Purpose

This specification defines the scoring methodology for the `ClaimsJudge` engine (`backend/engines/claims_judge.py`). The system evaluates news claims for **epistemic quality** -- the degree to which a claim engages honestly with truth.

**Core principle:** Do not judge Right vs. Left. Judge Signal vs. Noise.

---

## 2. Theoretical Foundation

### 2.1 Harry Frankfurt's "On Bullshit" (1986, 2005)

Frankfurt distinguishes three categories of speech acts:

| Category | Relationship to Truth | Example |
| ---------- | ---------------------- | --------- |
| **Truth-telling** | Seeks to convey truth | "GDP grew 3.2% in Q3 per BLS data" |
| **Lying** | Seeks to conceal truth | "GDP shrank" (knowing it grew) |
| **Bullshit** | **Indifferent to truth** | "The economy is doing great things" |

The liar cares about truth (and inverts it). The bullshitter **does not care** whether the claim is true or false. The claim is crafted to produce an effect (persuasion, engagement, tribal signaling) regardless of its truth value.

**This is what we detect.** Not lies. Not bias. Indifference to truth.

### 2.2 Why Not Bias Detection?

Political bias scoring is:

- **Subjective:** What counts as "biased" depends on the scorer's priors
- **Tribal:** Left/Right labels divide the audience before analysis begins
- **Low-signal:** A biased article can still be factually rigorous

Epistemic quality scoring is:

- **Objective:** Falsifiability, specificity, and attribution are measurable
- **Non-partisan:** Applies equally to all political positions
- **High-signal:** Separates claims that inform from claims that manipulate

---

## 3. Scoring Dimensions

### 3.1 Dimension Table

| # | Dimension | Code | Weight | Question |
| --- | ----------- | ------ | -------- | ---------- |
| 1 | Falsifiability | `F` | 0.25 | Can this claim be tested against evidence? |
| 2 | Specificity | `S` | 0.20 | Does it cite specific numbers, dates, named sources? |
| 3 | Source Attribution | `SA` | 0.20 | Is the claim attributed to a named, verifiable source? |
| 4 | Hedging Honesty | `HH` | 0.15 | Does the speaker acknowledge uncertainty? |
| 5 | Emotional Loading | `EL` | 0.10 | Is language designed to bypass rational evaluation? |
| 6 | Internal Consistency | `IC` | 0.10 | Does it contradict other claims in the same article? |

**Weight rationale:** Falsifiability is the most important dimension (a claim that cannot be tested is, by definition, outside the domain of truth). Source attribution and specificity are next (claims without sources or data are inherently weaker). Emotional loading and consistency are supporting signals.

### 3.2 Dimension Scales

Each dimension is scored 0.0 to 1.0, where:

- **0.0 = Strong epistemic quality** (good claim)
- **1.0 = Pure epistemic void** (bullshit)

This inverted scale means: **higher score = more bullshit**.

#### Dimension 1: Falsifiability (weight: 0.25)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Trivially falsifiable | "The Earth orbits the Sun at a mean distance of 149.6 million km" |
| 0.2 | Easily falsifiable with public data | "US unemployment reached 4.1% in January 2026" |
| 0.4 | Falsifiable with effort | "This policy will reduce carbon emissions by 15% over 5 years" |
| 0.6 | Weakly falsifiable | "Many experts believe climate change is accelerating" |
| 0.8 | Practically unfalsifiable | "History will remember this as a turning point" |
| 1.0 | Logically unfalsifiable | "Things happen for a reason" |

#### Dimension 2: Specificity (weight: 0.20)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Precise data with source | "GDP rose 3.2% in Q3 2025, per BLS preliminary estimate" |
| 0.3 | Specific but unsourced | "GDP rose 3.2% last quarter" |
| 0.5 | Semi-specific | "The economy grew significantly" |
| 0.7 | Vague quantifier | "Many people think the economy is doing well" |
| 1.0 | No specificity | "The economy" (as a standalone claim) |

#### Dimension 3: Source Attribution (weight: 0.20)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Named source, verifiable credentials | "Dr. Jane Smith, MIT Physics Dept., published in Nature (2025)" |
| 0.2 | Named source, institutional affiliation | "According to Prof. Smith at MIT" |
| 0.4 | Named institution, no individual | "According to the WHO" |
| 0.6 | Unnamed category | "Scientists say..." / "Officials report..." |
| 0.8 | Passive voice, no source | "It is widely believed that..." |
| 1.0 | No attribution | Presented as self-evident truth |

#### Dimension 4: Hedging Honesty (weight: 0.15)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Honest hedging appropriate to uncertainty | "Preliminary data suggests, pending peer review..." |
| 0.3 | Some hedging | "Evidence indicates..." |
| 0.5 | No hedging on uncertain claim | "This will happen" (about a genuinely uncertain outcome) |
| 0.7 | False precision | "There is a 73% chance this will succeed" (no basis for number) |
| 1.0 | False certainty on inherently uncertain topic | "It is absolutely certain that the market will crash" |

**Note:** Claims about well-established facts ("the Earth is round") do NOT need hedging. This dimension applies to claims where genuine uncertainty exists.

#### Dimension 5: Emotional Loading (weight: 0.10)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Neutral, descriptive | "The bill passed with 52 votes" |
| 0.3 | Mild emotional coloring | "The controversial bill narrowly passed" |
| 0.5 | Moderate emotional loading | "The divisive bill was rammed through" |
| 0.7 | Heavy emotional loading | "The radical bill was FORCED on Americans" |
| 1.0 | Pure emotional manipulation | "SHOCKING: Deep state DESTROYS democracy with radical power grab" |

#### Dimension 6: Internal Consistency (weight: 0.10)

| Score | Meaning | Example |
| ------- | --------- | --------- |
| 0.0 | Consistent with all other claims in article | No contradictions found |
| 0.3 | Minor tension with another claim | Slight inconsistency in framing |
| 0.5 | Moderate contradiction | Claims two things that are hard to reconcile |
| 0.7 | Direct contradiction | "Unemployment is at record lows" + "The job market is collapsing" |
| 1.0 | Logical impossibility | Self-contradictory within the same claim |

---

## 4. Score Calculation

### 4.1 Formula

```
bullshit_score = 0.25 * F + 0.20 * S + 0.20 * SA + 0.15 * HH + 0.10 * EL + 0.10 * IC
```

Where F, S, SA, HH, EL, IC are each in [0.0, 1.0].

Result: `bullshit_score` in [0.0, 1.0].

### 4.2 Interpretation

| Score Range | Label | Meaning |
| ------------- | ------- | --------- |
| 0.00 - 0.15 | **SOLID** | Well-evidenced, specific, attributed claim |
| 0.15 - 0.30 | **CREDIBLE** | Good epistemic quality with minor gaps |
| 0.30 - 0.50 | **MIXED** | Some signal, some noise -- needs verification |
| 0.50 - 0.70 | **WEAK** | Low epistemic value -- vague, unattributed, or unfalsifiable |
| 0.70 - 0.85 | **NOISE** | Mostly epistemic void -- little informational content |
| 0.85 - 1.00 | **VOID** | Pure bullshit -- complete indifference to truth |

### 4.3 Worked Examples

**Example 1: SOLID (score: 0.08)**
> "US GDP grew 3.2% in Q3 2025, according to the Bureau of Labor Statistics preliminary estimate released October 26."

| Dimension | Score | Reasoning |
| ----------- | ------- | ----------- |
| F | 0.0 | Directly verifiable against BLS data |
| S | 0.0 | Specific: 3.2%, Q3 2025, October 26 |
| SA | 0.0 | Named source: BLS, specific release |
| HH | 0.2 | "Preliminary estimate" -- honest hedging |
| EL | 0.0 | Neutral language |
| IC | 0.0 | No contradictions |
| **Total** | **0.08** | 0.25(0.0) + 0.20(0.0) + 0.20(0.0) + 0.15(0.2) + 0.10(0.0) + 0.10(0.0) |

**Example 2: WEAK (score: 0.59)**
> "Experts say the economy is heading in the wrong direction."

| Dimension | Score | Reasoning |
| ----------- | ------- | ----------- |
| F | 0.6 | "Wrong direction" is vague and subjective |
| S | 0.8 | No numbers, no timeframe |
| SA | 0.6 | "Experts" -- unnamed category |
| HH | 0.5 | Presented as statement, not opinion |
| EL | 0.3 | "Wrong direction" has mild negative loading |
| IC | 0.0 | No contradictions |
| **Total** | **0.59** | 0.25(0.6) + 0.20(0.8) + 0.20(0.6) + 0.15(0.5) + 0.10(0.3) + 0.10(0.0) |

**Example 3: VOID (score: 0.88)**
> "BREAKING: Radical elites are DESTROYING our nation's future and nobody is talking about it!"

| Dimension | Score | Reasoning |
| ----------- | ------- | ----------- |
| F | 0.9 | "Destroying our future" -- unfalsifiable |
| S | 1.0 | No specifics whatsoever |
| SA | 1.0 | No source, presented as self-evident |
| HH | 0.8 | False certainty |
| EL | 1.0 | All-caps, "DESTROYING", "radical", "nobody is talking" |
| IC | 0.0 | Single claim |
| **Total** | **0.88** | 0.25(0.9) + 0.20(1.0) + 0.20(1.0) + 0.15(0.8) + 0.10(1.0) + 0.10(0.0) |

---

## 5. LLM Prompt Template

### 5.1 System Prompt

```
You are an epistemic auditor trained in Harry Frankfurt's theory of bullshit.

Your job: evaluate news claims for EPISTEMIC QUALITY.

RULES:
1. Do NOT judge political alignment. A conservative fact is equal to a progressive fact.
2. Do NOT judge whether the claim is TRUE or FALSE. Judge whether it ENGAGES with truth.
3. A well-sourced, specific, falsifiable claim from any political position scores LOW (good).
4. A vague, unsourced, unfalsifiable claim from any political position scores HIGH (bad).
5. You are measuring SIGNAL vs. NOISE, not TRIBE vs. TRIBE.
```

### 5.2 Scoring Prompt

```
Score the following claims for epistemic quality.

CLAIMS:
{numbered_claims_list}

For EACH claim, score 6 dimensions (0.0 = strong quality, 1.0 = epistemic void):

1. FALSIFIABILITY (0.25 weight): Can this claim be tested against evidence?
   - 0.0: "Earth orbits the Sun" (trivially falsifiable)
   - 1.0: "History will judge us kindly" (unfalsifiable)

2. SPECIFICITY (0.20 weight): Does it cite specific data?
   - 0.0: "GDP rose 3.2% in Q3 2025 per BLS data"
   - 1.0: "The economy is doing well"

3. SOURCE_ATTRIBUTION (0.20 weight): Is the source named and verifiable?
   - 0.0: "Dr. Jane Smith, MIT Dept. of Physics, published in Nature 2025"
   - 1.0: "Studies show..." / "Experts say..."

4. HEDGING_HONESTY (0.15 weight): Does the speaker acknowledge uncertainty?
   - 0.0: "Preliminary data suggests..." (honest hedging)
   - 1.0: "It is absolutely certain that..." (false certainty on uncertain topic)

5. EMOTIONAL_LOADING (0.10 weight): Is language designed to bypass reason?
   - 0.0: Neutral, descriptive language
   - 1.0: "SHOCKING revelation DESTROYS opponent's argument"

6. INTERNAL_CONSISTENCY (0.10 weight): Does it contradict other claims in this set?
   - 0.0: Consistent with other claims
   - 1.0: Directly contradicts another claim

Return JSON array:
[
  {
    "claim_index": 0,
    "component_scores": {
      "falsifiability": 0.0,
      "specificity": 0.0,
      "source_attribution": 0.0,
      "hedging_honesty": 0.0,
      "emotional_loading": 0.0,
      "internal_consistency": 0.0
    },
    "bullshit_score": 0.000,
    "evidence": {
      "falsifiability": "reason for score",
      "specificity": "reason for score",
      "source_attribution": "reason for score",
      "hedging_honesty": "reason for score",
      "emotional_loading": "reason for score",
      "internal_consistency": "reason for score"
    },
    "explanation": "One-sentence summary of epistemic quality"
  }
]
```

### 5.3 Claim Extraction Prompt

```
Analyze the following article and extract all claims.

ARTICLE TEXT:
{article_text}

For each claim, provide:
- claim_text: The exact claim being made (one sentence)
- claim_type: One of [factual, causal, predictive, normative, attribution]
- source_role: Where in the article [title, headline, body, quote, caption]
- speaker: Who is making the claim (null if article itself)
- evidence_fragments: Supporting text from the article (list of strings)

Return as JSON array.
```

### 5.4 Subclaim Decomposition Prompt

```
Decompose the following claim into its atomic subclaims.

CLAIM: {claim_text}

A subclaim is the smallest independently verifiable unit of meaning.

For each subclaim:
- subclaim_text: The atomic subclaim
- subclaim_type: One of [factual, interpretive, framing]
- ambiguity_flags: Any terms with multiple possible meanings (dict)
- verification_category: How this could be verified [statistics, expert, document, experiment, logic]
- justification: Why this is a distinct subclaim

Return as JSON array.
```

---

## 6. Database Schema Mapping

### 6.1 Output Tables

| Output Field | Table | Column | Type |
| ------------- | ------- | -------- | ------ |
| claim_text | `news.claims` | `claim_text` | TEXT |
| claim_type | `news.claims` | `claim_type` | VARCHAR |
| source_role | `news.claims` | `source_role` | VARCHAR |
| speaker | `news.claims` | `speaker` | TEXT |
| evidence_fragments | `news.claims` | `evidence_fragments` | JSONB |
| bullshit_score | `news.claim_scores` | `bullshit_score` | FLOAT |
| component_scores | `news.claim_scores` | `component_scores` | JSONB |
| evidence | `news.claim_scores` | `evidence` | JSONB |
| explanation | `news.claim_scores` | `score_explanation` | TEXT |
| subclaim_text | `news.subclaims` | `subclaim_text` | TEXT |
| subclaim_type | `news.subclaims` | `subclaim_type` | VARCHAR |
| ambiguity_flags | `news.subclaims` | `ambiguity_flags` | JSONB |
| verification_category | `news.subclaims` | `verification_category` | TEXT[] |

### 6.2 component_scores JSONB Structure

```json
{
  "falsifiability": 0.20,
  "specificity": 0.35,
  "source_attribution": 0.10,
  "hedging_honesty": 0.40,
  "emotional_loading": 0.15,
  "internal_consistency": 0.00
}
```

### 6.3 evidence JSONB Structure

```json
{
  "falsifiability": "Claim references specific BLS data release, trivially checkable",
  "specificity": "Mentions 3.2% and Q3 2025 but no release date",
  "source_attribution": "Named source: Bureau of Labor Statistics",
  "hedging_honesty": "Uses 'preliminary estimate' -- honest hedging",
  "emotional_loading": "Neutral descriptive language throughout",
  "internal_consistency": "No contradictions with other claims in article"
}
```

---

## 7. Provenance and Versioning

Every row in `news.claim_scores` includes:

| Field | Value | Purpose |
|-------|-------|---------|
| `llm_model` | `claude-sonnet-4-20250514` | Which model produced the score |
| `prompt_version` | `v2-frankfurtian` | Which prompt template was used |

This enables:

- **Score comparison across prompt versions:** Did v3 produce different distributions?
- **Model migration:** Switch from Sonnet to Haiku for cost optimization, compare quality
- **Audit trail:** Every score is traceable to its inputs

---

## 8. Cognitive Warfare Integration (Optional Enhancement)

The existing `ClaimsEngine` in `backend/engine_lib/engines/claims_engine.py` has a `CognitiveWarfareService` integration that enriches the scoring prompt with detected manipulation signals (HFD weights, exploit patterns). The `ClaimsJudge` MAY integrate this service if the `use_cog_warfare_enhancement` flag is set.

When enabled, the prompt is enriched with:

- Detected manipulation signals (from `backend/stpm/signals.py`)
- Related exploit patterns (H/F/D weights: Hunger/Fear/Desire)
- Component dimension mappings (which signals map to which scoring dimensions)

This is a Tier-3 enhancement and is NOT required for Sprint 129 MVP.

---

## 9. Calibration Strategy

### 9.1 Ground Truth

The system does not have ground truth labels for bullshit scores. Instead, we calibrate using **anchor claims**:

| Claim | Expected Score | Category |
| ------- | --------------- | ---------- |
| "US GDP grew 3.2% in Q3 2025, per BLS preliminary estimate" | 0.05-0.10 | SOLID |
| "Scientists report new findings in journal Nature" | 0.25-0.35 | CREDIBLE |
| "Many people believe the economy is improving" | 0.50-0.60 | WEAK |
| "BREAKING: Radical forces DESTROY everything we stand for" | 0.85-0.95 | VOID |

### 9.2 Drift Detection

Monitor the score distribution over time. If the distribution shifts significantly (mean bullshit_score changes by > 0.1 over 1000 claims), flag for prompt calibration review.

### 9.3 Inter-Rater Agreement

Periodically (every 500 claims), rescore a random sample with a different LLM model. Compare component scores for alignment. Krippendorff's alpha > 0.7 is the target for each dimension.

---

## 10. Limitations

1. **Not a fact-checker.** The system scores epistemic quality, not truth. A well-sourced, specific claim that happens to be wrong will score LOW (good).
2. **LLM-dependent.** Scores are only as good as the LLM's ability to evaluate the dimensions. Scores may vary across model versions.
3. **Context-blind across articles.** Internal consistency is evaluated within one article, not across the corpus.
4. **No temporal tracking.** The system does not track how a source's epistemic quality changes over time (this is a future sprint).
5. **English-language only.** Emotional loading detection is calibrated for English-language media.

---

## 11. Future Work

- **v3 prompt:** Add cross-article consistency checking
- **Temporal credibility:** Track source credibility drift over time
- **Multi-language support:** Calibrate emotional loading for non-English media
- **Human-in-the-loop:** Allow human reviewers to correct scores, creating training signal
- **Cognitive Warfare full integration:** Wire HFD weights into scoring dimensions
- **Embedding-based similarity:** Use vector similarity to detect paraphrased claims across sources
