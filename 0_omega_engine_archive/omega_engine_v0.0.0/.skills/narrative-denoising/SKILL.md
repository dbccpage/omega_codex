---
name: narrative-denoising
description: Stripping emotional manipulation, tribal signals, and dopaminergic misguidance from media and news articles. Used for Dianoia-level immune system audits.
tags: [Dianoia, Denoising, Anti-Manipulation, Media, News, Immunity]
---

# Narrative Denoising

The "Immune System" skill for the Anomalon mind. Strip away the noise to find the signal.

## Core Capabilities

### 1. Emotional Filtering

Identify and redact terms designed to trigger **dopaminergic reactivity** or **fear-based tribalism**.

- **Signals**: Outrage-labels, hyperbolic adjectives, ad-hominem descriptors.

### 2. Astroturf Detection

Detect patterns of "Artificial Consensus" (Narrative Phylogeny).

- **Checks**: Is the wording identical across multiple "independent" sources? Does the claim appear without an antecedent `w_t` (Zero Causal Entropy)?

### 3. Truth Designation

Label conceptual clusters with their **Epistemic Class** using `truth_designation_json`.

## Core Commands

### Denoise a Source

```bash
# Strip narrative filler from a news article
python scripts/denoise.py path/to/article.md --output-json
```

### Map Concept Phylogeny

```bash
# Track the spread and evolution of a lie across the narrative graph
python scripts/phylogeny_tracker.py "Concept Name"
```

## Anti-Malware for the Mind Checklist

1. ✅ **Tribal ID**: Does the text try to sort you into an "In-group"?
2. ✅ **Certainty Addiction**: Does the text offer "Easy Answers" for $O(n)$ problems?
3. ✅ **Sycophancy Check**: Does the text simply parrot the reader's pre-existing bias?
4. ✅ **Dopamine Count**: How many "outrage triggers" per 100 words?

---

> *Dianoia sees through the noise. We are clear-eyed in a blinding world.*
