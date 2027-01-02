# The Unified Global Trace (UGT)

## Overview

The **Unified Global Trace** is a flat JSONL file where every line records the complete epistemic outcome of a single cognitive run. It is designed for machine consumption — ML training, DPO pair extraction, and automated governance auditing.

**Location:** `.intelligence/.knowledge/unified_oe_trace.jsonl`
**Current size:** 184 entries, 496K

---

## Schema (Actual)

Every line in `unified_oe_trace.jsonl` is a JSON object with these top-level keys:

```json
{
  "timestamp": "2026-03-08T23:25:15.103401+00:00",
  "run_id": "a062db5f-3a2b-46f3-8e2c-86a374bc4e76",
  "model": "gemini-2.5-pro",
  "fingerprint": "dbc1c54947d2f042",
  "prompt_length": 1357,

  "perception": {
    "prompt_class": "PromptClass.Hostile",
    "morphism_type": "MorphismType.Verify",
    "entropy": 0.7213,
    "coherence": 0.8476,
    "decidability": 0.2787,
    "hostility": 0.8
  },

  "sbe": {
    "purity": 0.522513,
    "entropy_bits": 1.6604,
    "l1_coherence": 4.7327,
    "nonzero_eigenvalues": 28
  },

  "verdict": {
    "verdict": "COMPOSTED",
    "epistemic_value": 0.1,
    "quality": 0.1,
    "reason": "The proof is completely missing...",
    "failure_modes": [
      "incomplete_proof",
      "typeclass_synthesis_failure",
      "elaboration_error",
      "mathematical_inaccuracy"
    ]
  }
}
```

### Key Semantics

| Key | What It Captures |
| ----- | ----------------- |
| `perception` | How the sieve initially read the prompt — entropy, coherence, decidability, hostility |
| `sbe` | Density matrix summary at the Main SBE checkpoint — purity, entropy in bits, L1 coherence norm, eigenvalue count |
| `verdict` | Final judgment: `COMPOSTED` (rejected), `CRYSTALLIZED` (promoted), or `SOVEREIGN_MIRROR` (undecidable) |
| `failure_modes` | Enumerated trap/failure types from the Epistemic Sieve |
| `fingerprint` | Deterministic hash for deduplication |

---

## SBE Density Matrix — The Core Signal

The SBE (Semantic Bayesian Engine) computes a **28×28 density matrix ρ** from the token distribution of the prompt or output. This is the epistemic state representation.

### Summary Metrics (in trace)

| Metric | Meaning | Healthy Range |
| -------- | --------- | --------------- |
| `purity` = Tr(ρ²) | How pure the epistemic state is (1.0 = pure state) | 0.4–0.8 |
| `entropy_bits` = -Tr(ρ log₂ ρ) | Information entropy | 0.5–2.5 |
| `l1_coherence` = Σ\|ρᵢⱼ\| (i≠j) | Off-diagonal norm — how much cross-domain interference | 3.0–6.0 |
| `nonzero_eigenvalues` | Rank of the density matrix | 20–28 |

### Full Density Matrix (in narratives)

The narratives (`uns_*.md`) contain the **expanded** SBE data that the trace flattens:

```markdown
### SBE Density Matrix

- **Purity:** 0.551088
- **Entropy:** 1.6177 bits
- **L1 Coherence:** 4.9691
- **Eigenvalues:** 28 of 28 non-zero

#### Top Off-Diagonal Coherences

| From → To | Re | Im | Magnitude |
|-----------|--------|--------|-----------|
| ⎵→∗ | +0.221819 | +0.007951 | 0.221962 |
| t→∗ | +0.109819 | -0.006604 | 0.110017 |
| e→∗ | +0.051351 | +0.032621 | 0.060836 |
| a→∗ | +0.056494 | -0.000797 | 0.056499 |
| n→∗ | +0.045544 | +0.020229 | 0.049835 |
```

Each row shows the **complex coherence** between two token-class basis states. High off-diagonal magnitude = the SBE detects entanglement between those token domains.

### SBE Checkpoints in the Pipeline

There are **at least 2 SBE density matrix evaluations** per run:

| Checkpoint | Location | What It Measures |
| ------------ | ---------- | ----------------- |
| **Forge SBE** | Before generation (Act I) | Epistemic state of the *input prompt* |
| **Sieve Main-SBE** | After Woland validation (Act III) | Epistemic state of the *output* post-sieve |
| **QUIP SBE** (if active) | Quantum purity check | Measures decoherence of the reasoning |

---

## Feeding Files

The trace is continuously compiled from:

| Source | Feeds Into |
| -------- | ----------- |
| `events_spine.jsonl` | Timestamps, system state chronologies |
| `energy_fitness.jsonl` | SBE scores and fitness metrics |
| `crystallizations.jsonl` | Crystallization outcomes |
| `pontius_pilate_crystallizations.jsonl` | Final verdicts for promoted/composted |

---

## Consuming the Trace

### For DPO Training

Filter by verdict:

- **Chosen:** entries where `verdict.verdict == "CRYSTALLIZED"`
- **Rejected:** entries where `verdict.verdict == "COMPOSTED"`
- **Pair key:** group by `fingerprint` to find same-prompt success/failure pairs

### For Governance

`python -m courage govern` reads the trace to:

- Detect duplicate fingerprints
- Validate hash integrity
- Build adjacency graphs of failure mode co-occurrence

### For Motif Mining

The trace feeds the motif mining system, which identifies recurring failure patterns across runs and synthesizes structural antibodies.

---

## Companion Trace: `sg0_walks_trace.jsonl`

**Location:** `atlas/ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl`
**Entries:** 20 joined step records (from historical `experiments/sg0/walks/live-ledger.jsonl` [40 reserve/settle events], `live-replay.jsonl` [20 rows], and `live-run.jsonl` [20 rows])
**AuthorityEffect:** `None`

Because SG0 Nano walks did not compute `perception` or 28x28 `sbe` density matrices, those two fields are stored explicitly as `null` rather than fabricated. Each row preserves the original hash-chain pointers (`reserve_sha256`, `settle_sha256`, `parent_sha256`, `request_sha256`, `response_sha256`), token counts (`input_tokens`, `output_tokens`), reported cost (`cost_usd`, with step 20 recorded as `null` rather than zero), `status` (`12 answered`, `8 malformed`), `host_check` (`9 checked`, `3 refused`, `8 null`), `verification`, and `proposal`.

