---
title: unified_narrative_system
file_name: unified_narrative_system.md
file_location: ~/anomalon_kernel/omega_core/.docs/
status: Crystal
invariance_level: Tier 8
logic_system: Subobject Classifier (Ω)
substrate: Markdown
version: 3
---
# The Unified Narrative System (UNS)

## Purpose

While the Unified Global Trace (`unified_oe_trace.jsonl`) is a flat JSONL for machine consumption, the **Unified Narrative System** exists for **human researchers and LLM contextual reading**.

Every narrative reads like a research log — the complete story of one cognitive attempt, with every ugly detail from the first prompt geometry reading through the character debates to the final verdict. This is where researchers can see exactly where the engine made mistakes, where mathematics can be improved, and where new trap patterns emerge.

**Directory:** `.intelligence/.narratives/`
**Filename:** `uns_YYYYMMDD_HHMMSS_UUID.md`
**Current count:** 32 narratives

---

## The 7-Act Structure

Every UNS file records one complete evolutionary run through 7 acts:

### Act I: The Catalyst & Perception

The raw input and how the engine initially reads the problem.

**Must contain:**

1. **Original Prompt** — The exact, unmodified human input (in a code block)
2. **Perceived Prompt** — Output from `courage.bridges.prompt_geometry.perceive()`

    | Metric | Example |
    | -------- | --------- |
    | Prompt Class | `PromptClass.Assertion` |
    | Entropy | 0.6708 |
    | Coherence | 0.9344 |
    | Decidability | 0.3292 |
    | Hostility | 0.0000 |
    | Status | LIQUID |

3. **Forge SBE Density Matrix** — The density matrix of the *input prompt*, computed before generation:

    | Metric | Value |
    | -------- | ------- |
    | total_eigenvalues | 28 |
    | nonzero_eigenvalues | 25 |
    | purity | 0.207001 |
    | entropy_bits | 2.839430 |
    | l1_coherence | 5.140790 |

    **+ Top Off-Diagonal Coherences** (when available):

    | From → To | Re | Im | Magnitude |
    | ----------- | -------- | -------- | ----------- |
    | ⎵→∗ | +0.221819 | +0.007951 | 0.221962 |
    | t→∗ | +0.109819 | -0.006604 | 0.110017 |
    | e→∗ | +0.051351 | +0.032621 | 0.060836 |
    | ... | | | |

4. **Immune System Antibodies** — Loaded constraints from structural antibodies and auto-synthesized rules
5. **Categorical Proof Decomposition** — How the proof was decomposed into local sections (lemmas)

### Act II: The Retinue Debate

The actual generation and adversarial critique. Every detail of the Retinue's work.

**Must contain:**

1. **Model Selection** — Which model was selected and why (entropy/decidability routing)
2. **Begemot's Assertions** — Full code from each candidate (1–3 begemots), with character metadata:
    - Model, temperature, mode (Rust/Lean/Python)
    - L1 obstruction score per candidate
    - Full source code in fenced blocks
3. **Compilation Gate** — Pass/fail per candidate, retry count
4. **Koroviev's Critique** — The full adversarial counter-argument, rigor score, specific counterexamples
5. **Cartographer's Map** — Domain boundaries and context injections (when present)

### Act III: The Epistemic Sieve & Verification

Where chaos meets formal logic.

**Must contain:**

1. **Woland Validation** — The complete PASS/FAIL message with the Woland's reasoning
2. **Sieve Main-SBE Density Matrix** — The density matrix of the *output* after validation:

    | Metric | Value |
    | -------- | ------- |
    | total_eigenvalues | 28 |
    | nonzero_eigenvalues | 27 |
    | purity | 0.598010 |
    | entropy_bits | 1.369990 |
    | l1_coherence | 3.432628 |

    **+ Top Off-Diagonal Coherences** (required for research):

    | From → To | Re | Im | Magnitude |
    | ----------- | -------- | -------- | ----------- |
    | ⎵→∗ | +0.283814 | -0.014181 | 0.284168 |
    | s→∗ | +0.093811 | +0.008286 | 0.094177 |
    | ... | | | |

3. **QUIP SBE** — If active, the quantum purity density matrix with its own off-diagonal table

### Act IV: Margarita Sandbox (Static Analysis)

**Must contain:**

1. **Safety audit table** — Each check (unsafe blocks, non-termination, file I/O, network, shell, obfuscation, unbounded mutability)
2. **Overall verdict** — PASS/VETOED with issue count
3. **Issues detected** — Specific findings with counts

### Act V: The Final Verdict

**Must contain:**

1. **Master's Assessment** — Full JSON verdict with `verdict`, `epistemic_value`, `quality`, `reason`, `failure_modes`
2. **Verdict Sync** — Decision + reason (e.g., `COMPOSTED — safety_veto`)

### Act VI: The Intern's Report

**Must contain:**

1. **File integrity checks** — Trace exists, fitness exists, compost directory exists
2. **Integrity score** — N/N checks passed

### Act VII: Abadonna's Crystallization

**Must contain:**

1. **Motif Mining** — Analysis of all traces with failure frequency table:

    | Motif | Canonical | Frequency | Score | Status |
    |-------|-----------|-----------|-------|--------|
    | `parse_error` | SyntaxFailure | 21 | 0.145 | 🛡️ OPERATOR SYNTHESIZED |
    | `H^2 formal bound violation` | Uncategorized | 9 | 0.062 | 🛡️ OPERATOR SYNTHESIZED |

2. **Structural Reasoning Motifs** — DAG topology patterns:

    | Topology Signature | Occurrences | Avg Purity | Dominant Failure |
    |--------------------|-------------|------------|------------------|
    | `linear:n1:e0:b0:m0:d0` | 28 | 1.0000 | `parse_error` |

3. **Crystallization** — The artifact written to `pontius_pilate_crystallizations.jsonl`

---

## SBE Density Matrix Specification

Every SBE checkpoint **should** produce the full density matrix report. The minimum required fields:

```
### [Checkpoint Name] SBE Density Matrix

- **Purity:** Tr(ρ²) — 1.0 = pure state, low = mixed
- **Entropy:** -Tr(ρ log₂ ρ) bits — information content
- **L1 Coherence:** Σ|ρᵢⱼ| (i≠j) — off-diagonal norm
- **Eigenvalues:** N of 28 non-zero — rank of the state

#### Top Off-Diagonal Coherences

| From → To | Re | Im | Magnitude |
|-----------|--------|--------|-----------|
| (token class pairs, sorted by magnitude descending) |
```

The off-diagonal coherences are the research gold — they show which token-class domains are entangled in the prompt/output state. High `⎵→∗` coherence means space-wildcard coupling. Character-specific coherences (e.g., `t→∗`, `e→∗`) reveal which token streams dominate the reasoning geometry.

---

## Implications

### 1. Research Instrument

The narrative is the primary tool for understanding *why* the engine succeeds or fails. The flattened trace gives you the `failure_modes` array; the narrative gives you Koroviev's exact counterexample that broke the logic.

### 2. Few-Shot Training

5 successful `uns_*.md` narratives in an LLM's context window teach it the required tone, deference to Koroviev, and geometric constraints.

### 3. The Library of Babel

`.narratives/` is a chronological encyclopedia of machine cognition debating mathematical structures.
