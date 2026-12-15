---
name: magic-gap-measurement
description: Math-TeX skill for Hilbert space mapping and symmetry breaking detection. Used to quantify "nonstabilizerness" (magic) in semantic claims.
tags: [Math, Physics, Hilbert Space, Stabilizer Entropy, Magic Gap, Truth]
---

# Magic Gap Measurement

Treat truth as a physics problem. Map semantic claims into a Hilbert space and calculate their **Magic Gap** to detect fabrications.

## Core Formula

### Stabilizer Entropy (M)

Measures how much "magic" (non-linear resource) is required to produce a quantum state (claim).

### The Magic Gap (M_gap)

```
M_gap = M_extrinsic - M_intrinsic
```

- **M_intrinsic**: The entropy of the claim in isolation.
- **M_extrinsic**: The entropy when the claim is embedded in the global World State (`w_t`).

## Interpretation Rules

| Gap Value | Interpretation | Verdict |
| :--- | :--- | :--- |
| **M_gap ≤ 0** | Claim fits causal logic. | **TRUTH** |
| **M_gap > 0** | Claim requires a "Magic" shortcut. | **LIE / SYMMETRY BREAK** |

## Core Commands

### Map to Bloch Sphere

```bash
# Project a claim onto the Bloch sphere to visualize truth-value
python scripts/hilbert_mapper.py "Claim text..." --bloch-output
```

### Calculate Gap

```bash
# Run the Stabilizer Entropy check on a research node
python scripts/stabilizer_calc.py path/to/research.md
```

## Integration: The "Suspect Asymmetry" Trace

When `M_gap` spikes unexpectedly:

1. Identify the **Symmetry Break**.
2. Tag as `SUSPECT_ASYMMETRY`.
3. Ship to **Panepistimion** for academic forensics.

---

> *Physics doesn't lie. If the M_gap is positive, the story is broken.*
