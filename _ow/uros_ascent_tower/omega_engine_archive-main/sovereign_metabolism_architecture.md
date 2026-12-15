--- yaml
title: sovereign_metabolism_architecture
file_name: sovereign_metabolism_architecture.md
file_location: ~/anomalon/anomalon_kernel/.codex/codex/sovereign_metabolism_architecture.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Sovereign Metabolism Architecture

The Sovereign Metabolism (`engines/metabolism.py`) has been refactored from an imperative state machine into a **Categorical Pipeline** using the `catkit` library.

## 1. Compositional Structure (Kleisli Category)

The core logic is a composition of morphisms in the Kleisli category of the `Escalation` monad:

$$ \text{Pipeline} = \text{Forge} \circ \text{Triage} \circ \text{VectorSearch} \circ \text{Distill} \circ \text{Filter} $$

In Python code:

```python
result = (
    Escalation.escalate(anomaly)
    .bind(self._tier_2_vector_search)
    .bind(self._tier_3_triage)
    .bind(self._tier_4_forge)
)
```

## 2. Monads

### Tier 0: The Filter (`Maybe` Monad)

Handles the "Existence" context.

- **Input:** `FileEvent`
- **Output:** `Maybe[tuple[path, content]]`
- **Semantics:** If `Nothing`, the file is ignored (debounce, wrong extension, unchanged hash). If `Just`, it proceeds.

### Tiers 1-4: The Pyramid (`Escalation` Monad)

Handles the "Resolution" context.

- **Input:** `Anomaly`
- **Output:** `Escalation[Anomaly]`
- **Semantics:**
  - `Left(Handled)`: The issue was resolved or classified as benign. **Short-circuits** the pipeline.
  - `Right(Escalate)`: The issue is novel/unhandled. **Propagates** to the next tier.

## 3. Tiers

| Tier | Component | Function | Monadic Action |
|---|---|---|---|
| **0** | **Filter** | Input Validation, Debounce, Hashing | `Maybe` (Stop if invalid) |
| **1** | **Distill** | AST Scan (`SovereignCodeAuditor`) | Fan-out to List (then `Escalation` per item) |
| **2** | **Vector** | Vector Search (Vertex AI) | Stop if Match / Escalate if Novel |
| **3** | **Triage** | LLM Classifier (Sonnet) | Stop if Benign / Escalate if Novel |
| **4** | **Forge** | Rule Synthesis (Opus) | Stop (Draft Rule) |

## 4. State Management (Coalgebra)

The `SovereignMetabolism` class acts as a Coalgebra:
$$ S \times E \to S \times O $$
Where $S$ is `(seen_hashes, file_hashes)`, $E$ is `FileEvent`, and $O$ is the side-effect (Logging/Rule Creation). State updates happen strictly in Tier 0.
