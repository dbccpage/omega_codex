---
documentation_contract: symbol-game-documentation/v1
title: "00. Foundations of 4E Cognition and Affective Stance Modeling"
kind: concept-exposition
status: active
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/four_e_cognition.py
  - omega_engine_cognitive_operations/domain/personality.py
  - omega_engine_cognitive_operations/use_cases/affective_code_dialogue.py
last_verified: 2026-10-01
---

# 00. Foundations of 4E Cognition and Affective Stance Modeling

**AuthorityEffect:** None.

## 1. The 4E Cognitive Science Framework in Software Systems

Cognitive operations within the Omega Engine are grounded in the **4E Cognition** paradigm, which models mental phenomena not as isolated centralized processes, but as structurally:

1. **Embodied**: Bound to the concrete operational physics, memory budgets, and token limits of the executing runtime environment.
2. **Embedded**: Situated within active repository worktrees, directory topologies, and git changeset states.
3. **Enactive**: Generated continuously through reciprocal tool calls, edits, and compiler feedback loops rather than passive internal reflection.
4. **Extended**: Distributed across external artifacts, including append-only ledgers, verification receipts, and multi-agent message busses.

```mermaid
graph TD
    A["4E Cognitive Agent"] --> B["Embodied: Token Budgets & Memory Fences"]
    A --> C["Embedded: Worktree & Git Topologies"]
    A --> D["Enactive: Tool Use & Compiler Feedback"]
    A --> E["Extended: External Ledgers & Proof Receipts"]
```

---

## 2. Personality Vectors & Affective Stance

The domain model under `domain/personality.py` formalizes agent temperament using multi-dimensional psychological coordinates:

### Big Five / HEXACO Dimensions
- **Openness to Experience** ($O \in [0.0, 1.0]$): Propensity to explore non-canonical heuristic branches versus adhering to established patterns.
- **Conscientiousness** ($C \in [0.0, 1.0]$): Rigor in receipt generation, type assertion checking, and claim hygiene.
- **Extraversion** ($E \in [0.0, 1.0]$): Degree of broadcast verbosity during council deliberation.
- **Agreeableness** ($A \in [0.0, 1.0]$): Willingness to compromise across contentious PR debates versus maintaining unyielding adversarial posture.
- **Neuroticism / Emotional Stability** ($N \in [0.0, 1.0]$): Sensitivity to test suite regressions and adversarial exploit probes.

### Affective Telemetry
Agent dialogues are monitored across three orthogonal emotional axes:
- **Valence** ($V \in [-1.0, 1.0]$): Subjective pleasantness/cooperation state of the interaction.
- **Arousal** ($A \in [0.0, 1.0]$): Urgency and intensity of token production.
- **Dominance** ($D \in [-1.0, 1.0]$): Degree of authority assertion within council deliberation.

---

## 3. Affective Code Dialogue Use Case

The `use_cases/affective_code_dialogue.py` pipeline coordinates code reviews wherein agent stances are dynamically adapted based on review findings:
- Clean, well-tested contributions elicit high valence, low arousal cooperative feedback.
- Boundary violations, swallowed exceptions, or unverified claims elicit low valence, high dominance corrective guidance.

---

## 4. Check for Understanding

1. *Why does the Omega Engine formalize external git artifacts as part of extended cognition?*
   - Because agent deliberation and context are bounded; persisting state into verified external ledgers extends the agent's working memory beyond individual context window constraints.
2. *What is the mathematical authority of an affective stance assessment?*
   - Strictly `AuthorityEffect: None`. Affective stances are diagnostic telemetry models, not legal or mathematical authorizations.
