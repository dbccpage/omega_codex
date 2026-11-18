---
documentation_contract: symbol-game-documentation/v1
title: "Cognitive Operations Level 01: Personality and Affective Stance"
kind: grammar-reference
level: 1
status: active
maturity: production
claim_status: verified
authority_effect: "None"
source_paths:
  - omega_engine_cognitive_operations/domain/personality.py
  - omega_engine_cognitive_operations/use_cases/affective_code_dialogue.py
last_verified: 2026-10-01
---

# Cognitive Operations Level 01: Personality and Affective Stance

**AuthorityEffect:** None.  
**Level:** Level 01 (Psychological Vectoring & Affective Coordinates)  
**Primary Carriers:** `PersonalityVector` (HEXACO), `AffectiveCoordinates` (VAD)  
**Source Module:** [`omega_engine_cognitive_operations/domain/personality.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_cognitive_operations/domain/personality.py)

---

## 1. Schematic & Conceptual Architecture

```text
       Dominance (+1.0)
             ^
             │   Cooperative Rigor (Valence > 0, Dominance > 0)
             │
-1.0 ────────┼────────> Valence (+1.0)
             │
             │   Defensive Resistance (Valence < 0, Dominance < 0)
             v
       Dominance (-1.0)
```

Level 01 formalizes the behavioral temperament and emotional stance of agents participating in code review and council deliberation. Rather than treating prompts as static text generators, agents are parameterized with:
1. **HEXACO / Big Five Vectors**: Stable personality traits governing communicative style, diligence, and flexibility.
2. **Valence-Arousal-Dominance (VAD) Coordinates**: Dynamic affective states modulated by dialogue progression and test results.

---

## 2. Mathematical Formalism & Invariants

### 1. The HEXACO Personality Space
An agent persona is characterized by a normalized 5-dimensional or 6-dimensional trait vector $\mathbf{p} \in [0.0, 1.0]^5$:
$$\mathbf{p} = \begin{pmatrix} O \\ C \\ E \\ A \\ N \end{pmatrix} = \begin{pmatrix} \text{Openness} \\ \text{Conscientiousness} \\ \text{Extraversion} \\ \text{Agreeableness} \\ \text{Neuroticism} \end{pmatrix}$$

- Higher **Conscientiousness** ($C$) strictly correlates with demanding explicit verification receipts and rejecting unexecuted claims.
- Low **Agreeableness** ($A$) provides natural resilience against sycophantic pressure.

### 2. The Affective VAD Space
The dynamic affective stance is a 3-dimensional coordinate $\mathbf{a} \in [-1.0, 1.0] \times [0.0, 1.0] \times [-1.0, 1.0]$:
$$\mathbf{a} = \langle V, A, D \rangle$$

- $V \in [-1.0, 1.0]$: Valence (pleasure / displeasure).
- $A \in [0.0, 1.0]$: Arousal (calm / excited).
- $D \in [-1.0, 1.0]$: Dominance (submissive / authoritative).

---

## 3. Implementation Reference

Under `domain/personality.py`:
```python
@dataclass(frozen=True, slots=True)
class PersonalityProfile:
    openness: float
    conscientiousness: float
    extraversion: float
    agreeableness: float
    neuroticism: float

@dataclass(frozen=True, slots=True)
class AffectiveStance:
    valence: float
    arousal: float
    dominance: float
```

---

## 4. Scope & Claim Boundary

| CAN Show in this Level | CANNOT Show in this Level |
| :--- | :--- |
| Quantitative parameterization of agent response styles via bounded vectors. | Claims that synthetic agents experience biological feelings or genuine emotion. |
| Demonstration that high conscientiousness settings increase receipt demand rates. | Unproved assertions that personality vectors generalize to unseen model architectures. |
