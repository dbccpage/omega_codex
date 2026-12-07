---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 1600.02: Personality Vectors and Affective Code Dialogue"
kind: pedagogical-lesson
track: 1600_cognitive_operations_foundations
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 1600.02: Personality Vectors and Affective Code Dialogue

**AuthorityEffect:** None.  
**Track:** 1600_cognitive_operations_foundations  
**Domain Location:** [`omega_engine_cognitive_operations/domain/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_cognitive_operations/domain)  

---

## 1. Pedagogical Objective

In this lesson, you will master the mathematical formalisms used to model synthetic personality profiles (Big Five / HEXACO) and dynamic affective state vectors (Valence, Arousal, Dominance) across multi-agent code review dialogues.

---

## 2. Mathematical Formalisms of Affective States

Agents in the cognitive operations framework maintain typed psychological state spaces:

### 1. The VAD Affective Space
Each dialogue turn updates a three-dimensional affective vector $\mathbf{v} \in [-1, 1]^3$:
$$\mathbf{v} = (v, a, d)$$
- **Valence ($v \in [-1, 1]$):** Positivity or negative distress of the critique.
- **Arousal ($a \in [-1, 1]$):** Urgency or calm intensity of the interaction.
- **Dominance ($d \in [-1, 1]$):** Assertive authority versus yielding compliance.

### 2. Personality Archetypes (HEXACO / Big Five)
Agents are initialized with fixed baseline personality profiles:
$$\mathbf{p} = (O, C, E, A, N, H) \in [0, 1]^6$$
representing Openness, Conscientiousness, Extraversion, Agreeableness, Neuroticism, and Honesty-Humility.

---

## 3. Affective Code Dialogue Dynamics

During multi-agent code reviews, high arousal combined with low agreeableness can signal contentious review deadlocks:
- **Sycophancy Trap:** High Agreeableness ($A \approx 1$) and Low Dominance ($d < 0$) causes agents to praise flawed code, failing to detect subtle logic errors.
- **Hyper-Criticism Deadlock:** Very Low Valence ($v < -0.8$) and High Dominance ($d > 0.8$) causes endless nitpicking without progressive convergence.

The cognitive engine tracks these dynamics to detect when swarms diverge into non-productive cognitive attractors.

---

## 4. Check for Understanding

1. **Why does the cognitive operations engine track the Dominance dimension ($d$)?**  
   *Answer:* To detect asymmetric power dynamics and sycophantic yielding where subordinate agents withhold valid technical critiques.
2. **What happens when an agent's baseline Agreeableness is too high in a security review?**  
   *Answer:* The agent risks approving unsafe code due to polite consensus pressure rather than rigorous defect auditing.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports the formal mathematical tracking of synthetic agent state vectors across dialectical dialogues.
2. **What it does not support:** Does not claim that agent personality models mirror actual biological human consciousness.
3. **Narrowest defensible claim:** VAD vectors and HEXACO profiles provide a bounded toy framework for measuring and steering dialectical interaction dynamics in agent swarms.
4. **Next test needed:** Deliberation bouts in Track 1610.
