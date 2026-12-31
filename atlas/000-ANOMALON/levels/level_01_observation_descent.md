---
documentation_contract: education-documentation/v1
title: "CODA Level 01: Observation, Image Factorization & Descent"
kind: mathematical-reference
level: 1
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 01: Observation, Image Factorization & Descent

**AuthorityEffect:** None.  
**Level:** Level 01 (Observation)  
**CODA Reference:** §2.2–2.3  
**Claim IDs:** CODA-02, CODA-03

**What is proved here:** CODA-02 and CODA-03 have Lean proofs. Section 3 is a reading link, not a proof.

---

## 1. Schematic & Conceptual Architecture

![Level 01: Observation, Image Factorization & Descent](../../ANA-100-CODA/images/coda_01_observation_descent.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

Once a witnessed distinction exists (Level 00), CODA adds an **observation** $p : X \to P$ and a **query** $q : X \to Y$. The central question: can the query be computed from the observation alone?

---

## 2. Mathematical Presentation

1. **Image Factorization:**
   - Let $I = p(X)$ be the **realized image**. Query descent asks for $\bar{q} : I \to Y$ with $\bar{q}(p(x)) = q(x)$.

2. **CODA-02 (Descent on the Image):**
   - **Theorem:** A unique image factor $\bar{q} : I \to Y$ exists if and only if $p(x) = p(y) \implies q(x) = q(y)$ for all $x, y$.
   - **Proof:** A factor sends equal observations to equal answers. The converse sets $\bar{q}(z) = q(x)$ for a chosen $x$ with $p(x) = z$; fiber constancy makes this independent of the choice, and every $z \in I$ has such an $x$, which gives uniqueness.
   - **Status:** Lean theorem [`image_factor_iff`](../lean4/LevelClaims.lean#L43). It uses `Classical.choice` (to pick representatives) and `Quot.sound`. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

3. **CODA-03 (Collision Persistence):**
   - A **collision witness** is a pair $(x, y)$ with $p(x) = p(y)$ but $q(x) \neq q(y)$.
   - **Theorem:** A collision rules out a factor through $p$ and through every coarsening $c \circ p$. Any observation through which the same query factors must separate that pair.
   - **Status:** Lean theorems [`collision_no_factor`](../lean4/LevelClaims.lean#L64), [`collision_no_factor_coarsened`](../lean4/LevelClaims.lean#L70), [`factoring_observation_separates`](../lean4/LevelClaims.lean#L75). No axioms.
   - Separating one exhibited pair can leave another collision: [`one_pair_separated_another_left`](../lean4/LevelClaims.lean#L81).

---

## 3. Connection to Genesis & S(n)

A reading link only; no map is proved here.

- [Genesis Level 07](../../ANA-000-ALEPH/levels/gen/07_observational_context_profiles.md) states that two data collapse exactly when all declared context readouts agree. That is a statement about its own admission regime, not an instance of CODA-02 proved here.

---

## 4. What This Level Supports

- Exact necessary-and-sufficient condition for query descent through an observation.
- Collision persistence under coarsening (observation degradation cannot repair a collision).

## 5. What This Level Does Not Support

- A map on all of $P$ (only on the realized image $I$).
- Constructive inverse or surjectivity of observation.
- Any authority or repair capability.

## 6. Narrowest Defensible Claim

A query factors uniquely through the realized image of an observation if and only if it is constant on observation fibers.

## 7. Next Test Needed

Add repair families and exhaustion predicates to handle what happens when descent fails (Level 02).
