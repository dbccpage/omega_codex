---
documentation_contract: education-documentation/v1
title: "CODA Level 08: Finite Descent Authority (FDA) & GTLA Architecture"
kind: mathematical-reference
level: 8
status: active
maturity: research
claim_status: source_scoped
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 08: Finite Descent Authority (FDA) & GTLA Architecture

**AuthorityEffect:** None.  
**Level:** Level 08 (Authority)  
**CODA Reference:** §7, §8.3–8.4  
**Claim IDs:** CODA-11, CODA-14, CODA-21 through CODA-26

**What is proved here:** CODA-11 and one induction under CODA-24 have Lean proofs. Everything else on this page is declared policy or analogy.

---

## 1. Schematic & Conceptual Architecture

![Level 08: FDA & GTLA Authority Architecture](../../ANA-100-CODA/images/coda_08_fda_gtla_authority.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

FDA organizes the movement from a proposal to a finite packet, verifier result, and scoped decision grade. GTLA is the declared architecture that records evidence and grants separately. Apart from CODA-11 and one induction under CODA-24, this level states policies. A policy is a requirement someone adopts; no page here shows that any program enforces it.

---

## 2. Mathematical Presentation

1. **CODA-11 (Standing = Evidence AND Grant)** (a definition, with its elementary properties):
   $$\operatorname{Standing}(E, G) := E \land G$$
   - **Theorem:** Standing implies a grant; evidence alone does not imply standing.
   - **Proof:** A conjunction gives its second part. $E = \text{True}, G = \text{False}$ has evidence but lacks standing.
   - **Status:** Lean theorems [`standing_requires_grant`](../lean4/LevelClaims.lean#L176), [`evidence_alone_insufficient`](../lean4/LevelClaims.lean#L178). No axioms. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0. They are properties of the declared definition, not of any authorization system.

2. **Seven FDA Guards** (names defined in the [FDA package](../../ANA-107-CODA-FDA/code/coda_fda_core.py)):
   - g₁ `accepted`, g₂ `deterministic`, g₃ `zero_residual_mass`, g₄ `skeleton_preserving`, g₅ `exhaustive`, g₆ `no_pending_lift`, g₇ `no_refusal`.

3. **Six Authority Boundaries (CODA-21 through CODA-26):**

   | Claim | Statement | Status |
   |---|---|---|
   | CODA-21 (Coproduct Separation) | Terminal type $\mathbb{T} := \mathbb{T}_{\mathsf{auth}} \amalg \mathbb{T}_{\mathrm{res}} \amalg \mathbb{F}_{\mathrm{term}}$. | Declared policy |
   | CODA-22 (Role Non-Impersonation) | Categories $\mathcal{P}, \mathcal{E}, \mathcal{A}$ are to have disjoint morphism classes. | Declared policy |
   | CODA-23 (Authority Gap) | $\operatorname{eval}(x) = \mathrm{valid}$ does not by itself give $\operatorname{grant}(x) = \mathrm{authorized}$. | Declared policy |
   | CODA-24 (Reasoning Non-Generation) | **If** $\operatorname{step}(\mathcal{E}) \subseteq \mathcal{E}$, then $\forall n,\; \operatorname{step}^n(\mathcal{E}) \subseteq \mathcal{E}$. | The implication: Lean [`closed_under_iteration`](../lean4/LevelClaims.lean#L188) (no axioms). Without the hypothesis it is false: [`closure_hypothesis_needed`](../lean4/LevelClaims.lean#L194). That real reasoning steps satisfy the hypothesis, and the finite-budget requirement, are declared policy |
   | CODA-25 (Anomalon Boundary) | A class with positive $\ell^1$ quotient distance is to be retained, not averaged or suppressed. | Declared policy |
   | CODA-26 (Verification Limits) | When an envelope is identified as outside what the verifier can decide, halt with a typed refusal. No particular envelope is shown undecidable here, and no decision procedure is given. | Declared policy |

4. **CODA-14 (Declared Workflow Loop)** (declared policy):
   Supply → Declare → Evaluate → Grant → Admit → Record.

---

## 3. Connection to Genesis & S(n)

Analogies only.

- [Genesis Level 15](../../ANA-000-ALEPH/levels/gen/15_progress_licensing_contract.md) describes a reference implementation that binds execution licenses to their inputs, and says identity of the authority remains the consumer's obligation.
- [Genesis Level 80](../../ANA-000-ALEPH/levels/gen/80_scoped_authorization_invariants.md) reports that an invariant kept by every event is constant on reachable states, and says this does not authenticate a license.
- [Domain D of the four domains](../../../omega_engine_operads/skills/governance-pfp/references/two_object_identity_and_four_domains.md) declares that local receipts never confer authority.

---

## 4. What This Level Supports

- In the declared model, evidence does not imply a grant and a grant does not imply evidence ([`evidence_grant_independent`](../lean4/LevelClaims.lean#L182)).
- Six declared authority boundaries, as policies.
- A declared workflow with typed terminal outcomes.

## 5. What This Level Does Not Support

- Authentication of a grantor, enforcement of roles, or cryptographic signatures.
- Proof that any implementation actually enforces these policies.
- General decision procedure for undecidable authorization envelopes.

## 6. Narrowest Defensible Claim

In the declared logical model, evidence alone does not confer standing. The six authority boundaries are design requirements; the only mathematical content claimed for them here is the induction under CODA-24, on its stated hypothesis.

## 7. Next Test Needed

Assemble all components into the unified eight-component architecture with typed residuals (Level 09).
