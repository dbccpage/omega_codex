---
documentation_contract: education-documentation/v1
title: "CODA Level 05: Representation Transport (MUR) & Loss Ledgers"
kind: mathematical-reference
level: 5
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 05: Representation Transport (MUR) & Loss Ledgers

**AuthorityEffect:** None.  
**Level:** Level 05 (Transport)  
**CODA Reference:** §5.1  
**Claim ID:** CODA-07

**What is proved here:** Only CODA-07 has a Lean proof. The loss ledger is a declared record format, the quantitative transport paragraph is prose, and section 3 gives analogies.

---

## 1. Schematic & Conceptual Architecture

![Level 05: Representation Transport (MUR) & Loss Ledgers](../../ANA-100-CODA/images/coda_05_mur_transport_loss.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

MUR (Meta-Unifying Re-Presentation) concerns transport of representations between state spaces through commuting squares, and records of what a transport loses.

---

## 2. Mathematical Presentation

1. **Transport Commuting Square:**
   $$p' \circ F = f \circ p$$
   where $F : X \to X'$, $f : P \to P'$, and $p, p'$ are observations.

2. **CODA-07 (Transported Query Factor):**
   - **Terms:** $q' : X' \to Y$, $\bar{q}' : P' \to Y$, and the square above.
   - **Theorem:** If $q' = \bar{q}' \circ p'$, then $q' \circ F = \bar{q}' \circ f \circ p$.
   - **Proof:** Substitute the square identity into $q'(F(x)) = \bar{q}'(p'(F(x)))$.
   - **Status:** Lean theorem [`transport_factor`](../lean4/LevelClaims.lean#L108). No axioms. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

3. **Loss Ledger** (a declared record format; nothing is proved about it):
   - **Erased** (distinction lost by transport)
   - **Identified** (distinct elements mapped to the same target)
   - **Approximated** (preserved within a stated tolerance)
   - **Unresolved** (no determination made)

4. **Quantitative Transport** (prose): for FOC packets, compatible linear transports satisfy $T_1 d_0 = d_0' T_0$, $T_2 d_1 = d_1' T_1$, and $T_2 a_2 = a_2' S_2$. The first and third give $T_1(\operatorname{im} d_0) \subseteq \operatorname{im} d_0'$ and $T_2(\operatorname{im} a_2) \subseteq \operatorname{im} a_2'$, so classes go to classes. In finite dimension $T_1$ and $T_2$ have finite weighted norms $C_1$, $C_2$, and the squares give $\Phi_1' \le C_1\Phi_1$ and $\Gamma_2' \le C_2\Gamma_2$. They do not show that the values stay the same or do not grow; not growing follows if $C_1, C_2 \le 1$. This has no Lean proof here.

---

## 3. Connection to Genesis & S(n)

Analogies only.

- [Genesis Level 16](../../ANA-000-ALEPH/levels/gen/16_presentation_descent_coherence.md) supplies a retraction $r \circ u = \operatorname{id}$ as an assumption; CODA-07 has no retraction.
- For the MSS-N tower, $d_N(u_N(x)) = x$ is recorded as an [obligation on future lifts](../../../omega_engine_operads/skills/governance-pfp/references/mssn_tower_grammar_and_stages.md), with no predecessor lift claimed. It is not an established law.
- The [two-object note](../../../omega_engine_operads/skills/governance-pfp/references/two_object_identity_and_four_domains.md) says the PFP runtime emits residual loss ledgers. No map to the ledger above is given.

---

## 4. What This Level Supports

- Transfer of a particular query factor through a commuting square.
- A vocabulary of four entries for recording what a transport loses.

## 5. What This Level Does Not Support

- Injectivity, invertibility, or norm preservation of transport.
- Preservation of every query (only the named one).
- Authority or grants from successful transport.

## 6. Narrowest Defensible Claim

A commuting observation square transfers a named query factor. The loss ledger is a record to be filled in; the theorem does not fill it.

## 7. Next Test Needed

Test whether multiple local solutions can be assembled into a global section (Level 06).
