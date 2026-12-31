---
documentation_contract: education-documentation/v1
title: "CODA Level 02: Repair Families, Exhaustion & Extension"
kind: mathematical-reference
level: 2
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 02: Repair Families, Exhaustion & Extension

**AuthorityEffect:** None.  
**Level:** Level 02 (Repair)  
**CODA Reference:** §3  
**Claim ID:** CODA-04

**What is proved here:** CODA-04 has Lean proofs. The split into repair, extension and refusal is a declared policy. The remark that failed repairs do not yield an extension is prose. Section 3 gives reading links, not proofs.

---

## 1. Schematic & Conceptual Architecture

![Level 02: Repair Families, Exhaustion & Extension](../../ANA-100-CODA/images/coda_02_repair_exhaustion_extension.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

When observation descent fails (a collision exists), CODA introduces a **repair problem**: a set $A$ of admitted moves and a predicate $R(a)$ saying move $a$ meets the protected requirement.

---

## 2. Mathematical Presentation

1. **Exhaustion Predicate:**
   $$\operatorname{Exhausted}(A, R) \;:\Longleftrightarrow\; (\forall a \in A)\;\neg R(a)$$
   An obstruction is this scoped assertion or a proved criterion for it.

2. **CODA-04 (Exhaustion and Ties):**
   - A working member of $A$ refutes exhaustion of $A$: [`working_member_refutes`](../lean4/LevelClaims.lean#L89).
   - If $B \subseteq A$, exhaustion of $A$ implies exhaustion of $B$: [`exhausted_submenu`](../lean4/LevelClaims.lean#L92). The converse is false in general: [`submenu_converse_fails`](../lean4/LevelClaims.lean#L95).
   - If $a, b \in A$ and $c(a) = c(b)$, and $c(a)$ is least over $A$, then $c(b)$ is least over $A$: [`tied_minimum`](../lean4/LevelClaims.lean#L101).
   - **Status:** Lean theorems, no axioms. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

3. **The Tripartite Action Split** (declared policy, not a theorem):
   - **Repair:** Uses already declared operations (same level, same carrier).
   - **Extension:** Changes the observation, carrier, operations, or requirements, and so poses a new problem.
   - **Refusal:** Records a reason to stop attempting (not a numerical residual).

---

## 3. Connection to Genesis & S(n)

Reading links only; none of them is proved from CODA-04.

- [Genesis Level 13](../../ANA-000-ALEPH/levels/gen/13_primitive_passage_routing.md) concerns a remove/build menu that is exhaustive for its own grammar, and says neither label authorizes execution.
- [Genesis Level 14](../../ANA-000-ALEPH/levels/gen/14_search_exhaustion_gate.md) keeps "no witness in a fully searched finite domain" apart from resource exhaustion and from an unbounded impossibility theorem.
- The [Tripartite Non-Conflation Law](../../../omega_engine_operads/skills/governance-pfp/references/two_object_identity_and_four_domains.md) is a declared rule: repair, extension and promotion are different acts.

---

## 4. What This Level Supports

- Scoped exhaustion over a declared menu, inherited by submenus.
- Equal-cost candidates share the least-cost property. No rule for breaking the tie is given.
- A declared separation of repair, extension, and refusal.

## 5. What This Level Does Not Support

- Existence of a successful repair from menu failure.
- Selection of a unique extension when repair fails.
- Existence of a minimum: nothing here shows that a least cost is attained. (For a finite nonempty set of working moves with totally ordered costs it is, but that is not one of these theorems.)

## 6. Narrowest Defensible Claim

A working member refutes scoped exhaustion; exhaustion passes to submenus and not in general back; failure of all current repairs does not establish that a successful extension exists.

## 7. Next Test Needed

Introduce finite-dimensional vector spaces and the cochain complex to quantify repair residuals (Level 03).
