---
documentation_contract: education-documentation/v1
title: "CODA Level 00: Witnessed Difference & Primitive Distinction"
kind: mathematical-reference
level: 0
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 00: Witnessed Difference & Primitive Distinction

**AuthorityEffect:** None.  
**Level:** Level 00 (Foundation)  
**CODA Reference:** §2.1 (Witnessed Difference)  
**Claim ID:** CODA-01

**What is proved here:** CODA-01 has a Lean proof. The remarks on symmetry and quotients (section 2, items 2 and 4) are prose, and section 3 gives reading links, not proofs.

---

## 1. Schematic & Conceptual Architecture

![Level 00: Witnessed Difference & Primitive Distinction](../../ANA-100-CODA/images/coda_00_witnessed_difference.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

CODA begins with a **witnessed irreflexive relation**: a carrier, a relation that no element bears to itself, and one exhibited related pair. No measurement, algebra, repair, cost or authority is part of this signature.

---

## 2. Mathematical Presentation

1. **Witnessed Difference Signature:**
   $$W = (X, D, a, b, w), \quad D \subseteq X \times X, \quad (\forall x \in X)\;\neg D(x,x), \quad w : D(a,b)$$

2. **Properties Absent from the Definition:**
   - Symmetry, transitivity, decidability, finiteness, and numerical magnitude are not assumed.
   - Ordinary equality in the ambient mathematics is already available; CODA does not construct a new notion of identity.

3. **CODA-01 (Inhabited Distinction):**
   - **Theorem:** The supplied elements satisfy $a \neq b$.
   - **Proof:** Substituting $a = b$ into $D(a,b)$ gives $D(a,a)$, contradicting irreflexivity. The witness $a$ also shows that the carrier is not empty.
   - **Status:** Lean theorem [`witnessed_distinct`](../lean4/LevelClaims.lean#L27); detector form [`detector_pair_distinct`](../lean4/LevelClaims.lean#L33). No axioms. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

4. **Detector Alternate Path:**
   - A detector $\delta : X \times X \to V$ with $\delta(x,x) = 0_V$ and $\delta(a,b) \neq 0_V$ defines a derived irreflexive relation $D_\delta(x,y) :\Leftrightarrow \delta(x,y) \neq 0_V$.
   - Symmetry requires an additional law; a quotient by $\delta(x,y) = 0_V$ requires that zero-relation to be an equivalence relation.

---

## 3. Connection to Genesis & S(n)

These are reading links. No map between CODA and either system is proved here.

- [Genesis Level 00](../../ANA-000-ALEPH/levels/gen/00_presentation_void.md) is titled "Opaque supply": supplying a token leaves the regime unchanged. That page states no identity with an S(n) stage.
- [Genesis Level 02](../../ANA-000-ALEPH/levels/gen/02_primitive_difference_separation.md) reports the same elementary argument, $a \neq b$ from a witness and irreflexivity, with its own sources.
- The [S(n) level table](../../../omega_engine_operads/skills/governance-pfp/references/sn_mssn_level_decomposition_and_epochs.md) lists $V_0 = \emptyset$ for its Level 00. CODA-01 starts from a carrier that already has two elements.

---

## 4. What This Level Supports

- An exhibited pair $(a, b)$ with $a \neq b$ in the carrier.
- The carrier therefore has at least two distinct elements.
- Nothing about the relation beyond irreflexivity and the one witness.

## 5. What This Level Does Not Support

- Symmetry, transitivity, or metric structure.
- Any numerical magnitude or distance measure.
- Any authority, observation, or repair capability.

## 6. Narrowest Defensible Claim

If a relation on a carrier is irreflexive and $D(a,b)$ is supplied, then $a \neq b$.

## 7. Next Test Needed

Add an observation map $p : X \to P$ and test whether a query $q : X \to Y$ can factor through it (Level 01).
