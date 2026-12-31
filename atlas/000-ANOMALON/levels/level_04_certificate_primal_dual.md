---
documentation_contract: education-documentation/v1
title: "CODA Level 04: Certificate Verification & Primal-Dual Bounds"
kind: mathematical-reference
level: 4
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 04: Certificate Verification & Primal-Dual Bounds

**AuthorityEffect:** None.  
**Level:** Level 04 (Certificates)  
**CODA Reference:** §4.2  
**Claim ID:** CODA-06

**What is proved here:** CODA-06 and the three example rows have Lean proofs. Statements about the Python checker are descriptions of code, not theorems. Section 3 gives analogies.

---

## 1. Schematic & Conceptual Architecture

![Level 04: Certificate Verification & Primal-Dual Bounds](../../ANA-100-CODA/images/coda_04_certificate_primal_dual.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

A claimed value of $\Phi_1$ can be checked by supplying a matching **dual witness**. The same theorem with $a_2$ in place of $d_0$ checks $\Gamma_2$. That a matching witness always exists is not proved here.

---

## 2. Mathematical Presentation

1. **CODA-06 (Matching Dual Bound):**
   - **Theorem:** Suppose $r = x + d_0 f$, a covector $y$ satisfies $y \cdot d_0 = 0$ and $|y_i| \le w_i$, and $y(x) = \|r\|_{1,w}$. Then $f$ is an optimal repair and that common value equals $\Phi_1([x])$.
   - **Proof:** For every $g$, annihilation gives $y(x + d_0 g) = y(x)$, while coordinate bounds give $y(x + d_0 g) \le \|x + d_0 g\|_{1,w}$. The supplied repair attains this lower bound.
   - **Status:** Lean theorem [`matching_dual_bound`](../lean4/LevelClaimsMathlib.lean#L154), over the reals with finitely many coordinates. The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.

2. **Worked Examples (Exact Rational):**
   The packet is $C^1 = \mathbb{R}^3$, $d_0(t) = (t,0,0)$, $d_1(a,b,c) = c$, $a_2 = 0$, all weights 1. For input $(a,b,c)$ the repair is $f=-a$, the residual $(0,b,c)$, the dual witness $y = (0, \operatorname{sgn} b, \operatorname{sgn} c)$, and $\Phi_1 = |b|+|c|$, $\Gamma_2 = |c|$.

   | Input | Repair | Residual | $\Phi_1$ | $\Gamma_2$ | Grade |
   |---|---|---|---:|---:|---|
   | $(2, 0, 0)$ | $-2$ | $(0, 0, 0)$ | 0 | 0 | `ExactRepair` |
   | $(2, 3, 0)$ | $-2$ | $(0, 3, 0)$ | 3 | 0 | `CoherentResidual` |
   | $(2, 3, 5)$ | $-2$ | $(0, 3, 5)$ | 8 | 5 | `NonclosedDefect` |

   - **Status:** Lean theorems [`ex_values`](../lean4/LevelClaimsMathlib.lean#L191) and [`level04_rows`](../lean4/LevelClaimsMathlib.lean#L212).

---

## 3. Connection to Genesis & S(n)

Analogies only; none of these is used to prove CODA-06.

- [Level 08: the D8 bound and its path witness](../../ANA-000-ALEPH/levels/gen/08_discrete_primal_dual.md) pairs a lower bound with a path witness in its own package.
- [`lp_max_form_weak_duality`](../../ANA-300-TFQM/lean4/LpWeakDuality.lean) is weak duality for a maximum-form linear program. It is a different statement, and its file says it does not prove the norm and dual-norm bound used for $\Phi_1$.

---

## 4. What This Level Supports

- Independent checking of a supplied primal-dual pair.
- The three example rows. The companion Python checker uses exact `Fraction` arithmetic; the Lean theorems are stated over the reals.

## 5. What This Level Does Not Support

- Assertion that a particular solver always finds a certificate.
- Extension of the certificate beyond the specific packet, weights, and query.

## 6. Narrowest Defensible Claim

A supplied primal repair and matching dual witness certify optimality when annihilation and coordinate bounds hold.

## 7. Next Test Needed

Test whether the FOC representation can be transported between different state spaces (Level 05).
