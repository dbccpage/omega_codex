---
documentation_contract: education-documentation/v1
title: "CODA Level 07: Finite Shadows (CS), Continuum (Q) & Bridge (CS_Q)"
kind: mathematical-reference
level: 7
status: active
maturity: research
claim_status: verified
authority_effect: "None"
source_paths:
  - atlas/ANA-100-CODA/paper.md
  - atlas/ANA-100-CODA/paper_claim_ledger.md
---

# CODA Level 07: Finite Shadows (CS), Continuum (Q) & Bridge (CS_Q)

**AuthorityEffect:** None.  
**Level:** Level 07 (Shadows & Continuum)  
**CODA Reference:** §6  
**Claim IDs:** CODA-09, CODA-10

**What is proved here:** CODA-09 and CODA-10 and the worked numbers have Lean proofs. The roles CS, Q and CS_Q are declared definitions. Section 3 gives analogies.

---

## 1. Schematic & Conceptual Architecture

![Level 07: Finite Shadows, Continuum Models & Bridge](../../ANA-100-CODA/images/coda_07_cs_q_finite_shadows.svg)

The diagram is a schematic. It is not evidence for any claim on this page.

Three related components address the boundary between finite observations and continuum models:

- **CS (Continuum Shadow):** A declared observation family $p_\lambda : X \to P_\lambda$ — a finite shadow.
- **Q (Continuum):** Continuum models requiring admitted metric, topological, or completion data.
- **CS_Q (Bridge):** Whether a continuum query factors through a given shadow family.

---

## 2. Mathematical Presentation

1. **CODA-09 (The Sampling Collision):**
   - **Theorem:** On a nondegenerate compact real interval, a finite set of point samples does not determine the integral of every continuous function.
   - **Proof:** For sample nodes $x_1, \ldots, x_k$, set $h(x) = \prod_i (x - x_i)^2$ (with $h = 1$ if there are none). This polynomial vanishes at every node, is nonnegative, and is nonzero somewhere in the interval, so it has positive integral. Thus $f$ and $f + h$ have identical samples but different integrals.
   - **Status:** Lean theorems [`sampling_collision`](../lean4/LevelClaimsMathlib.lean#L224) and [`no_integral_from_samples`](../lean4/LevelClaimsMathlib.lean#L239). The Lean files linked on this page are part of the default builds in [lean4](../lean4/README.md), Lean 4.35.0.
   - **Worked Example:** $f(x)=x$ on $[0, 10]$, samples at $\{0, 5, 10\}$, $h = [(x/10)(x/10 - 1/2)(x/10 - 1)]^2$, $\int_0^{10} h = 1/84$. Integrals: $50$ and $4201/84$. Lean: [`bump_samples`](../lean4/LevelClaimsMathlib.lean#L298), [`bump_integral`](../lean4/LevelClaimsMathlib.lean#L300), [`perturbed_integral`](../lean4/LevelClaimsMathlib.lean#L310).

2. **CODA-10 (Affine Quadrature):**
   - For $f(x) = x$ on $[0, 10]$ and $N \ge 1$ equal panels: $L_N = 50 - 50/N$, $R_N = 50 + 50/N$, $T_N = (L_N+R_N)/2 = 50 = \int_0^{10} x\,dx$.
   - The trapezoid rule is exact on affine functions, and samples at two distinct points determine an affine function. Neither reconstructs an arbitrary continuous function.
   - **Status:** Lean theorems [`left_right_sums`](../lean4/LevelClaimsMathlib.lean#L258), [`integral_identity_on_ten`](../lean4/LevelClaimsMathlib.lean#L275), [`trapezoid_affine`](../lean4/LevelClaimsMathlib.lean#L279), [`two_samples_determine_affine`](../lean4/LevelClaimsMathlib.lean#L288).

---

## 3. Connection to Genesis & S(n)

Analogies only; none follows from CODA-09 or CODA-10.

- [Genesis Level 18](../../ANA-000-ALEPH/levels/gen/18_discrete_cochain_fencing.md) asks that a cochain model be supplied explicitly, with $\partial^2 = 0$ checked, before homology is read from it.
- [Genesis Level 19](../../ANA-000-ALEPH/levels/gen/19_spectral_zeta_fencing.md) says that finite spectral data do not by themselves give analytic or physical objects.
- [WDP nonclaim N1](../../../omega_engine_operads/skills/governance-pfp/references/two_object_identity_and_four_domains.md) is "No Continuous Spacetime". Here the interval and the integral are supplied before any sample is taken.

---

## 4. What This Level Supports

- Finite samples cannot determine arbitrary continuous integrals (sampling collision).
- When the admissible class is restricted (e.g., affine), reconstruction may succeed.

## 5. What This Level Does Not Support

- Construction of the continuum domain from finite observations.
- Convergence theorems from family names alone.
- Authority from finite-continuum agreement.

## 6. Narrowest Defensible Claim

Identical finite samples can go with different integrals of continuous functions. Recovering the integral from the samples needs a smaller function class, for example affine functions with two distinct sample points.

## 7. Next Test Needed

Introduce authority separation between evidence and grants (Level 08).
