# BOUNTY 018: l¹ Uniqueness Theorem

**Status:** OPEN
**Priority:** CRITICAL — blocks all downstream papers
**Problem:** ANA000000003
**Depends on:** Paper 001 (UCF v2.1), hardened lambda `universal_coefficient_functor.py`
**Anticipated attacker:** Terence Tao (functional analysis), any referee with category theory

---

## The Problem

Paper 001 proves that the l¹ coboundary norm I(σ) = Σ_e ||δσ(e)||₁ is **initial** among l^p diagnostics in the **symmetric local-monotone class**. The uniqueness theorem (Paper 001, lines 836-853) says:

> I is the UNIQUE local faithful monotone diagnostic whose monotonicity constant for a c-contractive morphism equals the operator norm bound c, WITHIN THE SYMMETRIC LOCAL-MONOTONE CLASS.

A referee will ask: **why is the symmetric class the right class?** What about:
- Weighted l¹ norms with edge-dependent weights
- Orlicz norms (e.g., Σ φ(||δσ(e)||) for convex φ)
- Nonlinear combinations of edge norms
- Asymmetric functionals that weight different edges differently

If any of these also achieve monotonicity constant = c, the "universal" claim collapses.

---

## Bounty Structure (3 independent sub-problems)

### BOUNTY 018-A: Characterize the Full Class

**Input:** A finite poset P with covering relations E_cov, a normed coefficient system A, and the space of presheaf sections Γ(F).

**Definition.** A functional J: Γ(F) → ℝ≥0 is a **local faithful monotone diagnostic** if:
1. **Locality:** J(s) = Σ_{(a,b) ∈ E_cov} j_{a,b}(s_a, s_b) for local contribution functions j_{a,b}
2. **Faithfulness:** J(s) = 0 ⟺ s is a global section (δs = 0 on all edges)
3. **Monotonicity:** For any coefficient morphism φ with operator bound c, J(φ_*(s)) ≤ M(c) · J(s) for some monotonicity function M: ℝ≥0 → ℝ≥0

**Task:** Characterize ALL functionals satisfying (1)-(3). Specifically:
- Must j_{a,b} depend only on δ_{a,b}(s) = r_{b,a}(s_b) - s_a? Or can it depend on s_a and s_b independently?
- If j_{a,b} depends only on δ_{a,b}(s), prove it. If not, exhibit a counterexample.
- What is the most general form of j_{a,b} satisfying faithfulness?

**Expected output:** A parametrization of the full class. Something like: "Every local faithful monotone diagnostic has the form J(s) = Σ_e f_e(||δ_e(s)||) where f_e: ℝ≥0 → ℝ≥0 is convex with f_e(0) = 0 and f_e(t) > 0 for t > 0."

---

### BOUNTY 018-B: Prove l¹ is Unique with Monotonicity Constant = c

**Input:** The full class from 018-A.

**Definition.** The **monotonicity constant** of J for a c-bounded morphism φ is:

    M_J(c) := sup_{s: J(s)>0} J(φ_*(s)) / J(s)

For l¹: M_{l¹}(c) = c (the operator bound itself — this is tight).
For l^p, p>1: M_{l^p}(c) = c^p (strictly worse when c > 1).

**Task:** Prove that among ALL functionals in the class from 018-A:

> l¹ is the UNIQUE functional (up to positive scalar multiple) satisfying M_J(c) = c for all c ≥ 0.

Or find a counterexample: another functional J ≠ α·I that also achieves M_J(c) = c.

**Key sub-cases to check:**
1. Weighted l¹: J_w(s) = Σ_e w_e · ||δ_e(s)||. If w_e are non-uniform, does M_{J_w}(c) = c still hold?
2. Orlicz norms: J_φ(s) = Σ_e φ(||δ_e(s)||). For which convex φ does M_{J_φ}(c) = c?
3. Asymmetric: J(s) = Σ_e w_e(direction) · ||δ_e(s)||. Same question.

**Expected output:** A theorem: "M_J(c) = c for all c ≥ 0 if and only if J(s) = α · Σ_e ||δ_e(s)|| for some α > 0." Or: "M_J(c) = c iff J is in the class X, which contains l¹ and also Y."

---

### BOUNTY 018-C: Prove the Class is Natural (Canonical)

**Input:** The uniqueness result from 018-B, plus the definition of the class from 018-A.

**Task:** Prove that the axioms (locality, faithfulness, monotonicity) are **not cherry-picked** — they are the minimal axioms forced by the physics.

Specifically, for each axiom, show what breaks if you drop it:
1. **Drop locality:** Exhibit a faithful monotone non-local functional with M(c) = c that gives pathological results (e.g., assigns zero obstruction to a system with genuine local inconsistency, or infinite obstruction to a near-consistent system).
2. **Drop faithfulness:** Show that J(s) = 0 for some s with δs ≠ 0 leads to false negatives in obstruction detection.
3. **Drop monotonicity:** Show that a local faithful non-monotone functional fails to transport obstruction across coefficient morphisms.

**Bonus:** If the axioms can be derived from a more primitive categorical requirement (e.g., "J is a natural transformation from the sections functor to ℝ≥0"), prove that. This would connect to enriched Lawvere theories over Met and close the Lawvere gap (Attack 010).

**Expected output:** A statement like: "The axioms (locality, faithfulness, monotonicity with M(c) = c) are equivalent to requiring that J is a natural transformation in the category X, which is the enriched Lawvere theory over Met for presheaf diagnostics."

---

## Success Criteria

- 018-A PASS: Full parametrization of local faithful monotone diagnostics
- 018-B PASS: l¹ uniqueness theorem (or characterized equivalence class)
- 018-C PASS: Naturality of axioms (minimality proof)

## Constraints

- All proofs must be constructive (exhibit objects, don't just claim existence)
- Counterexamples must be concrete (specific poset, specific coefficient system, specific section)
- Use the Poset, CoefficientSystem, DiagnosticSystem classes from `universal_coefficient_functor.py`
- Import from `anomalon_kernel.application.engines.hardened_lambdas.universal_coefficient_functor`
- Self-verifying: running the output file must execute all checks
- If a sub-problem is IMPOSSIBLE (e.g., l¹ is NOT unique), document the exact failure and characterize the equivalence class

## References

- Paper 001 (UCF v2.1): `anomalon_kernel/docs/reference/fsp/papers/golden_python/001_universal_coefficient_functor.md`
- Hardened lambda: `anomalon_kernel/application/engines/hardened_lambdas/universal_coefficient_functor.py`
- LocalDiag class and prove_l1_initiality(): lines 758-949 of Paper 001
- Red-team feedback: Paper 001 lines 836-853 (symmetric class restriction)
