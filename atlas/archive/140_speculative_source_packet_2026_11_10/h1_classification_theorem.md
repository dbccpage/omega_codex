--- yaml
title: h1_classification_theorem
file_name: h1_classification_theorem.md
file_location: ~/anomalon_kernel/docs/research/.ooutwire_research/.academic_publications/.archive/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: fcc1ac384a7a561e653b84b9827fec8f20f464afde7909f0be51946a965f5fde
version: 2
---

> **PROMOTED.** This paper has been folded into Paper 4 as Theorem 2 and
> Section 4: `../fsp_research_publications/fsp_paper4_resource_theory.md`.
> All content (classification theorem, Choi matrix characterization, physical
> interpretation, counterexample) is preserved in Paper 4 with additional
> FSP cross-references. This file is retained as a historical record only.

# Classification of Natural CPTP Transformations

## 1. The Problem

Given $\mathcal{H}_b \cong \mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}}$, classify all
CPTP maps $\Lambda_b$ such that:

$$\mathrm{Tr}_{\mathrm{env}} \circ \Lambda_b = \Lambda_a \circ \mathrm{Tr}_{\mathrm{env}}
\quad \forall\, \rho_b \in \mathcal{D}(\mathcal{H}_b) \tag{NAT}$$

**Conjecture (Tensor Product):** $\Lambda_b = \Lambda_a \otimes \Lambda_{\mathrm{env}}$.

**Verdict: SUFFICIENT but NOT NECESSARY.**

## 2. The Tensor Product Conjecture Fails

### 2.1 Sufficiency (Trivial)

If $\Lambda_b = \Lambda_a \otimes \Lambda_{\mathrm{env}}$, then for any $\rho$:

$$\mathrm{Tr}_{\mathrm{env}}[(\Lambda_a \otimes \Lambda_{\mathrm{env}})(\rho)]
= \Lambda_a[\mathrm{Tr}_{\mathrm{env}}(\Lambda_{\mathrm{env}}(\cdot))]$$

Since $\mathrm{Tr}_{\mathrm{env}} \circ \Lambda_{\mathrm{env}} = \mathrm{Tr}_{\mathrm{env}}$
(trace-preserving), we get $\Lambda_a[\mathrm{Tr}_{\mathrm{env}}(\rho)]$. $\checkmark$

### 2.2 Counter-Example (Necessity Fails)

**Construction.** Let $d_a = d_{\mathrm{env}} = 2$. Define Kraus operators:

$$K_i = |i\rangle\langle i|_a \otimes U_i^{\mathrm{env}}, \quad i \in \{0, 1\}$$

with $U_0 = I$, $U_1 = X$ (Pauli-X). Completeness: $\sum_i K_i^\dagger K_i = I$. $\checkmark$

The channel acts as: "dephase system $a$, then apply $U_i$ to environment
conditioned on the $i$-th diagonal element of $a$."

**Naturality check:**

$$\mathrm{Tr}_{\mathrm{env}}[\Lambda_b(\rho)] = \sum_i [\mathrm{Tr}_{\mathrm{env}}(\rho)]_{ii}\, |i\rangle\langle i|
= \Delta_a[\mathrm{Tr}_{\mathrm{env}}(\rho)]$$

where $\Delta_a$ is the dephasing channel. So $\Lambda_a = \Delta_a$
and (NAT) holds for ALL states. $\checkmark$

**Not a tensor product:**

$$\Lambda_b(|{+}\rangle\langle{+}| \otimes |0\rangle\langle 0|)
= \tfrac{1}{2}|0\rangle\langle 0| \otimes |0\rangle\langle 0|
+ \tfrac{1}{2}|1\rangle\langle 1| \otimes |1\rangle\langle 1|$$

The output is classically correlated — impossible for any $\Lambda_a \otimes \Lambda_{\mathrm{env}}$. $\blacksquare$

## 3. The Classification Theorem

**Theorem 2** (Classification of Natural Transformations).

*A CPTP map $\Lambda_b: \mathcal{D}(\mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}})
\to \mathcal{D}(\mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}})$ satisfies (NAT)
if and only if it is **semicausal from env to a**, i.e., semilocalizable:*

$$\Lambda_b = (\mathrm{id}_a \otimes \Psi) \circ (\Phi \otimes \mathrm{id}_{\mathrm{env}})$$

*where:*
- $\Phi: \mathcal{D}(\mathcal{H}_a) \to \mathcal{D}(\mathcal{H}_a \otimes \mathcal{H}_C)$
  is a channel (system $a$ acts, producing ancilla $C$)
- $\Psi: \mathcal{D}(\mathcal{H}_C \otimes \mathcal{H}_{\mathrm{env}}) \to \mathcal{D}(\mathcal{H}_{\mathrm{env}})$
  is a channel (environment responds to ancilla)
- $\Lambda_a = \mathrm{Tr}_C \circ \Phi$

*The class of tensor product channels $\Lambda_a \otimes \Lambda_{\mathrm{env}}$
corresponds to the special case $\dim \mathcal{H}_C = 1$.*

**Reference:** Eggeling, Schlingemann, Werner, "Semicausal operations are
semilocalizable" (2002). Beckman, Gottesman, Nielsen, Preskill, "Causal and
localizable quantum operations" (2001).

### Proof Sketch

**Sufficiency.** Given the decomposition, for any $\rho$:

$$\mathrm{Tr}_{\mathrm{env}}[\Lambda_b(\rho)]
= \mathrm{Tr}_{\mathrm{env}}[(\mathrm{id}_a \otimes \Psi)(\Phi \otimes \mathrm{id}_{\mathrm{env}})(\rho)]$$

Since $\Psi$ is trace-preserving, $\mathrm{Tr}_{\mathrm{env}} \circ (\mathrm{id}_a \otimes \Psi) = \mathrm{Tr}_{C,\mathrm{env}}$.
Therefore:

$$= \mathrm{Tr}_{C,\mathrm{env}}[(\Phi \otimes \mathrm{id}_{\mathrm{env}})(\rho)]
= \mathrm{Tr}_C[\Phi(\mathrm{Tr}_{\mathrm{env}}(\rho))]
= \Lambda_a[\mathrm{Tr}_{\mathrm{env}}(\rho)] \quad \checkmark$$

**Necessity.** (Eggeling-Schlingemann-Werner) Uses the Stinespring dilation
of $\Lambda_b$ and the constraint (NAT) to factor the isometry into
sequential form. The key tool is the characterization of the commutant
of the partial trace in the space of CP maps.

### Choi Matrix Characterization

In terms of the Choi matrix $J(\Lambda_b) \in \mathcal{H}_{a}^{\mathrm{out}} \otimes
\mathcal{H}_{\mathrm{env}}^{\mathrm{out}} \otimes \mathcal{H}_{a}^{\mathrm{in}} \otimes
\mathcal{H}_{\mathrm{env}}^{\mathrm{in}}$, the condition (NAT) is equivalent to:

$$\mathrm{Tr}_{\mathrm{env}^{\mathrm{out}}}[J(\Lambda_b)]
= J(\Lambda_a) \otimes \frac{I_{\mathrm{env}^{\mathrm{in}}}}{d_{\mathrm{env}}}$$

This constrains the Choi matrix to have a specific marginal structure.

## 4. Physical Interpretation

**Naturality = Causal Ordering of Noise.**

The semicausal decomposition says:

1. **Step 1:** The *past* (system $a$) undergoes noise $\Phi$, possibly producing
   a "classical record" $C$ of what happened.
2. **Step 2:** The *future* (environment) undergoes noise $\Psi$ that may depend
   on the record $C$, but cannot send information back to $a$.

This is precisely **one-way LOCC from past to future** — noise that respects
the causal arrow. The environment's noise can depend on the past, but the
past's reduced state is determined solely by $\Lambda_a$, independent of what
happens in the future.

**Key insight:** Naturality does NOT require noise to be local (independent
on subsystems). It allows correlations and conditional operations, provided
information flows only forward along the causal order. This is strictly
weaker than tensor product structure but strictly stronger than arbitrary CPTP.

### Hierarchy

$$\text{Tensor Product} \subsetneq \text{Semicausal (Natural)} \subsetneq \text{General CPTP}$$

### Relation to Zaghi's Contextual Update

The "Optimal Contextual Update" (Zaghi, Theorem 2) minimizes relative entropy
subject to contextual constraints. The semicausal condition is the *channel-level*
analogue: it constrains the *dynamics* to respect contextual structure, just as
Zaghi constrains the *states*. Both enforce a form of "no backward signaling."

## 5. Summary Table

| Channel Class | Satisfies (NAT)? | H¹ Monotone? | Example |
|---|---|---|---|
| Tensor product $\Lambda_a \otimes \Lambda_{\mathrm{env}}$ | ✅ Always | ✅ | Depolarizing, product unitaries |
| Semicausal (semilocalizable) | ✅ Always | ✅ | Dephase-then-conditional-unitary |
| Entangling (non-semicausal) | ❌ Generally | ❌ | $e^{-i\theta X \otimes X}$ |

## 6. Resolved Problems

**Quantitative bound on violation.** For a channel $\Lambda_b$ with
"non-semicausality measure", we have successfully established the bound:

$$H^1(\Lambda(\rho)) \le H^1(\rho) + \frac{1}{2|E_{\mathrm{cov}}|} \sum_{(a,b)} \|\mathcal{E}_{a,b}(\rho_b)\|_1$$

where $\epsilon_{a,b}$ is the naturality defect. This is proven as **Proposition 3** in the main Monotonicity Theorem paper.
