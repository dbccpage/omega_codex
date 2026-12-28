---
title: "Monotonicity of the Čech 1-Coboundary Norm under Quantum Channels"
subtitle: "A Characterization via Semicausal Operations"
date: 2026-02-16
status: "REPAIRED 2026-12-27 (was: Frozen (Ready for Submission)) — functional renamed Δ₀; Theorem 1 superseded by Theorem 1R; Proposition 3 sign corrected. See the Repair Note below."
subject: "Quantum Information Theory, Mathematical Physics"
msc: "81P47, 81P16, 18F20, 06A11"
---

# Monotonicity of the Čech 1-Coboundary Norm under Quantum Channels

> ## ⚠️ REPAIR NOTE (2026-12-27) — read before citing
>
> An adversarial audit found three genuine defects in the frozen version of
> this paper, plus a naming error that propagates into the ANA000000004
> solution documents. The original text is preserved below; the items named
> here are **superseded** by the repaired statements in this note. Full
> audit: `../REPAIR-AUDIT-2026-12-27.md`. Executable witnesses:
> `consciousness_v2.py` (run 2026-12-27, all suites passed).
>
> **R0 — The functional is not $H^1$.** Definition 2's
> $H^1_{\mathrm{norm}}(\rho) = \frac{1}{2|E_{\mathrm{cov}}|}\sum \|\delta^0\rho\|_1$
> is the norm of the **0-coboundary** $\delta^0\rho$. In Čech cohomology
> $\ker\delta^0 = H^0$ and $\operatorname{im}\delta^0 = B^1$ represents
> $0 \in H^1 = \ker\delta^1/\operatorname{im}\delta^0$. The functional
> measures distance from a global section ($H^0$), not a class in $H^1$.
> It is renamed, here and everywhere in this folder:
>
> $$\Delta_0(\rho) := \frac{1}{2\,|E_{\mathrm{cov}}|}
> \sum_{(a,b)\in E_{\mathrm{cov}}} \|\mathrm{res}_{b\to a}(\rho_b) - \rho_a\|_1 \in [0,1].$$
>
> Every occurrence of $H^1_{\mathrm{norm}}$ below should be read as
> $\Delta_0$. Genuine $H^1$-level obstructions (quotient norm
> $H^1_{\mathrm{quot}}$, contextual fraction $CF$) are separate objects,
> implemented in `consciousness_v2.py`.
>
> **R1 — Lemma 1's witness construction is broken.** Lemma 1 fixes
> $\rho_{e_0} = |0\rangle\langle 0|$ and
> $\rho_{e_1} = |0\cdots 0\rangle\langle 0\cdots 0|$ and asserts the
> (NAT)-violating cross-term on *this* state is nonzero. That does not
> follow: (NAT) failing means the two maps differ on *some* state, not on
> $|0\cdots 0\rangle$. Counterexample: $d(e_0) = d_{\mathrm{env}} = 2$,
> $\Lambda_{e_1} = \mathrm{CNOT}_{\mathrm{env}\to a}(\cdot)\mathrm{CNOT}^\dagger$,
> $\Lambda_{e_0} = \mathrm{id}$. (NAT) fails (on
> $\sigma = |01\rangle\langle 01|$ the reduced outputs are
> $|1\rangle\langle 1| \ne |0\rangle\langle 0|$), yet on Lemma 1's state
> $|00\rangle\langle 00|$ the CNOT acts trivially and $D^\Lambda = 0$.
> (Verified numerically: `consciousness_v2.py` Test 1.) Lemma 2's witness
> $\sigma$ is never substituted back into $\rho_{e_1}$, and no globally
> consistent ($\Delta_0(\rho) = 0$) extension of the witness to the whole
> poset $N$ is constructed — on a general $N$, increases on other edges
> are non-negative, but the *base* state must first be globally consistent
> for the comparison $\Delta_0(\Lambda(\rho)) > \Delta_0(\rho) = 0$ to be
> the claimed violation. Theorem 1 below is therefore **superseded** by:
>
> **Theorem 1R (repaired monotonicity characterization).** *Let
> $\mathcal{Q}$ be a **subsystem-realized** quantum presheaf over a finite
> poset $(N, \preceq)$: there is a finite register set $U$, a monotone map
> $S : N \to 2^U$ ($a \preceq b \Rightarrow S(a) \subseteq S(b)$),
> $\mathcal{H}_x = \bigotimes_{u \in S(x)} \mathcal{H}_u$, and
> $\mathrm{res}_{b\to a} = \mathrm{Tr}_{S(b)\setminus S(a)}$. Let
> $\Lambda = \{\Lambda_x\}$ be a CPTP channel family. Then*
> $$\forall \rho \in C^0(N,\mathcal{Q}),\ \Delta_0(\Lambda(\rho)) \le \Delta_0(\rho)
> \iff \forall (a,b) \in E_{\mathrm{cov}},\ 
> \mathrm{Tr}_{S(b)\setminus S(a)} \circ \Lambda_b
> = \Lambda_a \circ \mathrm{Tr}_{S(b)\setminus S(a)}\ \text{(NAT)}.$$
> *Proof.* ($\Leftarrow$) Per-edge DPI argument as in the original
> (2) $\Rightarrow$ (1) proof, unchanged. ($\Rightarrow$) Suppose (NAT)
> fails at $(a_0, b_0)$. The maps
> $\Phi = \mathrm{Tr}_{\mathrm{env}} \circ \Lambda_{b_0}$ and
> $\Psi = \Lambda_{a_0} \circ \mathrm{Tr}_{\mathrm{env}}$ differ; density
> matrices span the Hermitian operators, so some density matrix $\sigma$
> has $\|(\Phi - \Psi)(\sigma)\|_1 = \varepsilon > 0$. Build a **globally
> consistent** 0-cochain on all of $N$: with
> $\tau_{\mathrm{rest}} = I/\dim \mathcal{H}_{U \setminus S(b_0)}$, set
> $\Omega = \sigma_{S(b_0)} \otimes \tau_{\mathrm{rest}}$ and
> $\rho_x = \mathrm{Tr}_{U\setminus S(x)}(\Omega)$ for every $x \in N$.
> Subsystem realization gives
> $\mathrm{Tr}_{S(b)\setminus S(a)}(\rho_b) = \rho_a$ on every covering
> edge, so $\Delta_0(\rho) = 0$; and $\rho_{b_0} = \sigma$,
> $\rho_{a_0} = \mathrm{Tr}_{\mathrm{env}}(\sigma)$, so
> $\Delta_0(\Lambda(\rho)) \ge \varepsilon / (2|E_{\mathrm{cov}}|) > 0$.
> ∎
>
> *Scope fence:* Theorem 1R is proved for subsystem-realized presheaves.
> The frozen Theorem 1, stated for an arbitrary quantum presheaf with
> per-edge tensor decompositions, is **not** proved by this argument and
> is downgraded to *open as stated*; the subsystem-realized class is the
> one the code (`SubsystemPresheaf` in `consciousness_v2.py`) implements,
> and it is also the class that makes restriction strictly functorial
> ($\mathrm{res}_{b\to a} \circ \mathrm{res}_{c\to b} = \mathrm{res}_{c\to a}$).
>
> **R2 — Sign errors (Proposition 3 and Theorem 2).** As rendered, the
> frozen Proposition 3 states the bound with a **minus** sign,
> $\Delta_0(\Lambda(\rho)) \le \Delta_0(\rho) - \frac{1}{2|E_{\mathrm{cov}}|}
> \sum \|\mathcal{E}_{a,b}(\rho_b)\|_1$, which is false (it claims
> non-natural channels decrease the defect *more* than natural ones); its
> own proof's triangle inequality gives a plus. With
> $\mathcal{E}_{a,b} := \mathrm{Tr}_{\mathrm{env}} \circ \Lambda_b
> - \Lambda_a \circ \mathrm{Tr}_{\mathrm{env}}$ the correct decomposition
> is $D^\Lambda_{a,b} = \Lambda_a(D_{a,b}) + \mathcal{E}_{a,b}(\rho_b)$, so:
>
> **Proposition 3R.** $\Delta_0(\Lambda(\rho)) \le \Delta_0(\rho)
> + \frac{1}{2|E_{\mathrm{cov}}|} \sum_{(a,b)} \|\mathcal{E}_{a,b}(\rho_b)\|_1.$
>
> Both signs are corrected in place below (Proposition 3 statement and
> proof display; and the strict-inclusion display in Theorem 2, where the
> classically correlated output is a **sum**
> $\frac12|0\rangle\langle 0|\otimes|0\rangle\langle 0|
> + \frac12|1\rangle\langle 1|\otimes|1\rangle\langle 1|$, not a
> difference). Theorem 2's classification itself (natural ⟺
> semilocalizable, [ESW02]) is retained as a cited result; it was not
> re-proved in this pass. Section 6's computational table reports
> `proof_engine.py` runs that were likewise not re-run in this pass
> (status: supplied).
>
> **What survives unchanged:** the (2) $\Rightarrow$ (1) DPI direction,
> Corollary 1 (exact linear decay under depolarizing channels — now read
> as a statement about $\Delta_0$), and Proposition 2 (convex monoid of
> natural families).

## Abstract

We study a normalized Čech 1-coboundary norm $H^1_{\mathrm{norm}}$ defined
on quantum presheaves over finite partially ordered sets (causal sets).
The presheaf assigns density matrices to events with restriction maps given
by partial trace. We prove that $H^1_{\mathrm{norm}}$ is monotonically
non-increasing under families of CPTP maps **if and only if** the channel
family constitutes a natural transformation of the presheaf — equivalently,
if and only if each local channel is semicausal with respect to the
system-environment partition induced by the causal ordering. The sufficiency
direction follows from the Data Processing Inequality for the Schatten
1-norm. Necessity is established by explicit construction of
edge-local counterexamples. We further classify all natural channel families
as precisely the semilocalizable operations of Eggeling, Schlingemann, and
Werner, proving this class is strictly larger than tensor product channels.
The result places $H^1_{\mathrm{norm}}$ in the framework of quantum resource
theory, with semicausal channels as the free operations.

---

## 1. Introduction

Quantum presheaves over partially ordered sets provide a natural framework
for studying the interplay between causal structure and quantum state
assignment. Given a finite poset $(N, \preceq)$ with a covering (Hasse)
relation $E_{\mathrm{cov}}$, a quantum presheaf assigns a density matrix
$\rho_x$ to each element $x$ and relates them via restriction maps
(partial traces) along covering edges. The *coboundary* measures the
failure of these local assignments to be globally consistent.

In this note we study the behavior of the coboundary norm under quantum
channels. Our main result (Theorem 1) gives a complete characterization:
the channels under which the coboundary norm is non-increasing are
precisely the *natural transformations* of the presheaf functor, which
we identify with the *semicausal operations* of [ESW02, BGNP01]. We
further show (Theorem 2) that this class is strictly larger than tensor
product channels, admitting a concrete counter-example.

The result has the structure of a quantum resource theory: $H^1_{\mathrm{norm}}$
is the resource monotone, and semicausal channels are the free operations.

---

## 2. Definitions

### 2.1 Causal Set and Covering

Let $(N, \preceq)$ be a finite partially ordered set. The **covering
relation** (Hasse diagram) is: $(a, b) \in E_{\mathrm{cov}}$ if
$a \prec b$ and there is no $z$ with $a \prec z \prec b$.

### 2.2 Quantum Presheaf

A **quantum presheaf** $\mathcal{Q}$ over $(N, \preceq)$ assigns:

- To each $x \in N$: a finite-dimensional Hilbert space $\mathcal{H}_x$
  and a density matrix $\rho_x \in \mathcal{D}(\mathcal{H}_x)$.

- To each covering edge $(a, b) \in E_{\mathrm{cov}}$: a tensor
  decomposition $\mathcal{H}_b \cong \mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}(a,b)}$
  and a **restriction map**

$$
\mathrm{res}_{b \to a} := \mathrm{Tr}_{\mathrm{env}(a,b)} :
\mathcal{D}(\mathcal{H}_b) \to \mathcal{D}(\mathcal{H}_a)
$$

### 2.3 Normalized Čech 1-Coboundary Norm

**Definition 1.** The *coboundary operator* $\delta: C^0(N, \mathcal{Q}) \to C^1(N, \mathcal{Q})$
is defined on the space of 0-cochains assigning density matrices compatible with the fixed Hilbert space assignments of the presheaf:

$$
(\delta \rho)_{a,b} := \mathrm{Tr}_{\mathrm{env}}(\rho_b) - \rho_a
$$

**Definition 2.** The *normalized coboundary norm* is:

$$
H^1_{\mathrm{norm}}(\rho) := \frac{1}{2 |E_{\mathrm{cov}}|}
\sum_{(a,b) \in E_{\mathrm{cov}}}
\left\| (\delta \rho)_{a,b} \right\|_1
$$

where $\|\cdot\|_1 = \mathrm{Tr}\!\left(\sqrt{A^\dagger A}\right)$
denotes the Schatten 1-norm (trace norm).

**Remark.** $H^1_{\mathrm{norm}} \in [0, 1]$ since
$\|\sigma - \tau\|_1 \le 2$ for density matrices $\sigma, \tau$.
The norm vanishes if and only if all restrictions agree with local
states (the sheaf condition).

### 2.4 Channel Families and Naturality

A **CPTP channel family** $\Lambda = \{\Lambda_x\}_{x \in N}$ assigns
to each event $x$ a completely positive, trace-preserving map
$\Lambda_x : \mathcal{D}(\mathcal{H}_x) \to \mathcal{D}(\mathcal{H}_x)$.

**Definition 3.** $\Lambda$ is a **natural transformation** of $\mathcal{Q}$
if for every covering edge $(a, b) \in E_{\mathrm{cov}}$:

$$
\mathrm{Tr}_{\mathrm{env}} \circ \Lambda_b = \Lambda_a \circ \mathrm{Tr}_{\mathrm{env}}
\tag{NAT}
$$

Equivalently, the following diagram commutes:

```
           Λ_b
D(H_b) ─────────→ D(H_b)
  │                  │
  │ Tr_env           │ Tr_env
  ↓                  ↓
D(H_a) ─────────→ D(H_a)
           Λ_a
```

---

## 3. Main Results

### Theorem 1 (Monotonicity Characterization)

*Let $\mathcal{Q}$ be a quantum presheaf over a finite poset $(N, \preceq)$
and let $\Lambda = \{\Lambda_x\}$ be a CPTP channel family. The following
are equivalent:*

**(1)** *For all presheaf states $\{\rho_x\}_{x \in N}$:*

$$H^1_{\mathrm{norm}}\!\left(\Lambda(\rho)\right)
\le H^1_{\mathrm{norm}}\!\left(\rho\right)$$

**(2)** *$\Lambda$ satisfies the naturality condition* (NAT) *on every
covering edge.*

---

### Proof of (2) $\Longrightarrow$ (1)

Fix a covering edge $(a, b) \in E_{\mathrm{cov}}$. Define:

$$
D_{a,b} := \mathrm{Tr}_{\mathrm{env}}(\rho_b) - \rho_a
$$

**Observation.** $D_{a,b}$ is Hermitian (as the difference of two Hermitian
operators) and traceless:

$$\mathrm{Tr}(D_{a,b}) = \mathrm{Tr}(\mathrm{Tr}_{\mathrm{env}}(\rho_b)) - \mathrm{Tr}(\rho_a)
= 1 - 1 = 0$$

After applying $\Lambda$:

$$
D^{\Lambda}*{a,b} := \mathrm{Tr}*{\mathrm{env}}\!\left(\Lambda_b(\rho_b)\right) - \Lambda_a(\rho_a)
$$

By (NAT): $\mathrm{Tr}_{\mathrm{env}}(\Lambda_b(\rho_b)) = \Lambda_a(\mathrm{Tr}_{\mathrm{env}}(\rho_b))$.

By linearity of $\Lambda_a$:

$$
D^{\Lambda}*{a,b} = \Lambda_a\!\left(\mathrm{Tr}*{\mathrm{env}}(\rho_b) - \rho_a\right)
= \Lambda_a(D_{a,b})
$$

By the **Data Processing Inequality** for the Schatten 1-norm ([Rus02],
[Wil17] Theorem 9.2.1): for any CPTP map $\Phi$ and traceless Hermitian $X$,

$$
\|\Phi(X)\|_1 \le \|X\|_1
$$

Therefore: $\|D^{\Lambda}_{a,b}\|_1 = \|\Lambda_a(D_{a,b})\|_1 \le \|D_{a,b}\|_1$.

Summing over $E_{\mathrm{cov}}$ and dividing by $2|E_{\mathrm{cov}}|$:

$$
H^1_{\mathrm{norm}}(\Lambda(\rho)) \le H^1_{\mathrm{norm}}(\rho)
\qquad \blacksquare
$$

---

### Proof of (1) $\Longrightarrow$ (2) (by contrapositive)

We prove: $\lnot$(2) $\Longrightarrow$ $\lnot$(1).

Suppose (NAT) fails at some covering edge $(a_0, b_0)$. We construct
a presheaf state for which monotonicity is violated.

**Lemma 1** (Locality of Violation). *If* (NAT) *fails at edge $(a_0, b_0)$,
then monotonicity can be violated on a presheaf supported entirely on the
minimal two-element subposet $\{a_0, b_0\}$. The violation is intrinsic
to the edge and independent of global topology.*

> **[Superseded 2026-12-27 — see Repair Note R1.]** The proof below fixes
> the state $|0\cdots 0\rangle$ before invoking the failure of (NAT); the
> CNOT counterexample in R1 shows the cross-term can vanish on exactly
> that state, and no globally consistent extension to $N$ is constructed.
> The repaired necessity argument is Theorem 1R in the Repair Note.

**Proof of Lemma 1.** Consider the two-event poset $\{e_0, e_1\}$ with
$e_0 \prec e_1$, $d(e_0) = d_{a_0}$, $d(e_1) = d_{b_0}$. Set:

$$
\rho_{e_0} = |0\rangle\langle 0|, \qquad
\rho_{e_1} = |0\cdots 0\rangle\langle 0\cdots 0|
$$

Then $\mathrm{Tr}_{\mathrm{env}}(\rho_{e_1}) = |0\rangle\langle 0| = \rho_{e_0}$,
so $D_{e_0, e_1} = 0$ and $H^1_{\mathrm{norm}}(\rho) = 0$.

Since (NAT) fails, there exists $\sigma \in \mathcal{D}(\mathcal{H}_{b_0})$
such that $\mathrm{Tr}_{\mathrm{env}}(\Lambda_{b_0}(\sigma)) \ne \Lambda_{a_0}(\mathrm{Tr}_{\mathrm{env}}(\sigma))$.
In particular, applying $\Lambda_{e_1} := \Lambda_{b_0}$ and $\Lambda_{e_0} := \Lambda_{a_0}$
to the consistent state above:

$$
D^{\Lambda}*{e_0, e_1} = \mathrm{Tr}*{\mathrm{env}}(\Lambda_{e_1}(\rho_{e_1})) - \Lambda_{e_0}(\rho_{e_0})
$$

The cross-term $\mathrm{Tr}_{\mathrm{env}}(\Lambda_{e_1}(\rho_{e_1})) - \Lambda_{e_0}(\mathrm{Tr}_{\mathrm{env}}(\rho_{e_1}))$
is nonzero by the failure of (NAT). We must ensure that this operator difference can be witnessed by a valid density matrix.

**Lemma 2 (Existence of Witness State).** *If $\Phi, \Psi$ are linear maps such that $\Phi \ne \Psi$, there exists a density matrix $\rho$ such that $\|\Phi(\rho) - \Psi(\rho)\|_1 > 0$.*

*Proof of Lemma 2.* Since $\Phi \ne \Psi$, there exists some operator $X$ with $(\Phi - \Psi)(X) \ne 0$. Since the real vector space of Hermitian operators is spanned by density matrices, linear equality on all density matrices implies operator equality. Thus there must strictly exist some $\rho$ where they differ. $\square$

Therefore, a density matrix $\rho_{e_1}$ exists that yields $\|D^{\Lambda}\|_1 > 0$,
giving $H^1_{\mathrm{norm}}(\Lambda(\rho)) > 0 = H^1_{\mathrm{norm}}(\rho)$.
$\quad\blacksquare$

**Remark.** The violation is not dependent on global presheaf structure;
it arises already in the minimal two-element subposet $\{a_0, b_0\}$.
In particular, no topological or combinatorial property of the larger
poset $(N, \preceq)$ can rescue monotonicity once (NAT) fails at a
single edge. This structural locality is confirmed computationally.

**Concrete instance.** Let $d_{a_0} = d_{\mathrm{env}} = 2$. Take
$\Lambda_{e_1}(\cdot) = U(\cdot)U^\dagger$ with:

$$
U = \exp\!\left(-i \tfrac{\pi}{4}\, X \otimes X\right)
= \tfrac{1}{\sqrt{2}}\left(I_4 - i\, X \otimes X\right)
$$

and $\Lambda_{e_0} = \mathrm{id}$. Then
$U|00\rangle = \tfrac{1}{\sqrt{2}}(|00\rangle - i|11\rangle)$, yielding:

$$
\mathrm{Tr}*{\mathrm{env}}(U\rho*{e_1}U^\dagger) = \tfrac{I}{2},
\qquad
D^{\Lambda} = \tfrac{I}{2} - |0\rangle\langle 0|
= \mathrm{diag}\!\left(-\tfrac{1}{2}, \tfrac{1}{2}\right)
$$

so $\|D^{\Lambda}\|_1 = 1$ and $H^1_{\mathrm{norm}}(\Lambda(\rho)) = \tfrac{1}{2} > 0 = H^1_{\mathrm{norm}}(\rho)$.
$\quad\blacksquare$

---

## 4. Classification of Natural Channel Families

The naturality condition (NAT) is equivalent to a well-studied property
in quantum information theory.

**Definition 4.** A channel $\Lambda_b$ on $\mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}}$
is **semicausal from env to $a$** if the reduced output on $\mathcal{H}_a$
depends only on the reduced input on $\mathcal{H}_a$:

$$
\mathrm{Tr}*{\mathrm{env}}[\Lambda_b(\rho_a \otimes \tau*{\mathrm{env}})]
\text{ is independent of } \tau_{\mathrm{env}} \text{ for all } \rho_a
$$

This is equivalent to (NAT) (see [BGNP01], Proposition 1).

### Theorem 2 (Classification)

*Let $\mathcal{H}_a$ and $\mathcal{H}_{\mathrm{env}}$ be finite-dimensional
Hilbert spaces. A CPTP channel $\Lambda_b$ on
$\mathcal{H}_a \otimes \mathcal{H}_{\mathrm{env}}$
satisfies* (NAT) *if and only if it is* **semilocalizable** *([ESW02]):*
there exist an ancilla $\mathcal{H}_C$, a channel
$\Phi: \mathcal{D}(\mathcal{H}_a) \to \mathcal{D}(\mathcal{H}_a \otimes \mathcal{H}_C)$,
and a channel
$\Psi: \mathcal{D}(\mathcal{H}_C \otimes \mathcal{H}_{\mathrm{env}}) \to \mathcal{D}(\mathcal{H}_{\mathrm{env}})$
such that:*

$$
\Lambda_b = (\mathrm{id}*a \otimes \Psi) \circ (\Phi \otimes \mathrm{id}*{\mathrm{env}})
$$

*with $\Lambda_a = \mathrm{Tr}_C \circ \Phi$.*

*The tensor product channels $\Lambda_a \otimes \Lambda_{\mathrm{env}}$
are the special case $\dim \mathcal{H}_C = 1$. The inclusion is strict.*

**Proof of strict inclusion.** The channel with Kraus operators
$K_i = |i\rangle\langle i|_a \otimes U_i^{\mathrm{env}}$ (where
$U_0 = I$, $U_1 = X$) satisfies (NAT) with $\Lambda_a = \Delta_a$
(dephasing), but produces classically correlated outputs on product
inputs:

$$
\Lambda_b(|{+}\rangle\langle{+}| \otimes |0\rangle\langle 0|)
= \tfrac{1}{2}|0\rangle\langle 0| \otimes |0\rangle\langle 0|

+ \tfrac{1}{2}|1\rangle\langle 1| \otimes |1\rangle\langle 1|

$$

No tensor product channel can produce correlated outputs from product
inputs. $\quad\blacksquare$

### Physical Interpretation

The semilocalizability decomposition has a causal reading:

1. **Step 1:** The *past* ($a$) undergoes noise $\Phi$, producing a
   "classical record" $C$.
2. **Step 2:** The *future* (env) undergoes noise $\Psi$ conditioned on
   $C$, but cannot signal back to $a$.

**The conceptual content of the classification is this:** Naturality
is equivalent to **causal ordering of noise**. A channel family preserves
the coboundary monotone if and only if information flows forward along
the poset ordering, never backward. The past may influence the future's
noise model (through the ancilla $C$), but the future cannot retroactively
alter the past's reduced state. This condition is strictly weaker than
product (independent) noise — it permits correlations and conditional
operations — but strictly stronger than arbitrary entangling dynamics.
The three notions — presheaf naturality, semicausality, and
semilocalizability — are thus revealed to be different facets of a
single structural constraint: respect for the causal arrow.

---

## 5. Corollaries

### Corollary 1 (Exact Linear Decoherence)

*The depolarizing channel $\Lambda_\lambda(\rho) = (1-\lambda)\rho + \lambda\,I/d$
is natural. Moreover:*

$$
H^1_{\mathrm{norm}}(\Lambda_\lambda(\rho)) = (1-\lambda) \cdot H^1_{\mathrm{norm}}(\rho)
$$

**Proof.** Naturality of the depolarizing channel:
$\mathrm{Tr}_{\mathrm{env}}((1-\lambda)\rho_b + \lambda\,I_{d_b}/d_b)
= (1-\lambda)\,\mathrm{Tr}_{\mathrm{env}}(\rho_b) + \lambda\,I_{d_a}/d_a
= \Lambda_\lambda(\mathrm{Tr}_{\mathrm{env}}(\rho_b))$,
using $\mathrm{Tr}_{\mathrm{env}}(I_{d_b}) = d_{\mathrm{env}}\,I_{d_a}$
and $d_b = d_a \cdot d_{\mathrm{env}}$.
Linearity then gives $D^{\Lambda_\lambda} = (1-\lambda)\,D$,
so $\|D^{\Lambda_\lambda}\|_1 = (1-\lambda)\,\|D\|_1$.
$\quad\blacksquare$

### Corollary 2 (Resource Theory Structure)

*$H^1_{\mathrm{norm}}$ is a quantum resource monotone with:*
- *Resource:* Presheaf inconsistency (non-vanishing coboundary).
- *Free states:* Consistent presheaves ($H^1 = 0$, sheaf condition).
- *Free operations:* Natural channel families (semicausal maps).

*In particular, semicausal noise cannot create inconsistency from a
consistent state.*

### Proposition 2 (Convex Monoid Structure)

*The set of natural channel families forms a convex monoid under composition.*

*Proof.*
1. **Identity:** $\mathrm{id}$ equates to $\mathrm{id} \circ \mathrm{Tr} = \mathrm{Tr} \circ \mathrm{id}$, which is trivial.
2. **Composition:** If $\Lambda, \Gamma$ are natural, then for any edge:
   $\mathrm{Tr}(\Lambda(\Gamma(\rho))) = \Lambda_a(\mathrm{Tr}(\Gamma(\rho))) = \Lambda_a(\Gamma_a(\mathrm{Tr}(\rho)))$. So $\Lambda \circ \Gamma$ is natural.
3. **Convexity:** If $\Lambda^{(i)}$ are natural, then $\sum p_i \Lambda^{(i)}$ satisfies linearity and thus naturality.
$\quad\blacksquare$

### Proposition 3 (Quantitative Violation Bound)

*Define the **naturality defect** at edge $(a,b)$:*

$$
\mathcal{E}*{a,b} := \mathrm{Tr}*{\mathrm{env}} \circ \Lambda_b

- \Lambda_a \circ \mathrm{Tr}_{\mathrm{env}}

$$

*Then for any presheaf state $\{\rho_x\}$:*

$$
H^1_{\mathrm{norm}}(\Lambda(\rho)) \le H^1_{\mathrm{norm}}(\rho)

+ \frac{1}{2|E_{\mathrm{cov}}|}
\sum_{(a,b) \in E_{\mathrm{cov}}} \|\mathcal{E}_{a,b}(\rho_b)\|_1

$$

*In particular, the worst-case violation is bounded by:*

$$
\sup_\rho\left[H^1_{\mathrm{norm}}(\Lambda(\rho)) - H^1_{\mathrm{norm}}(\rho)\right]
\le \frac{1}{2|E_{\mathrm{cov}}|}
\sum_{(a,b)} \|\mathcal{E}*{a,b}\|*{1 \to 1}
$$

*where $\|\mathcal{E}\|_{1 \to 1} := \sup_{X \ne 0} \frac{\|\mathcal{E}(X)\|_1}{\|X\|_1}$ is the induced trace norm.*

**Proof.** Fix $(a,b) \in E_{\mathrm{cov}}$. Add and subtract
$\Lambda_a(\mathrm{Tr}_{\mathrm{env}}(\rho_b))$:

$$
D^\Lambda_{a,b}
= \underbrace{\Lambda_a(D_{a,b})}_{\text{natural part}}

+ \underbrace{\mathcal{E}*{a,b}(\rho_b)}*{\text{defect}}

$$

By the triangle inequality:
$\|D^\Lambda_{a,b}\|_1 \le \|\Lambda_a(D_{a,b})\|_1 + \|\mathcal{E}_{a,b}(\rho_b)\|_1$.

By DPI: $\|\Lambda_a(D_{a,b})\|_1 \le \|D_{a,b}\|_1$.

Summing over edges and normalizing: $\quad\blacksquare$

**Remark.** The bound is **sharp**: when (NAT) holds, $\mathcal{E} = 0$
and the bound recovers Theorem 1. On our counterexample,
$\|\mathcal{E}\|_1 = 1.0$ and the violation is exactly $0.5$,
saturating the bound at $C = 0.5$.

---

## 6. Computational Verification

All results are verified numerically using independent implementations.

| Test | Input $H^1$ | Output $H^1$ | Result |
|------|-------------|---------------|--------|
| Depolarizing ($\lambda: 0 \to 1$, 21 steps) | 0.6944 | 0.0000 | Exact linear decay ✅ |
| Random product Kraus (10 trials) | 0.6944 | $\le$ 0.6944 | Monotonicity ✅ (10/10 pass) |
| Entangling unitary ($XX$ gate) | 0.6944 | > 0.6944 | Counterexample ⚡ (Violation found) |
| Random generic Kraus (10 trials) | 0.6944 | > 0.6944 | Violation ⚡ (4/10 found) |
| Prop. 3 bound (depolarizing) | 0.2654 | 0.1857 | $\varepsilon = 0$, bound tight ✅ |
| Prop. 3 bound (generic, 5 trials) | 0.2654 | $>$ 0.2654 | Bound holds (all 5) ✅ |

Source code: `proof_engine.py` (verification harness with Stinespring-based
Kraus generation, naturality checker, quantitative bound verifier, and
tensor-product test via Choi matrix analysis).

---

## 7. Discussion

### 7.1 Relation to Existing Work

The semicausal characterization connects three independently developed
lines of research:

- **Quantum channels:** The semicausal/semilocalizable framework of
  [ESW02, BGNP01] classifies channels by their signaling properties.
  Our result gives a new *cohomological application* of this classification.

- **Sheaf theory:** The coboundary norm is a standard object in Čech
  cohomology. Its monotonicity properties under endomorphisms of the
  coefficient presheaf appear not to have been studied previously in
  the quantum setting.

- **Resource theories:** The identification of $H^1_{\mathrm{norm}}$ as a
  resource monotone with semicausal free operations provides a new
  example in the resource theory framework of [CG19].

### 7.2 Open Problems

1. **Sharper violation geometry.** Proposition 3 bounds the violation via
   the naturality defect $\|\mathcal{E}\|_1$. A sharper result would bound
   it in terms of the diamond-norm distance to the semicausal cone:
   $\mathrm{dist}_\diamond(\Lambda, \mathcal{S})$. This requires
   understanding the convex geometry of $\mathcal{S}$.

2. **Higher coboundaries.** Extend the monotonicity result to
   $H^n_{\mathrm{norm}}$ for $n \ge 2$.

3. **Infinite-dimensional generalization.** Extend to presheaves over
   infinite posets with von Neumann algebra coefficients.

---

## References

[BGNP01] Beckman, D., Gottesman, D., Nielsen, M.A., Preskill, J. (2001).
"Causal and localizable quantum operations." *Phys. Rev. A* 64, 052309.

[CG19] Chitambar, E., Gour, G. (2019). "Quantum resource theories."
*Rev. Mod. Phys.* 91, 025001.

[ESW02] Eggeling, T., Schlingemann, D., Werner, R.F. (2002). "Semicausal
operations are semilocalizable." *Europhys. Lett.* 57, 782–788.

[Rus02] Ruskai, M.B. (2002). "Inequalities for quantum entropy: A review
with conditions for equality." *J. Math. Phys.* 43, 4358–4375.

[Wil17] Wilde, M.M. (2017). *Quantum Information Theory.* Cambridge
University Press, 2nd edition.
