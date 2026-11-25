# prose bundle for atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative

Part 1. Unique sources: 18.

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md`
- sha256: `969c464fc11a0a25eaf3187acfbcf4e7b7ace9828eb0b8824bd9ca937c90c85d`
- words: 3880

```markdown
# Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction

**Author:** Jeremy H. Carroll

**Date:** 2026-10-15

**Version:** 0.1.1

## Abstract

Evaluator agreements across finite stages of an inverse system need not imply the existence of a solution in the original carrier. On a finite chain, one element of the last stage pulls back along the transition maps to a nonempty compatible thread. The general statement that a cofiltered inverse limit of nonempty finite sets is nonempty is cited from Stacks Tag 086J. Thread existence does not imply realization by an element of the original carrier: in an explicit $2$-adic arithmetic family, the congruence $3x+1 \equiv 0 \pmod{2^n}$ admits an exact solution $x_n = -\sum_{k=0}^{n-1}(-2)^k$ at every stage $n$ and forms a compatible thread, yet no integer satisfies all stages simultaneously because $2^n \mid 3x+1$ for all $n \ge 1$ forces $x = -1/3 \notin \mathbb{Z}$. The unique solution lives in the completion $\mathbb{Z}_2$. We formulate a general reflection image criterion: completed solutions descend to original-carrier solutions if and only if they belong to the image of the canonical reflection map $\eta$. For a finite list of families, the overlap defect $2(B-k^*)$ equals the dual value used by the rational certificate, and it vanishes when a common element exists. The general statement that the Mittag–Leffler condition implies $R^1 \varprojlim A_n = 0$ is cited from Stacks Tag 07KV.

---

## 1. Problem and Relation to the LGGR Series

The foundational papers in this series address evaluator composition over a fixed finite observation presentation:

- **LGGR I** [1] examines sample identities, weighted path-kernel composition, and carrier collisions under binary evaluator defects.
- **LGGR II** [2] establishes the organizational composition of boundary owners, distinguishing definitional sufficiency from true factorization and identifying quotient-level boundary defects.
- **LGGR III** [3] layers this defect across six explicit system roles under finite sums and quotient descent.
- **LGGR V** [4] characterizes linear observation blind spots, showing that full interface coverage can leave an undetected subspace $\ker Q$ whenever $\operatorname{im} D \cap \ker Q \neq \{0\}$.
- **LGGR VI** [5] establishes that downstream nonlinear post-processing cannot recover directions already erased by an observation operator $Q$.

Each of those results operates on a single, fixed stage of observation. **LGGR IV** addresses an orthogonal mathematical question:

> *Can a system appear solvable across an unbounded tower of finite observation stages, while admitting no solution in the original carrier—even though a valid solution emerges after completion?*

When an engineered system or formal evaluator is subjected to progressively refined testing stages $\pi_n: X \to X_n$, one observed outcome is that every finite stage passes: for every $n$, there exists a state $x_n$ satisfying the $n$-th requirement. If these requirements are mutually compatible, one might hope that a global state $x \in X$ exists satisfying the requirements across all stages simultaneously.

This paper establishes that such an inference is invalid in general:

1. **Local Green**: Every finite refinement stage $n$ admits a valid witness.
2. **Global Red in the Original Carrier**: No element in the original carrier $X$ satisfies all stages.
3. **Completion Green**: A valid global witness exists in a completion $\widehat{X}$.

We show that solving a problem in the completion does not retroactively solve the problem in the original carrier. We formalize this distinction through a reflection image criterion and clarify the homological boundary where lifting obstructions vanish.

---

## 2. Finite-Stage Descent and the Moving-Witness Criterion

Let $X$ denote a state space, and let $I$ be a directed index set. Consider an inverse system of quotient or observation projections:

\[
\{\pi_i: X \longrightarrow X_i\}_{i \in I}.
\]

We formalize what it means for a defect or property to factor through a finite stage.

### Definition 2.1 (Finite Descent)

Let $D: X \to Y$ be an evaluation or defect function. We say that $D$ has **finite descent** through the family $\{\pi_i\}_{i \in I}$, denoted $\operatorname{FinDesc}(D)$, if there exists an index $i \in I$ and a function $d_i: X_i \to Y$ such that

\[
D = d_i \circ \pi_i.
\]

When $D = d_i \circ \pi_i$, any two states $x, y \in X$ that agree at stage $i$ (that is, $\pi_i(x) = \pi_i(y)$) must satisfy $D(x) = D(y)$. The failure of finite descent is characterized by the following criterion.

### Theorem 2.1 (Moving-Witness Collision Criterion)

Let $X$ and $Y$ be sets with $Y$ nonempty, and let $\{\pi_i: X \to X_i\}_{i \in I}$ be a family of surjective observation maps. A defect $D: X \to Y$ fails to have finite descent through $\{\pi_i\}_{i \in I}$ if and only if for every stage $i \in I$, there exists a pair of states $x_i, y_i \in X$ such that

\[
\pi_i(x_i) = \pi_i(y_i) \quad \text{and} \quad D(x_i) \neq D(y_i).
\]

*Proof.*

- $(\implies)$ If $\operatorname{FinDesc}(D)$ fails, then for every $i \in I$, no function $d_i: X_i \to Y$ satisfies $D = d_i \circ \pi_i$. Because each $\pi_i$ is surjective, a function $d_i: X_i \to Y$ satisfying $D = d_i \circ \pi_i$ exists if and only if $D$ is constant on the fibers of $\pi_i$ (that is, $\pi_i(x) = \pi_i(y) \implies D(x) = D(y)$ for all $x, y \in X$). Without surjectivity, fiber constancy only defines $d_i$ on the image $\operatorname{im} \pi_i \subseteq X_i$, requiring an extension to $X_i \setminus \operatorname{im} \pi_i$ using $Y \neq \emptyset$. Under surjectivity (or extension), the failure of factorization implies that for every $i \in I$, some fiber contains at least two points on which $D$ takes different values: that is, states $x_i, y_i \in X$ with $\pi_i(x_i) = \pi_i(y_i)$ and $D(x_i) \neq D(y_i)$.
- $(\impliedby)$ Conversely, if such a pair $(x_i, y_i)$ exists for every $i \in I$, then no function $d_i: X_i \to Y$ can satisfy both $d_i(\pi_i(x_i)) = D(x_i)$ and $d_i(\pi_i(y_i)) = D(y_i)$, since $\pi_i(x_i) = \pi_i(y_i)$ forces $d_i(\pi_i(x_i)) = d_i(\pi_i(y_i))$ whereas $D(x_i) \neq D(y_i)$. Hence no stage $i$ factors $D$, and $\operatorname{FinDesc}(D)$ is false. $\square$

The Lean development formalizes this equivalence for a finite complete state list, using one default output value to extend a stage map off its image (`LggrIV.finite_notFinDesc_iff_collisions`). It does not treat an arbitrary non-enumerated carrier as a separate theorem.

### Remark 2.1 (Moving Witnesses vs. Fixed Collisions)

The pairs $(x_i, y_i)$ depend on the stage $i$. If the projective family $\{\pi_i\}_{i \in I}$ is **jointly separating**—meaning that for every pair $x \neq y$ in $X$, there exists some index $j \in I$ such that $\pi_j(x) \neq \pi_j(y)$—then no *fixed* pair $(x, y)$ can satisfy $\pi_i(x) = \pi_i(y)$ for all $i \in I$. Thus, failure of finite descent in a separating system is necessarily driven by moving witnesses: as the stage $i$ deepens, the colliding pair $(x_i, y_i)$ must shift.

---

## 3. A Non-Obstruction Theorem for Finite Repair Fibers

Before demonstrating how global solvability can fail, we establish a structural regime where failure does not arise: namely, when the repair sets at each finite stage are finite and nonempty.

Let $(I, \le)$ be a directed partially ordered set. An inverse system of sets over $I$ consists of sets $\{S_i\}_{i \in I}$ together with transition maps $f_{ij}: S_j \to S_i$ for all $i \le j$, satisfying $f_{ii} = \operatorname{id}_{S_i}$ and $f_{ik} = f_{ij} \circ f_{jk}$ for all $i \le j \le k$.

The inverse limit is the set of compatible threads:

\[
\varprojlim_{i \in I} S_i = \left\{ (s_i)_{i \in I} \in \prod_{i \in I} S_i \;\middle|\; \forall i \le j,\; s_i = f_{ij}(s_j) \right\}.
\]

### Theorem 3.1 (Finite Fiber Coherence; Stacks Tag 086J)

Let $(I, \le)$ be a directed partially ordered set, and let $\{S_i, f_{ij}\}$ be an inverse system of sets. If each $S_i$ is **finite and nonempty**, then the inverse limit is nonempty:

\[
\varprojlim_{i \in I} S_i \neq \emptyset.
\]

*Proof.*
Equip each finite set $S_i$ with the discrete topology. Because $S_i$ is finite, it is compact and Hausdorff. By Tychonoff's theorem, the product $\prod_{i \in I} S_i$ is compact and Hausdorff. For each pair $i \le j$, the condition $E_{ij} = \{(s_k) \in \prod S_k \mid s_i = f_{ij}(s_j)\}$ is a closed subset.

For any finite subset of indices $J \subseteq I$, choose an upper bound $m \in I$ such that $j \le m$ for all $j \in J$. Since $S_m$ is nonempty, choose $s_m \in S_m$ and set $s_j = f_{jm}(s_m)$ for $j \in J$. This shows that any finite intersection $\bigcap_{i \le j \in J} E_{ij}$ is nonempty. By the finite intersection property of compact spaces,

\[
\varprojlim_{i \in I} S_i = \bigcap_{i \le j} E_{ij} \neq \emptyset. \quad \square
\]

The Lean companion formalizes only the finite-chain case (`LggrIV.finite_chain_limit_nonempty`): one element of the last stage, pulled back along a finite list of transition functions, yields a nonempty compatible thread. Tag 086J remains a classical citation, and the topological compactness argument above is cited from the classical literature.

### Corollary 3.1 (Non-Obstruction for Finite Diagnostic Repair)

Suppose an evaluator pipeline defines for each stage $i$ a set of valid repairs $R_i \subseteq X_i$. If each $R_i$ is finite and nonempty, and transition maps preserve validity ($f_{ij}(R_j) \subseteq R_i$), then there exists a coherent global repair sequence $(r_i)_{i \in I} \in \varprojlim R_i$.

Consequently, an obstruction between finite-stage solvability and global thread existence requires infinite fibers at the finite stages, whereas an obstruction between thread existence and original-carrier descent persists even when all finite repair sets are singletons.
---

## 4. The Explicit $3x+1 \equiv 0 \pmod{2^n}$ Arithmetic Counterexample

We now construct an elementary arithmetic inverse system that illustrates the triple phenomenon:
$$\boxed{ \text{finite-stage green} \;+\; \text{original-carrier red} \;+\; \text{completion green} }$$

### 4.1 System Definition

Let the original carrier be the ring of integers:

\[
X = \mathbb{Z}.
\]

For each integer $n \ge 1$, let the $n$-th observation stage be the residue ring:

\[
X_n = \mathbb{Z}/2^n\mathbb{Z},
\]

with canonical projection $\pi_n: \mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ given by $\pi_n(x) = x \bmod 2^n$. The transition maps $f_{nm}: \mathbb{Z}/2^m\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ for $m \ge n$ are the standard quotient projections.

The goal at each stage $n$ is to satisfy the linear affine congruence:

\[
3x + 1 \equiv 0 \pmod{2^n}.
\]

### 4.2 Finite-Stage Solvability (Local Green)

For each $n \ge 1$, define the integer:

\[
x_n = -\sum_{k=0}^{n-1} (-2)^k.
\]

### Proposition 4.1 (Exact Finite-Stage Solution)

For every $n \ge 1$, the integer $x_n$ satisfies:

\[
3x_n + 1 = (-2)^n.
\]

In particular, $2^n \mid (3x_n + 1)$, so $\pi_n(x_n)$ is an exact solution in $\mathbb{Z}/2^n\mathbb{Z}$.

*Proof.*
Recall the geometric series identity for any real or algebraic variable $t$:
\[
(1 - t)\sum_{k=0}^{n-1} t^k = 1 - t^n.
\]
Setting $t = -2$, we obtain $1 - t = 1 - (-2) = 3$. Therefore:
\[
3 \sum_{k=0}^{n-1} (-2)^k = 1 - (-2)^n.
\]
Multiplying through by $-1$:
\[
3 \left( -\sum_{k=0}^{n-1} (-2)^k \right) = (-2)^n - 1.
\]
Substituting the definition $x_n = -\sum_{k=0}^{n-1} (-2)^k$:
\[
3x_n = (-2)^n - 1 \iff 3x_n + 1 = (-2)^n.
\]
Because $(-2)^n = (-1)^n 2^n$, the term $3x_n + 1$ is an exact multiple of $2^n$:
\[
3x_n + 1 \equiv 0 \pmod{2^n}. \quad \square
\]

### Proposition 4.2 (Compatibility Across Stages)

The sequence of residues $(\pi_n(x_n))_{n \ge 1}$ forms a compatible thread in $\varprojlim \mathbb{Z}/2^n\mathbb{Z}$.

*Proof.*
For any $n \ge 1$:
\[
x_{n+1} - x_n = -\sum_{k=0}^n (-2)^k - \left( -\sum_{k=0}^{n-1} (-2)^k \right) = -(-2)^n.
\]
Since $-(-2)^n = (-1)^{n+1} 2^n$, we have $x_{n+1} \equiv x_n \pmod{2^n}$. Thus, under the projection $f_{n,n+1}: \mathbb{Z}/2^{n+1}\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$,
\[
f_{n,n+1}(\pi_{n+1}(x_{n+1})) = \pi_n(x_n). \quad \square
\]

The first four terms of this sequence illustrate the progression:

- $n = 1$: $x_1 = -1 \implies 3(-1) + 1 = -2 \equiv 0 \pmod 2$.
- $n = 2$: $x_2 = -(1 - 2) = 1 \implies 3(1) + 1 = 4 \equiv 0 \pmod 4$.
- $n = 3$: $x_3 = -(1 - 2 + 4) = -3 \implies 3(-3) + 1 = -8 \equiv 0 \pmod 8$.
- $n = 4$: $x_4 = -(1 - 2 + 4 - 8) = 5 \implies 3(5) + 1 = 16 \equiv 0 \pmod{16}$.

Every finite observation stage evaluates to zero defect (Local Green).

### 4.3 Original-Carrier Failure (Global Red)

### Theorem 4.1 (Impossibility of an Integral Global Solution)

There exists no integer $x \in \mathbb{Z}$ such that

\[
3x + 1 \equiv 0 \pmod{2^n} \quad \text{for all } n \ge 1.
\]

*Proof.*
Suppose there exists $x \in \mathbb{Z}$ satisfying $3x + 1 \equiv 0 \pmod{2^n}$ for all $n \ge 1$. This implies that $2^n$ divides the fixed integer $3x + 1$ for every positive integer $n$:

\[
\forall n \ge 1, \quad 2^n \mid (3x + 1).
\]

In the integers, the only element divisible by $2^n$ for all $n \ge 1$ is $0$. Therefore:

\[
3x + 1 = 0 \implies x = -\frac{1}{3}.
\]

However, $-1/3 \notin \mathbb{Z}$. Thus no such integer exists. $\square$

### 4.4 Completion Solvability (Completion Green)

The inverse limit of the finite residue rings $\mathbb{Z}/2^n\mathbb{Z}$ defines the ring of $2$-adic integers:

\[
\mathbb{Z}_2 = \varprojlim_{n \ge 1} \mathbb{Z}/2^n\mathbb{Z}.
\]

There is a canonical injective ring homomorphism $\eta: \mathbb{Z} \to \mathbb{Z}_2$ mapping an integer to its coherent sequence of residues $(\pi_n(x))_{n \ge 1}$.

### Classical record 4.3 (existence and uniqueness in the 2-adic completion)

This argument is cited from standard $2$-adic analysis [9].

In $\mathbb{Z}_2$, the equation $3x + 1 = 0$ has a unique solution:

\[
x_\infty = -\frac{1}{3} \in \mathbb{Z}_2.
\]

Moreover, the thread $(\pi_n(x_n))_{n \ge 1}$ converges $2$-adically to $x_\infty$.

*Proof.*
The prime $2$ does not divide $3$. In the ring $\mathbb{Z}_2$, an element is a unit if and only if its residue modulo $2$ is nonzero. Since $3 \equiv 1 \pmod 2$, $3$ is a unit in $\mathbb{Z}_2$. Hence the linear equation $3x + 1 = 0$ has the unique solution $x = -3^{-1} = -1/3$.

The sequence of partial sums $x_n = -\sum_{k=0}^{n-1} (-2)^k$ satisfies:
\[
|x_n - x_\infty|_2 = \left| -\frac{1 - (-2)^n}{3} - \left(-\frac{1}{3}\right) \right|_2 = \left| \frac{(-2)^n}{3} \right|_2 = \frac{1}{2^n} \xrightarrow{n \to \infty} 0.
\]
Thus $x_n \to -1/3$ in $\mathbb{Z}_2$. $\square$

---

## 5. Completion-Relative Versus Original-Carrier Repair

The arithmetic example illustrates the structural hazard of completion laundering: an evaluator observing passing checks at every stage $n$ concludes that the system is locally valid everywhere, and a solver operating on the completion finds an exact limit point $-1/3 \in \mathbb{Z}_2$. However, if the operational system requires a solution in $\mathbb{Z}$, the system remains red.

### 5.1 The Reflection Image Criterion

Let $X$ be an arbitrary carrier space, and let $\eta: X \to \widehat{X}$ denote its completion or limit embedding with respect to an inverse family of projections.

Let $R_X \subseteq X$ denote the predicate of valid states in the original carrier, and let $R_{\widehat{X}} \subseteq \widehat{X}$ denote the extended predicate in the completion. We require that the extension is faithful on the image of $X$:

\[
\eta(R_X) = R_{\widehat{X}} \cap \operatorname{im}(\eta).
\]

### Criterion 5.1 (Reflection Descent Criterion)

Let $\hat{r} \in R_{\widehat{X}}$ be a valid solution in the completion. Then $\hat{r}$ descends to a valid solution in the original carrier $X$ if and only if

\[
\hat{r} \in \operatorname{im}(\eta).
\]

When $\hat{r} \notin \operatorname{im}(\eta)$, the element $\hat{r}$ constitutes a **completion-only witness**.

### 5.2 The Completion Residual

For a general completion, the primitive residual witnessing original-carrier obstruction is given by the set membership failure:

\[
\operatorname{Res}_{\text{refl}}(\hat{r}) = \hat{r} \notin \operatorname{im}(\eta).
\]

When $X$ and $\widehat{X}$ possess abelian group structures and $\eta: X \hookrightarrow \widehat{X}$ is an injective homomorphism, the obstruction can be packaged additively as a non-trivial coset in the quotient group:

\[
[\hat{r}] \in \widehat{X} / \operatorname{im}(X).
\]

In our $2$-adic example, the element $-1/3 \in \mathbb{Z}_2$ defines a nonzero residual class in the quotient group $\mathbb{Z}_2 / \mathbb{Z}$.

### 5.3 Operational Rule: No Completion Laundering

We state the operational discipline required to prevent invalid claim promotion:

> **Principle of No Completion Laundering**: Demonstrating that every finite refinement stage $n$ admits a witness, or demonstrating that a coherent witness exists in a completion $\widehat{X}$, does not establish the existence of a solution in the original carrier $X$. A completed witness cannot be promoted to an operational certificate unless its reflection descent $\hat{r} \in \operatorname{im}(\eta)$ is explicitly verified.

---

## 6. Scope and Non-Claims

To ensure claim hygiene, we explicitly fence the interpretive boundaries of this paper:

1. **Diagnostic Geometry, Not Physics or Ontology**: The divergence between $\mathbb{Z}$ and $\mathbb{Z}_2$ is a property of projective limits and metric completions. It does not model physical spacetime quantization, ontological emergence, or quantum measurement.
2. **Representation Limits**: The existence of moving-witness collisions under $\neg \operatorname{FinDesc}(D)$ reflects the lossiness of finite stages, not an inherent defect in the underlying mathematical reality.
3. **No Continuum Extrapolation**: Passing a countable sequence of finite tests provides evidence only for those tests. It does not authorize unverified assertions about continuous limits.

---

## Appendix: Derived Limits and the Mittag–Leffler Vanishing Theorem

In this appendix, we place the lifting obstruction into the standard framework of homological algebra. We clarify the role of the Mittag–Leffler condition, correcting a common misconception regarding the derived inverse limit $R^1 \varprojlim$.

### A.1 The Inverse System Exact Sequence

Let $0 \to A_n \xrightarrow{\iota_n} B_n \xrightarrow{p_n} C_n \to 0$ be a sequence of short exact sequences of abelian groups, compatible with transition maps:

``​`text
0 ---> A_{n+1} ---> B_{n+1} ---> C_{n+1} ---> 0
         |              |              |
         v              v              v
0 --->   A_n   --->   B_n   --->   C_n   ---> 0
``​`

Applying the left-exact inverse limit functor $\varprojlim$ yields the standard six-term exact sequence:

\[
0 \longrightarrow \varprojlim A_n \longrightarrow \varprojlim B_n \longrightarrow \varprojlim C_n \xrightarrow{\;\delta\;} R^1 \varprojlim A_n \longrightarrow R^1 \varprojlim B_n \longrightarrow R^1 \varprojlim C_n \longrightarrow 0.
\]

Here, $R^1 \varprojlim A_n$ denotes the first derived limit of the inverse system $\{A_n\}$.

### A.2 The Lifting Obstruction Class

Suppose we are given a compatible sequence of target requirements $(c_n) \in \varprojlim C_n$.

- At each finite stage $n$, surjectivity of $p_n$ ensures that there exists some $b_n \in B_n$ lifting $c_n$ (Finite-Stage Green).
- However, the choices of $b_n$ may not be compatible under transition maps: $f_{n,n+1}(b_{n+1})$ need not equal $b_n$.
- The connecting homomorphism $\delta: \varprojlim C_n \to R^1 \varprojlim A_n$ maps the compatible family $(c_n)$ to an obstruction class:

\[
\omega = \delta((c_n)) \in R^1 \varprojlim A_n.
\]

By exactness of the sequence, the compatible family $(c_n)$ lifts to a global coherent element $(b_n) \in \varprojlim B_n$ if and only if $\omega = 0$.

### A.3 The Mittag–Leffler Condition (Stacks Tag 07KV, Tag 0597)

### Definition A.1 (Mittag–Leffler Condition)

An inverse system of abelian groups $\{A_n, f_{nm}\}$ satisfies the **Mittag–Leffler (ML) condition** if for every $n$, the descending chain of images

\[
\operatorname{im}(f_{n, n+k}) \subseteq A_n \quad (k \ge 0)
\]

eventually stabilizes: that is, there exists $k_0$ such that for all $k \ge k_0$, $\operatorname{im}(f_{n, n+k}) = \operatorname{im}(f_{n, n+k_0})$.

### Theorem A.1 (Mittag–Leffler Vanishing; Stacks Tag 07KV)

If $\{A_n\}$ is an inverse system of abelian groups indexed by the natural numbers that satisfies the Mittag–Leffler condition, then:

\[
R^1 \varprojlim A_n = 0.
\]

*Proof.* See Stacks Project, Tag 07KV. $\square$

The Lean companion formalizes only the finite overlap identity (`LggrIV.overlap_dual_residual`): for a finite list of families the primal defect $2(B-k^*)$ equals the dual value $\mu - \sum \alpha_i$, and a nonempty list with $k^*=B$ has a common element. Tag 07KV remains a classical citation.

### Corollary A.1 (Vanishing of the Lifting Obstruction)

If the kernel system $\{A_n\}$ satisfies the Mittag–Leffler condition, then every compatible family $(c_n) \in \varprojlim C_n$ lifts to a compatible family $(b_n) \in \varprojlim B_n$.

### Remark A.1 (Correction to the Role of Mittag–Leffler)

The Mittag–Leffler condition does *not* create an obstruction; rather, it ensures the *absence* of a lifting obstruction ($R^1 \varprojlim A_n = 0$). Consequently, coherent lifting failure (Local Green, Global Red in an abelian tower) can occur only when the kernel transition system $\{A_n\}$ fails the Mittag–Leffler condition.

### A.4 The Direct Arithmetic Bridge: $R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}$

The derived-limit exact sequence of Section A.1 applies directly to the paper's primary arithmetic system. For each $n \ge 1$, consider the short exact sequence of abelian groups:

\[
0 \longrightarrow 2^n \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2^n \mathbb{Z} \longrightarrow 0,
\]

equipped with standard inclusion homomorphisms on the submodules $2^n \mathbb{Z}$, identity transitions on the constant tower $\mathbb{Z}$, and modular reductions on the residue rings $\mathbb{Z}/2^n \mathbb{Z}$.

Evaluating the projective limits:
1. $\varprojlim 2^n \mathbb{Z} = \bigcap_{n \ge 1} 2^n \mathbb{Z} = \{0\}$.
2. The constant tower $\{\mathbb{Z}, \operatorname{id}\}$ satisfies the Mittag–Leffler condition (its transition images are identically $\mathbb{Z}$), hence $\varprojlim \mathbb{Z} = \mathbb{Z}$ and $R^1 \varprojlim \mathbb{Z} = 0$.
3. $\varprojlim \mathbb{Z}/2^n \mathbb{Z} = \mathbb{Z}_2$ (the ring of $2$-adic integers).

Substituting these evaluations into the six-term derived limit exact sequence yields:

\[
0 \longrightarrow 0 \longrightarrow \mathbb{Z} \xrightarrow{\;\eta\;} \mathbb{Z}_2 \xrightarrow{\;\delta\;} R^1 \varprojlim (2^n \mathbb{Z}) \longrightarrow 0.
\]

Consequently, as abelian groups:

\[
R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}.
\]

The connecting homomorphism $\delta: \mathbb{Z}_2 \to R^1 \varprojlim (2^n \mathbb{Z})$ is the canonical quotient projection modulo the embedded integers $\eta(\mathbb{Z})$.

In our arithmetic system, the unique $2$-adic solution $x_\infty = -1/3 \in \mathbb{Z}_2$ does not lie in the image of $\mathbb{Z}$. Therefore:

\[
\delta(x_\infty) = [-1/3] \neq 0 \in R^1 \varprojlim (2^n \mathbb{Z}).
\]

Thus, the completion residual $\hat{r} \notin \operatorname{im}(\eta)$ and the non-vanishing derived limit lifting obstruction $\delta(x_\infty) \neq 0$ coincide on the paper's primary system.

At the level of finite representatives, the chosen stage solutions $(x_n)_{n \ge 1}$ satisfy the step discrepancies:
\[
x_n - x_{n+1} = (-2)^n \in 2^n \mathbb{Z}.
\]
If these step discrepancies were trivialized by compatible kernel corrections $k_n \in 2^n \mathbb{Z}$, the corrected sequence $x_n' = x_n - k_n$ would stabilize to a single integer $x \in \mathbb{Z}$ satisfying $3x + 1 \equiv 0 \pmod{2^n}$ for all $n \ge 1$, which is ruled out by Theorem 4.1.

*Note on quotient topology:* The isomorphism $R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}$ is an algebraic group isomorphism. Because $\mathbb{Z}$ is dense in $\mathbb{Z}_2$ under the $2$-adic metric, the quotient does not carry a Hausdorff metric; non-zero cosets admit representatives arbitrarily close to $0$ in metric distance. This separation reinforces Criterion 5.1: finite-stage or metric proximity cannot substitute for exact reflection descent into the original operational carrier.

---

## References

1. Carroll, J. H. *Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability.* Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22881911>.
2. Carroll, J. H. *Local Green, Global Red II: Organizational Evaluator Gluing.* Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22882042>.
3. Carroll, J. H. *Local Green, Global Red III: A finite evaluator overlay across six system roles.* Zenodo preprint, 2026.
4. Carroll, J. H. *Local Green, Global Red V: Linear Observation Blind Spots and Kernel Intersections.* Zenodo preprint, 2026.
5. Carroll, J. H. *Local Green, Global Red VI: Nonlinear Aggregation and Adjoint Probing.* Zenodo preprint, 2026.
6. The Stacks Project Authors. *Tag 086J: Inverse limits of finite nonempty sets.* <https://stacks.math.columbia.edu/tag/086J>.
7. The Stacks Project Authors. *Tag 07KV: Derived inverse limits and the Mittag–Leffler condition.* <https://stacks.math.columbia.edu/tag/07KV>.
8. The Stacks Project Authors. *Tag 0597: Mittag–Leffler systems of sets.* <https://stacks.math.columbia.edu/tag/0597>.
9. Koblitz, N. *p-adic Numbers, p-adic Analysis, and Zeta-Functions.* Graduate Texts in Mathematics, vol. 58, Springer, 1984.
10. Weibel, C. A. *An Introduction to Homological Algebra.* Cambridge Studies in Advanced Mathematics, vol. 38, Cambridge University Press, 1994.

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.tex`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.tex`
- sha256: `3b115134d0e5adb8cb4a897167a41e9b8d1076291f0ec6baf58d239f650d457a`
- words: 4763

```tex
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
  11pt,
]{article}
\pdftrailerid{}
\usepackage{xcolor}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{color}
\usepackage{fancyvrb}
\newcommand{\VerbBar}{|}
\newcommand{\VERB}{\Verb[commandchars=\\\{\}]}
\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\{\}}
% Add ',fontsize=\small' for more characters per line
\usepackage{framed}
\definecolor{shadecolor}{RGB}{248,248,248}
\newenvironment{Shaded}{\begin{snugshade}}{\end{snugshade}}
\newcommand{\AlertTok}[1]{\textcolor[rgb]{0.94,0.16,0.16}{#1}}
\newcommand{\AnnotationTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textbf{\textit{#1}}}}
\newcommand{\AttributeTok}[1]{\textcolor[rgb]{0.13,0.29,0.53}{#1}}
\newcommand{\BaseNTok}[1]{\textcolor[rgb]{0.00,0.00,0.81}{#1}}
\newcommand{\BuiltInTok}[1]{#1}
\newcommand{\CharTok}[1]{\textcolor[rgb]{0.31,0.60,0.02}{#1}}
\newcommand{\CommentTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textit{#1}}}
\newcommand{\CommentVarTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textbf{\textit{#1}}}}
\newcommand{\ConstantTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{#1}}
\newcommand{\ControlFlowTok}[1]{\textcolor[rgb]{0.13,0.29,0.53}{\textbf{#1}}}
\newcommand{\DataTypeTok}[1]{\textcolor[rgb]{0.13,0.29,0.53}{#1}}
\newcommand{\DecValTok}[1]{\textcolor[rgb]{0.00,0.00,0.81}{#1}}
\newcommand{\DocumentationTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textbf{\textit{#1}}}}
\newcommand{\ErrorTok}[1]{\textcolor[rgb]{0.64,0.00,0.00}{\textbf{#1}}}
\newcommand{\ExtensionTok}[1]{#1}
\newcommand{\FloatTok}[1]{\textcolor[rgb]{0.00,0.00,0.81}{#1}}
\newcommand{\FunctionTok}[1]{\textcolor[rgb]{0.13,0.29,0.53}{\textbf{#1}}}
\newcommand{\ImportTok}[1]{#1}
\newcommand{\InformationTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textbf{\textit{#1}}}}
\newcommand{\KeywordTok}[1]{\textcolor[rgb]{0.13,0.29,0.53}{\textbf{#1}}}
\newcommand{\NormalTok}[1]{#1}
\newcommand{\OperatorTok}[1]{\textcolor[rgb]{0.81,0.36,0.00}{\textbf{#1}}}
\newcommand{\OtherTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{#1}}
\newcommand{\PreprocessorTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textit{#1}}}
\newcommand{\RegionMarkerTok}[1]{#1}
\newcommand{\SpecialCharTok}[1]{\textcolor[rgb]{0.81,0.36,0.00}{\textbf{#1}}}
\newcommand{\SpecialStringTok}[1]{\textcolor[rgb]{0.31,0.60,0.02}{#1}}
\newcommand{\StringTok}[1]{\textcolor[rgb]{0.31,0.60,0.02}{#1}}
\newcommand{\VariableTok}[1]{\textcolor[rgb]{0.00,0.00,0.00}{#1}}
\newcommand{\VerbatimStringTok}[1]{\textcolor[rgb]{0.31,0.60,0.02}{#1}}
\newcommand{\WarningTok}[1]{\textcolor[rgb]{0.56,0.35,0.01}{\textbf{\textit{#1}}}}
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% obstruction_preamble.tex — shared house style for ALL papers.
% Engine: pdfLaTeX (portable, no font cache). Injected by pandoc (see makefile).
% pandoc loads fontenc(T1)+inputenc(utf8) before this; hyperref after (so we set
% link colors via pandoc -V flags, not here).

% ---- Fonts & math ----
\IfFileExists{lmodern.sty}{\usepackage{lmodern}}{}   % Latin Modern if present
\usepackage{amsmath,amssymb,amsthm}                  % \mathbb \mathfrak \square ...
\usepackage{microtype}

% ---- Over-wide \boxed kernel statements shrink to fit the text width ----
% A long \boxed{\text{...}} line can exceed \linewidth because \text does not
% line-break in math mode. "max width=\linewidth" scales down ONLY boxes that
% are wider than the text block; short math boxes are left at natural size.
% One place, all papers.
\usepackage{adjustbox}
\let\oboldboxed\boxed
\renewcommand{\boxed}[1]{\adjustbox{max width=\linewidth}{\oboldboxed{#1}}}
\setlength{\emergencystretch}{3em}

% ---- Line breaking for verbatim and code blocks ----
\usepackage{fancyvrb}

% ---- Safe line breaking for typewriter font & long URLs/DOIs ----
\usepackage[htt]{hyphenat}
\usepackage{xurl}
\usepackage[hyphens]{url}


% ---- Flawless fix: literal Unicode (ℓ¹ Φ₁ κ¹ ⊗ →) in TEXT mode ----
% In $...$ these already work; this maps stray text-mode glyphs to math so
% nothing renders blank and you never rewrite source. If a build ever says
% "Unicode character X not set up", add one line here for that glyph.
\usepackage{newunicodechar}
\newcommand{\um}[1]{\ensuremath{#1}}
\newunicodechar{ℓ}{\um{\ell}}
\newunicodechar{Φ}{\um{\Phi}}\newunicodechar{φ}{\um{\varphi}}
\newunicodechar{Ψ}{\um{\Psi}}\newunicodechar{ψ}{\um{\psi}}
\newunicodechar{⇔}{\um{\Leftrightarrow}}
\newunicodechar{Γ}{\um{\Gamma}}\newunicodechar{γ}{\um{\gamma}}
\newunicodechar{Ω}{\um{\Omega}}\newunicodechar{ω}{\um{\omega}}
\newunicodechar{κ}{\um{\kappa}}\newunicodechar{χ}{\um{\chi}}
\newunicodechar{Λ}{\um{\Lambda}}\newunicodechar{λ}{\um{\lambda}}
\newunicodechar{Θ}{\um{\Theta}}\newunicodechar{θ}{\um{\theta}}
\newunicodechar{Δ}{\um{\Delta}}\newunicodechar{δ}{\um{\delta}}
\newunicodechar{Σ}{\um{\Sigma}}\newunicodechar{σ}{\um{\sigma}}
\newunicodechar{Π}{\um{\Pi}}\newunicodechar{π}{\um{\pi}}
\newunicodechar{α}{\um{\alpha}}\newunicodechar{β}{\um{\beta}}
\newunicodechar{ε}{\um{\varepsilon}}\newunicodechar{μ}{\um{\mu}}
\newunicodechar{ρ}{\um{\rho}}\newunicodechar{τ}{\um{\tau}}
\newunicodechar{ν}{\um{\nu}}\newunicodechar{ξ}{\um{\xi}}
\newunicodechar{ζ}{\um{\zeta}}\newunicodechar{η}{\um{\eta}}
\newunicodechar{ℝ}{\um{\mathbb{R}}}\newunicodechar{ℚ}{\um{\mathbb{Q}}}
\newunicodechar{ℤ}{\um{\mathbb{Z}}}\newunicodechar{ℕ}{\um{\mathbb{N}}}
\newunicodechar{ℂ}{\um{\mathbb{C}}}
\newunicodechar{𝒟}{\um{\mathcal{D}}}
\newunicodechar{→}{\um{\to}}\newunicodechar{↦}{\um{\mapsto}}
\newunicodechar{≤}{\um{\leq}}\newunicodechar{≥}{\um{\geq}}
\newunicodechar{≠}{\um{\neq}}\newunicodechar{≈}{\um{\approx}}
\newunicodechar{≅}{\um{\cong}}\newunicodechar{≡}{\um{\equiv}}
\newunicodechar{⊗}{\um{\otimes}}\newunicodechar{⊕}{\um{\oplus}}
\newunicodechar{∘}{\um{\circ}}\newunicodechar{∂}{\um{\partial}}
\newunicodechar{∇}{\um{\nabla}}\newunicodechar{∑}{\um{\sum}}
\newunicodechar{∏}{\um{\prod}}\newunicodechar{∞}{\um{\infty}}
\newunicodechar{⊆}{\um{\subseteq}}\newunicodechar{⊂}{\um{\subset}}
\newunicodechar{⊇}{\um{\supseteq}}\newunicodechar{∈}{\um{\in}}
\newunicodechar{∉}{\um{\notin}}\newunicodechar{∩}{\um{\cap}}
\newunicodechar{∪}{\um{\cup}}\newunicodechar{∖}{\um{\setminus}}
\newunicodechar{∅}{\um{\varnothing}}\newunicodechar{⊥}{\um{\perp}}
\newunicodechar{∀}{\um{\forall}}\newunicodechar{∃}{\um{\exists}}
\newunicodechar{±}{\um{\pm}}\newunicodechar{×}{\um{\times}}\newunicodechar{−}{\um{-}}
\newunicodechar{·}{\um{\cdot}}\newunicodechar{√}{\um{\surd}}
\newunicodechar{⟨}{\um{\langle}}\newunicodechar{⟩}{\um{\rangle}}
\newunicodechar{≪}{\um{\ll}}\newunicodechar{≫}{\um{\gg}}
\newunicodechar{∝}{\um{\propto}}\newunicodechar{≜}{\um{\triangleq}}
\newunicodechar{⇒}{\um{\Rightarrow}}\newunicodechar{⇐}{\um{\Leftarrow}}
\newunicodechar{∧}{\um{\wedge}}\newunicodechar{∨}{\um{\vee}}
\newunicodechar{⟺}{\um{\iff}}\newunicodechar{□}{\um{\square}}
\newunicodechar{⊔}{\um{\sqcup}}\newunicodechar{…}{\dots}\newunicodechar{‖}{\um{\Vert}}
\newunicodechar{▼}{\um{\blacktriangledown}}\newunicodechar{«}{\guillemotleft}\newunicodechar{»}{\guillemotright}
\newunicodechar{─}{--}\newunicodechar{│}{|}\newunicodechar{┌}{+}\newunicodechar{┐}{+}\newunicodechar{┼}{+}
\newunicodechar{═}{=}\newunicodechar{║}{\um{\parallel}}\newunicodechar{̄}{\={}}
\newunicodechar{⟹}{\um{\implies}}\newunicodechar{⟸}{\um{\impliedby}}
\newunicodechar{⁰}{\textsuperscript{0}}\newunicodechar{¹}{\textsuperscript{1}}
\newunicodechar{²}{\textsuperscript{2}}\newunicodechar{³}{\textsuperscript{3}}
\newunicodechar{⁴}{\textsuperscript{4}}\newunicodechar{⁵}{\textsuperscript{5}}
\newunicodechar{⁶}{\textsuperscript{6}}\newunicodechar{⁷}{\textsuperscript{7}}
\newunicodechar{⁸}{\textsuperscript{8}}\newunicodechar{⁹}{\textsuperscript{9}}
\newunicodechar{⁻}{\textsuperscript{-}}\newunicodechar{⁺}{\textsuperscript{+}}
\newunicodechar{ⁿ}{\textsuperscript{n}}
\newunicodechar{₀}{\textsubscript{0}}\newunicodechar{₁}{\textsubscript{1}}\newunicodechar{ᵀ}{\textsuperscript{T}}
\newunicodechar{₂}{\textsubscript{2}}\newunicodechar{₃}{\textsubscript{3}}
\newunicodechar{ₜ}{\textsubscript{t}}\newunicodechar{ₑ}{\textsubscript{e}}\newunicodechar{ₙ}{\textsubscript{n}}

% ---- Geometry & spacing ----
\usepackage{geometry}\geometry{letterpaper,margin=1in}
\setlength{\parindent}{0pt}\setlength{\parskip}{0.55\baselineskip}\linespread{1.04}

% ---- Palette ----
\usepackage{xcolor}
\definecolor{oblink}{HTML}{1A4D8F}\definecolor{obrule}{HTML}{C2CCD6}
\definecolor{obboxbg}{HTML}{F6F8FA}
\definecolor{obproven}{HTML}{1B7F4B}   % PROVEN / DERIVED / STANDARD
\definecolor{obconj}{HTML}{B45309}     % CONJECTURE / OPEN / FALSE
\definecolor{obdef}{HTML}{6B21A8}      % DEFINITION / INTERPRETIVE
\definecolor{obneutral}{HTML}{475569}

% ---- Headings ----
\usepackage{titlesec}
\titleformat{\section}{\Large\bfseries}{\thesection}{0.6em}{}
\titleformat{\subsection}{\large\bfseries}{\thesubsection}{0.6em}{}
\titleformat{\subsubsection}{\normalsize\bfseries}{\thesubsubsection}{0.6em}{}
\titlespacing*{\section}{0pt}{1.4em}{0.5em}
\titlespacing*{\subsection}{0pt}{1.1em}{0.4em}

% ---- Theorem environments (for when you adopt semantic theorems) ----
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{conjecture}[theorem]{Conjecture}
\theoremstyle{definition}\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}\newtheorem*{remark}{Remark}

% ---- Blockquotes -> one uniform left-ruled callout ----
% pandoc wraps every `>` block (your theorems, Status notes, caveats) in `quote`.
\usepackage{mdframed}
\renewenvironment{quote}{%
  \begin{mdframed}[linewidth=0pt,leftline=true,linecolor=obrule,
    rightline=false,topline=false,bottomline=false,
    innerleftmargin=1em,innerrightmargin=0.8em,innertopmargin=0.5em,
    innerbottommargin=0.5em,skipabove=0.6em,skipbelow=0.6em,
    backgroundcolor=obboxbg]\small}{\end{mdframed}}

% ---- Claim-type tag macro ----
\newcommand{\claimtag}[2]{{\small\sffamily\bfseries\color{#1}[#2]}}

% ---- Inline code / file references -> standard breakable typewriter font ----
\DeclareRobustCommand{\texttt}[1]{%
  \ifmmode
    \mathtt{#1}%
  \else
    {\ttfamily\small\renewcommand{\_}{\symbol{95}\allowbreak}#1}%
  \fi}



% ---- "What this does not claim" box ----
\usepackage[most]{tcolorbox}
\newtcolorbox{nonclaim}{colback=obboxbg,colframe=obrule,boxrule=0.6pt,arc=2pt,
  left=1em,right=1em,top=0.5em,bottom=0.5em,
  title={What this does not claim},fonttitle=\bfseries,
  coltitle=black,colbacktitle=obboxbg}

% ---- Tables ----
\usepackage{booktabs}\renewcommand{\arraystretch}{1.15}
\usepackage{etoolbox}
% Compact tables, and let over-long \mathsf{CamelCase} status identifiers wrap
% inside cells. In math, \mathsf{ContinuumShadowBecomesFakeAuthority} is a single
% unbreakable atom and overruns narrow pandoc columns. Scoped to tables only, we
% re-render \mathsf as a sequence of per-word \mathsf atoms split before each
% interior capital and joined by \allowbreak, so the identifier wraps at the math
% top level (an \allowbreak between atoms IS a legal break in inline math; a text
% \mbox/\seqsplit is not). Also shrink the table font and tighten column padding.
% Body math is untouched; table cells carry only plain ASCII identifiers, so the
% splitter is emoji-safe. One place, all papers.
\let\obmathsforig\mathsf
\ExplSyntaxOn
\tl_new:N \l__obt_run_tl
\int_new:N \l__obt_i_int
\cs_new_protected:Npn \__obt_emit:
  {
    \tl_if_empty:NF \l__obt_run_tl
      {
        \int_compare:nNnT { \l__obt_i_int } > { 1 } { \allowbreak }
        \exp_args:NV \obmathsforig \l__obt_run_tl
        \int_incr:N \l__obt_i_int
        \tl_clear:N \l__obt_run_tl
      }
  }
\cs_new_protected:Npn \obtablesf #1
  {
    \tl_clear:N \l__obt_run_tl
    \int_set:Nn \l__obt_i_int { 1 }
    \tl_map_inline:nn {#1}
      {
        \str_if_eq:eeT { \str_uppercase:n {##1} } {##1}
          { \str_if_eq:eeF { \str_lowercase:n {##1} } {##1} { \__obt_emit: } }
        \tl_put_right:Nn \l__obt_run_tl {##1}
      }
    \__obt_emit:
  }
\ExplSyntaxOff
\AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\let\mathsf\obtablesf}
\AtBeginEnvironment{tabular}{\let\mathsf\obtablesf}

% ---- Title block polish (pandoc \maketitle) ----
% Title and subtitle both centered under each other. Body metadata stays plain
% roman (never a monospaced identity dump). Public monographs must not put
% internal programme IDs (PO-xxx, GS-xxx, …) in the title line.
\usepackage{titling}
\newcommand{\obsubtitle}{}
% Capture pandoc's \subtitle{...} (provide later is a no-op once this is defined).
\newcommand{\subtitle}[1]{\gdef\obsubtitle{#1}}
\pretitle{\begin{center}\LARGE\bfseries}
\posttitle{%
  \par
  \ifx\obsubtitle\empty\else
    \vskip0.4em
    {\large\itshape \obsubtitle\par}%
  \fi
  \end{center}\vskip0.75em}
\preauthor{\begin{center}\large}\postauthor{\par\end{center}}
\predate{\begin{center}\normalsize}\postdate{\par\end{center}\vskip0.5em\hrule\vskip1em}

% ---- Status-box markers (emoji rendered as text glyphs; one place, all papers) ----
\newunicodechar{§}{\S}
\newunicodechar{–}{--}
\newunicodechar{—}{---}
\newunicodechar{‘}{`}
\newunicodechar{’}{'}
\newunicodechar{“}{``}
\newunicodechar{”}{''}
\newunicodechar{✅}{\um{\checkmark}}
\newunicodechar{⚠}{\textbf{!}}
\newunicodechar{☣}{\um{\boxtimes}}
\newunicodechar{⊣}{\um{\dashv}}
\newunicodechar{🔷}{\textcolor{oblink}{\um{\blacklozenge}}}
\newunicodechar{️}{}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  colorlinks=true,
  linkcolor={oblink},
  filecolor={Maroon},
  citecolor={oblink},
  urlcolor={oblink},
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{2026-10-15}

\begin{document}

\section{Local Green, Global Red IV: Finite-Stage Solvability and
Completion-Relative
Obstruction}\label{local-green-global-red-iv-finite-stage-solvability-and-completion-relative-obstruction}

\textbf{Author:} Jeremy H. Carroll

\textbf{Date:} 2026-10-15

\textbf{Version:} 0.1.1

\subsection{Abstract}\label{abstract}

Evaluator agreements across finite stages of an inverse system need not
imply the existence of a solution in the original carrier. On a finite
chain, one element of the last stage pulls back along the transition
maps to a nonempty compatible thread. The general statement that a
cofiltered inverse limit of nonempty finite sets is nonempty is cited
from Stacks Tag 086J. Thread existence does not imply realization by an
element of the original carrier: in an explicit \(2\)-adic arithmetic
family, the congruence \(3x+1 \equiv 0 \pmod{2^n}\) admits an exact
solution \(x_n = -\sum_{k=0}^{n-1}(-2)^k\) at every stage \(n\) and
forms a compatible thread, yet no integer satisfies all stages
simultaneously because \(2^n \mid 3x+1\) for all \(n \ge 1\) forces
\(x = -1/3 \notin \mathbb{Z}\). The unique solution lives in the
completion \(\mathbb{Z}_2\). We formulate a general reflection image
criterion: completed solutions descend to original-carrier solutions if
and only if they belong to the image of the canonical reflection map
\(\eta\). For a finite list of families, the overlap defect \(2(B-k^*)\)
equals the dual value used by the rational certificate, and it vanishes
when a common element exists. The general statement that the
Mittag--Leffler condition implies \(R^1 \varprojlim A_n = 0\) is cited
from Stacks Tag 07KV.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{1. Problem and Relation to the LGGR
Series}\label{problem-and-relation-to-the-lggr-series}

The foundational papers in this series address evaluator composition
over a fixed finite observation presentation:

\begin{itemize}
\tightlist
\item
  \textbf{LGGR I} {[}1{]} examines sample identities, weighted
  path-kernel composition, and carrier collisions under binary evaluator
  defects.
\item
  \textbf{LGGR II} {[}2{]} establishes the organizational composition of
  boundary owners, distinguishing definitional sufficiency from true
  factorization and identifying quotient-level boundary defects.
\item
  \textbf{LGGR III} {[}3{]} layers this defect across six explicit
  system roles under finite sums and quotient descent.
\item
  \textbf{LGGR V} {[}4{]} characterizes linear observation blind spots,
  showing that full interface coverage can leave an undetected subspace
  \(\ker Q\) whenever \(\operatorname{im} D \cap \ker Q \neq \{0\}\).
\item
  \textbf{LGGR VI} {[}5{]} establishes that downstream nonlinear
  post-processing cannot recover directions already erased by an
  observation operator \(Q\).
\end{itemize}

Each of those results operates on a single, fixed stage of observation.
\textbf{LGGR IV} addresses an orthogonal mathematical question:

\begin{quote}
\emph{Can a system appear solvable across an unbounded tower of finite
observation stages, while admitting no solution in the original
carrier---even though a valid solution emerges after completion?}
\end{quote}

When an engineered system or formal evaluator is subjected to
progressively refined testing stages \(\pi_n: X \to X_n\), one observed
outcome is that every finite stage passes: for every \(n\), there exists
a state \(x_n\) satisfying the \(n\)-th requirement. If these
requirements are mutually compatible, one might hope that a global state
\(x \in X\) exists satisfying the requirements across all stages
simultaneously.

This paper establishes that such an inference is invalid in general:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Local Green}: Every finite refinement stage \(n\) admits a
  valid witness.
\item
  \textbf{Global Red in the Original Carrier}: No element in the
  original carrier \(X\) satisfies all stages.
\item
  \textbf{Completion Green}: A valid global witness exists in a
  completion \(\widehat{X}\).
\end{enumerate}

We show that solving a problem in the completion does not retroactively
solve the problem in the original carrier. We formalize this distinction
through a reflection image criterion and clarify the homological
boundary where lifting obstructions vanish.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{2. Finite-Stage Descent and the Moving-Witness
Criterion}\label{finite-stage-descent-and-the-moving-witness-criterion}

Let \(X\) denote a state space, and let \(I\) be a directed index set.
Consider an inverse system of quotient or observation projections:

\[
\{\pi_i: X \longrightarrow X_i\}_{i \in I}.
\]

We formalize what it means for a defect or property to factor through a
finite stage.

\subsubsection{Definition 2.1 (Finite
Descent)}\label{definition-2.1-finite-descent}

Let \(D: X \to Y\) be an evaluation or defect function. We say that
\(D\) has \textbf{finite descent} through the family
\(\{\pi_i\}_{i \in I}\), denoted \(\operatorname{FinDesc}(D)\), if there
exists an index \(i \in I\) and a function \(d_i: X_i \to Y\) such that

\[
D = d_i \circ \pi_i.
\]

When \(D = d_i \circ \pi_i\), any two states \(x, y \in X\) that agree
at stage \(i\) (that is, \(\pi_i(x) = \pi_i(y)\)) must satisfy
\(D(x) = D(y)\). The failure of finite descent is characterized by the
following criterion.

\subsubsection{Theorem 2.1 (Moving-Witness Collision
Criterion)}\label{theorem-2.1-moving-witness-collision-criterion}

Let \(X\) and \(Y\) be sets with \(Y\) nonempty, and let
\(\{\pi_i: X \to X_i\}_{i \in I}\) be a family of surjective observation
maps. A defect \(D: X \to Y\) fails to have finite descent through
\(\{\pi_i\}_{i \in I}\) if and only if for every stage \(i \in I\),
there exists a pair of states \(x_i, y_i \in X\) such that

\[
\pi_i(x_i) = \pi_i(y_i) \quad \text{and} \quad D(x_i) \neq D(y_i).
\]

\emph{Proof.}

\begin{itemize}
\tightlist
\item
  \((\implies)\) If \(\operatorname{FinDesc}(D)\) fails, then for every
  \(i \in I\), no function \(d_i: X_i \to Y\) satisfies
  \(D = d_i \circ \pi_i\). Because each \(\pi_i\) is surjective, a
  function \(d_i: X_i \to Y\) satisfying \(D = d_i \circ \pi_i\) exists
  if and only if \(D\) is constant on the fibers of \(\pi_i\) (that is,
  \(\pi_i(x) = \pi_i(y) \implies D(x) = D(y)\) for all \(x, y \in X\)).
  Without surjectivity, fiber constancy only defines \(d_i\) on the
  image \(\operatorname{im} \pi_i \subseteq X_i\), requiring an
  extension to \(X_i \setminus \operatorname{im} \pi_i\) using
  \(Y \neq \emptyset\). Under surjectivity (or extension), the failure
  of factorization implies that for every \(i \in I\), some fiber
  contains at least two points on which \(D\) takes different values:
  that is, states \(x_i, y_i \in X\) with \(\pi_i(x_i) = \pi_i(y_i)\)
  and \(D(x_i) \neq D(y_i)\).
\item
  \((\impliedby)\) Conversely, if such a pair \((x_i, y_i)\) exists for
  every \(i \in I\), then no function \(d_i: X_i \to Y\) can satisfy
  both \(d_i(\pi_i(x_i)) = D(x_i)\) and \(d_i(\pi_i(y_i)) = D(y_i)\),
  since \(\pi_i(x_i) = \pi_i(y_i)\) forces
  \(d_i(\pi_i(x_i)) = d_i(\pi_i(y_i))\) whereas \(D(x_i) \neq D(y_i)\).
  Hence no stage \(i\) factors \(D\), and \(\operatorname{FinDesc}(D)\)
  is false. \(\square\)
\end{itemize}

The Lean development formalizes this equivalence for a finite complete
state list, using one default output value to extend a stage map off its
image (\texttt{LggrIV.finite\_notFinDesc\_iff\_collisions}). It does not
treat an arbitrary non-enumerated carrier as a separate theorem.

\subsubsection{Remark 2.1 (Moving Witnesses vs.~Fixed
Collisions)}\label{remark-2.1-moving-witnesses-vs.-fixed-collisions}

The pairs \((x_i, y_i)\) depend on the stage \(i\). If the projective
family \(\{\pi_i\}_{i \in I}\) is \textbf{jointly separating}---meaning
that for every pair \(x \neq y\) in \(X\), there exists some index
\(j \in I\) such that \(\pi_j(x) \neq \pi_j(y)\)---then no \emph{fixed}
pair \((x, y)\) can satisfy \(\pi_i(x) = \pi_i(y)\) for all \(i \in I\).
Thus, failure of finite descent in a separating system is necessarily
driven by moving witnesses: as the stage \(i\) deepens, the colliding
pair \((x_i, y_i)\) must shift.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{3. A Non-Obstruction Theorem for Finite Repair
Fibers}\label{a-non-obstruction-theorem-for-finite-repair-fibers}

Before demonstrating how global solvability can fail, we establish a
structural regime where failure does not arise: namely, when the repair
sets at each finite stage are finite and nonempty.

Let \((I, \le)\) be a directed partially ordered set. An inverse system
of sets over \(I\) consists of sets \(\{S_i\}_{i \in I}\) together with
transition maps \(f_{ij}: S_j \to S_i\) for all \(i \le j\), satisfying
\(f_{ii} = \operatorname{id}_{S_i}\) and
\(f_{ik} = f_{ij} \circ f_{jk}\) for all \(i \le j \le k\).

The inverse limit is the set of compatible threads:

\[
\varprojlim_{i \in I} S_i = \left\{ (s_i)_{i \in I} \in \prod_{i \in I} S_i \;\middle|\; \forall i \le j,\; s_i = f_{ij}(s_j) \right\}.
\]

\subsubsection{Theorem 3.1 (Finite Fiber Coherence; Stacks Tag
086J)}\label{theorem-3.1-finite-fiber-coherence-stacks-tag-086j}

Let \((I, \le)\) be a directed partially ordered set, and let
\(\{S_i, f_{ij}\}\) be an inverse system of sets. If each \(S_i\) is
\textbf{finite and nonempty}, then the inverse limit is nonempty:

\[
\varprojlim_{i \in I} S_i \neq \emptyset.
\]

\emph{Proof.} Equip each finite set \(S_i\) with the discrete topology.
Because \(S_i\) is finite, it is compact and Hausdorff. By Tychonoff's
theorem, the product \(\prod_{i \in I} S_i\) is compact and Hausdorff.
For each pair \(i \le j\), the condition
\(E_{ij} = \{(s_k) \in \prod S_k \mid s_i = f_{ij}(s_j)\}\) is a closed
subset.

For any finite subset of indices \(J \subseteq I\), choose an upper
bound \(m \in I\) such that \(j \le m\) for all \(j \in J\). Since
\(S_m\) is nonempty, choose \(s_m \in S_m\) and set
\(s_j = f_{jm}(s_m)\) for \(j \in J\). This shows that any finite
intersection \(\bigcap_{i \le j \in J} E_{ij}\) is nonempty. By the
finite intersection property of compact spaces,

\[
\varprojlim_{i \in I} S_i = \bigcap_{i \le j} E_{ij} \neq \emptyset. \quad \square
\]

The Lean companion formalizes only the finite-chain case
(\texttt{LggrIV.finite\_chain\_limit\_nonempty}): one element of the
last stage, pulled back along a finite list of transition functions,
yields a nonempty compatible thread. Tag 086J remains a classical
citation, and the topological compactness argument above is cited from
the classical literature.

\subsubsection{Corollary 3.1 (Non-Obstruction for Finite Diagnostic
Repair)}\label{corollary-3.1-non-obstruction-for-finite-diagnostic-repair}

Suppose an evaluator pipeline defines for each stage \(i\) a set of
valid repairs \(R_i \subseteq X_i\). If each \(R_i\) is finite and
nonempty, and transition maps preserve validity
(\(f_{ij}(R_j) \subseteq R_i\)), then there exists a coherent global
repair sequence \((r_i)_{i \in I} \in \varprojlim R_i\).

\subsection{Consequently, an obstruction between finite-stage
solvability and global thread existence requires infinite fibers at the
finite stages, whereas an obstruction between thread existence and
original-carrier descent persists even when all finite repair sets are
singletons.}\label{consequently-an-obstruction-between-finite-stage-solvability-and-global-thread-existence-requires-infinite-fibers-at-the-finite-stages-whereas-an-obstruction-between-thread-existence-and-original-carrier-descent-persists-even-when-all-finite-repair-sets-are-singletons.}

\subsection{\texorpdfstring{4. The Explicit \(3x+1 \equiv 0 \pmod{2^n}\)
Arithmetic
Counterexample}{4. The Explicit 3x+1 \textbackslash equiv 0 \textbackslash pmod\{2\^{}n\} Arithmetic Counterexample}}\label{the-explicit-3x1-equiv-0-pmod2n-arithmetic-counterexample}

We now construct an elementary arithmetic inverse system that
illustrates the triple phenomenon:
\[\boxed{ \text{finite-stage green} \;+\; \text{original-carrier red} \;+\; \text{completion green} }\]

\subsubsection{4.1 System Definition}\label{system-definition}

Let the original carrier be the ring of integers:

\[
X = \mathbb{Z}.
\]

For each integer \(n \ge 1\), let the \(n\)-th observation stage be the
residue ring:

\[
X_n = \mathbb{Z}/2^n\mathbb{Z},
\]

with canonical projection
\(\pi_n: \mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}\) given by
\(\pi_n(x) = x \bmod 2^n\). The transition maps
\(f_{nm}: \mathbb{Z}/2^m\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}\) for
\(m \ge n\) are the standard quotient projections.

The goal at each stage \(n\) is to satisfy the linear affine congruence:

\[
3x + 1 \equiv 0 \pmod{2^n}.
\]

\subsubsection{4.2 Finite-Stage Solvability (Local
Green)}\label{finite-stage-solvability-local-green}

For each \(n \ge 1\), define the integer:

\[
x_n = -\sum_{k=0}^{n-1} (-2)^k.
\]

\subsubsection{Proposition 4.1 (Exact Finite-Stage
Solution)}\label{proposition-4.1-exact-finite-stage-solution}

For every \(n \ge 1\), the integer \(x_n\) satisfies:

\[
3x_n + 1 = (-2)^n.
\]

In particular, \(2^n \mid (3x_n + 1)\), so \(\pi_n(x_n)\) is an exact
solution in \(\mathbb{Z}/2^n\mathbb{Z}\).

\emph{Proof.} Recall the geometric series identity for any real or
algebraic variable \(t\): \[
(1 - t)\sum_{k=0}^{n-1} t^k = 1 - t^n.
\] Setting \(t = -2\), we obtain \(1 - t = 1 - (-2) = 3\). Therefore: \[
3 \sum_{k=0}^{n-1} (-2)^k = 1 - (-2)^n.
\] Multiplying through by \(-1\): \[
3 \left( -\sum_{k=0}^{n-1} (-2)^k \right) = (-2)^n - 1.
\] Substituting the definition \(x_n = -\sum_{k=0}^{n-1} (-2)^k\): \[
3x_n = (-2)^n - 1 \iff 3x_n + 1 = (-2)^n.
\] Because \((-2)^n = (-1)^n 2^n\), the term \(3x_n + 1\) is an exact
multiple of \(2^n\): \[
3x_n + 1 \equiv 0 \pmod{2^n}. \quad \square
\]

\subsubsection{Proposition 4.2 (Compatibility Across
Stages)}\label{proposition-4.2-compatibility-across-stages}

The sequence of residues \((\pi_n(x_n))_{n \ge 1}\) forms a compatible
thread in \(\varprojlim \mathbb{Z}/2^n\mathbb{Z}\).

\emph{Proof.} For any \(n \ge 1\): \[
x_{n+1} - x_n = -\sum_{k=0}^n (-2)^k - \left( -\sum_{k=0}^{n-1} (-2)^k \right) = -(-2)^n.
\] Since \(-(-2)^n = (-1)^{n+1} 2^n\), we have
\(x_{n+1} \equiv x_n \pmod{2^n}\). Thus, under the projection
\(f_{n,n+1}: \mathbb{Z}/2^{n+1}\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}\),
\[
f_{n,n+1}(\pi_{n+1}(x_{n+1})) = \pi_n(x_n). \quad \square
\]

The first four terms of this sequence illustrate the progression:

\begin{itemize}
\tightlist
\item
  \(n = 1\): \(x_1 = -1 \implies 3(-1) + 1 = -2 \equiv 0 \pmod 2\).
\item
  \(n = 2\):
  \(x_2 = -(1 - 2) = 1 \implies 3(1) + 1 = 4 \equiv 0 \pmod 4\).
\item
  \(n = 3\):
  \(x_3 = -(1 - 2 + 4) = -3 \implies 3(-3) + 1 = -8 \equiv 0 \pmod 8\).
\item
  \(n = 4\):
  \(x_4 = -(1 - 2 + 4 - 8) = 5 \implies 3(5) + 1 = 16 \equiv 0 \pmod{16}\).
\end{itemize}

Every finite observation stage evaluates to zero defect (Local Green).

\subsubsection{4.3 Original-Carrier Failure (Global
Red)}\label{original-carrier-failure-global-red}

\subsubsection{Theorem 4.1 (Impossibility of an Integral Global
Solution)}\label{theorem-4.1-impossibility-of-an-integral-global-solution}

There exists no integer \(x \in \mathbb{Z}\) such that

\[
3x + 1 \equiv 0 \pmod{2^n} \quad \text{for all } n \ge 1.
\]

\emph{Proof.} Suppose there exists \(x \in \mathbb{Z}\) satisfying
\(3x + 1 \equiv 0 \pmod{2^n}\) for all \(n \ge 1\). This implies that
\(2^n\) divides the fixed integer \(3x + 1\) for every positive integer
\(n\):

\[
\forall n \ge 1, \quad 2^n \mid (3x + 1).
\]

In the integers, the only element divisible by \(2^n\) for all
\(n \ge 1\) is \(0\). Therefore:

\[
3x + 1 = 0 \implies x = -\frac{1}{3}.
\]

However, \(-1/3 \notin \mathbb{Z}\). Thus no such integer exists.
\(\square\)

\subsubsection{4.4 Completion Solvability (Completion
Green)}\label{completion-solvability-completion-green}

The inverse limit of the finite residue rings
\(\mathbb{Z}/2^n\mathbb{Z}\) defines the ring of \(2\)-adic integers:

\[
\mathbb{Z}_2 = \varprojlim_{n \ge 1} \mathbb{Z}/2^n\mathbb{Z}.
\]

There is a canonical injective ring homomorphism
\(\eta: \mathbb{Z} \to \mathbb{Z}_2\) mapping an integer to its coherent
sequence of residues \((\pi_n(x))_{n \ge 1}\).

\subsubsection{Classical record 4.3 (existence and uniqueness in the
2-adic
completion)}\label{classical-record-4.3-existence-and-uniqueness-in-the-2-adic-completion}

This argument is cited from standard \(2\)-adic analysis {[}9{]}.

In \(\mathbb{Z}_2\), the equation \(3x + 1 = 0\) has a unique solution:

\[
x_\infty = -\frac{1}{3} \in \mathbb{Z}_2.
\]

Moreover, the thread \((\pi_n(x_n))_{n \ge 1}\) converges \(2\)-adically
to \(x_\infty\).

\emph{Proof.} The prime \(2\) does not divide \(3\). In the ring
\(\mathbb{Z}_2\), an element is a unit if and only if its residue modulo
\(2\) is nonzero. Since \(3 \equiv 1 \pmod 2\), \(3\) is a unit in
\(\mathbb{Z}_2\). Hence the linear equation \(3x + 1 = 0\) has the
unique solution \(x = -3^{-1} = -1/3\).

The sequence of partial sums \(x_n = -\sum_{k=0}^{n-1} (-2)^k\)
satisfies: \[
|x_n - x_\infty|_2 = \left| -\frac{1 - (-2)^n}{3} - \left(-\frac{1}{3}\right) \right|_2 = \left| \frac{(-2)^n}{3} \right|_2 = \frac{1}{2^n} \xrightarrow{n \to \infty} 0.
\] Thus \(x_n \to -1/3\) in \(\mathbb{Z}_2\). \(\square\)

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{5. Completion-Relative Versus Original-Carrier
Repair}\label{completion-relative-versus-original-carrier-repair}

The arithmetic example illustrates the structural hazard of completion
laundering: an evaluator observing passing checks at every stage \(n\)
concludes that the system is locally valid everywhere, and a solver
operating on the completion finds an exact limit point
\(-1/3 \in \mathbb{Z}_2\). However, if the operational system requires a
solution in \(\mathbb{Z}\), the system remains red.

\subsubsection{5.1 The Reflection Image
Criterion}\label{the-reflection-image-criterion}

Let \(X\) be an arbitrary carrier space, and let
\(\eta: X \to \widehat{X}\) denote its completion or limit embedding
with respect to an inverse family of projections.

Let \(R_X \subseteq X\) denote the predicate of valid states in the
original carrier, and let \(R_{\widehat{X}} \subseteq \widehat{X}\)
denote the extended predicate in the completion. We require that the
extension is faithful on the image of \(X\):

\[
\eta(R_X) = R_{\widehat{X}} \cap \operatorname{im}(\eta).
\]

\subsubsection{Criterion 5.1 (Reflection Descent
Criterion)}\label{criterion-5.1-reflection-descent-criterion}

Let \(\hat{r} \in R_{\widehat{X}}\) be a valid solution in the
completion. Then \(\hat{r}\) descends to a valid solution in the
original carrier \(X\) if and only if

\[
\hat{r} \in \operatorname{im}(\eta).
\]

When \(\hat{r} \notin \operatorname{im}(\eta)\), the element \(\hat{r}\)
constitutes a \textbf{completion-only witness}.

\subsubsection{5.2 The Completion
Residual}\label{the-completion-residual}

For a general completion, the primitive residual witnessing
original-carrier obstruction is given by the set membership failure:

\[
\operatorname{Res}_{\text{refl}}(\hat{r}) = \hat{r} \notin \operatorname{im}(\eta).
\]

When \(X\) and \(\widehat{X}\) possess abelian group structures and
\(\eta: X \hookrightarrow \widehat{X}\) is an injective homomorphism,
the obstruction can be packaged additively as a non-trivial coset in the
quotient group:

\[
[\hat{r}] \in \widehat{X} / \operatorname{im}(X).
\]

In our \(2\)-adic example, the element \(-1/3 \in \mathbb{Z}_2\) defines
a nonzero residual class in the quotient group
\(\mathbb{Z}_2 / \mathbb{Z}\).

\subsubsection{5.3 Operational Rule: No Completion
Laundering}\label{operational-rule-no-completion-laundering}

We state the operational discipline required to prevent invalid claim
promotion:

\begin{quote}
\textbf{Principle of No Completion Laundering}: Demonstrating that every
finite refinement stage \(n\) admits a witness, or demonstrating that a
coherent witness exists in a completion \(\widehat{X}\), does not
establish the existence of a solution in the original carrier \(X\). A
completed witness cannot be promoted to an operational certificate
unless its reflection descent \(\hat{r} \in \operatorname{im}(\eta)\) is
explicitly verified.
\end{quote}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{6. Scope and Non-Claims}\label{scope-and-non-claims}

To ensure claim hygiene, we explicitly fence the interpretive boundaries
of this paper:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Diagnostic Geometry, Not Physics or Ontology}: The divergence
  between \(\mathbb{Z}\) and \(\mathbb{Z}_2\) is a property of
  projective limits and metric completions. It does not model physical
  spacetime quantization, ontological emergence, or quantum measurement.
\item
  \textbf{Representation Limits}: The existence of moving-witness
  collisions under \(\neg \operatorname{FinDesc}(D)\) reflects the
  lossiness of finite stages, not an inherent defect in the underlying
  mathematical reality.
\item
  \textbf{No Continuum Extrapolation}: Passing a countable sequence of
  finite tests provides evidence only for those tests. It does not
  authorize unverified assertions about continuous limits.
\end{enumerate}

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{Appendix: Derived Limits and the Mittag--Leffler Vanishing
Theorem}\label{appendix-derived-limits-and-the-mittagleffler-vanishing-theorem}

In this appendix, we place the lifting obstruction into the standard
framework of homological algebra. We clarify the role of the
Mittag--Leffler condition, correcting a common misconception regarding
the derived inverse limit \(R^1 \varprojlim\).

\subsubsection{A.1 The Inverse System Exact
Sequence}\label{a.1-the-inverse-system-exact-sequence}

Let \(0 \to A_n \xrightarrow{\iota_n} B_n \xrightarrow{p_n} C_n \to 0\)
be a sequence of short exact sequences of abelian groups, compatible
with transition maps:

\begin{Shaded}
\begin{Highlighting}[]
\NormalTok{0 {-}{-}{-}\textgreater{} A\_\{n+1\} {-}{-}{-}\textgreater{} B\_\{n+1\} {-}{-}{-}\textgreater{} C\_\{n+1\} {-}{-}{-}\textgreater{} 0}
\NormalTok{         |              |              |}
\NormalTok{         v              v              v}
\NormalTok{0 {-}{-}{-}\textgreater{}   A\_n   {-}{-}{-}\textgreater{}   B\_n   {-}{-}{-}\textgreater{}   C\_n   {-}{-}{-}\textgreater{} 0}
\end{Highlighting}
\end{Shaded}

Applying the left-exact inverse limit functor \(\varprojlim\) yields the
standard six-term exact sequence:

\[
0 \longrightarrow \varprojlim A_n \longrightarrow \varprojlim B_n \longrightarrow \varprojlim C_n \xrightarrow{\;\delta\;} R^1 \varprojlim A_n \longrightarrow R^1 \varprojlim B_n \longrightarrow R^1 \varprojlim C_n \longrightarrow 0.
\]

Here, \(R^1 \varprojlim A_n\) denotes the first derived limit of the
inverse system \(\{A_n\}\).

\subsubsection{A.2 The Lifting Obstruction
Class}\label{a.2-the-lifting-obstruction-class}

Suppose we are given a compatible sequence of target requirements
\((c_n) \in \varprojlim C_n\).

\begin{itemize}
\tightlist
\item
  At each finite stage \(n\), surjectivity of \(p_n\) ensures that there
  exists some \(b_n \in B_n\) lifting \(c_n\) (Finite-Stage Green).
\item
  However, the choices of \(b_n\) may not be compatible under transition
  maps: \(f_{n,n+1}(b_{n+1})\) need not equal \(b_n\).
\item
  The connecting homomorphism
  \(\delta: \varprojlim C_n \to R^1 \varprojlim A_n\) maps the
  compatible family \((c_n)\) to an obstruction class:
\end{itemize}

\[
\omega = \delta((c_n)) \in R^1 \varprojlim A_n.
\]

By exactness of the sequence, the compatible family \((c_n)\) lifts to a
global coherent element \((b_n) \in \varprojlim B_n\) if and only if
\(\omega = 0\).

\subsubsection{A.3 The Mittag--Leffler Condition (Stacks Tag 07KV, Tag
0597)}\label{a.3-the-mittagleffler-condition-stacks-tag-07kv-tag-0597}

\subsubsection{Definition A.1 (Mittag--Leffler
Condition)}\label{definition-a.1-mittagleffler-condition}

An inverse system of abelian groups \(\{A_n, f_{nm}\}\) satisfies the
\textbf{Mittag--Leffler (ML) condition} if for every \(n\), the
descending chain of images

\[
\operatorname{im}(f_{n, n+k}) \subseteq A_n \quad (k \ge 0)
\]

eventually stabilizes: that is, there exists \(k_0\) such that for all
\(k \ge k_0\),
\(\operatorname{im}(f_{n, n+k}) = \operatorname{im}(f_{n, n+k_0})\).

\subsubsection{Theorem A.1 (Mittag--Leffler Vanishing; Stacks Tag
07KV)}\label{theorem-a.1-mittagleffler-vanishing-stacks-tag-07kv}

If \(\{A_n\}\) is an inverse system of abelian groups indexed by the
natural numbers that satisfies the Mittag--Leffler condition, then:

\[
R^1 \varprojlim A_n = 0.
\]

\emph{Proof.} See Stacks Project, Tag 07KV. \(\square\)

The Lean companion formalizes only the finite overlap identity
(\texttt{LggrIV.overlap\_dual\_residual}): for a finite list of families
the primal defect \(2(B-k^*)\) equals the dual value
\(\mu - \sum \alpha_i\), and a nonempty list with \(k^*=B\) has a common
element. Tag 07KV remains a classical citation.

\subsubsection{Corollary A.1 (Vanishing of the Lifting
Obstruction)}\label{corollary-a.1-vanishing-of-the-lifting-obstruction}

If the kernel system \(\{A_n\}\) satisfies the Mittag--Leffler
condition, then every compatible family \((c_n) \in \varprojlim C_n\)
lifts to a compatible family \((b_n) \in \varprojlim B_n\).

\subsubsection{Remark A.1 (Correction to the Role of
Mittag--Leffler)}\label{remark-a.1-correction-to-the-role-of-mittagleffler}

The Mittag--Leffler condition does \emph{not} create an obstruction;
rather, it ensures the \emph{absence} of a lifting obstruction
(\(R^1 \varprojlim A_n = 0\)). Consequently, coherent lifting failure
(Local Green, Global Red in an abelian tower) can occur only when the
kernel transition system \(\{A_n\}\) fails the Mittag--Leffler
condition.

\subsubsection{\texorpdfstring{A.4 The Direct Arithmetic Bridge:
\(R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}\)}{A.4 The Direct Arithmetic Bridge: R\^{}1 \textbackslash varprojlim (2\^{}n \textbackslash mathbb\{Z\}) \textbackslash cong \textbackslash mathbb\{Z\}\_2 / \textbackslash mathbb\{Z\}}}\label{a.4-the-direct-arithmetic-bridge-r1-varprojlim-2n-mathbbz-cong-mathbbz_2-mathbbz}

The derived-limit exact sequence of Section A.1 applies directly to the
paper's primary arithmetic system. For each \(n \ge 1\), consider the
short exact sequence of abelian groups:

\[
0 \longrightarrow 2^n \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2^n \mathbb{Z} \longrightarrow 0,
\]

equipped with standard inclusion homomorphisms on the submodules
\(2^n \mathbb{Z}\), identity transitions on the constant tower
\(\mathbb{Z}\), and modular reductions on the residue rings
\(\mathbb{Z}/2^n \mathbb{Z}\).

Evaluating the projective limits: 1.
\(\varprojlim 2^n \mathbb{Z} = \bigcap_{n \ge 1} 2^n \mathbb{Z} = \{0\}\).
2. The constant tower \(\{\mathbb{Z}, \operatorname{id}\}\) satisfies
the Mittag--Leffler condition (its transition images are identically
\(\mathbb{Z}\)), hence \(\varprojlim \mathbb{Z} = \mathbb{Z}\) and
\(R^1 \varprojlim \mathbb{Z} = 0\). 3.
\(\varprojlim \mathbb{Z}/2^n \mathbb{Z} = \mathbb{Z}_2\) (the ring of
\(2\)-adic integers).

Substituting these evaluations into the six-term derived limit exact
sequence yields:

\[
0 \longrightarrow 0 \longrightarrow \mathbb{Z} \xrightarrow{\;\eta\;} \mathbb{Z}_2 \xrightarrow{\;\delta\;} R^1 \varprojlim (2^n \mathbb{Z}) \longrightarrow 0.
\]

Consequently, as abelian groups:

\[
R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}.
\]

The connecting homomorphism
\(\delta: \mathbb{Z}_2 \to R^1 \varprojlim (2^n \mathbb{Z})\) is the
canonical quotient projection modulo the embedded integers
\(\eta(\mathbb{Z})\).

In our arithmetic system, the unique \(2\)-adic solution
\(x_\infty = -1/3 \in \mathbb{Z}_2\) does not lie in the image of
\(\mathbb{Z}\). Therefore:

\[
\delta(x_\infty) = [-1/3] \neq 0 \in R^1 \varprojlim (2^n \mathbb{Z}).
\]

Thus, the completion residual \(\hat{r} \notin \operatorname{im}(\eta)\)
and the non-vanishing derived limit lifting obstruction
\(\delta(x_\infty) \neq 0\) coincide on the paper's primary system.

At the level of finite representatives, the chosen stage solutions
\((x_n)_{n \ge 1}\) satisfy the step discrepancies: \[
x_n - x_{n+1} = (-2)^n \in 2^n \mathbb{Z}.
\] If these step discrepancies were trivialized by compatible kernel
corrections \(k_n \in 2^n \mathbb{Z}\), the corrected sequence
\(x_n' = x_n - k_n\) would stabilize to a single integer
\(x \in \mathbb{Z}\) satisfying \(3x + 1 \equiv 0 \pmod{2^n}\) for all
\(n \ge 1\), which is ruled out by Theorem 4.1.

\emph{Note on quotient topology:} The isomorphism
\(R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}\) is
an algebraic group isomorphism. Because \(\mathbb{Z}\) is dense in
\(\mathbb{Z}_2\) under the \(2\)-adic metric, the quotient does not
carry a Hausdorff metric; non-zero cosets admit representatives
arbitrarily close to \(0\) in metric distance. This separation
reinforces Criterion 5.1: finite-stage or metric proximity cannot
substitute for exact reflection descent into the original operational
carrier.

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Carroll, J. H. \emph{Local Green, Global Red I: Evaluated Path Kernels
  for Composed Agent Reliability.} Zenodo preprint, 2026. DOI:
  \url{https://doi.org/10.5281/zenodo.22881911}.
\item
  Carroll, J. H. \emph{Local Green, Global Red II: Organizational
  Evaluator Gluing.} Zenodo preprint, 2026. DOI:
  \url{https://doi.org/10.5281/zenodo.22882042}.
\item
  Carroll, J. H. \emph{Local Green, Global Red III: A finite evaluator
  overlay across six system roles.} Zenodo preprint, 2026.
\item
  Carroll, J. H. \emph{Local Green, Global Red V: Linear Observation
  Blind Spots and Kernel Intersections.} Zenodo preprint, 2026.
\item
  Carroll, J. H. \emph{Local Green, Global Red VI: Nonlinear Aggregation
  and Adjoint Probing.} Zenodo preprint, 2026.
\item
  The Stacks Project Authors. \emph{Tag 086J: Inverse limits of finite
  nonempty sets.} \url{https://stacks.math.columbia.edu/tag/086J}.
\item
  The Stacks Project Authors. \emph{Tag 07KV: Derived inverse limits and
  the Mittag--Leffler condition.}
  \url{https://stacks.math.columbia.edu/tag/07KV}.
\item
  The Stacks Project Authors. \emph{Tag 0597: Mittag--Leffler systems of
  sets.} \url{https://stacks.math.columbia.edu/tag/0597}.
\item
  Koblitz, N. \emph{p-adic Numbers, p-adic Analysis, and
  Zeta-Functions.} Graduate Texts in Mathematics, vol.~58, Springer,
  1984.
\item
  Weibel, C. A. \emph{An Introduction to Homological Algebra.} Cambridge
  Studies in Advanced Mathematics, vol.~38, Cambridge University Press,
  1994.
\end{enumerate}

\end{document}

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative_change_log.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative_change_log.md`
- sha256: `e5289b6751b2d53f8bb499de54feb0f5a501082506df40b75401b67c0533df9c`
- words: 399

```markdown
# Change Log — LGGR IV (Finite Presentations and Completion-Relative Obstruction)

paper: `lggr_iv_finite_presentations_completion_relative.md`  
series: `001_finite_obstruction_calculus/012_local_green_global_red_foundational_series`  

| Date | Version | Summary of Changes | Author |
|------|---------|--------------------|--------|
| 2026-10-15 | 0.1.1 | Synchronized release metadata, date (2026-10-15), version (0.1.1), series references, and natural mathematical prose across manuscript, TeX, PDF, and release archive. | Jeremy H. Carroll |
| 2026-10-09 | v0.1.0 | The heading of the 2-adic existence argument is a classical record, not a proposition of this deposit. The proof stays visible. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | M6, the 2-adic completion solution, is a non-claim of this deposit. The prose argument stays visible. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | Narrowed M2 to the finite-chain thread (`LggrIV.finite_chain_limit_nonempty`, `test_finite_chain_thread`) and M8 to the finite overlap identity (`LggrIV.overlap_dual_residual`, `test_overlap_certificate`). Stacks Tag 086J and Stacks Tag 07KV stay citations. Version unchanged. No new DOI. | local repair |
| 2026-10-09 | v0.1.0 | Narrowed the mechanized moving-witness statement to a finite complete state list with one default output (`LggrIV.finite_notFinDesc_iff_collisions`, `descent_collision_iff`). The arbitrary non-enumerated carrier is not a Lean theorem. Version unchanged. No new DOI. | local repair |
| 2026-09-21 | v0.1.0 | Referee repair pass for initial Zenodo preprint release: separated thread existence from original-carrier descent across abstract, nonclaims, and ledger; added explicit surjectivity assumption to Theorem 2.1; downgraded Lean mechanization mapping for M1, M7, and D3; synchronized Markdown, TeX, and PDF builds, fixing formula formatting; excluded release ZIP from checksum manifests to prevent circular hash self-reference; added formal bibliographic citations for LGGR I–III with forthcoming notes for V–VI. | Jeremy H. Carroll |
| 2026-09-18 | v1.0.0 | Complete rebuild around standalone mathematical core: finite descent moving-witness criterion; finite fiber coherence (Stacks Tag 086J); explicit $3x+1 \equiv 0 \pmod{2^n}$ 2-adic counterexample (Local Green, Integral Red, Completion Green); reflection descent criterion; and corrected Mittag–Leffler vanishing theorem ($R^1\varprojlim A_n = 0$, Stacks Tag 07KV) in Appendix. Removed all internal synthesis routing, PR/PL identifiers, and house jargon. | Jeremy H. Carroll |
| 2026-09-13 | v0.1.3 | Removed prefix formatting from folders and filenames. | research-librarian |
| 2026-07-25 | v0.1.2 | Claim-ID body index packaging. | research-librarian |
| 2026-07-24 | v0.1.1 | Derived limit conditional; CR-LGGR definition. | research-librarian |
| 2026-07-24 | v0.1.0 | Initial pre-print draft and claim ledger. | research-librarian |

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative_claim_ledger.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative_claim_ledger.md`
- sha256: `1d42121f9b9cd1754adcb3742f5d4d2f8df35d5101f671f6d994f79836a13c07`
- words: 953

```markdown
---
paper: "Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction"
version: "0.1.1"
date: "2026-10-15"
---

# Claim Ledger — LGGR IV

This ledger separates mathematical statements, definitions, implementation contracts, and interpretation. The structured `Mechanization` column identifies which rows have Lean 4 formalization support. A Lean theorem supports only the statement in its row; it does not mechanize organizational or physical readings.

| ID | Statement | Type | Mechanization | Lean evidence | Python evidence | Status |
| --- | --- | --- | --- | --- | --- | --- |
| M1 | Moving-witness collision criterion on a finite complete state list: with one default output value extending each stage map off its image, $\neg\operatorname{FinDesc}(D)$ if and only if every stage has a colliding pair. An arbitrary non-enumerated carrier is not a separate Lean theorem. | theorem | LEAN | `LggrIV.finite_notFinDesc_iff_collisions` | `test_finite_descent_moving_witnesses` | checked |
| M2 | Finite-chain thread: one element of the last stage, pulled back along a finite list of transition maps, yields a nonempty compatible thread whose last entry is that element. Finiteness of the fibers is not used. The cofiltered nonemptiness statement is cited from Stacks Tag 086J and is outside this row. | theorem | LEAN | `LggrIV.finite_chain_limit_nonempty` | `test_finite_chain_thread` | checked |
| M3 | Explicit finite-stage solution: For $x_n = -\sum_{k=0}^{n-1} (-2)^k$, the identity $3x_n + 1 = (-2)^n$ holds for all $n \ge 1$; in particular $2^n \mid (3x_n + 1)$ (Local Green). | theorem | LEAN | `LggrIV.finite_stage_identity`, `LggrIV.finite_stage_divisibility` | `test_finite_stage_identity_and_divisibility` | checked |
| M4 | Sequence compatibility: $x_{n+1} - x_n = -(-2)^n$, so $x_{n+1} \equiv x_n \pmod{2^n}$, forming a compatible thread in $\varprojlim \mathbb{Z}/2^n\mathbb{Z}$. | theorem | LEAN | `LggrIV.thread_compatibility` | `test_stage_compatibility` | checked |
| M5 | Absence of integral global lift: There exists no integer $x \in \mathbb{Z}$ satisfying $2^n \mid (3x+1)$ for all $n \ge 1$ (Global Red in original carrier). | theorem | LEAN | `LggrIV.no_integral_global_solution` | `test_integral_global_red` | checked |
| M6 | Completion solution and convergence: In $\mathbb{Z}_2$, $3$ is a unit and $3x+1=0$ has unique solution $x_\infty = -1/3 \in \mathbb{Z}_2$; the thread $(x_n \bmod 2^n)$ converges $2$-adically to $x_\infty$ (Completion Green). | classical theorem | PROSE / MATH | Standard 2-adic analysis (Koblitz). Classical result, reproduced in prose, not mechanized here. | `test_p_adic_valuation_and_distance` | checked |
| M7 | Reflection descent criterion: For completed solution $\hat{r} \in R_{\widehat{X}}$, $\hat{r}$ descends to original carrier iff $\hat{r} \in \operatorname{im}(\eta)$. Primitive residual is $\hat{r} \notin \operatorname{im}(\eta)$. | theorem | MECHANIZED DEFINITION | `LggrIV.reflection_descent_criterion` (definition unfolding via `rfl`) | `test_reflection_descent_classification` | checked |
| M8 | Finite probability-simplex overlap identity: for a finite carrier $U$ and finite nonempty list of nonempty subsets $T_1, \dots, T_B \subseteq U$, with $B$ the family count and $k^* = \max_{u \in U} \#\{b : u \in T_b\}$, the primal defect on $\Delta(U)$ is $J = 2(B - k^*)$. That defect equals the exact rational dual lower bound $\mu - \sum \alpha_i$, where $\mu = B - 2k^*$ and each $\alpha_i = -1$ when $k^* < B$, and both are $0$ when $k^*=B$. A nonempty list with $k^*=B$ has an element common to every family. Stacks Tag 07KV is a citation and is outside this row. | theorem | LEAN | `LggrIV.overlap_dual_residual` | `test_overlap_certificate` | checked |
| D1 | Finite descent definition: $\operatorname{FinDesc}(D) :\iff \exists i \in I, \exists d_i: X_i \to Y, D = d_i \circ \pi_i$. | definition | LEAN | `LggrIV.FinDesc` | `lggr_iv_core.try_stage_factor` | implemented |
| D2 | Cofiltered inverse system, compatible thread, and projective limit definitions. | definition | PROSE | Standard category theory | `lggr_iv_core.CompatibleThread` | implemented |
| D3 | Completed repair set $R_{\widehat{X}}$, canonical reflection embedding $\eta: X \hookrightarrow \widehat{X}$, and completion residual $\hat{r} \notin \operatorname{im}(\eta)$. | definition | LEAN | `LggrIV.ReflectionDescent` | `lggr_iv_core.classify_witness` | implemented |
| D4 | Mittag–Leffler condition for inverse systems of abelian groups. | definition | PROSE | Stacks Tag 07KV | not duplicated in Python | definition |
| P1 | Principle of No Completion Laundering: Local-stage solvability or completion solvability does not establish original-carrier solvability. | operational rule | PROSE | none | none | binding |
| S1 | Diagnostic geometry fence: The arithmetic example is diagnostic mathematics of projective limits; it does not model physical spacetime quantization or quantum emergence. | scope fence | PROSE | none | none | binding |
| S2 | Representation limit fence: Moving-witness collisions under $\neg\operatorname{FinDesc}(D)$ reflect finite stage lossiness, not an ontological defect. | scope fence | PROSE | none | none | binding |
| S3 | No continuum extrapolation fence: Passing a countable tower of finite tests provides evidence only for those tests, not continuous limits. | scope fence | PROSE | none | none | binding |

## Formal Scope

The Lean formalization in `lean4/core.lean` mechanizes the core arithmetic claims M3, M4, M5, the structural definition D1, the reflection descent definition D3 and its unfolding M7, the finite complete-list form of M1 (`finite_notFinDesc_iff_collisions`), the finite-chain thread M2 (`finite_chain_limit_nonempty`), and the finite overlap identity M8 (`overlap_dual_residual`). `stage_collision_witness` establishes that a collision blocks factorization on an arbitrary carrier, and `not_FinDesc_iff` is the factorization form of descent failure. The arbitrary non-enumerated carrier is not a separate Lean theorem. Stacks Tag 086J and Stacks Tag 07KV remain citations. The axiom census (`lean4/check_axioms.lean`) verifies that dependencies remain strictly within standard kernel axioms (`Quot.sound`, `propext`), with zero `sorry` or `admit`.

## Interpretation Scope

The arithmetic model over $\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ and its completion $\mathbb{Z}_2$ is a deterministic diagnostic tool demonstrating the mathematical decoupling of finite-stage solvability from original-carrier solvability. It does not license claims regarding physical quantum mechanics, spacetime ontology, or continuous evaluation systems.

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/MANIFEST.sha256`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/MANIFEST.sha256`
- sha256: `cdbab4e23e1a8e2d777a3e2c40d136859afd07c8e2b09cc79aeafa94f62f2288`
- words: 76

```text
9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411  LICENSE
79c97d3f4f3dd21bad63790f0e37992127d9c149ffe793243f61340f3a7c5553  LICENSE-CODE
698f849ab90b8d9d0f6d5fc67e0e4b1c3ba59919eaaa29c2aad359d884536607  README.md
212e2daf3fce6ef945dc885cea86ff6259f37d92b1c46623cd3b2202a4b33748  code/generate_figures.py
0932bc2016163cb377aa2966e7649e350ce3d633f10f993a49ca0c910681feb0  code/lggr_iv_core.py
d42386b699e100ff8f2497a9e4037bde248340a3b4b8ed99750998bcdcd1b327  code/tests/test_derived_limits.py
012eeb55306f805cc80d543575698f1a2ecdfc6568b0a55b75154aa8fa6948cc  code/tests/test_figures.py
83024c54011d9d9e7a9eab95d794cdb86f8a3f2a5bd794832ac59c7ac4c38830  code/tests/test_finite_chain_and_overlap.py
a85a62e9fe98d370e889fcc6c3bb78a8febd0d04fce9a6eedcd9120e23d07e5b  code/tests/test_lggr_iv_core.py
15094c027b0b1105c0df41ba267adf7d0adeb328b09ec905ef2b59be5e0200fa  code/tests/test_notebook.py
4c9228dc14e5ab2f10dbd591a1c178751593263a0c2762d719f3075cf90e51cb  code/tests/test_rational_duality.py
d8cd71b3a4a71e17978c1987b7f9793c41e662d0c6bc1addce65d4edeb130066  docs/descriptions.md
1de76e75963eade16b8e708fb8ff43490b637397af577703a192d24303a017a8  docs/keywords.md
d4d833e5cd1dac72ac5b7c18eed94145b4a9568a7c4bd6c855d375117d7c5152  docs/lean_claim_map.md
46970608c5eada2b18d53c715a2260f0bda4b89edd0b1a2a8a9cacfd7e8a7357  docs/nonclaims.md
507694ecd5305652f0e817b8d338c44335ea5ecc6737e875071a459642125592  docs/quick_start.md
96b0ca0ea9f89ddee6295dd7221b129ef89c1fed2b57def6808a815ac4c24d52  docs/references.md
ec0f480f650a8ece14abd645513fd980a946eae508e8b0c8eea481014d92b710  jupyter_notebooks/001_finite_presentations.ipynb
225c485b17677c2d86854e49994b844743e207e77bc88b6c75fb1691d4f19861  lean4/axiom_report.txt
f9fdf41ad3a60bf47f572ff212a84afdfdd93a6bd29ba55f3277f9367f2ac7ef  lean4/check_axioms.lean
64e83ba478cfcb283e9c5195da26af4b346a95f562f7a2f5bce5355a8d406f7e  lean4/core.lean
2ee34b8d6bcc212ebb26df22fc7505470c13fcfbc0c072008e442e93e242da60  lean4/lake-manifest.json
297768e3f015d23a3b1998675f073cbc0bb656717f1b99d1811066d0d8a29ec1  lean4/lakefile.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean4/lean-toolchain
969c464fc11a0a25eaf3187acfbcf4e7b7ace9828eb0b8824bd9ca937c90c85d  lggr_iv_finite_presentations_completion_relative.md
630719793334ca7758316e32f9ce74e4b1d6a481b881ae9803f86492b15ca06b  lggr_iv_finite_presentations_completion_relative.pdf
3b115134d0e5adb8cb4a897167a41e9b8d1076291f0ec6baf58d239f650d457a  lggr_iv_finite_presentations_completion_relative.tex
e5289b6751b2d53f8bb499de54feb0f5a501082506df40b75401b67c0533df9c  lggr_iv_finite_presentations_completion_relative_change_log.md
1d42121f9b9cd1754adcb3742f5d4d2f8df35d5101f671f6d994f79836a13c07  lggr_iv_finite_presentations_completion_relative_claim_ledger.md
7ca6d292d2d9d3a830d821aa3d3083784d7e6f7013776d40681a50d80feca688  public_export/figure_1_refinement_tower_and_completion.pdf
b80affb7958fc4f9850c2caea78f403c716b7a3b127cf0d321e4fc96a0aa971c  public_export/figure_1_refinement_tower_and_completion.png
d8eddbe1b94f14670d7ef13407efe3afe9fe8274de192db8cfcbdf0c6fee9b93  pyproject.toml
128a60436d70c7758040273afa59170717869e9d5d5b223368205c18468e52f6  scripts/build_deposit_zip.py
01ee484e4fbb115ff7e28483ab1d512535232b5d2e758cc7412617bc0fb3135d  scripts/build_paper_artifacts.py
e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd  scripts/obstruction-preamble.tex
2a8b0568d4dcffd15130fb45d7f08a7732ac7cf94ba668f8f94760be3a4808f9  scripts/regen_sha256sums.py
d3a3b66004295d86ef01382f3bf69548cdc2f5a21e7021025ba85e52d35c3398  verify_deposit.py
8e159ff6bb8d9c9d59a9ca1b4385150b49d4966cfb6a79ab06387574e5f0e68b  zenodo_metadata.json

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/pyproject.toml`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/pyproject.toml`
- sha256: `d8eddbe1b94f14670d7ef13407efe3afe9fe8274de192db8cfcbdf0c6fee9b93`
- words: 83

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "lggr-iv-finite-presentations"
version = "0.1.1"
description = "Finite-Stage Solvability and Completion-Relative Obstruction"
readme = "README.md"
requires-python = ">=3.10"
license = "Apache-2.0"
authors = [
    { name = "Jeremy H. Carroll" }
]
keywords = [
    "finite-presentations",
    "inverse-limits",
    "adic-completion",
    "obstruction-calculus",
    "formal-verification",
    "lean4",
    "reproducible-research"
]
dependencies = [
    "numpy>=1.24.0",
    "matplotlib>=3.7.0"
]

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
    "pytest-xdist>=3.6.0"
]

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["lggr_iv_core", "generate_figures"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/README.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/README.md`
- sha256: `698f849ab90b8d9d0f6d5fc67e0e4b1c3ba59919eaaa29c2aad359d884536607`
- words: 521

```markdown
# Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction

**Author:** Jeremy H. Carroll  
**Date:** 2026-10-15  
**Version:** 0.1.1  
**DOI:** Not assigned  

Evaluator agreements across finite stages of an inverse system need not imply the existence of a solution in the original carrier. On a finite chain, one element of the last stage pulls back along the transition maps to a nonempty compatible thread. The general statement that a cofiltered inverse limit of nonempty finite sets is nonempty is cited from Stacks Tag 086J. Thread existence does not imply realization by an element of the original carrier: in an explicit $2$-adic arithmetic family, the congruence $3x+1 \equiv 0 \pmod{2^n}$ admits an exact solution $x_n = -\sum_{k=0}^{n-1}(-2)^k$ at every stage $n$ and forms a compatible thread, yet no integer satisfies all stages simultaneously because $2^n \mid 3x+1$ for all $n \ge 1$ forces $x = -1/3 \notin \mathbb{Z}$. The unique solution lives in the completion $\mathbb{Z}_2$. We formulate a general reflection image criterion: completed solutions descend to original-carrier solutions if and only if they belong to the image of the canonical reflection map $\eta$. For a finite list of families, the overlap defect $2(B-k^*)$ equals the dual value used by the rational certificate, and it vanishes when a common element exists. The general statement that the Mittag–Leffler condition implies $R^1 \varprojlim A_n = 0$ is cited from Stacks Tag 07KV.

## Core Structure

``​`text
├── code/
│   ├── lggr_iv_core.py                  # Exact integer/rational arithmetic, reflection classification
│   ├── generate_figures.py              # Figure 1 publication generator
│   └── tests/
│       ├── test_finite_chain_and_overlap.py  # Finite-chain thread (M2) and overlap identity (M8)
│       ├── test_lggr_iv_core.py         # Unit tests covering M1-M7
│       ├── test_derived_limits.py       # Non-abelian derived limits & ML obstruction tests (M8)
│       ├── test_rational_duality.py     # Exact rational LP/SDP duality certifier on Q[G] (M8)
│       └── test_notebook.py             # Headless notebook execution test
├── docs/
│   ├── descriptions.md                  # Public release descriptions
│   ├── keywords.md                      # Keyword taxonomy
│   ├── lean_claim_map.md                # Mechanized declaration mapping
│   ├── nonclaims.md                     # Claim hygiene fences
│   ├── quick_start.md                   # Reproduction instructions
│   └── references.md                    # Primary bibliographic sources
├── jupyter_notebooks/
│   └── 001_finite_presentations.ipynb
├── lean4/
│   ├── core.lean                        # Pure Lean 4 proofs of M1, the finite-chain M2, M3, M4, M5, M7, and the overlap M8
│   ├── check_axioms.lean                # Axiom census (#print axioms)
│   ├── lakefile.lean                    # Package configuration
│   ├── lean-toolchain                   # Toolchain pin (v4.33.1)
│   └── axiom_report.txt                 # Recorded axiom dependencies
├── public_export/
│   ├── figure_1_refinement_tower_and_completion.png
│   └── figure_1_refinement_tower_and_completion.pdf
├── scripts/
│   ├── build_deposit_zip.py             # Builds publishable release zip from pinned manifest
│   ├── build_paper_artifacts.py         # Builds TeX, PDF, and axiom report
│   ├── obstruction-preamble.tex         # Canonical LaTeX preamble
│   └── regen_sha256sums.py              # Checksum manifest generator
├── lggr_iv_finite_presentations_completion_relative.md
├── lggr_iv_finite_presentations_completion_relative.tex
├── lggr_iv_finite_presentations_completion_relative.pdf
├── lggr_iv_finite_presentations_completion_relative_claim_ledger.md
├── lggr_iv_finite_presentations_completion_relative_change_log.md
├── pyproject.toml
├── verify_deposit.py                    # Independent deposit verification harness
├── LICENSE                              # CC BY 4.0
└── LICENSE-CODE                         # Apache-2.0
``​`

## Quick Reproduction

1. **Run Python tests:**

   ``​`bash
   python -m pytest -n 8 code/tests --cov=lggr_iv_core --cov-branch --cov-report=term-missing
   ``​`

2. **Verify Lean formalization:**

   ``​`bash
   cd lean4
   lake build
   lake env lean check_axioms.lean
   cd ..
   ``​`

3. **Verify Deposit:**

   ``​`bash
   python verify_deposit.py --lean
   ``​`

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/SHA256SUMS`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/SHA256SUMS`
- sha256: `afd93c3c27be3052acdc54da1c56b143015fe272d7532531f33b55aadf75f10a`
- words: 78

```text
9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411  LICENSE
79c97d3f4f3dd21bad63790f0e37992127d9c149ffe793243f61340f3a7c5553  LICENSE-CODE
cdbab4e23e1a8e2d777a3e2c40d136859afd07c8e2b09cc79aeafa94f62f2288  MANIFEST.sha256
698f849ab90b8d9d0f6d5fc67e0e4b1c3ba59919eaaa29c2aad359d884536607  README.md
212e2daf3fce6ef945dc885cea86ff6259f37d92b1c46623cd3b2202a4b33748  code/generate_figures.py
0932bc2016163cb377aa2966e7649e350ce3d633f10f993a49ca0c910681feb0  code/lggr_iv_core.py
d42386b699e100ff8f2497a9e4037bde248340a3b4b8ed99750998bcdcd1b327  code/tests/test_derived_limits.py
012eeb55306f805cc80d543575698f1a2ecdfc6568b0a55b75154aa8fa6948cc  code/tests/test_figures.py
83024c54011d9d9e7a9eab95d794cdb86f8a3f2a5bd794832ac59c7ac4c38830  code/tests/test_finite_chain_and_overlap.py
a85a62e9fe98d370e889fcc6c3bb78a8febd0d04fce9a6eedcd9120e23d07e5b  code/tests/test_lggr_iv_core.py
15094c027b0b1105c0df41ba267adf7d0adeb328b09ec905ef2b59be5e0200fa  code/tests/test_notebook.py
4c9228dc14e5ab2f10dbd591a1c178751593263a0c2762d719f3075cf90e51cb  code/tests/test_rational_duality.py
d8cd71b3a4a71e17978c1987b7f9793c41e662d0c6bc1addce65d4edeb130066  docs/descriptions.md
1de76e75963eade16b8e708fb8ff43490b637397af577703a192d24303a017a8  docs/keywords.md
d4d833e5cd1dac72ac5b7c18eed94145b4a9568a7c4bd6c855d375117d7c5152  docs/lean_claim_map.md
46970608c5eada2b18d53c715a2260f0bda4b89edd0b1a2a8a9cacfd7e8a7357  docs/nonclaims.md
507694ecd5305652f0e817b8d338c44335ea5ecc6737e875071a459642125592  docs/quick_start.md
96b0ca0ea9f89ddee6295dd7221b129ef89c1fed2b57def6808a815ac4c24d52  docs/references.md
ec0f480f650a8ece14abd645513fd980a946eae508e8b0c8eea481014d92b710  jupyter_notebooks/001_finite_presentations.ipynb
225c485b17677c2d86854e49994b844743e207e77bc88b6c75fb1691d4f19861  lean4/axiom_report.txt
f9fdf41ad3a60bf47f572ff212a84afdfdd93a6bd29ba55f3277f9367f2ac7ef  lean4/check_axioms.lean
64e83ba478cfcb283e9c5195da26af4b346a95f562f7a2f5bce5355a8d406f7e  lean4/core.lean
2ee34b8d6bcc212ebb26df22fc7505470c13fcfbc0c072008e442e93e242da60  lean4/lake-manifest.json
297768e3f015d23a3b1998675f073cbc0bb656717f1b99d1811066d0d8a29ec1  lean4/lakefile.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean4/lean-toolchain
969c464fc11a0a25eaf3187acfbcf4e7b7ace9828eb0b8824bd9ca937c90c85d  lggr_iv_finite_presentations_completion_relative.md
630719793334ca7758316e32f9ce74e4b1d6a481b881ae9803f86492b15ca06b  lggr_iv_finite_presentations_completion_relative.pdf
3b115134d0e5adb8cb4a897167a41e9b8d1076291f0ec6baf58d239f650d457a  lggr_iv_finite_presentations_completion_relative.tex
e5289b6751b2d53f8bb499de54feb0f5a501082506df40b75401b67c0533df9c  lggr_iv_finite_presentations_completion_relative_change_log.md
1d42121f9b9cd1754adcb3742f5d4d2f8df35d5101f671f6d994f79836a13c07  lggr_iv_finite_presentations_completion_relative_claim_ledger.md
7ca6d292d2d9d3a830d821aa3d3083784d7e6f7013776d40681a50d80feca688  public_export/figure_1_refinement_tower_and_completion.pdf
b80affb7958fc4f9850c2caea78f403c716b7a3b127cf0d321e4fc96a0aa971c  public_export/figure_1_refinement_tower_and_completion.png
d8eddbe1b94f14670d7ef13407efe3afe9fe8274de192db8cfcbdf0c6fee9b93  pyproject.toml
128a60436d70c7758040273afa59170717869e9d5d5b223368205c18468e52f6  scripts/build_deposit_zip.py
01ee484e4fbb115ff7e28483ab1d512535232b5d2e758cc7412617bc0fb3135d  scripts/build_paper_artifacts.py
e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd  scripts/obstruction-preamble.tex
2a8b0568d4dcffd15130fb45d7f08a7732ac7cf94ba668f8f94760be3a4808f9  scripts/regen_sha256sums.py
d3a3b66004295d86ef01382f3bf69548cdc2f5a21e7021025ba85e52d35c3398  verify_deposit.py
8e159ff6bb8d9c9d59a9ca1b4385150b49d4966cfb6a79ab06387574e5f0e68b  zenodo_metadata.json

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/zenodo_metadata.json`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/zenodo_metadata.json`
- sha256: `8e159ff6bb8d9c9d59a9ca1b4385150b49d4966cfb6a79ab06387574e5f0e68b`
- words: 250

```json
{
  "title": "Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction",
  "upload_type": "publication",
  "publication_type": "preprint",
  "description": "Local Green, Global Red IV is an expository technical preprint examining the distinction among solvability at every finite stage, existence of a compatible inverse-limit thread, and realization of that thread by an element of the original carrier. Its central arithmetic example considers the congruences 3x+1≡0(mod 2^n). Explicit finite-stage solutions form a compatible thread converging to the unique solution -1/3 in the 2-adic integers, while no ordinary integer satisfies every stage simultaneously. The paper develops finite-descent and reflection-image criteria, reviews the nonemptiness theorem for inverse limits of finite nonempty sets, and summarizes the R¹ lim← lifting obstruction for countable towers of abelian groups together with its vanishing under the Mittag–Leffler condition. Companion materials include Python tests, a Jupyter notebook, reproducible figures, and Lean 4 proofs of the arithmetic core. The work is intended as a mathematical foundation for staged evaluation and governance architectures; completion-level solvability is not treated as evidence of validity in the original operational carrier.",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "access_right": "open",
  "license": "cc-by-4.0",
  "keywords": [
    "inverse systems",
    "inverse limits",
    "finite-stage solvability",
    "original-carrier obstruction",
    "completion descent",
    "2-adic integers",
    "p-adic completion",
    "Mittag-Leffler condition",
    "derived inverse limits",
    "formal verification",
    "Lean 4",
    "reproducible research"
  ],
  "publication_date": "2026-10-15",
  "version": "0.1.1",
  "language": "eng",
  "notes": "Zenodo preprint deposit. Manuscript text is CC-BY-4.0; companion code and Lean 4 sources are Apache-2.0.",
  "related_identifiers": [
    {
      "identifier": "https://github.com/dbccpage/the_symbol_game/tree/main/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_iv_finite_presentations_completion_relative",
      "relation": "isDerivedFrom",
      "resource_type": "software",
      "scheme": "url"
    }
  ]
}

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/descriptions.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/descriptions.md`
- sha256: `d8cd71b3a4a71e17978c1987b7f9793c41e662d0c6bc1addce65d4edeb130066`
- words: 918

```markdown
# Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction (LGGR IV)

Subtitle: Finite Presentations, Projective Limits, and Original-Carrier Lifting Failures

## Abstract

Local Green, Global Red IV is an expository technical preprint examining the distinction among solvability at every finite stage, existence of a compatible inverse-limit thread, and realization of that thread by an element of the original carrier. Its central arithmetic example considers the congruences 3x + 1 ≡ 0 (mod 2^n). Explicit finite-stage solutions form a compatible thread converging to the unique solution -1/3 in the 2-adic integers, while no ordinary integer satisfies every stage simultaneously. The paper develops finite-descent and reflection-image criteria, reviews the nonemptiness theorem for inverse limits of finite nonempty sets, and summarizes the R¹ lim← lifting obstruction for countable towers of abelian groups together with its vanishing under the Mittag–Leffler condition. Companion materials include Python tests, a Jupyter notebook, reproducible figures, and Lean 4 proofs of the arithmetic core. The work is intended as a mathematical foundation for staged evaluation and governance architectures; completion-level solvability is not treated as evidence of validity in the original operational carrier.

## Why This Matters

Systems engineering, formal verification, and multi-stage evaluation pipelines frequently assume that passing all finite approximation stages or boundary tests ensures the existence of a global solution in the intended execution environment. This monograph formalizes the boundary where this heuristic fails. By providing exact arithmetic counterexamples and categorical criteria, it establishes that local stage green verdicts and completion green solutions cannot be laundered into original-carrier validity without explicit reflection descent certification.

## Core Theorems

- Theorem LGGR4-M1 (Moving-Witness Collision Criterion): Under surjective observation maps, a defect predicate D fails to have finite descent if and only if at every finite stage there exist distinct elements sharing the same stage presentation but differing under D. Lean formalizes this equivalence for a finite complete state list with one default output (`LggrIV.finite_notFinDesc_iff_collisions`). An arbitrary non-enumerated carrier is not a separate Lean theorem.
- Theorem LGGR4-M2 (Finite-Chain Thread): One element of the last stage, pulled back along a finite list of transition maps, yields a nonempty compatible thread (`LggrIV.finite_chain_limit_nonempty`). The cofiltered nonemptiness statement remains the classical citation Stacks Tag 086J. It does not ensure descent to the original carrier.
- Theorem LGGR4-M3 (Explicit Finite-Stage Solution): For x_n = −∑_{k=0}^{n−1} (−2)^k, the identity 3x_n + 1 = (−2)^n holds for all n ≥ 1, yielding local divisibility 2^n | (3x_n + 1) at every stage (Local Green).
- Theorem LGGR4-M4 (Sequence Compatibility): The sequence satisfies x_{n+1} − x_n = −(−2)^n ≡ 0 (mod 2^n), forming a coherent thread in the projective limit.
- Theorem LGGR4-M5 (Absence of Integral Global Lift): There exists no integer x ∈ ℤ satisfying 2^n | (3x + 1) for all n ≥ 1 (Global Red in original carrier).
- LGGR4-M6 (Completion Solution and Metric Convergence) is cited from classical 2-adic analysis. In the 2-adic integers ℤ_2, 3 is a unit and 3x + 1 = 0 admits the unique solution x_∞ = −1/3; the compatible thread converges 2-adically with distance |x_n − (−1/3)|_2 = 2^{−n} (Completion Green).
- Theorem LGGR4-M7 (Reflection Descent Criterion): A completed solution descends to the original carrier if and only if it belongs to the image of the canonical reflection embedding η (formalized in Lean via definition unfolding `rfl`).
- Theorem LGGR4-M8 (Finite Overlap Identity): For a finite list of families, the primal defect is 0 when k* equals the family count and 2(B-k*) otherwise, and that value equals the dual μ − ∑α_i (`LggrIV.overlap_dual_residual`). A nonempty list with k*=B has a common element. Stacks Tag 07KV remains a citation.

## Formal Verification and Computational Artifacts

- Lean 4 Mechanization: Formalization of core arithmetic claims M3, M4, M5, reflection descent definition D3/M7, the finite complete-list moving-witness equivalence M1, the finite-chain thread M2, and the finite overlap identity M8 in `lean4/core.lean` under Lake v4.33.1. All proofs pass the kernel axiom audit (`lean4/check_axioms.lean`) restricted strictly to standard kernel axioms (`propext`, `Quot.sound`), with zero `sorry` or `admit` tokens. Stacks Tag 086J and Stacks Tag 07KV are citations.
- Python Reference Engine: Exact rational and integer arithmetic reference implementation in `code/lggr_iv_core.py`, backed by comprehensive pytest test suites in `code/tests/` achieving 100% line and branch coverage.
- Publication Figures: Vector figure generation in `code/generate_figures.py` rendering the refinement tower and 2-adic completion embedding in `public_export/figure_1_refinement_tower_and_completion.pdf`.
- Jupyter Companion Notebook: Headless-verified interactive walkthrough in `jupyter_notebooks/001_finite_presentations.ipynb` demonstrating thread construction, 2-adic metric convergence, and reflection descent classification.

## Scope Boundaries and Non-Claims

- Pure Mathematics Scope: The results establish mathematical and categorical boundaries for projective limits and completion descent. They do not claim physical spacetime discreteness or quantum mechanics emergence.
- No Completion Laundering: Solvability in a completion space or passing a countable tower of finite tests does not prove original-carrier existence.
- Non-Authority Invariant: Computational test passes and mechanical verification receipts document local consistency and do not mint unconditioned authority certificates.

## Reproduction

1. Environment Setup: Ensure Python 3.10+ and Lean 4 toolchain v4.33.1 are installed.
2. Run Test Suite: `python -m pytest -n 8 code/tests --cov=lggr_iv_core --cov=generate_figures --cov-branch`
3. Verify Lean Proofs: `cd lean4 && lake build && lake env lean check_axioms.lean && cd ..`
4. Compile Manuscript: `python scripts/build_paper_artifacts.py`
5. Verify Deposit Envelope: `python verify_deposit.py --lean`

## Related Identifiers & Citations

- Stacks Project: Tag 086J (Limits of finite sets) and Tag 07KV (Derived inverse limits and Mittag–Leffler).
- Series Predecessors: Local Green, Global Red I (Evaluated Path Kernels), II (Organizational Gluing), and III (A Finite Evaluator Overlay Across Six System Roles).

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/keywords.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/keywords.md`
- sha256: `1de76e75963eade16b8e708fb8ff43490b637397af577703a192d24303a017a8`
- words: 42

```markdown
# Keywords — LGGR IV

- inverse systems
- inverse limits
- finite-stage solvability
- original-carrier obstruction
- completion descent
- 2-adic integers
- p-adic completion
- Mittag-Leffler condition
- derived inverse limits
- formal verification
- Lean 4
- reproducible research

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/lean_claim_map.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/lean_claim_map.md`
- sha256: `d4d833e5cd1dac72ac5b7c18eed94145b4a9568a7c4bd6c855d375117d7c5152`
- words: 373

```markdown
# Lean Claim Map — LGGR IV

**Paper:** Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction  
**Version:** 0.1.1  
**Date:** 2026-10-15  
**Default build target:** `LGGR4`  
**Lean version:** `4.33.1`  
**Build result:** 4 jobs completed successfully  
**Axiom result:** 11 reports; 3 axiom-free; 1 uses only `{propext}`; 7 use only `{Quot.sound, propext}`  
**Source scan:** no `sorry` or `admit` token in any `lean4/*.lean` source  

## Declaration Ledger

| Ledger ID | Declaration | Source | Status | Description |
|---|---|---|---|---|
| `M1` | `LggrIV.finite_notFinDesc_iff_collisions` | `lean4/core.lean` | `MECHANIZED` | Finite complete state list: descent failure iff a collision at every stage, using one default output |
| `M1` | `LggrIV.not_FinDesc_iff` | `lean4/core.lean` | `MECHANIZED` | Failure of finite descent iff non-factorization at every stage |
| `M1` | `LggrIV.stage_collision_witness` | `lean4/core.lean` | `MECHANIZED` | A collision blocks stage factorization |
| `M2` | `LggrIV.finite_chain_limit_nonempty` | `lean4/core.lean` | `MECHANIZED` | Finite chain: one top element pulls back to a nonempty compatible thread |
| `M8` | `LggrIV.overlap_dual_residual` | `lean4/core.lean` | `MECHANIZED` | Finite overlap: primal defect equals the dual value, and $k^*=B$ yields a common element |
| `M3` | `LggrIV.finite_stage_identity` | `lean4/core.lean` | `MECHANIZED` | Exact arithmetic identity $3x_n + 1 = (-2)^n$ |
| `M3` | `LggrIV.neg_two_pow_eq` | `lean4/core.lean` | `MECHANIZED` | Representation $(-2)^n = 2^n \cdot (-1)^n$ |
| `M3` | `LggrIV.finite_stage_divisibility` | `lean4/core.lean` | `MECHANIZED` | Divisibility $2^n \mid (3x_n + 1)$ (Local Green) |
| `M4` | `LggrIV.thread_compatibility` | `lean4/core.lean` | `MECHANIZED` | Successive compatibility $2^n \mid (x_{n+1} - x_n)$ |
| `M5` | `LggrIV.no_integral_global_solution` | `lean4/core.lean` | `MECHANIZED` | Impossibility of integral global lift (Global Red) |
| `M7` | `LggrIV.reflection_descent_criterion` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Definition unfolding (via `rfl`): completed witness descends iff in $\operatorname{im}(\eta)$ |
| `D1` | `LggrIV.FinDesc` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Finite descent definition |
| `D3` | `LggrIV.ReflectionDescent` | `lean4/core.lean` | `MECHANIZED-DEFINITION` | Reflection descent definition |

## Axiom Censuses

From `lean4/axiom_report.txt`:

- `LggrIV.not_FinDesc_iff`: no axioms
- `LggrIV.stage_collision_witness`: no axioms
- `LggrIV.finite_notFinDesc_iff_collisions`: `[Quot.sound, propext]`
- `LggrIV.reflection_descent_criterion`: no axioms
- `LggrIV.finite_chain_limit_nonempty`: `[propext]`
- `LggrIV.overlap_dual_residual`: `[Quot.sound, propext]`
- `LggrIV.finite_stage_identity`: `[Quot.sound, propext]`
- `LggrIV.neg_two_pow_eq`: `[Quot.sound, propext]`
- `LggrIV.finite_stage_divisibility`: `[Quot.sound, propext]`
- `LggrIV.thread_compatibility`: `[Quot.sound, propext]`
- `LggrIV.no_integral_global_solution`: `[Quot.sound, propext]`

All declarations adhere strictly to the declared whitelist (`Quot.sound`, `propext`).

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/nonclaims.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/nonclaims.md`
- sha256: `46970608c5eada2b18d53c715a2260f0bda4b89edd0b1a2a8a9cacfd7e8a7357`
- words: 215

```markdown
# Non-Claims and Scope Boundaries — LGGR IV

To maintain strict claim hygiene, the results of this paper are bounded by the following explicit non-claims:

1. **Diagnostic Geometry, Not Physics or Spacetime**:
   The divergence between $\mathbb{Z}$ and its $2$-adic completion $\mathbb{Z}_2$ is a deterministic mathematical property of projective systems and metric completions. It does not model physical spacetime quantization, quantum foam, vacuum energy, or quantum measurement collapse.

2. **Thread Existence vs. Original-Carrier Descent**:
   The nonemptiness theorem for inverse systems of finite nonempty sets (Stacks Tag 086J) establishes that a coherent thread exists in the inverse limit (completion), precluding failure of thread existence. However, it does not ensure that the thread descends to an element of the original carrier $X$. In abelian towers, Mittag–Leffler kernel transitions (Stacks Tag 07KV) preclude lifting failure of compatible families ($R^1 \varprojlim A_n = 0$). Those two classical statements are citations. The proved rows of this deposit are the finite-chain thread and the finite overlap identity.

3. **Representation Limits vs. Reality**:
   Moving-witness collisions under $\neg\operatorname{FinDesc}(D)$ reflect the unavoidable lossiness of finite observation projections $\pi_i$, not an ontological defect in the underlying state space.

4. **No Continuous Extrapolation**:
   Verifying a countable tower of discrete congruence tests provides formal evidence only for those tests. It does not authorize unverified assertions regarding continuum dynamics.

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/quick_start.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/quick_start.md`
- sha256: `507694ecd5305652f0e817b8d338c44335ea5ecc6737e875071a459642125592`
- words: 219

```markdown
# Quick Start and Reproduction Guide — LGGR IV

**Date:** 2026-10-15  
**Version:** 0.1.1  

All commands should be executed from the package root.

## 1. Python Environment and Tests

Run the full test suite with parallel execution and branch coverage:

``​`bash
python -m pytest -n 8 code/tests --cov=lggr_iv_core --cov=generate_figures --cov-branch --cov-report=term-missing
``​`

The test suite covers:

- Exact finite-stage identity $3x_n + 1 = (-2)^n$ and local divisibility for $n = 1..50$;
- Transition compatibility $x_{n+1} \equiv x_n \pmod{2^n}$;
- Exhaustive integral failure search across range $[-1000, 1000]$;
- 2-adic valuation and metric distance convergence $|x_n - (-1/3)|_2 = 2^{-n}$;
- Reflection descent classification of completion witnesses;
- Moving-witness collision detection for non-finitary defects;
- Clean headless execution of the interactive companion notebook.

## 2. Publication Figures

Generate the publication figures in `public_export/`:

``​`bash
python code/generate_figures.py
``​`

Outputs:

- `public_export/figure_1_refinement_tower_and_completion.png`
- `public_export/figure_1_refinement_tower_and_completion.pdf`

## 3. Lean 4 Formalization

Verify the Lean 4 package and axiom census:

``​`bash
cd lean4
lake build
lake env lean check_axioms.lean
cd ..
``​`

Verify that no unapproved axioms or placeholder proof tokens exist:

``​`bash
git grep -E "\b(sorry|admit)\b" -- lean4
``​`

## 4. Manuscript Build

Rebuild the TeX and PDF artifacts from Markdown source using the shared obstruction preamble:

``​`bash
python scripts/build_paper_artifacts.py
``​`

## 5. Deposit Verification

Verify bit-level manifest consistency:

``​`bash
python verify_deposit.py --lean
``​`

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/references.md`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/docs/references.md`
- sha256: `96b0ca0ea9f89ddee6295dd7221b129ef89c1fed2b57def6808a815ac4c24d52`
- words: 195

```markdown
# References — LGGR IV

1. **Carroll, Jeremy H.** *Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability.*  
   Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22881911>.

2. **Carroll, Jeremy H.** *Local Green, Global Red II: Organizational Evaluator Gluing.*  
   Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22882042>.

3. **Carroll, Jeremy H.** *Local Green, Global Red III: A finite evaluator overlay across six system roles.*  
   Zenodo preprint, 2026.

4. **Carroll, Jeremy H.** *Local Green, Global Red V: Linear Observation Blind Spots and Kernel Intersections.*  
   Zenodo preprint, 2026.

5. **Carroll, Jeremy H.** *Local Green, Global Red VI: Nonlinear Aggregation and Adjoint Probing.*  
   Zenodo preprint, 2026.

6. **The Stacks Project Authors.** *Tag 086J: Inverse limits of finite nonempty sets.*  
   URL: <https://stacks.math.columbia.edu/tag/086J>

7. **The Stacks Project Authors.** *Tag 07KV: Derived inverse limits and the Mittag–Leffler condition.*  
   URL: <https://stacks.math.columbia.edu/tag/07KV>

8. **The Stacks Project Authors.** *Tag 0597: Mittag–Leffler systems of sets.*  
   URL: <https://stacks.math.columbia.edu/tag/0597>

9. **Koblitz, Neal.** *p-adic Numbers, p-adic Analysis, and Zeta-Functions.*  
   Graduate Texts in Mathematics, vol. 58, Springer-Verlag, New York, 1984.

10. **Weibel, Charles A.** *An Introduction to Homological Algebra.*  
    Cambridge Studies in Advanced Mathematics, vol. 38, Cambridge University Press, 1994.

11. **Bourbaki, Nicolas.** *General Topology: Chapters 1–4.*  
    Elements of Mathematics, Springer-Verlag, Berlin, 1989.


```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/jupyter_notebooks/001_finite_presentations.ipynb`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/jupyter_notebooks/001_finite_presentations.ipynb`
- sha256: `ec0f480f650a8ece14abd645513fd980a946eae508e8b0c8eea481014d92b710`
- words: 650

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "intro",
   "metadata": {},
   "source": [
    "# Local Green, Global Red IV: Finite-Stage Solvability and Completion-Relative Obstruction\n",
    "\n",
    "Interactive companion notebook illustrating:\n",
    "1. **Finite-Stage Solvability (Local Green):** The congruence $3x + 1 \\equiv 0 \\pmod{2^n}$ solves exactly at every finite stage $n \\ge 1$.\n",
    "2. **Stage Compatibility:** The partial sums $x_n = -\\sum_{k=0}^{n-1} (-2)^k$ satisfy $x_{n+1} \\equiv x_n \\pmod{2^n}$, defining a coherent thread in $\\varprojlim \\mathbb{Z}/2^n\\mathbb{Z}$.\n",
    "3. **Original-Carrier Failure (Global Red):** No integer in $\\mathbb{Z}$ satisfies all finite stages simultaneously.\n",
    "4. **Completion Solvability (Completion Green):** The thread converges $2$-adically to the unique root $x_\\infty = -1/3 \\in \\mathbb{Z}_2$.\n",
    "5. **Reflection Descent:** Completion green does not promote to original-carrier green."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "setup",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-21T22:07:30.725902Z",
     "iopub.status.busy": "2026-09-21T22:07:30.725593Z",
     "iopub.status.idle": "2026-09-21T22:07:30.742674Z",
     "shell.execute_reply": "2026-09-21T22:07:30.741302Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "from fractions import Fraction\n",
    "\n",
    "candidates = [Path.cwd(), *Path.cwd().parents]\n",
    "package_root = next(p for p in candidates if (p / \"code\" / \"lggr_iv_core.py\").is_file())\n",
    "sys.path.insert(0, str(package_root / \"code\"))\n",
    "\n",
    "from lggr_iv_core import (\n",
    "    WitnessClassification,\n",
    "    compute_x_n,\n",
    "    verify_finite_stage,\n",
    "    verify_compatibility,\n",
    "    get_residue_thread,\n",
    "    find_failing_stage_for_integer,\n",
    "    adic_distance_to_completion_solution,\n",
    "    classify_rational_witness,\n",
    ")\n",
    "\n",
    "print(f\"Loaded LGGR IV core apparatus from: {package_root}\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "section-1",
   "metadata": {},
   "source": [
    "## 1. Finite-Stage Solvability (Local Green)\n",
    "\n",
    "We evaluate the exact identity $3x_n + 1 = (-2)^n$ for the first 8 stages:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "finite-stages",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-21T22:07:30.745471Z",
     "iopub.status.busy": "2026-09-21T22:07:30.745144Z",
     "iopub.status.idle": "2026-09-21T22:07:30.750697Z",
     "shell.execute_reply": "2026-09-21T22:07:30.749942Z"
    }
   },
   "outputs": [],
   "source": [
    "print(f\"{'Stage n':<8} {'x_n':<12} {'3*x_n + 1':<14} {'(-2)^n':<12} {'Modulus':<10} {'Residue':<10} {'Green?'}\")\n",
    "print(\"-\" * 76)\n",
    "for n in range(1, 9):\n",
    "    rec = verify_finite_stage(n)\n",
    "    print(f\"{rec.stage:<8} {rec.x_n:<12} {rec.lhs:<14} {rec.rhs:<12} {rec.modulus:<10} {rec.residue:<10} {rec.is_locally_green}\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "section-2",
   "metadata": {},
   "source": [
    "## 2. Transition Compatibility Across Stages\n",
    "\n",
    "We verify that $x_{n+1} \\equiv x_n \\pmod{2^n}$ for successive stages:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "compatibility",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-21T22:07:30.752656Z",
     "iopub.status.busy": "2026-09-21T22:07:30.752411Z",
     "iopub.status.idle": "2026-09-21T22:07:30.758421Z",
     "shell.execute_reply": "2026-09-21T22:07:30.757185Z"
    }
   },
   "outputs": [],
   "source": [
    "for n in range(1, 9):\n",
    "    diff, mod, is_comp = verify_compatibility(n)\n",
    "    print(f\"Stage {n} -> {n+1}: x_{{{n+1}}} - x_{{{n}}} = {diff:<8} mod {mod:<6} == 0? {is_comp}\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "section-3",
   "metadata": {},
   "source": [
    "## 3. Original-Carrier Failure (Global Red)\n",
    "\n",
    "No ordinary integer in $\\mathbb{Z}$ satisfies all stages. For any tested integer, we find the first finite stage where the congruence fails:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "carrier-failure",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-21T22:07:30.760146Z",
     "iopub.status.busy": "2026-09-21T22:07:30.759958Z",
     "iopub.status.idle": "2026-09-21T22:07:30.764331Z",
     "shell.execute_reply": "2026-09-21T22:07:30.763468Z"
    }
   },
   "outputs": [],
   "source": [
    "sample_ints = [0, 1, -1, 5, -3, 21, 100, -100]\n",
    "for z in sample_ints:\n",
    "    fail_stage = find_failing_stage_for_integer(z, search_limit=20)\n",
    "    mod = 2**fail_stage\n",
    "    val = (3 * z + 1) % mod\n",
    "    print(f\"Integer z = {z:<5} fails at stage n = {fail_stage:<2} (3*{z}+1 = {3*z+1} != 0 mod {mod}, remainder = {val})\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "section-4",
   "metadata": {},
   "source": [
    "## 4. Completion Solvability and Reflection Descent\n",
    "\n",
    "In $\\mathbb{Z}_2$, $3$ is a unit, yielding the unique root $x_\\infty = -1/3$.\n",
    "We check the $2$-adic metric distance $|x_n - (-1/3)|_2 = 2^{-n}$ and classify candidates under reflection descent:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "completion-convergence",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-21T22:07:30.766456Z",
     "iopub.status.busy": "2026-09-21T22:07:30.766254Z",
     "iopub.status.idle": "2026-09-21T22:07:30.772796Z",
     "shell.execute_reply": "2026-09-21T22:07:30.770959Z"
    }
   },
   "outputs": [],
   "source": [
    "print(\"2-adic Convergence:\")\n",
    "for n in range(1, 9):\n",
    "    d = adic_distance_to_completion_solution(n)\n",
    "    print(f\"Stage {n}: |x_{n} - (-1/3)|_2 = {d} = {float(d):.6f}\")\n",
    "\n",
    "print(\"\\nReflection Descent Classification:\")\n",
    "sol_completion = Fraction(-1, 3)\n",
    "sol_class = classify_rational_witness(sol_completion)\n",
    "print(f\"Candidate -1/3 classification: {sol_class.value}\")\n",
    "print(f\"Does completion solution descend to Z? {sol_class == WitnessClassification.ORIGINAL_CARRIER}\")"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/axiom_report.txt`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/axiom_report.txt`
- sha256: `225c485b17677c2d86854e49994b844743e207e77bc88b6c75fb1691d4f19861`
- words: 94

```text
Paper IV Lean axiom report
Date: 2026-10-15
Toolchain: Lean (version 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Build target: LGGR4
Build result: success
Census command: lake env lean check_axioms.lean

'LggrIV.not_FinDesc_iff' does not depend on any axioms
'LggrIV.stage_collision_witness' does not depend on any axioms
'LggrIV.finite_notFinDesc_iff_collisions' depends on axioms: [propext, Quot.sound]
'LggrIV.finite_stage_identity' depends on axioms: [propext, Quot.sound]
'LggrIV.neg_two_pow_eq' depends on axioms: [propext, Quot.sound]
'LggrIV.finite_stage_divisibility' depends on axioms: [propext, Quot.sound]
'LggrIV.thread_compatibility' depends on axioms: [propext, Quot.sound]
'LggrIV.no_integral_global_solution' depends on axioms: [propext, Quot.sound]
'LggrIV.reflection_descent_criterion' does not depend on any axioms
'LggrIV.finite_chain_limit_nonempty' depends on axioms: [propext]
'LggrIV.overlap_dual_residual' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/lake-manifest.json`

- original: `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/lean4/lake-manifest.json`
- sha256: `2ee34b8d6bcc212ebb26df22fc7505470c13fcfbc0c072008e442e93e242da60`
- words: 12

```json
{"version": "1.0.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "LGGR4",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```
