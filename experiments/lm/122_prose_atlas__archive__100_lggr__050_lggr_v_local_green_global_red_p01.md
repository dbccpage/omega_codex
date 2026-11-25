# prose bundle for atlas/archive/100_lggr/050_lggr_v_local_green_global_red

Part 1. Unique sources: 19.

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/.zenodo.json`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/.zenodo.json`
- sha256: `f2bc70fee3148b62a69a20a5e86eefe0a64f8c387c148fbcff213bf5616636fb`
- words: 388
- also_byte_identical:
  - `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/zenodo_metadata.json`

```json
{
  "title": "Local Green, Global Red: Detection and Recovery in Finite Linear Evaluation Models",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-15",
  "version": "1.3.2",
  "access_right": "open",
  "description": "<p>Consider a finite system of sites joined by directed interfaces, with non-expansive linear translations and evaluators that measure selected interface defects through non-expansive linear maps. Every evaluator score is bounded by the total defect mass. All evaluators report zero exactly when the defects lie in their joint watcher kernels. Sound detection is equivalent to the absence of a nonzero realizable defect in the joint observation kernel.</p><p>An explicit six-site, six-interface construction has full coverage and an identically zero score vector while its total defect mass can have any positive size. Consequently no finite-valued function of its evaluator scores can uniformly recover an upper bound on the true defect. Edgewise joint-kernel triviality is sufficient but not necessary for soundness: coupling can eliminate otherwise invisible realizable directions. On a fixed finite-dimensional realizable defect space, soundness gives a uniform linear recovery bound by a compactness argument.</p><p>The paper also derives exact real repair distances and attainment sets on the diagonal and one skew line for the ℓ¹, Euclidean, and ℓ∞ norms. Lean 4 formalizes specified abstract observer statements and edge-level calculations, and a separate Rat module formalizes rational repair identities and squared Euclidean quantities. The finite-dimensional recovery proposition, six-site graph realization, real infima, and square-root conclusions are established by written proofs, not fully mechanized in Lean. Exact Fraction replays and a separate numerical harness supply bounded computational evidence. Cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments are retained as supplementary Lean material, not additional numbered theorems of this manuscript.</p><p>Applications require a concrete system satisfying the stated finite linear model; no empirical claim about an unspecified evaluation pipeline is made. Manuscript, figures, and documentation: CC BY 4.0 (LICENSE). Source code, Lean files, notebooks, and release tooling: Apache 2.0 (LICENSE-CODE).</p>",
  "creators": [
    {
      "name": "Carroll, Jeremy H.",
      "affiliation": "Independent Researcher"
    }
  ],
  "keywords": [
    "finite linear evaluation",
    "observer visibility",
    "joint kernels",
    "soundness",
    "no recovery",
    "repair distances",
    "Lean 4",
    "exact arithmetic"
  ],
  "license": "cc-by-4.0",
  "rights": [
    {
      "id": "cc-by-4.0",
      "description": "Manuscript, figures, and documentation (LICENSE)."
    },
    {
      "id": "apache-2.0",
      "description": "Source code, Lean files, notebooks, and release tooling (LICENSE-CODE)."
    }
  ],
  "related_identifiers": [
    {
      "identifier": "10.5281/zenodo.22289548",
      "relation": "cites",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.18896776",
      "relation": "cites",
      "scheme": "doi"
    }
  ]
}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md`
- sha256: `61662ba05369ffbe35bf17fd2bc017800a9cb6a65aa2e4c22c25e3f8aaf18772`
- words: 4795

```markdown
---
title: "Local Green, Global Red"
subtitle: "Detection and Recovery in Finite Linear Evaluation Models"
author: "Jeremy H. Carroll"
date: "2026-10-15"
series: "001_finite_obstruction_calculus / 001_local_green_global_red_foundational_series / lggr_v_local_green_global_red"
paper_id: "lggr_v_local_green_global_red"
version: "1.3.2"
abstract: |
  Consider a finite system of sites connected by directed interfaces. Each interface carries a non-expansive linear translation, and each evaluator observes a subset of interface defects through non-expansive linear measurements. We establish four principal conclusions. First, every evaluator score is bounded above by the total defect mass. Second, all evaluators score zero exactly when every interface defect lies in the joint kernel of that interface's watchers. Third, complete interface coverage does not ensure soundness: an explicit construction with three component sites, three overlap sites, six interfaces, and three evaluators has an identically zero score vector while its total defect mass can equal any prescribed $R > 0$. Consequently, no finite-valued function of the maximum evaluator score can uniformly upper-bound the true defect on this system. Fourth, trivial joint kernels at every interface are sufficient but not necessary for soundness, because coupling among realizable interface defects can eliminate otherwise invisible directions. The finite-dimensional quantitative recovery bound is proved in prose by compactness. Lean 4 formalizes the specified abstract observer statements and edge-level identities; rational repair identities include squared Euclidean quantities, while the real infima and square roots are established by the written proofs. The results apply only when a concrete evaluation system instantiates the stated finite linear model.
---

**Series:** `001_finite_obstruction_calculus / 001_local_green_global_red_foundational_series / lggr_v_local_green_global_red`  
**Paper ID:** `lggr_v_local_green_global_red`  
**Date:** 2026-10-15  
**Version:** 1.3.2  
**Claim Ledger:** `lggr_v_local_green_global_red_claim_ledger.md`  
**Change Log:** `lggr_v_local_green_global_red_change_log.md`  
**License:** CC-BY-4.0

---

## Why this matters

A dashboard can test every interface and still miss inconsistency if its measurements discard the relevant directions. This note makes that observation precise in a finite linear model. A fixed covered system admits assignments with the same all-zero score vector and arbitrarily large hidden defect mass.

Soundness depends on whether any nonzero realizable defect is invisible to all measurements. The note also gives a coupled system in which individually incomplete measurements jointly rule out hidden defects. Applications must specify the linear model and measurements to which these results are being applied.

## 1. The objects

Let $X$ and $E$ be finite sets of sites and interfaces, and let $A$ be a finite nonempty set of evaluators. Here “finite” refers to these index sets. The state spaces are real normed vector spaces; they need not be finite-dimensional unless explicitly stated. Assignments are unrestricted unless a state bound is specified.

* A finite set of **sites** and a finite set of directed **interfaces** between them. Each site $x$ carries a real normed vector space $F(x)$ (its state space), and each interface $e$ from site $a$ to site $b$ carries a linear map $r_e : F(b)\to F(a)$ with $\lVert r_e v\rVert\le\lVert v\rVert$ (a lossy translation of $b$'s state into $a$'s terms).
* An **assignment** $s$ gives each site a state $s(x)\in F(x)$. The **defect** of $s$ at interface $e=(a,b)$ is
  $$\Delta(s)_e := r_e\,s(b) - s(a) \in F(a),$$
  the disagreement between what $b$ claims (translated) and what $a$ holds. The **global inconsistency** is the total defect mass
  $$I(s) := \sum_e \lVert\Delta(s)_e\rVert .$$
  $I(s)=0$ means the assignment is globally consistent ("Global Green"); $I(s)>0$ is "Global Red".
  If site states are bounded by $\lVert s(x)\rVert \le B$, then because translations are contractive ($\lVert r_e v\rVert\le\lVert v\rVert$), each defect satisfies $\lVert\Delta(s)_e\rVert \le \lVert r_e s(b)\rVert + \lVert s(a)\rVert \le 2B$, yielding the contractivity bound
  $$I(s) \le 2B |E|.$$
  In particular, producing arbitrarily large global inconsistency requires an unbounded family of assignments.
* An evaluator $\alpha \in A$ is a pair: a set $E^\alpha \subseteq E$ of interfaces it watches, and for each watched interface a linear measurement $q_e^\alpha : F(a)\to V_e^\alpha$ into some normed space, with $\lVert q_e^\alpha v\rVert\le\lVert v\rVert$ (measurements do not amplify). Its **score** is
  $$J^\alpha(s) := \sum_{e\in E^\alpha}\bigl\lVert q_e^\alpha(\Delta(s)_e)\bigr\rVert .$$
  $J^\alpha(s)=0$ is "Local Green" for $\alpha$; the family is **All-Green** when every evaluator scores zero.
* The **blind spot** of interface $e$ is the set $K_e$ of defect values that *every* watcher of $e$ measures as zero (the intersection of the measurements' kernels). An unwatched interface's blind spot is everything.

That is the entire setup. An application of this note must name its sites, interfaces, state spaces, translation maps, evaluators, and measurements; if it cannot, the theorems below say nothing about it.

## 2. Monitoring is one-way

**Theorem 1 (evaluators cannot create inconsistency).** For every assignment $s$ and every evaluator $\alpha$: $J^\alpha(s)\le I(s)$. In particular, a globally consistent system makes every evaluator report green.

*Proof sketch.* Each measured term is at most the true term because measurements do not amplify; then a sum over some interfaces is at most the sum over all. $\blacksquare$

The useful direction would be the converse — do green evaluators certify a consistent system? Everything below is about exactly when that converse holds.

## 3. The exact mechanism of false green

**Theorem 2 (All-Green, characterized).** The family is All-Green at $s$ **if and only if** at every interface, the defect lies in that interface's blind spot: $\Delta(s)_e\in K_e$ for all $e$.

*Proof.* Each score is a finite sum of nonnegative terms, so it vanishes exactly when every measured term vanishes. Since measurement codomains are normed spaces, a measured term has zero norm exactly when its measured vector is zero. Requiring this for every evaluator is precisely $\Delta(s)_e\in K_e$ for every interface. The unwatched case imposes no condition. $\blacksquare$

So "all evaluators green" does not, without further assumptions, imply no defect; it means "no defect *outside the blind spots*". Whether that is reassuring depends entirely on the blind spots, which brings us to:

**Theorem 3 (false green with full coverage, at any severity).** There is an explicit system — three component sites $u_0, u_1, u_2$ and three overlap sites $x_{01}, x_{12}, x_{20}$ (six sites total) connected by six directed interfaces $e_{01}^0 = (x_{01}, u_0)$, $e_{01}^1 = (x_{01}, u_1)$, $e_{12}^1 = (x_{12}, u_1)$, $e_{12}^2 = (x_{12}, u_2)$, $e_{20}^2 = (x_{20}, u_2)$, and $e_{20}^0 = (x_{20}, u_0)$, state spaces $\mathbb R^3$ with the $\ell^1$ norm, identity translations $r_e = I_3$ — and three evaluators $\alpha \in \{0, 1, 2\}$ that jointly watch *every* interface, such that for every number $R>0$ there is an assignment $s_R$ with:

* every evaluator scores exactly zero (All-Green), and
* $I(s_R) = R$.

The six-site construction is explicit: for any amplitude $\lambda \in \mathbb R$, define the assignment $s^{(\lambda)}$ by setting $s^{(\lambda)}(u_i) = \lambda e_i$ for each component site $i \in \{0, 1, 2\}$, where $e_i$ is the standard basis vector in $\mathbb R^3$, and $s^{(\lambda)}(x_{ij}) = 0$ on all overlap sites. On each interface into component site $u_i$, the defect is $\Delta(s^{(\lambda)})_e = r_e s^{(\lambda)}(u_i) - s^{(\lambda)}(x_{ij}) = \lambda e_i$. Evaluator $i \in \{0, 1, 2\}$ watches the two interfaces incident to component site $u_i$ via the measurement $q^i$ that deletes coordinate $i$. Because the defects at those interfaces point precisely along coordinate $i$, each evaluator measures zero: $J^i(s^{(\lambda)}) = 0$. The global inconsistency is
$$I(s^{(\lambda)}) = \sum_{e} \lVert\Delta(s^{(\lambda)})_e\rVert_1 = 6 \lVert\lambda e_i\rVert_1 = 6 |\lambda|.$$
Setting $s_R := s^{(R/6)}$ gives the severity-indexed assignment with $I(s_R) = 6(R/6) = R$ and All-Green score vector $(0, 0, 0)$.

*Why this construction uses overlap sites (not a minimality claim).* On a literal bidirected three-site triangle without overlap sites, interfaces between sites $u$ and $v$ in opposite directions have defects $s(v) - s(u) = -(s(u) - s(v))$. Opposite defects are negatives of each other; requiring them to lie along different coordinate axes forces them to vanish. Introducing the three overlap sites $x_{ij}$ with $s(x_{ij}) = 0$ decouples the interfaces. Setting the overlap states to zero makes both interfaces at component $u_i$ carry the same defect $\lambda e_i$. This realizes the required hidden directions without the opposite-edge constraint of the literal bidirected triangle; it does not make all six defects independent. Six sites are used for this construction, with no minimality claim.

**Theorem 4 (no recovery function).** Over the fixed system of Theorem 3, there is **no finite-valued function** $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with
$$I(s)\ \le\ f\Bigl(\max_\alpha J^\alpha(s)\Bigr)\quad\text{for all assignments }s ;$$
and in the stronger **joint** form, no finite-valued function $F : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}$ of the full score vector with
$$I(s)\ \le\ F\bigl(J^0(s),\,J^1(s),\,J^2(s)\bigr)\quad\text{for all assignments }s .$$
The finite-valued qualification excludes the vacuous extended-real bound $F\equiv+\infty$. Every fixed finite rescaling of the zero score vector still leaves that vector compatible with arbitrarily large hidden defect mass. This conclusion uses unrestricted assignments; on a state-bounded family, the bound $I(s)\le 2B|E|$ from §1 remains available. Aggregating, weighting, or post-processing that vector cannot manufacture a finite uniform upper bound.

*Proof.* Suppose such a function $f$ (or $F$) exists. Evaluating the bound on the family of assignments $s_R$ from Theorem 3 with $R > 0$, we have $J^\alpha(s_R) = 0$ for all $\alpha \in \{0, 1, 2\}$, so $\max_\alpha J^\alpha(s_R) = 0$ and the score vector is $(0, 0, 0)$. The bound requires $R = I(s_R) \le f(0)$ (or $R \le F(0, 0, 0)$) for every $R > 0$. Taking $R = f(0) + 1$ (or $F(0, 0, 0) + 1$) produces an immediate contradiction since $f(0) < \infty$. $\blacksquare$

## 4. What actually restores soundness — and what does not

For an interface $e=(a(e),b(e))$, define the assignment and defect spaces by
$$C^0:=\prod_{x\in X}F(x),\qquad
C^1:=\prod_{e\in E}F(a(e)).$$
The linear defect operator $D: C^0\to C^1$ is
$$(Ds)_e=r_e s(b(e))-s(a(e)).$$
Equip $C^1$ with the sum norm
$$\lVert\omega\rVert_{1,E}:=\sum_{e\in E}\lVert\omega_e\rVert_{F(a(e))}.$$
Thus $I(s)=\lVert Ds\rVert_{1,E}$. Write $K:=\prod_{e\in E}K_e$.

**Soundness Criterion.** All-Green implies $I(s)=0$ for every assignment $s\in C^0$ if and only if
$$\operatorname{im}D\cap K=\{0\}.$$

*Proof.* By Theorem 2, All-Green is equivalent to $Ds\in K$. Every such defect also belongs to $\operatorname{im}D$, and $I(s)=0$ exactly when $Ds=0$. Thus soundness says that $\operatorname{im}D\cap K$ contains no nonzero vector. Both spaces contain zero, giving the stated equality. $\blacksquare$

The criterion concerns realizable defects. The sufficient condition in Theorem 5 makes all ambient blind spots trivial; Theorem 6 shows how coupling can give soundness without that stronger condition. The relation to the formalization's seminormed hypotheses is recorded in §6.

Let $Q$ stack all the individual linear measurements of defect cochains. Then $\ker Q=K$, and the soundness criterion is injectivity of $Q$ on $\operatorname{im}D$. This is the familiar null-space criterion for linear observation; compare [2]. The present note expresses it for composed interface evaluation, gives explicit covered and coupled examples, and supplies accompanying formal proof artifacts.

**Theorem 5 (a sufficient condition).** If every interface is watched and every interface's blind spot is trivial ($K_e=\{0\}$ — the watchers of each interface *jointly* separate all states, though no single watcher need do so), then All-Green implies $I(s)=0$.

This corresponds to the special case where the ambient product $\prod_e K_e = \{0\}$ is trivial, so its intersection with $\operatorname{im} D$ is automatically $\{0\}$ regardless of the system's coupling.

**Theorem 6 (the condition is not necessary).** Trivial blind spots are not required for soundness. There is a second explicit system — one shared site under two others, with *zero maps* as translations, so that both interface defects are forced to be the same vector $v \in \mathbb R^2$ — monitored by two evaluators with coordinate projections $q^0(v) = v_1$ and $q^1(v) = v_2$ (whose blind spots are the coordinate axes $K_0 = \{0\} \times \mathbb R$ and $K_1 = \mathbb R \times \{0\}$). Each evaluator has a full line as its blind spot, yet All-Green still forces $I(s)=0$: the shared defect $v$ must satisfy $q^0(v) = v_1 = 0$ and $q^1(v) = v_2 = 0$, forcing $v = (0, 0) = 0$. Here $\prod_e K_e \ne \{0\}$, but structural *coupling* ensures $\operatorname{im} D \cap \prod_e K_e = \{0\}$. Coupling between interfaces can compensate for individual blindness.

*Proof.* Let every site carry $\mathbb R^2$ with its $\ell^1$ norm. Take sites $\{a_0,a_1,b\}$, interfaces $e_i=(b,a_i)$, and zero translations. For every assignment $s$, both interface defects equal $-s(b)$, independently of $s(a_0)$ and $s(a_1)$. Evaluator 0 watches $e_0$ and measures the first coordinate; evaluator 1 watches $e_1$ and measures the second. Their blind spots are respectively $\{0\}\times\mathbb R$ and $\mathbb R\times\{0\}$, so both are nontrivial and every interface is watched. If both scores vanish, both coordinates of $s(b)$ vanish. Hence both defects vanish and $I(s)=0$. This demonstrates soundness despite nontrivial blind spots on both interfaces. $\blacksquare$

The design consequence cuts both ways. A family failing the Theorem 5 condition is not automatically unsound — but proving it sound then requires an argument about the specific coupling, and Theorem 3 shows what happens when nobody makes that argument.

**Remark (Raw inconsistency and distance to the repair image).** The raw inconsistency is $I(s)=\lVert Ds\rVert_{1,E}$. For an arbitrary defect cochain $\omega\in C^1$, define its distance to the image of the allowed repair operator by
$$\Phi(\omega):=\inf_{t\in C^0}\lVert\omega-Dt\rVert_{1,E},$$
the infimal residual under adjustments of site states $t$. Exactness means $\omega\in\operatorname{im}D$ and implies $\Phi(\omega)=0$. The converse requires closedness of the image in the chosen norm; it holds for the finite-dimensional diagonal image in the example below but is not asserted for arbitrary normed fibers. A positive value of $\Phi$ excludes even approximation by repairs.

**Proposition (finite-dimensional quantitative recovery; proved in prose).** If the realizable defect space $Y=\operatorname{im}D$ is finite-dimensional and soundness holds, there is a constant $C>0$, depending on the fixed system and measurements, such that
$$I(s)\le C\max_{\alpha\in A}J^\alpha(s)\quad\text{for all }s\in C^0.$$
*Proof.* Put
$$p(\omega):=\max_{\alpha\in A}\sum_{e\in E^\alpha}\lVert q_e^\alpha(\omega_e)\rVert.$$
If $Y\ne\{0\}$, the continuous function $p$ is positive on the compact unit sphere of $Y$, so its minimum $m$ there is positive. Homogeneity gives $\lVert\omega\rVert_{1,E}\le p(\omega)/m$ on $Y$; take $C=1/m$. If $Y=\{0\}$, the bound is immediate, for example with $C=1$. $\blacksquare$

This is a proved finite-dimensional result, not Lean-mechanized in this deposit. The expression $\inf_{s:I(s)=1}\max_\alpha J^\alpha(s)$ is used only when $Y\ne\{0\}$; otherwise its constraint set is empty. The floating-point helper `compute_recovery_constant` instead uses ambient edgewise injectivity, singular values, and norm-conversion factors. It need not detect recovery supplied only by coupling and does not compute this compact-sphere optimum.

Crucially, these represent two entirely distinct failure modes:

1. **Raw Inconsistency / False Green:** The three-patch witness of Theorem 3 has $I(s_R) = R > 0$, but because its defect is generated by an actual section $s_R$, $\Delta(s_R) \in \operatorname{im} D$, and hence $\Phi(\Delta(s_R)) = 0$ by definition.
2. **Quotient Inconsistency / Non-Exact Defect:** On the coupled system of Theorem 6 with scalar states, the defect operator $Ds = (-\alpha, -\alpha)$ has diagonal image $\operatorname{im} D = \{(-\alpha, -\alpha) : \alpha \in \mathbb R\}$. The test cochain $\omega = (1, -1)$ cannot arise as $\Delta(s)$ for any section at all: $\omega \notin \operatorname{im} D$. For this cochain,
$$\Phi(\omega)\ =\ \inf_{\alpha \in \mathbb R} \bigl(|1 + \alpha| + |-1 + \alpha|\bigr)\ =\ 2\ >\ 0,$$
Indeed, for every real $\alpha$,
$$|1+\alpha|+|\alpha-1|\ge |(1+\alpha)-(\alpha-1)|=2,$$
and $\alpha=0$ attains two (machine-checked by `repair_mass_ge_two`, `repair_mass_attained`, and `omega_not_exact`).

**Lemma (Infimal Minkowski repair distances).** Let the scalar coupled repair image be $\{(-\alpha,-\alpha):\alpha\in\mathbb R\}$ and let $\omega=(1,-1)$. The residual is $r(\alpha)=(1+\alpha,\alpha-1)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then $\Phi_1(\omega)=2$, $\Phi_2(\omega)=\sqrt{2}$, and $\Phi_\infty(\omega)=1$. The value $2$ is attained at every $\alpha\in[-1,1]$. The values $\sqrt{2}$ and $1$ are attained only at $\alpha=0$.

*Proof.* For $\alpha\in[-1,1]$ one has $1+\alpha\ge 0$ and $1-\alpha\ge 0$, so
$$\|r(\alpha)\|_1=(1+\alpha)+(1-\alpha)=2.$$
For $\alpha>1$ the sum is $2\alpha>2$. For $\alpha<-1$ the sum is $-2\alpha>2$. Thus the infimum is $2$, attained exactly on $[-1,1]$. The inequality $\ge 2$ is the comparison already used for $\Phi$; the attainment set is new.

Next,
$$\|r(\alpha)\|_2^2=(1+\alpha)^2+(\alpha-1)^2=2\alpha^2+2=2(\alpha^2+1)\ge 2,$$
with equality if and only if $\alpha=0$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2=\sqrt{2}\,\sqrt{\alpha^2+1}\ge\sqrt{2},$$
with equality only at $\alpha=0$.

If $\alpha\ge 0$, then $\|r(\alpha)\|_\infty\ge|1+\alpha|=1+\alpha\ge 1$, so equality forces $\alpha=0$. If $\alpha\le 0$, then $\|r(\alpha)\|_\infty\ge|\alpha-1|=1-\alpha\ge 1$, so equality forces $\alpha=0$. At $\alpha=0$, $\|r(0)\|_\infty=\max(1,1)=1$.

The chain $1\le\sqrt{2}\le 2$ is therefore the chain of these three infima. Evaluating the three norms only at $\alpha=0$ gives upper bounds on the infima. The matching lower bounds are the three calculations above. The $\ell^1$ identity and the squared $\ell^2$ identity are rational. The symbol $\sqrt{2}$ names the positive square root of the proved square $2$; the real square-root conclusion is proved above and has no separate Lean declaration here. $\blacksquare$

The lemma is one cochain and one diagonal repair line. The next lemma keeps that image and replaces the single residual by the residual of an arbitrary scalar pair. Neither lemma computes a quotient distance for a general norm or a non-diagonal image. The rational content — the $\ell^1$ attainment interval, the squared Euclidean identity and its unique minimizer, and the $\ell^\infty$ identity — is `MinkowskiRepair.r2_l1_iff`, `MinkowskiRepair.r2_l2_sq_iff`, and `MinkowskiRepair.r2_linf_iff` in `lean4/minkowski_repair.lean`. That file is not a Lake root. `quotient_attained_minkowski_chain` still evaluates the three norms only at $\alpha=0$ and does not prove these infima. The positive square roots name the proved squares. The pointwise comparison $\|r(\alpha)\|_\infty\le\|r(\alpha)\|_2\le\|r(\alpha)\|_1$ does not by itself name the infima. No dashboard margin, sheaf, or observation map is added.

**Lemma (Minkowski distances of a stated scalar cochain).** Let the scalar coupled repair image remain $\{(-\alpha,-\alpha):\alpha\in\mathbb R\}$. Let $\omega=(a,b)$ with $a,b\in\mathbb R$, and let the residual be $r(\alpha)=(a+\alpha,\,b+\alpha)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then
$$\Phi_1(\omega)=|a-b|,\qquad\Phi_2(\omega)=\frac{|a-b|}{\sqrt{2}},\qquad\Phi_\infty(\omega)=\frac{|a-b|}{2}.$$
Let $m=\min(a,b)$ and $M=\max(a,b)$. The value $|a-b|$ is attained at every $\alpha\in[-M,-m]$. The values $|a-b|/\sqrt{2}$ and $|a-b|/2$ are attained only at $\alpha=-(a+b)/2$. In particular $\Phi_p(\omega)=0$ if and only if $a=b$, in which case the only attaining repair is $\alpha=-a$ and $\omega$ lies on the repair image. The pair $(a,b)=(1,-1)$ is the preceding lemma.

Evaluating the three norms at the zero repair $\alpha=0$ produces $\|(a,b)\|_p$. Each such number is only an upper bound on $\Phi_p(\omega)$. It equals $\Phi_1(\omega)$ if and only if $ab\le 0$, and it equals $\Phi_2(\omega)$ or $\Phi_\infty(\omega)$ if and only if $b=-a$.

*Proof.* For the $\ell^1$ norm and every real $\alpha$,
$$|a+\alpha|+|b+\alpha|\ge|(a+\alpha)-(b+\alpha)|=|a-b|.$$
Set $t=-\alpha$. If $m\le t\le M$, then $t$ lies between $a$ and $b$, so the sum equals $|a-b|$. If $t>M$, then $t>a$ and $t>b$, and
$$|a-t|+|b-t|=2t-(a+b)=|a-b|+2(t-M),$$
using $a+b=m+M$ and $|a-b|=M-m$. If $t<m$, the same expansion gives $|a-b|+2(m-t)$. Thus the infimum is $|a-b|$, attained exactly for $t\in[m,M]$, that is for $\alpha\in[-M,-m]$.

For the Euclidean norm,
$$\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+\alpha)^2=2\alpha^2+2(a+b)\alpha+a^2+b^2=2\left(\alpha+\frac{a+b}{2}\right)^2-\frac{(a+b)^2}{2}+a^2+b^2.$$
The constant term equals $(a-b)^2/2$, because
$$-\frac{(a+b)^2}{2}+a^2+b^2=\frac{-(a^2+2ab+b^2)+2a^2+2b^2}{2}=\frac{(a-b)^2}{2}.$$
Hence
$$\|r(\alpha)\|_2^2=2\left(\alpha+\frac{a+b}{2}\right)^2+\frac{(a-b)^2}{2}.$$
The squared shift is nonnegative and vanishes only at $\alpha=-(a+b)/2$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2\ge\frac{|a-b|}{\sqrt{2}},$$
with equality only at that repair.

For the supremum norm, set $\delta=|a-b|/2$. Then
$$\max(|a-t|,|b-t|)\ge\frac{|a-t|+|b-t|}{2}\ge\delta.$$
At $t=(a+b)/2$ both absolute values equal $\delta$, so the maximum equals $\delta$. Suppose the maximum equals $\delta$. Then $t$ lies in both $[a-\delta,a+\delta]$ and $[b-\delta,b+\delta]$. If $a\le b$, these intervals are $[a-\delta,(a+b)/2]$ and $[(a+b)/2,b+\delta]$, whose intersection is the singleton $\{(a+b)/2\}$. The case $b\le a$ is symmetric. Hence $\Phi_\infty(\omega)=\delta=|a-b|/2$, attained only at $\alpha=-(a+b)/2$.

The three formulas give the chain $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$. They vanish simultaneously exactly when $a=b$.

The zero-repair residual is $r(0)=(a,b)$, so $\|(a,b)\|_p\ge\Phi_p(\omega)$. For $p=1$, the repair $\alpha=0$ lies in $[-M,-m]$ if and only if $m\le 0\le M$, equivalently $ab\le 0$; then $|a|+|b|=|a-b|$. If $ab>0$, then $\alpha=0$ lies outside that interval and $|a|+|b|>|a-b|$. For $p\in\{2,\infty\}$ the only attaining repair is $\alpha=0$ if and only if $a+b=0$. If $a+b\ne 0$, the zero-repair value is strictly larger than the infimum. $\blacksquare$

The lemma is every cochain in $\mathbb R^2$ and the same diagonal repair line. It does not compute a quotient distance for a norm other than $p\in\{1,2,\infty\}$, a non-diagonal image, a third component, or a vector-valued fiber. The rational content is `MinkowskiRepair.diag_l1_iff`, `MinkowskiRepair.diag_l2_sq_iff`, and `MinkowskiRepair.diag_linf_iff` in `lean4/minkowski_repair.lean`. The symbol $|a-b|/\sqrt{2}$ names the positive square root of the proved square $(a-b)^2/2$. The declaration `quotient_attained_minkowski_chain` still evaluates a residual only at $\alpha=0$, and for a general pair that evaluation is the upper bound above, not the infimum. No dashboard margin, sheaf, or observation map is added. The next lemma leaves this diagonal image and computes the same three distances on one stated non-diagonal line.

**Lemma (Minkowski distances on one non-diagonal line).** Let the repair image be $\{(-\alpha,-2\alpha):\alpha\in\mathbb R\}$, the line through the origin in the direction $(-1,-2)$. It is not the diagonal. Let $\omega=(a,b)$ with $a,b\in\mathbb R$, and let the residual be $r(\alpha)=(a+\alpha,\,b+2\alpha)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then
$$\Phi_1(\omega)=\frac{|2a-b|}{2},\qquad\Phi_2(\omega)=\frac{|2a-b|}{\sqrt{5}},\qquad\Phi_\infty(\omega)=\frac{|2a-b|}{3}.$$
The attainment sets are the singletons
$$A_1(\omega)=\left\{-\frac{b}{2}\right\},\qquad A_2(\omega)=\left\{-\frac{a+2b}{5}\right\},\qquad A_\infty(\omega)=\left\{-\frac{a+b}{3}\right\}.$$
Thus $\Phi_1$ is attained only at $\alpha=-b/2$, $\Phi_2$ only at $\alpha=-(a+2b)/5$, and $\Phi_\infty$ only at $\alpha=-(a+b)/3$. The three distances vanish if and only if $b=2a$, in which case $\omega$ lies on the image and the only attaining repair is $\alpha=-a$. The three attainment sets coincide if and only if $b=2a$. Since $2<\sqrt{5}<3$, the coefficients satisfy $1/3<1/\sqrt{5}<1/2$, so $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$, and any two of the three distances agree if and only if $b=2a$. The pair $(a,b)=(1,-1)$ gives $\Phi_1=3/2$, $\Phi_2=3/\sqrt{5}$, and $\Phi_\infty=1$, with attainment sets $\{1/2\}$, $\{1/5\}$, and $\{0\}$. Those are not the diagonal values of the preceding lemmas.

Evaluating the three norms at the zero repair $\alpha=0$ produces $\|(a,b)\|_p$. Each such number is only an upper bound on $\Phi_p(\omega)$. It equals $\Phi_1(\omega)$ if and only if $b=0$, it equals $\Phi_2(\omega)$ if and only if $a+2b=0$, and it equals $\Phi_\infty(\omega)$ if and only if $a+b=0$.

*Proof.* For every real $\alpha$,
$$|2a-b|=|2(a+\alpha)-(b+2\alpha)|\le 2|a+\alpha|+|b+2\alpha|\le 2\bigl(|a+\alpha|+|b+2\alpha|\bigr).$$
The second inequality is an equality if and only if $b+2\alpha=0$. When $b+2\alpha=0$, the first inequality is an equality for every $a$. Thus
$$\|r(\alpha)\|_1\ge\frac{|2a-b|}{2},$$
with equality only at $\alpha=-b/2$. At that repair the residual is $(a-b/2,\,0)$, whose $\ell^1$ norm is $|2a-b|/2$.

For the Euclidean norm,
$$\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+2\alpha)^2=5\alpha^2+2(a+2b)\alpha+a^2+b^2=5\left(\alpha+\frac{a+2b}{5}\right)^2-\frac{(a+2b)^2}{5}+a^2+b^2.$$
The constant term equals $(2a-b)^2/5$, because
$$-\frac{(a+2b)^2}{5}+a^2+b^2=\frac{-(a^2+4ab+4b^2)+5a^2+5b^2}{5}=\frac{4a^2-4ab+b^2}{5}=\frac{(2a-b)^2}{5}.$$
Hence
$$\|r(\alpha)\|_2^2=5\left(\alpha+\frac{a+2b}{5}\right)^2+\frac{(2a-b)^2}{5}.$$
The squared shift is nonnegative and vanishes only at $\alpha=-(a+2b)/5$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2\ge\frac{|2a-b|}{\sqrt{5}},$$
with equality only at that repair.

For the supremum norm, set $\delta=|2a-b|/3$. The same linear combination gives
$$|2a-b|\le 2|a+\alpha|+|b+2\alpha|\le 3\max\bigl(|a+\alpha|,|b+2\alpha|\bigr),$$
so $\|r(\alpha)\|_\infty\ge\delta$. At $\alpha=-(a+b)/3$,
$$a+\alpha=\frac{2a-b}{3},\qquad b+2\alpha=-\frac{2a-b}{3},$$
and the maximum equals $\delta$. Suppose the maximum equals $\delta$. Then both inequalities above are equalities, so $|a+\alpha|=|b+2\alpha|=\delta$ and $|2x+y|=2|x|+|y|$ for $x=a+\alpha$ and $y=-(b+2\alpha)$. For real numbers, $|u+v|=|u|+|v|$ if and only if $uv\ge 0$. Taking $u=2x$ and $v=y$ gives $xy\ge 0$, hence $(a+\alpha)(b+2\alpha)\le 0$. Two real numbers of equal absolute value whose product is at most zero are negatives of each other, so $a+\alpha=-(b+2\alpha)$, that is $\alpha=-(a+b)/3$. Thus $\Phi_\infty(\omega)=\delta$, attained only at that repair.

Since $2<\sqrt{5}<3$, the coefficients $1/3$, $1/\sqrt{5}$, and $1/2$ are strictly ordered. The three formulas therefore give $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$, and any two of the distances agree if and only if $b=2a$. They vanish simultaneously exactly when $b=2a$. In that case each stated attainment point equals $-a$, and $r(-a)=(0,0)$. Conversely, if the three singletons are equal, then $-b/2=-(a+b)/3$, so $b=2a$.

The zero-repair residual is $r(0)=(a,b)$, so $\|(a,b)\|_p\ge\Phi_p(\omega)$. Each infimum is attained at exactly one repair, so equality holds if and only if that repair is $\alpha=0$. For $p=1$ this says $b=0$. For $p=2$ it says $a+2b=0$. For $p=\infty$ it says $a+b=0$. If the corresponding linear condition fails, the zero-repair value is strictly larger than the infimum. $\blacksquare$

The lemma is every cochain in $\mathbb R^2$ and this one line. The line is not the image of the scalar coupled operator. The lemma does not compute a quotient distance for a norm other than $p\in\{1,2,\infty\}$, a second direction, a third component, or a vector-valued fiber. The rational content is `MinkowskiRepair.skew_l1_iff`, `MinkowskiRepair.skew_l2_sq_iff`, and `MinkowskiRepair.skew_linf_iff` in `lean4/minkowski_repair.lean`. The symbol $|2a-b|/\sqrt{5}$ names the positive square root of the proved square $(2a-b)^2/5$. The declaration `quotient_attained_minkowski_chain` still evaluates a diagonal residual only at $\alpha=0$. No dashboard margin, sheaf, or observation map is added.

For the companion discussion, see §7.4.12 of the anchor manuscript, in the v6.3 release cited as [1]. False green (Theorem 3) and irreparable red reflect distinct structural failures: raw inconsistency in the presence of unobserved directions versus unreachability in the quotient geometry. Raw section defects belong to $\operatorname{im}D$; a positive quotient distance instead identifies a cochain that remains separated from that fixed repair image. Changing the allowed repair operator is a different problem.

## 5. What this note does *not* claim

* Nothing here is about any particular AI system, evaluation suite, or organization. The theorems constrain the *shape* of composed evaluation; whether a real evaluation stack instantiates the setup — and with which kernels — is an empirical modeling question each application must answer and document.
* The results are worst-case and exact, not average-case or statistical. They show green scores *can* be uninformative, and exactly when; they do not show any particular green dashboard *is*.
* No result here authorizes or forbids any action. A theorem about evaluator blind spots is an input to judgment, not a substitute for it.
* The severity number $I(s)$ is one declared diagnostic (a sum of interface norms). Other diagnostics make other choices; the companion anchor paper [1] states the axioms under which this additive form is forced.

## 6. The machine-checked evidence

The declaration list below maps the note's results to accompanying Lean declarations for the abstract observer statements and explicit defect calculations. The formalization boundaries are described below; in particular, the graph realization in Theorem 3 is supplied by the mathematical construction in §3. The recorded evidence, including axiom inventory (within `propext`, `Classical.choice`, `Quot.sound`) and compile receipts, is in `lean4/PROVENANCE.md`. This deposit ships three mathematical Lean sources under `lean4/`: `observer_visibility.lean`, the anchor snapshot `po000_l004_observer_visibility.lean`, and the mathlib-free rational repair module `minkowski_repair.lean`. `Census.lean` and `lakefile.lean` are build infrastructure; see `lean4/README.md` and `lean4/PROVENANCE.md` for provenance and compile receipts. The map names this deposit's `observer_visibility.lean`. The byte-identical anchor snapshot `po000_l004_observer_visibility.lean` retains the seven core results under the `PO000.` prefix; it does not contain either the joint score-vector strengthening or the Master Soundness Criterion. Both additions live in this deposit's own source.

All declarations below have the prefix `ObserverVisibility.`. Where a subnamespace is specified, append it before the declaration name.

**Theorem 1**

- `tally_le_rawNorm`
- `localGreen_of_globalGreen`

**Theorem 2**

- `allGreen_iff_kernel`

**Master Soundness Criterion**

- `master_soundness_iff`

**Theorem 3 — subnamespace `ThreePatch`**

- `three_patch_witness`
- `rawNorm_scaled`
- `scaledDefect_is_section_defect`

**Theorem 4 — subnamespace `ThreePatch`**

- Maximum-score form: `no_recovery_modulus`
- Full-score-vector form: `vector_no_recovery_modulus`

**Theorem 5**

- `rawNorm_eq_zero_of_allGreen`
- Coverage consequence: `coverage_of_jointTrivial`

**Theorem 6 — subnamespace `Coupled`**

- `full_coverage`
- `joint_kernel_nontrivial`
- `allGreen_forces_zero`

**Quotient-distance remark — subnamespace `QuotientWitness`**

- `repair_mass_ge_two`
- `repair_mass_attained`
- `omega_not_exact`

**Repair lemmas — namespace `MinkowskiRepair` in `minkowski_repair.lean`**

- Diagonal repair: `diag_l1_iff`, `diag_l2_sq_iff`, `diag_linf_iff`.
- The pair $(1,-1)$: `r2_l1_iff`, `r2_l2_sq_iff`, `r2_linf_iff`.
- Skew repair: `skew_l1_iff`, `skew_l2_sq_iff`, `skew_linf_iff`, `skew_pair_values`.
- Zero-repair, vanishing, and coincident-attainment identities: `diag_zero_l1_iff`, `diag_zero_l2_iff`, `diag_zero_linf_iff`, `diag_vanish_iff`, `skew_vanish_iff`, `skew_points_coincide_iff`, `skew_zero_l1_iff`, `skew_zero_l2_iff`, `skew_zero_linf_iff`.

These 19 reported declarations are over `Rat`. Euclidean identities concern squares. The real-valued infimum and square-root statements in §4 are proved in prose. The finite-dimensional recovery proposition also has a written proof and no Lean declaration here.

The `CycleBlindSpot`, `Redundancy`, `NonlinearEvaluation`, and `MinkowskiQuotient` developments in `observer_visibility.lean` are supplementary. Their historical labels “Theorem 7”, “Theorem 7-prime”, and “Redundancy Corollary” do not refer to numbered results in this manuscript, whose numbered theorems are 1–6. They remain available without enlarging the current paper's claims.

Theorems 1, 2, and 5 are proved over arbitrary finite interface sets, seminormed state spaces, and contractive measurements. The Master Soundness Criterion additionally assumes `hnorm_zero` on the supplied realizable set; for arbitrary cochain subsets $S$ it establishes $S \cap K \subseteq \{0\}$, and its intersection-equals-singleton form $S \cap K = \{0\}$ uses $0 \in S$ (such as $S = \operatorname{im} D$). Theorems 3, 4, and 6 are the explicit finite systems described, with their exact constants. For Theorem 3, the Lean declarations cover the edge-level defect calculations described below. The six-site graph realization follows from the explicit assignment and calculation in §3. The exact Python replay checks the resulting edge-cochain arithmetic; it does not independently reconstruct the graph incidence operator.

*Formalization boundary for Theorem 3.* The per-edge realization declaration listed above formalizes the algebraic identity $v=v-0$ on edge-indexed vectors. It does not encode the graph incidence operator or the six site objects. The graph realization used in this note is established by the explicit assignment and calculation in §3.

At unit amplitude, the six-interface example has defect mass $I(s^{(1)})=6$ and score vector $(J^0(s^{(1)}), J^1(s^{(1)}), J^2(s^{(1)})) = (0, 0, 0)$. The full exact-arithmetic replays — the unit-amplitude assignment, the scaled family $I(s^{(\lambda)})=6\lvert\lambda\rvert$, the coupled system of Theorem 6, and the repair-mass minimum of the Remark — are in `code/lgr_replay.py`, with every constant pinned by exact rational equality in `code/test_lgr_replay.py`.

## 7. Provenance

This note extracts and restates observer-visibility results from §7.4 of the author's anchor manuscript, Projection Obstruction for Factorized States. The corresponding Zenodo release is v6.3 Pre-Print, issued on 4 September 2026, with version DOI [10.5281/zenodo.22289548](https://doi.org/10.5281/zenodo.22289548) [1]. The concept DOI [10.5281/zenodo.18896776](https://doi.org/10.5281/zenodo.18896776) identifies the anchor's version family.

This note presents its mathematical statements and proof arguments directly. The accompanying Lean sources and their recorded provenance are identified in §6. The distinction there between abstract formalization and the six-site graph realization applies throughout.

Nothing in this note depends on the anchor's quantum-mechanical or differential-geometric material.

No external funding. No conflicts of interest.

## References

[1] Carroll, J. H. (2026). Projection Obstruction Anchor: Product Projections and Exact Short-Time Defect Bounds. v6.3 Pre-Print. Zenodo. https://doi.org/10.5281/zenodo.22289548.

[2] Boyd, S. (2008). Observability and state estimation. EE263, Lecture 19, Stanford University, especially slides 19–5 to 19–7 and 19–17. https://ee263.stanford.edu/archive/observ.pdf.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.tex`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.tex`
- sha256: `bf16db2128f49cdb7035cbb47096318b8f84233dd906510db37871013759c631`
- words: 5653

```tex
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
  11pt,
]{article}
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
\newunicodechar{₄}{\textsubscript{4}}\newunicodechar{₅}{\textsubscript{5}}\newunicodechar{⋯}{\um{\cdots}}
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
  pdftitle={Local Green, Global Red},
  pdfauthor={Jeremy H. Carroll},
  colorlinks=true,
  linkcolor={oblink},
  filecolor={Maroon},
  citecolor={oblink},
  urlcolor={oblink},
  pdfcreator={LaTeX via pandoc}}

\title{Local Green, Global Red}
\usepackage{etoolbox}
\makeatletter
\providecommand{\subtitle}[1]{% add subtitle to \maketitle
  \apptocmd{\@title}{\par {\large #1 \par}}{}{}
}
\makeatother
\subtitle{Detection and Recovery in Finite Linear Evaluation Models}
\author{Jeremy H. Carroll}
\date{2026-10-15}

\begin{document}
\maketitle
\begin{abstract}
Consider a finite system of sites connected by directed interfaces. Each
interface carries a non-expansive linear translation, and each evaluator
observes a subset of interface defects through non-expansive linear
measurements. We establish four principal conclusions. First, every
evaluator score is bounded above by the total defect mass. Second, all
evaluators score zero exactly when every interface defect lies in the
joint kernel of that interface's watchers. Third, complete interface
coverage does not ensure soundness: an explicit construction with three
component sites, three overlap sites, six interfaces, and three
evaluators has an identically zero score vector while its total defect
mass can equal any prescribed \(R > 0\). Consequently, no finite-valued
function of the maximum evaluator score can uniformly upper-bound the
true defect on this system. Fourth, trivial joint kernels at every
interface are sufficient but not necessary for soundness, because
coupling among realizable interface defects can eliminate otherwise
invisible directions. The finite-dimensional quantitative recovery bound
is proved in prose by compactness. Lean 4 formalizes the specified
abstract observer statements and edge-level identities; rational repair
identities include squared Euclidean quantities, while the real infima
and square roots are established by the written proofs. The results
apply only when a concrete evaluation system instantiates the stated
finite linear model.
\end{abstract}

\textbf{Series:}
\texttt{001\_finite\_obstruction\_calculus\ /\ 001\_local\_green\_global\_red\_foundational\_series\ /\ lggr\_v\_local\_green\_global\_red}\\
\textbf{Paper ID:} \texttt{lggr\_v\_local\_green\_global\_red}\\
\textbf{Date:} 2026-10-15\\
\textbf{Version:} 1.3.2\\
\textbf{Claim Ledger:}
\texttt{lggr\_v\_local\_green\_global\_red\_claim\_ledger.md}\\
\textbf{Change Log:}
\texttt{lggr\_v\_local\_green\_global\_red\_change\_log.md}\\
\textbf{License:} CC-BY-4.0

\begin{center}\rule{0.5\linewidth}{0.5pt}\end{center}

\subsection{Why this matters}\label{why-this-matters}

A dashboard can test every interface and still miss inconsistency if its
measurements discard the relevant directions. This note makes that
observation precise in a finite linear model. A fixed covered system
admits assignments with the same all-zero score vector and arbitrarily
large hidden defect mass.

Soundness depends on whether any nonzero realizable defect is invisible
to all measurements. The note also gives a coupled system in which
individually incomplete measurements jointly rule out hidden defects.
Applications must specify the linear model and measurements to which
these results are being applied.

\subsection{1. The objects}\label{the-objects}

Let \(X\) and \(E\) be finite sets of sites and interfaces, and let
\(A\) be a finite nonempty set of evaluators. Here ``finite'' refers to
these index sets. The state spaces are real normed vector spaces; they
need not be finite-dimensional unless explicitly stated. Assignments are
unrestricted unless a state bound is specified.

\begin{itemize}
\tightlist
\item
  A finite set of \textbf{sites} and a finite set of directed
  \textbf{interfaces} between them. Each site \(x\) carries a real
  normed vector space \(F(x)\) (its state space), and each interface
  \(e\) from site \(a\) to site \(b\) carries a linear map
  \(r_e : F(b)\to F(a)\) with \(\lVert r_e v\rVert\le\lVert v\rVert\) (a
  lossy translation of \(b\)'s state into \(a\)'s terms).
\item
  An \textbf{assignment} \(s\) gives each site a state \(s(x)\in F(x)\).
  The \textbf{defect} of \(s\) at interface \(e=(a,b)\) is
  \[\Delta(s)_e := r_e\,s(b) - s(a) \in F(a),\] the disagreement between
  what \(b\) claims (translated) and what \(a\) holds. The
  \textbf{global inconsistency} is the total defect mass
  \[I(s) := \sum_e \lVert\Delta(s)_e\rVert .\] \(I(s)=0\) means the
  assignment is globally consistent (``Global Green''); \(I(s)>0\) is
  ``Global Red''. If site states are bounded by
  \(\lVert s(x)\rVert \le B\), then because translations are contractive
  (\(\lVert r_e v\rVert\le\lVert v\rVert\)), each defect satisfies
  \(\lVert\Delta(s)_e\rVert \le \lVert r_e s(b)\rVert + \lVert s(a)\rVert \le 2B\),
  yielding the contractivity bound \[I(s) \le 2B |E|.\] In particular,
  producing arbitrarily large global inconsistency requires an unbounded
  family of assignments.
\item
  An evaluator \(\alpha \in A\) is a pair: a set
  \(E^\alpha \subseteq E\) of interfaces it watches, and for each
  watched interface a linear measurement
  \(q_e^\alpha : F(a)\to V_e^\alpha\) into some normed space, with
  \(\lVert q_e^\alpha v\rVert\le\lVert v\rVert\) (measurements do not
  amplify). Its \textbf{score} is
  \[J^\alpha(s) := \sum_{e\in E^\alpha}\bigl\lVert q_e^\alpha(\Delta(s)_e)\bigr\rVert .\]
  \(J^\alpha(s)=0\) is ``Local Green'' for \(\alpha\); the family is
  \textbf{All-Green} when every evaluator scores zero.
\item
  The \textbf{blind spot} of interface \(e\) is the set \(K_e\) of
  defect values that \emph{every} watcher of \(e\) measures as zero (the
  intersection of the measurements' kernels). An unwatched interface's
  blind spot is everything.
\end{itemize}

That is the entire setup. An application of this note must name its
sites, interfaces, state spaces, translation maps, evaluators, and
measurements; if it cannot, the theorems below say nothing about it.

\subsection{2. Monitoring is one-way}\label{monitoring-is-one-way}

\textbf{Theorem 1 (evaluators cannot create inconsistency).} For every
assignment \(s\) and every evaluator \(\alpha\):
\(J^\alpha(s)\le I(s)\). In particular, a globally consistent system
makes every evaluator report green.

\emph{Proof sketch.} Each measured term is at most the true term because
measurements do not amplify; then a sum over some interfaces is at most
the sum over all. \(\blacksquare\)

The useful direction would be the converse --- do green evaluators
certify a consistent system? Everything below is about exactly when that
converse holds.

\subsection{3. The exact mechanism of false
green}\label{the-exact-mechanism-of-false-green}

\textbf{Theorem 2 (All-Green, characterized).} The family is All-Green
at \(s\) \textbf{if and only if} at every interface, the defect lies in
that interface's blind spot: \(\Delta(s)_e\in K_e\) for all \(e\).

\emph{Proof.} Each score is a finite sum of nonnegative terms, so it
vanishes exactly when every measured term vanishes. Since measurement
codomains are normed spaces, a measured term has zero norm exactly when
its measured vector is zero. Requiring this for every evaluator is
precisely \(\Delta(s)_e\in K_e\) for every interface. The unwatched case
imposes no condition. \(\blacksquare\)

So ``all evaluators green'' does not, without further assumptions, imply
no defect; it means ``no defect \emph{outside the blind spots}''.
Whether that is reassuring depends entirely on the blind spots, which
brings us to:

\textbf{Theorem 3 (false green with full coverage, at any severity).}
There is an explicit system --- three component sites \(u_0, u_1, u_2\)
and three overlap sites \(x_{01}, x_{12}, x_{20}\) (six sites total)
connected by six directed interfaces \(e_{01}^0 = (x_{01}, u_0)\),
\(e_{01}^1 = (x_{01}, u_1)\), \(e_{12}^1 = (x_{12}, u_1)\),
\(e_{12}^2 = (x_{12}, u_2)\), \(e_{20}^2 = (x_{20}, u_2)\), and
\(e_{20}^0 = (x_{20}, u_0)\), state spaces \(\mathbb R^3\) with the
\(\ell^1\) norm, identity translations \(r_e = I_3\) --- and three
evaluators \(\alpha \in \{0, 1, 2\}\) that jointly watch \emph{every}
interface, such that for every number \(R>0\) there is an assignment
\(s_R\) with:

\begin{itemize}
\tightlist
\item
  every evaluator scores exactly zero (All-Green), and
\item
  \(I(s_R) = R\).
\end{itemize}

The six-site construction is explicit: for any amplitude
\(\lambda \in \mathbb R\), define the assignment \(s^{(\lambda)}\) by
setting \(s^{(\lambda)}(u_i) = \lambda e_i\) for each component site
\(i \in \{0, 1, 2\}\), where \(e_i\) is the standard basis vector in
\(\mathbb R^3\), and \(s^{(\lambda)}(x_{ij}) = 0\) on all overlap sites.
On each interface into component site \(u_i\), the defect is
\(\Delta(s^{(\lambda)})_e = r_e s^{(\lambda)}(u_i) - s^{(\lambda)}(x_{ij}) = \lambda e_i\).
Evaluator \(i \in \{0, 1, 2\}\) watches the two interfaces incident to
component site \(u_i\) via the measurement \(q^i\) that deletes
coordinate \(i\). Because the defects at those interfaces point
precisely along coordinate \(i\), each evaluator measures zero:
\(J^i(s^{(\lambda)}) = 0\). The global inconsistency is
\[I(s^{(\lambda)}) = \sum_{e} \lVert\Delta(s^{(\lambda)})_e\rVert_1 = 6 \lVert\lambda e_i\rVert_1 = 6 |\lambda|.\]
Setting \(s_R := s^{(R/6)}\) gives the severity-indexed assignment with
\(I(s_R) = 6(R/6) = R\) and All-Green score vector \((0, 0, 0)\).

\emph{Why this construction uses overlap sites (not a minimality
claim).} On a literal bidirected three-site triangle without overlap
sites, interfaces between sites \(u\) and \(v\) in opposite directions
have defects \(s(v) - s(u) = -(s(u) - s(v))\). Opposite defects are
negatives of each other; requiring them to lie along different
coordinate axes forces them to vanish. Introducing the three overlap
sites \(x_{ij}\) with \(s(x_{ij}) = 0\) decouples the interfaces.
Setting the overlap states to zero makes both interfaces at component
\(u_i\) carry the same defect \(\lambda e_i\). This realizes the
required hidden directions without the opposite-edge constraint of the
literal bidirected triangle; it does not make all six defects
independent. Six sites are used for this construction, with no
minimality claim.

\textbf{Theorem 4 (no recovery function).} Over the fixed system of
Theorem 3, there is \textbf{no finite-valued function}
\(f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}\) with
\[I(s)\ \le\ f\Bigl(\max_\alpha J^\alpha(s)\Bigr)\quad\text{for all assignments }s ;\]
and in the stronger \textbf{joint} form, no finite-valued function
\(F : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}\) of the full score
vector with
\[I(s)\ \le\ F\bigl(J^0(s),\,J^1(s),\,J^2(s)\bigr)\quad\text{for all assignments }s .\]
The finite-valued qualification excludes the vacuous extended-real bound
\(F\equiv+\infty\). Every fixed finite rescaling of the zero score
vector still leaves that vector compatible with arbitrarily large hidden
defect mass. This conclusion uses unrestricted assignments; on a
state-bounded family, the bound \(I(s)\le 2B|E|\) from §1 remains
available. Aggregating, weighting, or post-processing that vector cannot
manufacture a finite uniform upper bound.

\emph{Proof.} Suppose such a function \(f\) (or \(F\)) exists.
Evaluating the bound on the family of assignments \(s_R\) from Theorem 3
with \(R > 0\), we have \(J^\alpha(s_R) = 0\) for all
\(\alpha \in \{0, 1, 2\}\), so \(\max_\alpha J^\alpha(s_R) = 0\) and the
score vector is \((0, 0, 0)\). The bound requires
\(R = I(s_R) \le f(0)\) (or \(R \le F(0, 0, 0)\)) for every \(R > 0\).
Taking \(R = f(0) + 1\) (or \(F(0, 0, 0) + 1\)) produces an immediate
contradiction since \(f(0) < \infty\). \(\blacksquare\)

\subsection{4. What actually restores soundness --- and what does
not}\label{what-actually-restores-soundness-and-what-does-not}

For an interface \(e=(a(e),b(e))\), define the assignment and defect
spaces by \[C^0:=\prod_{x\in X}F(x),\qquad
C^1:=\prod_{e\in E}F(a(e)).\] The linear defect operator
\(D: C^0\to C^1\) is \[(Ds)_e=r_e s(b(e))-s(a(e)).\] Equip \(C^1\) with
the sum norm
\[\lVert\omega\rVert_{1,E}:=\sum_{e\in E}\lVert\omega_e\rVert_{F(a(e))}.\]
Thus \(I(s)=\lVert Ds\rVert_{1,E}\). Write \(K:=\prod_{e\in E}K_e\).

\textbf{Soundness Criterion.} All-Green implies \(I(s)=0\) for every
assignment \(s\in C^0\) if and only if
\[\operatorname{im}D\cap K=\{0\}.\]

\emph{Proof.} By Theorem 2, All-Green is equivalent to \(Ds\in K\).
Every such defect also belongs to \(\operatorname{im}D\), and \(I(s)=0\)
exactly when \(Ds=0\). Thus soundness says that
\(\operatorname{im}D\cap K\) contains no nonzero vector. Both spaces
contain zero, giving the stated equality. \(\blacksquare\)

The criterion concerns realizable defects. The sufficient condition in
Theorem 5 makes all ambient blind spots trivial; Theorem 6 shows how
coupling can give soundness without that stronger condition. The
relation to the formalization's seminormed hypotheses is recorded in §6.

Let \(Q\) stack all the individual linear measurements of defect
cochains. Then \(\ker Q=K\), and the soundness criterion is injectivity
of \(Q\) on \(\operatorname{im}D\). This is the familiar null-space
criterion for linear observation; compare {[}2{]}. The present note
expresses it for composed interface evaluation, gives explicit covered
and coupled examples, and supplies accompanying formal proof artifacts.

\textbf{Theorem 5 (a sufficient condition).} If every interface is
watched and every interface's blind spot is trivial (\(K_e=\{0\}\) ---
the watchers of each interface \emph{jointly} separate all states,
though no single watcher need do so), then All-Green implies \(I(s)=0\).

This corresponds to the special case where the ambient product
\(\prod_e K_e = \{0\}\) is trivial, so its intersection with
\(\operatorname{im} D\) is automatically \(\{0\}\) regardless of the
system's coupling.

\textbf{Theorem 6 (the condition is not necessary).} Trivial blind spots
are not required for soundness. There is a second explicit system ---
one shared site under two others, with \emph{zero maps} as translations,
so that both interface defects are forced to be the same vector
\(v \in \mathbb R^2\) --- monitored by two evaluators with coordinate
projections \(q^0(v) = v_1\) and \(q^1(v) = v_2\) (whose blind spots are
the coordinate axes \(K_0 = \{0\} \times \mathbb R\) and
\(K_1 = \mathbb R \times \{0\}\)). Each evaluator has a full line as its
blind spot, yet All-Green still forces \(I(s)=0\): the shared defect
\(v\) must satisfy \(q^0(v) = v_1 = 0\) and \(q^1(v) = v_2 = 0\),
forcing \(v = (0, 0) = 0\). Here \(\prod_e K_e \ne \{0\}\), but
structural \emph{coupling} ensures
\(\operatorname{im} D \cap \prod_e K_e = \{0\}\). Coupling between
interfaces can compensate for individual blindness.

\emph{Proof.} Let every site carry \(\mathbb R^2\) with its \(\ell^1\)
norm. Take sites \(\{a_0,a_1,b\}\), interfaces \(e_i=(b,a_i)\), and zero
translations. For every assignment \(s\), both interface defects equal
\(-s(b)\), independently of \(s(a_0)\) and \(s(a_1)\). Evaluator 0
watches \(e_0\) and measures the first coordinate; evaluator 1 watches
\(e_1\) and measures the second. Their blind spots are respectively
\(\{0\}\times\mathbb R\) and \(\mathbb R\times\{0\}\), so both are
nontrivial and every interface is watched. If both scores vanish, both
coordinates of \(s(b)\) vanish. Hence both defects vanish and
\(I(s)=0\). This demonstrates soundness despite nontrivial blind spots
on both interfaces. \(\blacksquare\)

The design consequence cuts both ways. A family failing the Theorem 5
condition is not automatically unsound --- but proving it sound then
requires an argument about the specific coupling, and Theorem 3 shows
what happens when nobody makes that argument.

\textbf{Remark (Raw inconsistency and distance to the repair image).}
The raw inconsistency is \(I(s)=\lVert Ds\rVert_{1,E}\). For an
arbitrary defect cochain \(\omega\in C^1\), define its distance to the
image of the allowed repair operator by
\[\Phi(\omega):=\inf_{t\in C^0}\lVert\omega-Dt\rVert_{1,E},\] the
infimal residual under adjustments of site states \(t\). Exactness means
\(\omega\in\operatorname{im}D\) and implies \(\Phi(\omega)=0\). The
converse requires closedness of the image in the chosen norm; it holds
for the finite-dimensional diagonal image in the example below but is
not asserted for arbitrary normed fibers. A positive value of \(\Phi\)
excludes even approximation by repairs.

\textbf{Proposition (finite-dimensional quantitative recovery; proved in
prose).} If the realizable defect space \(Y=\operatorname{im}D\) is
finite-dimensional and soundness holds, there is a constant \(C>0\),
depending on the fixed system and measurements, such that
\[I(s)\le C\max_{\alpha\in A}J^\alpha(s)\quad\text{for all }s\in C^0.\]
\emph{Proof.} Put
\[p(\omega):=\max_{\alpha\in A}\sum_{e\in E^\alpha}\lVert q_e^\alpha(\omega_e)\rVert.\]
If \(Y\ne\{0\}\), the continuous function \(p\) is positive on the
compact unit sphere of \(Y\), so its minimum \(m\) there is positive.
Homogeneity gives \(\lVert\omega\rVert_{1,E}\le p(\omega)/m\) on \(Y\);
take \(C=1/m\). If \(Y=\{0\}\), the bound is immediate, for example with
\(C=1\). \(\blacksquare\)

This is a proved finite-dimensional result, not Lean-mechanized in this
deposit. The expression \(\inf_{s:I(s)=1}\max_\alpha J^\alpha(s)\) is
used only when \(Y\ne\{0\}\); otherwise its constraint set is empty. The
floating-point helper \texttt{compute\_recovery\_constant} instead uses
ambient edgewise injectivity, singular values, and norm-conversion
factors. It need not detect recovery supplied only by coupling and does
not compute this compact-sphere optimum.

Crucially, these represent two entirely distinct failure modes:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{Raw Inconsistency / False Green:} The three-patch witness of
  Theorem 3 has \(I(s_R) = R > 0\), but because its defect is generated
  by an actual section \(s_R\), \(\Delta(s_R) \in \operatorname{im} D\),
  and hence \(\Phi(\Delta(s_R)) = 0\) by definition.
\item
  \textbf{Quotient Inconsistency / Non-Exact Defect:} On the coupled
  system of Theorem 6 with scalar states, the defect operator
  \(Ds = (-\alpha, -\alpha)\) has diagonal image
  \(\operatorname{im} D = \{(-\alpha, -\alpha) : \alpha \in \mathbb R\}\).
  The test cochain \(\omega = (1, -1)\) cannot arise as \(\Delta(s)\)
  for any section at all: \(\omega \notin \operatorname{im} D\). For
  this cochain,
  \[\Phi(\omega)\ =\ \inf_{\alpha \in \mathbb R} \bigl(|1 + \alpha| + |-1 + \alpha|\bigr)\ =\ 2\ >\ 0,\]
  Indeed, for every real \(\alpha\),
  \[|1+\alpha|+|\alpha-1|\ge |(1+\alpha)-(\alpha-1)|=2,\] and
  \(\alpha=0\) attains two (machine-checked by
  \texttt{repair\_mass\_ge\_two}, \texttt{repair\_mass\_attained}, and
  \texttt{omega\_not\_exact}).
\end{enumerate}

\textbf{Lemma (Infimal Minkowski repair distances).} Let the scalar
coupled repair image be \(\{(-\alpha,-\alpha):\alpha\in\mathbb R\}\) and
let \(\omega=(1,-1)\). The residual is
\(r(\alpha)=(1+\alpha,\alpha-1)\). For \(p\in\{1,2,\infty\}\) set
\[\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.\] Then
\(\Phi_1(\omega)=2\), \(\Phi_2(\omega)=\sqrt{2}\), and
\(\Phi_\infty(\omega)=1\). The value \(2\) is attained at every
\(\alpha\in[-1,1]\). The values \(\sqrt{2}\) and \(1\) are attained only
at \(\alpha=0\).

\emph{Proof.} For \(\alpha\in[-1,1]\) one has \(1+\alpha\ge 0\) and
\(1-\alpha\ge 0\), so \[\|r(\alpha)\|_1=(1+\alpha)+(1-\alpha)=2.\] For
\(\alpha>1\) the sum is \(2\alpha>2\). For \(\alpha<-1\) the sum is
\(-2\alpha>2\). Thus the infimum is \(2\), attained exactly on
\([-1,1]\). The inequality \(\ge 2\) is the comparison already used for
\(\Phi\); the attainment set is new.

Next,
\[\|r(\alpha)\|_2^2=(1+\alpha)^2+(\alpha-1)^2=2\alpha^2+2=2(\alpha^2+1)\ge 2,\]
with equality if and only if \(\alpha=0\). The square root is increasing
on \([0,\infty)\), so
\[\|r(\alpha)\|_2=\sqrt{2}\,\sqrt{\alpha^2+1}\ge\sqrt{2},\] with
equality only at \(\alpha=0\).

If \(\alpha\ge 0\), then
\(\|r(\alpha)\|_\infty\ge|1+\alpha|=1+\alpha\ge 1\), so equality forces
\(\alpha=0\). If \(\alpha\le 0\), then
\(\|r(\alpha)\|_\infty\ge|\alpha-1|=1-\alpha\ge 1\), so equality forces
\(\alpha=0\). At \(\alpha=0\), \(\|r(0)\|_\infty=\max(1,1)=1\).

The chain \(1\le\sqrt{2}\le 2\) is therefore the chain of these three
infima. Evaluating the three norms only at \(\alpha=0\) gives upper
bounds on the infima. The matching lower bounds are the three
calculations above. The \(\ell^1\) identity and the squared \(\ell^2\)
identity are rational. The symbol \(\sqrt{2}\) names the positive square
root of the proved square \(2\); the real square-root conclusion is
proved above and has no separate Lean declaration here. \(\blacksquare\)

The lemma is one cochain and one diagonal repair line. The next lemma
keeps that image and replaces the single residual by the residual of an
arbitrary scalar pair. Neither lemma computes a quotient distance for a
general norm or a non-diagonal image. The rational content --- the
\(\ell^1\) attainment interval, the squared Euclidean identity and its
unique minimizer, and the \(\ell^\infty\) identity --- is
\texttt{MinkowskiRepair.r2\_l1\_iff},
\texttt{MinkowskiRepair.r2\_l2\_sq\_iff}, and
\texttt{MinkowskiRepair.r2\_linf\_iff} in
\texttt{lean4/minkowski\_repair.lean}. That file is not a Lake root.
\texttt{quotient\_attained\_minkowski\_chain} still evaluates the three
norms only at \(\alpha=0\) and does not prove these infima. The positive
square roots name the proved squares. The pointwise comparison
\(\|r(\alpha)\|_\infty\le\|r(\alpha)\|_2\le\|r(\alpha)\|_1\) does not by
itself name the infima. No dashboard margin, sheaf, or observation map
is added.

\textbf{Lemma (Minkowski distances of a stated scalar cochain).} Let the
scalar coupled repair image remain
\(\{(-\alpha,-\alpha):\alpha\in\mathbb R\}\). Let \(\omega=(a,b)\) with
\(a,b\in\mathbb R\), and let the residual be
\(r(\alpha)=(a+\alpha,\,b+\alpha)\). For \(p\in\{1,2,\infty\}\) set
\[\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.\] Then
\[\Phi_1(\omega)=|a-b|,\qquad\Phi_2(\omega)=\frac{|a-b|}{\sqrt{2}},\qquad\Phi_\infty(\omega)=\frac{|a-b|}{2}.\]
Let \(m=\min(a,b)\) and \(M=\max(a,b)\). The value \(|a-b|\) is attained
at every \(\alpha\in[-M,-m]\). The values \(|a-b|/\sqrt{2}\) and
\(|a-b|/2\) are attained only at \(\alpha=-(a+b)/2\). In particular
\(\Phi_p(\omega)=0\) if and only if \(a=b\), in which case the only
attaining repair is \(\alpha=-a\) and \(\omega\) lies on the repair
image. The pair \((a,b)=(1,-1)\) is the preceding lemma.

Evaluating the three norms at the zero repair \(\alpha=0\) produces
\(\|(a,b)\|_p\). Each such number is only an upper bound on
\(\Phi_p(\omega)\). It equals \(\Phi_1(\omega)\) if and only if
\(ab\le 0\), and it equals \(\Phi_2(\omega)\) or \(\Phi_\infty(\omega)\)
if and only if \(b=-a\).

\emph{Proof.} For the \(\ell^1\) norm and every real \(\alpha\),
\[|a+\alpha|+|b+\alpha|\ge|(a+\alpha)-(b+\alpha)|=|a-b|.\] Set
\(t=-\alpha\). If \(m\le t\le M\), then \(t\) lies between \(a\) and
\(b\), so the sum equals \(|a-b|\). If \(t>M\), then \(t>a\) and
\(t>b\), and \[|a-t|+|b-t|=2t-(a+b)=|a-b|+2(t-M),\] using \(a+b=m+M\)
and \(|a-b|=M-m\). If \(t<m\), the same expansion gives
\(|a-b|+2(m-t)\). Thus the infimum is \(|a-b|\), attained exactly for
\(t\in[m,M]\), that is for \(\alpha\in[-M,-m]\).

For the Euclidean norm,
\[\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+\alpha)^2=2\alpha^2+2(a+b)\alpha+a^2+b^2=2\left(\alpha+\frac{a+b}{2}\right)^2-\frac{(a+b)^2}{2}+a^2+b^2.\]
The constant term equals \((a-b)^2/2\), because
\[-\frac{(a+b)^2}{2}+a^2+b^2=\frac{-(a^2+2ab+b^2)+2a^2+2b^2}{2}=\frac{(a-b)^2}{2}.\]
Hence
\[\|r(\alpha)\|_2^2=2\left(\alpha+\frac{a+b}{2}\right)^2+\frac{(a-b)^2}{2}.\]
The squared shift is nonnegative and vanishes only at
\(\alpha=-(a+b)/2\). The square root is increasing on \([0,\infty)\), so
\[\|r(\alpha)\|_2\ge\frac{|a-b|}{\sqrt{2}},\] with equality only at that
repair.

For the supremum norm, set \(\delta=|a-b|/2\). Then
\[\max(|a-t|,|b-t|)\ge\frac{|a-t|+|b-t|}{2}\ge\delta.\] At \(t=(a+b)/2\)
both absolute values equal \(\delta\), so the maximum equals \(\delta\).
Suppose the maximum equals \(\delta\). Then \(t\) lies in both
\([a-\delta,a+\delta]\) and \([b-\delta,b+\delta]\). If \(a\le b\),
these intervals are \([a-\delta,(a+b)/2]\) and \([(a+b)/2,b+\delta]\),
whose intersection is the singleton \(\{(a+b)/2\}\). The case \(b\le a\)
is symmetric. Hence \(\Phi_\infty(\omega)=\delta=|a-b|/2\), attained
only at \(\alpha=-(a+b)/2\).

The three formulas give the chain
\(\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)\). They vanish
simultaneously exactly when \(a=b\).

The zero-repair residual is \(r(0)=(a,b)\), so
\(\|(a,b)\|_p\ge\Phi_p(\omega)\). For \(p=1\), the repair \(\alpha=0\)
lies in \([-M,-m]\) if and only if \(m\le 0\le M\), equivalently
\(ab\le 0\); then \(|a|+|b|=|a-b|\). If \(ab>0\), then \(\alpha=0\) lies
outside that interval and \(|a|+|b|>|a-b|\). For \(p\in\{2,\infty\}\)
the only attaining repair is \(\alpha=0\) if and only if \(a+b=0\). If
\(a+b\ne 0\), the zero-repair value is strictly larger than the infimum.
\(\blacksquare\)

The lemma is every cochain in \(\mathbb R^2\) and the same diagonal
repair line. It does not compute a quotient distance for a norm other
than \(p\in\{1,2,\infty\}\), a non-diagonal image, a third component, or
a vector-valued fiber. The rational content is
\texttt{MinkowskiRepair.diag\_l1\_iff},
\texttt{MinkowskiRepair.diag\_l2\_sq\_iff}, and
\texttt{MinkowskiRepair.diag\_linf\_iff} in
\texttt{lean4/minkowski\_repair.lean}. The symbol \(|a-b|/\sqrt{2}\)
names the positive square root of the proved square \((a-b)^2/2\). The
declaration \texttt{quotient\_attained\_minkowski\_chain} still
evaluates a residual only at \(\alpha=0\), and for a general pair that
evaluation is the upper bound above, not the infimum. No dashboard
margin, sheaf, or observation map is added. The next lemma leaves this
diagonal image and computes the same three distances on one stated
non-diagonal line.

\textbf{Lemma (Minkowski distances on one non-diagonal line).} Let the
repair image be \(\{(-\alpha,-2\alpha):\alpha\in\mathbb R\}\), the line
through the origin in the direction \((-1,-2)\). It is not the diagonal.
Let \(\omega=(a,b)\) with \(a,b\in\mathbb R\), and let the residual be
\(r(\alpha)=(a+\alpha,\,b+2\alpha)\). For \(p\in\{1,2,\infty\}\) set
\[\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.\] Then
\[\Phi_1(\omega)=\frac{|2a-b|}{2},\qquad\Phi_2(\omega)=\frac{|2a-b|}{\sqrt{5}},\qquad\Phi_\infty(\omega)=\frac{|2a-b|}{3}.\]
The attainment sets are the singletons
\[A_1(\omega)=\left\{-\frac{b}{2}\right\},\qquad A_2(\omega)=\left\{-\frac{a+2b}{5}\right\},\qquad A_\infty(\omega)=\left\{-\frac{a+b}{3}\right\}.\]
Thus \(\Phi_1\) is attained only at \(\alpha=-b/2\), \(\Phi_2\) only at
\(\alpha=-(a+2b)/5\), and \(\Phi_\infty\) only at \(\alpha=-(a+b)/3\).
The three distances vanish if and only if \(b=2a\), in which case
\(\omega\) lies on the image and the only attaining repair is
\(\alpha=-a\). The three attainment sets coincide if and only if
\(b=2a\). Since \(2<\sqrt{5}<3\), the coefficients satisfy
\(1/3<1/\sqrt{5}<1/2\), so
\(\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)\), and any two
of the three distances agree if and only if \(b=2a\). The pair
\((a,b)=(1,-1)\) gives \(\Phi_1=3/2\), \(\Phi_2=3/\sqrt{5}\), and
\(\Phi_\infty=1\), with attainment sets \(\{1/2\}\), \(\{1/5\}\), and
\(\{0\}\). Those are not the diagonal values of the preceding lemmas.

Evaluating the three norms at the zero repair \(\alpha=0\) produces
\(\|(a,b)\|_p\). Each such number is only an upper bound on
\(\Phi_p(\omega)\). It equals \(\Phi_1(\omega)\) if and only if \(b=0\),
it equals \(\Phi_2(\omega)\) if and only if \(a+2b=0\), and it equals
\(\Phi_\infty(\omega)\) if and only if \(a+b=0\).

\emph{Proof.} For every real \(\alpha\),
\[|2a-b|=|2(a+\alpha)-(b+2\alpha)|\le 2|a+\alpha|+|b+2\alpha|\le 2\bigl(|a+\alpha|+|b+2\alpha|\bigr).\]
The second inequality is an equality if and only if \(b+2\alpha=0\).
When \(b+2\alpha=0\), the first inequality is an equality for every
\(a\). Thus \[\|r(\alpha)\|_1\ge\frac{|2a-b|}{2},\] with equality only
at \(\alpha=-b/2\). At that repair the residual is \((a-b/2,\,0)\),
whose \(\ell^1\) norm is \(|2a-b|/2\).

For the Euclidean norm,
\[\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+2\alpha)^2=5\alpha^2+2(a+2b)\alpha+a^2+b^2=5\left(\alpha+\frac{a+2b}{5}\right)^2-\frac{(a+2b)^2}{5}+a^2+b^2.\]
The constant term equals \((2a-b)^2/5\), because
\[-\frac{(a+2b)^2}{5}+a^2+b^2=\frac{-(a^2+4ab+4b^2)+5a^2+5b^2}{5}=\frac{4a^2-4ab+b^2}{5}=\frac{(2a-b)^2}{5}.\]
Hence
\[\|r(\alpha)\|_2^2=5\left(\alpha+\frac{a+2b}{5}\right)^2+\frac{(2a-b)^2}{5}.\]
The squared shift is nonnegative and vanishes only at
\(\alpha=-(a+2b)/5\). The square root is increasing on \([0,\infty)\),
so \[\|r(\alpha)\|_2\ge\frac{|2a-b|}{\sqrt{5}},\] with equality only at
that repair.

For the supremum norm, set \(\delta=|2a-b|/3\). The same linear
combination gives
\[|2a-b|\le 2|a+\alpha|+|b+2\alpha|\le 3\max\bigl(|a+\alpha|,|b+2\alpha|\bigr),\]
so \(\|r(\alpha)\|_\infty\ge\delta\). At \(\alpha=-(a+b)/3\),
\[a+\alpha=\frac{2a-b}{3},\qquad b+2\alpha=-\frac{2a-b}{3},\] and the
maximum equals \(\delta\). Suppose the maximum equals \(\delta\). Then
both inequalities above are equalities, so
\(|a+\alpha|=|b+2\alpha|=\delta\) and \(|2x+y|=2|x|+|y|\) for
\(x=a+\alpha\) and \(y=-(b+2\alpha)\). For real numbers,
\(|u+v|=|u|+|v|\) if and only if \(uv\ge 0\). Taking \(u=2x\) and
\(v=y\) gives \(xy\ge 0\), hence \((a+\alpha)(b+2\alpha)\le 0\). Two
real numbers of equal absolute value whose product is at most zero are
negatives of each other, so \(a+\alpha=-(b+2\alpha)\), that is
\(\alpha=-(a+b)/3\). Thus \(\Phi_\infty(\omega)=\delta\), attained only
at that repair.

Since \(2<\sqrt{5}<3\), the coefficients \(1/3\), \(1/\sqrt{5}\), and
\(1/2\) are strictly ordered. The three formulas therefore give
\(\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)\), and any two
of the distances agree if and only if \(b=2a\). They vanish
simultaneously exactly when \(b=2a\). In that case each stated
attainment point equals \(-a\), and \(r(-a)=(0,0)\). Conversely, if the
three singletons are equal, then \(-b/2=-(a+b)/3\), so \(b=2a\).

The zero-repair residual is \(r(0)=(a,b)\), so
\(\|(a,b)\|_p\ge\Phi_p(\omega)\). Each infimum is attained at exactly
one repair, so equality holds if and only if that repair is
\(\alpha=0\). For \(p=1\) this says \(b=0\). For \(p=2\) it says
\(a+2b=0\). For \(p=\infty\) it says \(a+b=0\). If the corresponding
linear condition fails, the zero-repair value is strictly larger than
the infimum. \(\blacksquare\)

The lemma is every cochain in \(\mathbb R^2\) and this one line. The
line is not the image of the scalar coupled operator. The lemma does not
compute a quotient distance for a norm other than
\(p\in\{1,2,\infty\}\), a second direction, a third component, or a
vector-valued fiber. The rational content is
\texttt{MinkowskiRepair.skew\_l1\_iff},
\texttt{MinkowskiRepair.skew\_l2\_sq\_iff}, and
\texttt{MinkowskiRepair.skew\_linf\_iff} in
\texttt{lean4/minkowski\_repair.lean}. The symbol \(|2a-b|/\sqrt{5}\)
names the positive square root of the proved square \((2a-b)^2/5\). The
declaration \texttt{quotient\_attained\_minkowski\_chain} still
evaluates a diagonal residual only at \(\alpha=0\). No dashboard margin,
sheaf, or observation map is added.

For the companion discussion, see §7.4.12 of the anchor manuscript, in
the v6.3 release cited as {[}1{]}. False green (Theorem 3) and
irreparable red reflect distinct structural failures: raw inconsistency
in the presence of unobserved directions versus unreachability in the
quotient geometry. Raw section defects belong to \(\operatorname{im}D\);
a positive quotient distance instead identifies a cochain that remains
separated from that fixed repair image. Changing the allowed repair
operator is a different problem.

\subsection{\texorpdfstring{5. What this note does \emph{not}
claim}{5. What this note does not claim}}\label{what-this-note-does-not-claim}

\begin{itemize}
\tightlist
\item
  Nothing here is about any particular AI system, evaluation suite, or
  organization. The theorems constrain the \emph{shape} of composed
  evaluation; whether a real evaluation stack instantiates the setup ---
  and with which kernels --- is an empirical modeling question each
  application must answer and document.
\item
  The results are worst-case and exact, not average-case or statistical.
  They show green scores \emph{can} be uninformative, and exactly when;
  they do not show any particular green dashboard \emph{is}.
\item
  No result here authorizes or forbids any action. A theorem about
  evaluator blind spots is an input to judgment, not a substitute for
  it.
\item
  The severity number \(I(s)\) is one declared diagnostic (a sum of
  interface norms). Other diagnostics make other choices; the companion
  anchor paper {[}1{]} states the axioms under which this additive form
  is forced.
\end{itemize}

\subsection{6. The machine-checked
evidence}\label{the-machine-checked-evidence}

The declaration list below maps the note's results to accompanying Lean
declarations for the abstract observer statements and explicit defect
calculations. The formalization boundaries are described below; in
particular, the graph realization in Theorem 3 is supplied by the
mathematical construction in §3. The recorded evidence, including axiom
inventory (within \texttt{propext}, \texttt{Classical.choice},
\texttt{Quot.sound}) and compile receipts, is in
\texttt{lean4/PROVENANCE.md}. This deposit ships three mathematical Lean
sources under \texttt{lean4/}: \texttt{observer\_visibility.lean}, the
anchor snapshot \texttt{po000\_l004\_observer\_visibility.lean}, and the
mathlib-free rational repair module \texttt{minkowski\_repair.lean}.
\texttt{Census.lean} and \texttt{lakefile.lean} are build
infrastructure; see \texttt{lean4/README.md} and
\texttt{lean4/PROVENANCE.md} for provenance and compile receipts. The
map names this deposit's \texttt{observer\_visibility.lean}. The
byte-identical anchor snapshot
\texttt{po000\_l004\_observer\_visibility.lean} retains the seven core
results under the \texttt{PO000.} prefix; it does not contain either the
joint score-vector strengthening or the Master Soundness Criterion. Both
additions live in this deposit's own source.

All declarations below have the prefix \texttt{ObserverVisibility.}.
Where a subnamespace is specified, append it before the declaration
name.

\textbf{Theorem 1}

\begin{itemize}
\tightlist
\item
  \texttt{tally\_le\_rawNorm}
\item
  \texttt{localGreen\_of\_globalGreen}
\end{itemize}

\textbf{Theorem 2}

\begin{itemize}
\tightlist
\item
  \texttt{allGreen\_iff\_kernel}
\end{itemize}

\textbf{Master Soundness Criterion}

\begin{itemize}
\tightlist
\item
  \texttt{master\_soundness\_iff}
\end{itemize}

\textbf{Theorem 3 --- subnamespace \texttt{ThreePatch}}

\begin{itemize}
\tightlist
\item
  \texttt{three\_patch\_witness}
\item
  \texttt{rawNorm\_scaled}
\item
  \texttt{scaledDefect\_is\_section\_defect}
\end{itemize}

\textbf{Theorem 4 --- subnamespace \texttt{ThreePatch}}

\begin{itemize}
\tightlist
\item
  Maximum-score form: \texttt{no\_recovery\_modulus}
\item
  Full-score-vector form: \texttt{vector\_no\_recovery\_modulus}
\end{itemize}

\textbf{Theorem 5}

\begin{itemize}
\tightlist
\item
  \texttt{rawNorm\_eq\_zero\_of\_allGreen}
\item
  Coverage consequence: \texttt{coverage\_of\_jointTrivial}
\end{itemize}

\textbf{Theorem 6 --- subnamespace \texttt{Coupled}}

\begin{itemize}
\tightlist
\item
  \texttt{full\_coverage}
\item
  \texttt{joint\_kernel\_nontrivial}
\item
  \texttt{allGreen\_forces\_zero}
\end{itemize}

\textbf{Quotient-distance remark --- subnamespace
\texttt{QuotientWitness}}

\begin{itemize}
\tightlist
\item
  \texttt{repair\_mass\_ge\_two}
\item
  \texttt{repair\_mass\_attained}
\item
  \texttt{omega\_not\_exact}
\end{itemize}

\textbf{Repair lemmas --- namespace \texttt{MinkowskiRepair} in
\texttt{minkowski\_repair.lean}}

\begin{itemize}
\tightlist
\item
  Diagonal repair: \texttt{diag\_l1\_iff}, \texttt{diag\_l2\_sq\_iff},
  \texttt{diag\_linf\_iff}.
\item
  The pair \((1,-1)\): \texttt{r2\_l1\_iff}, \texttt{r2\_l2\_sq\_iff},
  \texttt{r2\_linf\_iff}.
\item
  Skew repair: \texttt{skew\_l1\_iff}, \texttt{skew\_l2\_sq\_iff},
  \texttt{skew\_linf\_iff}, \texttt{skew\_pair\_values}.
\item
  Zero-repair, vanishing, and coincident-attainment identities:
  \texttt{diag\_zero\_l1\_iff}, \texttt{diag\_zero\_l2\_iff},
  \texttt{diag\_zero\_linf\_iff}, \texttt{diag\_vanish\_iff},
  \texttt{skew\_vanish\_iff}, \texttt{skew\_points\_coincide\_iff},
  \texttt{skew\_zero\_l1\_iff}, \texttt{skew\_zero\_l2\_iff},
  \texttt{skew\_zero\_linf\_iff}.
\end{itemize}

These 19 reported declarations are over \texttt{Rat}. Euclidean
identities concern squares. The real-valued infimum and square-root
statements in §4 are proved in prose. The finite-dimensional recovery
proposition also has a written proof and no Lean declaration here.

The \texttt{CycleBlindSpot}, \texttt{Redundancy},
\texttt{NonlinearEvaluation}, and \texttt{MinkowskiQuotient}
developments in \texttt{observer\_visibility.lean} are supplementary.
Their historical labels ``Theorem 7'', ``Theorem 7-prime'', and
``Redundancy Corollary'' do not refer to numbered results in this
manuscript, whose numbered theorems are 1--6. They remain available
without enlarging the current paper's claims.

Theorems 1, 2, and 5 are proved over arbitrary finite interface sets,
seminormed state spaces, and contractive measurements. The Master
Soundness Criterion additionally assumes \texttt{hnorm\_zero} on the
supplied realizable set; for arbitrary cochain subsets \(S\) it
establishes \(S \cap K \subseteq \{0\}\), and its
intersection-equals-singleton form \(S \cap K = \{0\}\) uses \(0 \in S\)
(such as \(S = \operatorname{im} D\)). Theorems 3, 4, and 6 are the
explicit finite systems described, with their exact constants. For
Theorem 3, the Lean declarations cover the edge-level defect
calculations described below. The six-site graph realization follows
from the explicit assignment and calculation in §3. The exact Python
replay checks the resulting edge-cochain arithmetic; it does not
independently reconstruct the graph incidence operator.

\emph{Formalization boundary for Theorem 3.} The per-edge realization
declaration listed above formalizes the algebraic identity \(v=v-0\) on
edge-indexed vectors. It does not encode the graph incidence operator or
the six site objects. The graph realization used in this note is
established by the explicit assignment and calculation in §3.

At unit amplitude, the six-interface example has defect mass
\(I(s^{(1)})=6\) and score vector
\((J^0(s^{(1)}), J^1(s^{(1)}), J^2(s^{(1)})) = (0, 0, 0)\). The full
exact-arithmetic replays --- the unit-amplitude assignment, the scaled
family \(I(s^{(\lambda)})=6\lvert\lambda\rvert\), the coupled system of
Theorem 6, and the repair-mass minimum of the Remark --- are in
\texttt{code/lgr\_replay.py}, with every constant pinned by exact
rational equality in \texttt{code/test\_lgr\_replay.py}.

\subsection{7. Provenance}\label{provenance}

This note extracts and restates observer-visibility results from §7.4 of
the author's anchor manuscript, Projection Obstruction for Factorized
States. The corresponding Zenodo release is v6.3 Pre-Print, issued on 4
September 2026, with version DOI
\href{https://doi.org/10.5281/zenodo.22289548}{10.5281/zenodo.22289548}
{[}1{]}. The concept DOI
\href{https://doi.org/10.5281/zenodo.18896776}{10.5281/zenodo.18896776}
identifies the anchor's version family.

This note presents its mathematical statements and proof arguments
directly. The accompanying Lean sources and their recorded provenance
are identified in §6. The distinction there between abstract
formalization and the six-site graph realization applies throughout.

Nothing in this note depends on the anchor's quantum-mechanical or
differential-geometric material.

No external funding. No conflicts of interest.

\subsection{References}\label{references}

{[}1{]} Carroll, J. H. (2026). Projection Obstruction Anchor: Product
Projections and Exact Short-Time Defect Bounds. v6.3 Pre-Print. Zenodo.
https://doi.org/10.5281/zenodo.22289548.

{[}2{]} Boyd, S. (2008). Observability and state estimation. EE263,
Lecture 19, Stanford University, especially slides 19--5 to 19--7 and
19--17. https://ee263.stanford.edu/archive/observ.pdf.

\end{document}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_change_log.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_change_log.md`
- sha256: `5691512ce0e33dfa4bdabf78f36157aa241a4ba183b97d211ed93174fdeae393`
- words: 4863

```markdown
# Change log — Local Green, Global Red (Part V)

Paper: `lggr_v_local_green_global_red` (formerly `002_projection_obstruction/029_local_green_global_red`)
Series: `001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_v_local_green_global_red`
Canonical version: 1.3.2 · Date: 2026-10-15
Scope: This log records version history and package modifications.

Entries are newest-last.

## v0.1 (2026-08-31) — first deposit

* **Extraction provenance.** This deposit is a plain-language,
  self-contained extraction of §7.4 of the anchor paper *Projection
  Obstruction for Factorized States* (anchor version v6.3). Theorem 6 and
  the irreparability remark are new at anchor v6.3.
* **Version renumbering recorded.** The pre-deposit repository draft
  carried "Note (v1.0)" in its front matter. The deposit lineage starts at
  **v0.1 Pre-Print** by author directive. No claim content changed by the
  renumbering; it is recorded here rather than silently applied.
* **Deposit-language pass.** "In this repository" phrasing replaced with
  deposit-relative paths (§6 now points at `lean4/` and
  `lean4/PROVENANCE.md`). The anchor citation moved to its Zenodo concept
  DOI (10.5281/zenodo.18896776) with an honest version caveat: the
  anchor's published record is v6.1, so the Lean module for this note is
  snapshotted here rather than cited. The §5 "forced" bullet now carries
  the anchor DOI. The axiom set is named explicitly (`propext`,
  `Classical.choice`, `Quot.sound`) instead of "Lean's three standard
  axioms" alone. A non-authority scope line was added to the paper's
  front matter (previously only the directory README carried one).
* **Inline §6 replay converted** from numpy floats to pure-standard-library
  exact integer arithmetic, matching `code/` (whose canonical replays use
  `fractions.Fraction` throughout).
* **License decision recorded.** The entire deposit is CC-BY-4.0, code
  included. The anchor exemplar dual-licenses its code Apache-2.0; this
  deposit deliberately does not — one license for everything.
* **Packaging deviations from the packaging plan, recorded.** (1) The
  verification script is named `verify_deposit.py`, not the plan's
  `verify.py`, per the packaging directive's explicit file name. (2) In
  the compile receipt inside `lean4/PROVENANCE.md`, the packaging
  machine's absolute path prefix is abbreviated to `<PATH>` (stated there);
  the warning positions and all fourteen axiom-report lines are verbatim.
  (3) In an earlier internal layout, `code/tests/` shipped without an
  `__init__.py` (this was later flattened to `code/test_lgr_replay.py`):
  `unittest` discovery does not need one on the supported Python versions
  (>= 3.10), and the test file inserts `code/` onto `sys.path` itself.

## v0.1 (2026-08-31, second pass) — the hybrid union, reconciled honestly

This directory turned out to be a **hybrid of two parallel builds by two
different automations**, and a verified code review (findings F1, F3, F4)
caught the seams. Build (a), made directly on the mainline: a full
computational package — `code/code_core.py` and its five sibling modules,
`code/test_*.py` and `code/run_tests.py` (49 tests, 100% coverage gate),
`docs/` (`claim_ir.yaml`, `descriptions.md`, `lean_claim_map.md`,
`quick_start.md`), `lean4/observer_visibility.lean` (the stronger
mechanization: vector no-recovery, master soundness criterion, non-linear
evaluation bounds, Minkowski chains), `manifest.json` files, and a public
zip. Build (b), layered on top: the self-contained Zenodo deposit — the
note, `code/lgr_replay.py` + `code/test_lgr_replay.py` (originally staged
under `code/tests/test_lgr_replay.py` in an earlier internal layout),
`verify_deposit.py`, `SHA256SUMS`, `.zenodo.json`, `lean4/PROVENANCE.md` +
the anchor snapshot `lean4/po000_l004_observer_visibility.lean`. Neither
build saw the other's files, so each document described only its own half.
Credit to both: build (a) contributed the stronger Lean results, harness,
and documentation (whose claims and declaration maps were consolidated into
`README.md`, `local_green_global_red_claim_ledger.md`, `manifest.json`, and
`.zenodo.json`); build (b) contributed the deposit discipline (manifest,
verifier, provenance receipts). This pass unions them honestly rather than
purging either:

* **Second Lean source adjudicated, kept first-class (F3).**
  `lean4/observer_visibility.lean` was compiled on 2026-08-31 against the
  pinned toolchain: exit 0, 43 `#print axioms` reports, all within
  `{propext, Classical.choice, Quot.sound}`, no `sorry`, and it contains
  every declaration `docs/claim_ir.yaml` names (including
  `vector_no_recovery_modulus`, `master_soundness_iff`, and the five
  `NonlinearEvaluation.*` theorems). The MECHANIZED rows in
  `claim_ir.yaml` therefore stand. `lean4/README.md` and
  `lean4/PROVENANCE.md` now describe BOTH files accurately (snapshot vs.
  this deposit's own mechanization), with the new compile receipt in
  PROVENANCE Part 2.
* **Joint-scores claim restored to full mechanized strength (F4).** The
  note's §3 Theorem 4 now states both the max form and the joint
  (score-vector) form, and §6 cites
  `ObserverVisibility.ThreePatch.vector_no_recovery_modulus` for the joint
  form — which is proved in the deposit's own Lean file only. The §6 map
  now cites the deposit's own file throughout (unprefixed namespace); the
  snapshot carries the same core declarations under the `PO000.` prefix,
  as §6's preamble and the claim ledger's Lean-bindings note say. Without
  the second file, the "no function of the evaluators' scores, jointly"
  prose was backed only by the scalar `no_recovery_modulus`.
* **SHA256SUMS rebuilt over the union (F1).** The manifest previously
  listed only build (b)'s 12 files while build (a)'s files shipped
  alongside, so `verify_deposit.py`'s own "nothing unlisted" sweep failed
  with 23 FAIL lines at head. It now covers every shipped file, and
  `python verify_deposit.py` passes on this exact tree.
* **Duplicate metadata reconciled.** One canonical `manifest.json` at the
  deposit root (build (a)'s `lean4/manifest.json`, a partial 15-theorem
  inventory, was absorbed into it and deleted; the dead `lean_home`
  pointer to a nonexistent tree was dropped).
  One canonical `pyproject.toml` at the root (`code/pyproject.toml` from
  an earlier internal layout was absorbed — its numpy/scipy dependencies
  survive as the optional `harness` extra — and deleted). Both
  absorptions are noted in the surviving files.
* **Stale public zip deleted.** `local_green_global_red_20260831_public.zip`
  was extracted and inspected: it contained build (a) only (no
  `lgr_replay.py`, no `verify_deposit.py`, no `SHA256SUMS`, no anchor
  snapshot, plus `.coverage`/`.pytest_cache` noise, and README/note bytes
  differing from the shipped ones), so it contradicted the unioned tree it
  sat in. Deleted for the same reason the author approved deleting the
  anchor's stale zip; a future release build can regenerate a faithful one.
* **Counts corrected in prose.** `docs/quick_start.md` said "35 tests" and
  "17 declarations"; the shipped counts are 49 tests and 22 named
  declarations (43 axiom reports). `lean4/README.md` said "All 14
  declarations" while naming `observer_visibility.lean` as source —
  corrected to the per-file counts. Corrections are recorded in place, not
  silently.
* **Both suites re-run green after the union:** `python verify_deposit.py`
  (manifest + 11 replay tests) and `python code/run_tests.py` (49 tests,
  100% coverage).

## v0.1 (2026-09-06) — pre-deposit review remediation

* **Theorem 3 site count and realization corrected.** Replaced the three-site
  phrasing with the implemented six-site construction: three component sites
  $u_0, u_1, u_2$ and three overlap sites $x_{01}, x_{12}, x_{20}$ (six sites
  total) with six directed interfaces, state spaces $\mathbb R^3$ ($\ell^1$ norm),
  identity translations, and section assignment $s_R(u_i) = \lambda e_i$,
  $s_R(x_{ij}) = 0$, with scale $\lambda = R/6$. Documented the mathematical rationale:
  on a literal bidirected 3-site triangle, opposite defects are negatives and
  cancel, forcing them to vanish when constrained to coordinate axes.
* **Lean mechanization claim tightened.** Clarified that
  `scaledDefect_is_section_defect` formalizes the per-edge algebraic identity
  $v = v - 0$ witnessing section realizability, without encoding the six sites
  or incidence boundary maps in Lean.
* **Irreparability remark distinguished.** Introduced the quotient projection
  functional $\Phi(\omega) = \inf_t \|\omega - Dt\|_1$. Contrasted
  $\omega = (1, -1) \notin \operatorname{im} D$ (where $\Phi(\omega) = 2 > 0$) with
  valid section defects $\Delta(s) \in \operatorname{im} D$ (where $\Phi(\Delta(s)) = 0$).
  Anchored against PO-000 §7.4.12 (`projection_obstruction.md#L1182`).
* **Headline claims qualified.** Specified finite-valued functions in Theorem 4.
  The accompanying assertion that metric rescaling escapes the bound was
  incorrect and is withdrawn by the merge review below.
  Stated the contractivity bound $I(s) \le 2B|E|$ for $\|s(x)\| \le B$.
  Replaced "smallest mathematical model" with "a small mathematical model" (two
  sites with one interface and $q(x, y) = y$ suffices). Softened "never means no
  defect" to "does not, without further assumptions, imply no defect".
* **Exact soundness criterion included.** Added $\operatorname{im} D \cap \prod_e K_e = \{0\}$
  connecting Theorem 5 and Theorem 6, referencing `master_soundness_iff`.
* **Reproducible Lean build.** Added `lean4/lakefile.lean` and `lean4/lean-toolchain`
  pinning `leanprover/lean4:v4.34.0-rc1` and Mathlib; documented Lake build in
  `docs/quick_start.md`.
* **Numerical certificate hardening.** Added upfront finiteness validation
  (`np.all(np.isfinite(...))`) in `code/code_quotient_solver.py` to prevent
  `NaN`/`inf` bypasses, with regression tests in `code/test_quotient_solver.py`
  (harness test count increased to 50, 100% coverage maintained).
* **Metadata & title synchronization.** Synchronized title to "Local Green,
  Global Red: A Finite No-Recovery Theorem for Composed Evaluation, with Lean 4
  Proofs" across `manifest.json`, `README.md`, `pyproject.toml`, and `.zenodo.json`.
  Updated deposit description in `.zenodo.json` and manuscript abstract to match
  `docs/descriptions.md`. Updated Section 7 anchor citation to version v6.3.
* **Readable PDF generated.** Generated `local_green_global_red.pdf` via Pandoc.
* **SHA256SUMS rebuilt:** Re-hashed all deposit files so `python verify_deposit.py`
  was intended to pass on a fresh unpack. The merge review found that this
  claim was false: the manifest named a missing coverage cache and the wrong
  Lake configuration bytes.

## v0.1 (2026-09-06) — exact-head merge review corrections

* Removed the unshipped coverage-cache manifest entry and corrected the Lake
  configuration hash. Neither proof source is changed.
* Withdrew the six-site minimality heading and the metric-rescaling escape
  claim. The no-recovery theorem excludes finite bounds, not `+∞`.
* Restored `hnorm_zero` to the Master Soundness Criterion's stated scope.
  The displayed set equality also uses that the realizable set contains zero.
* Distinguished exactness from zero distance to a possibly nonclosed image.
  The explicit finite-dimensional coupled example is unchanged.
* Replayed the 11 exact tests and the 50-test computational harness; the latter
  reached its declared 100% statement-coverage threshold with eight workers.

## v0.1 (2026-09-08, internal review pass 1) — code review remediation

* **F1: Corrected numerical certification in quotient solver.**
  Resolved false non-zero distance on ill-conditioned systems (such as
  $D = [10^{-10}], \omega = [1.0]$, where the true quotient distance is zero):
  * Added pre-equilibration scaling of columns before LP/QP optimization.
  * Implemented exact projection of the dual witness onto $\ker(D^T)$ via
    QR decomposition with nullspace projection.
  * Hardened certificate verification: replaced absolute column defect with
    relative column orthogonality $\lvert D_{:, j}^T W\rvert / \lVert D_{:, j}\rVert_2 \le \text{tol}$.
  * Deprecated `is_exact_certified` in favor of `is_numerically_certified`.
  * Added adversarial rejections in `code/test_quotient_solver.py` covering
    non-finite values, corrupted residuals, non-contractive witnesses, and
    gap tampering.
* **F2: Qualified mechanization scope across documents.**
  Clarified in front matter, §1, §6, and `local_green_global_red_claim_ledger.md`
  that Lean 4 proofs cover abstract observer theorems and per-edge defect
  calculations, while the six-site graph incidence diagram is established in
  prose and verified by exact integer arithmetic in `code/lgr_replay.py`.
  Classified row LGR-T3 as `PROVEN-MECHANIZED (Edge) + PROSE-REALIZED (Graph)`.
* **F3: Stated missing nontrivial fiber hypothesis in ledger.**
  Updated LGR-T5 to include the explicit nonzero vector hypothesis ($v \ne 0$)
  required by `ObserverVisibility.coverage_of_jointTrivial`. An unwatched
  zero-dimensional fiber ($F(e) = \{0\}$) trivially has zero defect without
  having any watcher.
* **F4: Harmonized theorem 2 tolerance propagation.**
  Updated `check_theorem_2_characterization` in `code/code_theorems.py` to
  propagate the `tol` parameter uniformly to both `system.is_all_green` and
  `is_in_blind_spot`. Added regression test.
* **F5: Enforced evaluator and system structural invariants.**
  * Added `Evaluator.__post_init__` enforcing uniqueness of `watched_interfaces`
    (raising `ValueError` on duplicate interfaces) and validating matrix finiteness.
  * Enforced dimension compatibility between interfaces and evaluators in
    `System.add_interface` and `System.add_evaluator`.
  * Added comprehensive validation tests in `code/test_core.py`.
* **F6: Hardened CLI failure announcement and exit codes.**
  Updated `code/code_cli.py`: `main()` aggregates all check results, returns
  exit code 1 and logs failing checks on any failure, and returns exit code 0
  with confirmation only when all checks pass. Added CLI error path test in
  `code/test_cli.py`.
* **Editorial, theoretical, and test suite improvements:**
  * Renamed §4 remark heading to "Raw inconsistency and irreparable quotient defect."
  * Explicitly listed all six directed interfaces in §3 Theorem 3:
    $e_{01}^0 = (x_{01}, u_0)$, $e_{01}^1 = (x_{01}, u_1)$, $e_{12}^1 = (x_{12}, u_1)$,
    $e_{12}^2 = (x_{12}, u_2)$, $e_{20}^2 = (x_{20}, u_2)$, and $e_{20}^0 = (x_{20}, u_0)$.
  * Harmonized evaluator indices across text and theorems to $\{0, 1, 2\}$.
  * Provided explicit proofs for Theorem 4 (no recovery modulus) and Theorem 6
    (coupled witness sufficiency without necessity).
  * Added remark on quantitative soundness bounds on finite-dimensional spaces
    via unit sphere compactness: $I(s) \le C \max_\alpha J^\alpha(s)$.
  * Rephrased §4 category distinction prose to eliminate forbidden rhetoric.
  * Relabeled nonlinear manifold perturbation test in `code/test_quotient_solver.py`
    as transverse perturbation $p(\alpha) = [\sin(\alpha), 0]^T$ with exact
    $L_1$ bound $\le \epsilon$.
  * Re-established 100% statement coverage across all 6 computational modules
    (54 passed, 47 subtests passed, 584 statements, 0 missing).
  * Synchronized `manifest.json`, `SHA256SUMS`, and recompiled PDF via Pandoc.

## v0.1 (2026-09-09, internal review pass 2) — computational supplement remediation

* **Theorem 6 replacement proof (site state correction):**
  * Corrected the interface defect derivation in the proof of Theorem 6 (`local_green_global_red.md`). Under zero translation maps $r_{e_0} = r_{e_1} = 0$, the interface defect is $\Delta(s)_{e_i} = r_{e_i} s(a_i) - s(b) = -s(b)$, which evaluates identically to $-s(b)$ on both interfaces $e_0$ and $e_1$, independent of the site states $s(a_0), s(a_1)$.
  * Replaced the proof text with the direct single-site evaluation proof, recompiled PDF via Pandoc/xelatex, and confirmed Lean mechanized parity in `ObserverVisibility.Coupled.allGreen_forces_zero`.
* **Requested tolerance certification & exact recovery:**
  * Fixed quotient solver numerical certification in `code/code_quotient_solver.py`: `is_numerically_certified` now requires the duality gap to satisfy `gap <= tol` (the caller-requested tolerance) rather than a hardcoded $10^{-5}$ threshold, and requires the dual certificate norm to satisfy $\lVert W\rVert \le 1.0 + \text{tol}$.
  * For ill-conditioned systems where requested tolerance exceeds machine floating-point precision (e.g., $D = [[1, 1], [0, 10^{-13}]], \omega = [0, 10^{-6}], \text{tol} = 10^{-12}$), the numerical solver appropriately reports `is_numerically_certified = False` and non-zero residual.
  * Verified that exact rational elimination via `solve_exact_repair` resolves the true quotient distance as exactly zero with exact rational repair $\alpha = (-10^7, 10^7)$.
* **SVD numerical rank cutoff on redundant columns:**
  * Replaced strict positivity threshold `S > 0.0` in `_project_dual_witness` and `verify_certificate` with standard NumPy floating-point cutoff `S[0] * max(m, n) * eps`.
  * Prevents machine roundoff singular values (e.g. $3.35 \times 10^{-17}$) on redundant/collinear columns ($D_2 = [[1, 1], [1, 1]]$ vs $D_1 = [[1], [1]]$) from being classified as full row rank, ensuring dual witness certification parity.
* **Theorem 2 & 5 operator theoretical bounds diagnostics:**
  * In `code/code_theorems.py`, updated `diagnose_theorem_2` to test consistency against operator theoretical bounds rather than unscaled pointwise thresholds, correctly handling anisotropic contractive measurements (e.g., $Q = \operatorname{diag}(0.1, 1)$ with defect $(0, 5\times 10^{-8})$) and multi-interface aggregation (summed evaluator scores).
  * Added `compute_recovery_constant` and updated `check_theorem_5_sufficiency` to verify quantitative recovery bound $I(s) \le C \max_\alpha J^\alpha(s) + \text{tol}$ for approximate green assignments.
* **Metadata and manifest reconciliation:**
  * Synchronized version labels across deposit files.
  * Recomputed SHA-256 digests in `SHA256SUMS`.

## v0.1 (2026-09-09, internal review pass 3) — layout, provenance, notation, and proof additions

* **Margin and text overflow remediation:**
  * Replaced the wide two-column declaration table in §6 with a clean full-width markdown list grouped by result and subnamespace.
  * Replaced the inline Python code block in §6 with the unit-scale formula $I(s_1)=6, (J^0(s_1), J^1(s_1), J^2(s_1))=(0,0,0)$ and explicit reference to `code/lgr_replay.py`.
  * Preserved §4 heading together with the Soundness Criterion displayed equation on Page 5 via clean page break.
* **Anchor provenance and DOI synchronization:**
  * Updated §7 to cite the published Zenodo release v6.3 Pre-Print (issued 2026-09-04, version DOI [10.5281/zenodo.22289548](https://doi.org/10.5281/zenodo.22289548) [1], concept family DOI 10.5281/zenodo.18896776).
  * Excised dead/moving GitHub line links and updated §5 additive-diagnostic bullet to cite [1].
  * Added formal `## References` section citing Carroll (2026) [1] and Boyd (2008) [2].
* **Explicit index sets, assignment/defect spaces, and cochain norms:**
  * Defined finite index sets $X, E, A$ in §1 while establishing that state spaces $F(x)$ are real normed vector spaces.
  * Explicitly defined assignment space $C^0 := \prod_{x\in X} F(x)$, defect space $C^1 := \prod_{e\in E} F(a(e))$, linear defect operator $(Ds)_e = r_e s(b(e)) - s(a(e))$, sum norm $\lVert\omega\rVert_{1,E}$, and quotient distance functional $\Phi(\omega) := \inf_{t\in C^0} \lVert\omega - Dt\rVert_{1,E}$.
* **Self-contained mathematical justifications:**
  * Added short proof for Theorem 2 (All-Green characterization via normed kernel vanishing).
  * Added short proof for Master Soundness Criterion ($\operatorname{im} D \cap K = \{0\}$).
  * Added finite-dimensional quantitative recovery proof via unit sphere compactness ($C = 1/m$).
  * Added elementary lower bound derivation $|1+\alpha| + |\alpha-1| \ge 2$ for the quotient distance remark.
  * Connected soundness null-space injectivity to standard linear observability (Boyd EE263 [2]).
* **Editorial sharpening and scope clarification:**
  * Clarified §6 formalization boundaries for Theorem 3, removing unreferenced Minkowski/nonlinear discussion from prose.
  * Excised historical review/retraction language from §3 and §4, sharpening non-independence scope of overlap sites and bounded family constraints ($I(s) \le 2B|E|$).
  * Replaced "What this note shows, in one paragraph" with the concise "Why this matters" section; separated metadata lines in front matter.
* **Verification and rendering:**
  * Verified all 9 rendered pages in `local_green_global_red.pdf` for margin conformance and visual integrity.

## v0.1 Pre-Print (2026-09-09, release candidate) — first-publication readiness, declaration list rendering, and verifier hardening

* **Consistent publication release version (v0.1 Pre-Print):**
  * Set manuscript YAML to `version: "v0.1"` and visible status line to `**Status:** v0.1 Pre-Print · **License:** CC-BY-4.0`.
  * Set `local_green_global_red_claim_ledger.md` identity to `Canonical version: v0.1 Pre-Print (2026-09-09)`.
  * Set `README.md` title and table entries to `v0.1 Pre-Print`.
  * Set `manifest.json` version to `"v0.1"`, `.zenodo.json` version to `"0.1"`, and `pyproject.toml` version to `"0.1.0"` with description `(v0.1 Pre-Print)`.
  * Clarified throughout that this paper has never been published before; all preceding change log entries represent internal pre-publication drafts, reviews, and remediation passes.
* **Declaration list layout repaired (§6):**
  * Added blank lines between bold headings and declaration bullet lists in §6 to ensure standard Markdown parsing into LaTeX bullet lists in Pandoc/XeLaTeX.
  * Changed opening sentence from "The table below maps..." to "The declaration list below maps...".
  * Verified that page 8 declarations render entirely within text margins without horizontal overflow.
* **Narrowed six-site graph realization claim:**
  * Replaced §6 sentence and ledger row LGR-T3 scope with: "For Theorem 3, the Lean declarations cover the edge-level defect calculations described below. The six-site graph realization follows from the explicit assignment and calculation in §3. The exact Python replay checks the resulting edge-cochain arithmetic; it does not independently reconstruct the graph incidence operator."
* **Quotient solver & verifier remediation:**
  * In `code/code_quotient_solver.py`, implemented the exact rational repair bridge via `solve_exact`: when $D$ has discarded singular directions ($0 < S \le \text{cutoff}$), exact elimination resolves whether $\omega \in \operatorname{im}(D)$ in exact arithmetic, returning validated zero-distance repairs and never certifying a false positive distance.
  * In `verify_certificate`, enforced strict finiteness checks across all intermediate matrix products, residuals, norms, defect bounds, and duality gaps before tolerance comparisons, correctly rejecting non-finite or overflowing candidates (e.g. $10^{200}$).
  * Excised unconditional `dist < 1e-15` shortcut in `_solve_l2` to respect requested tolerances, and enforced duality gap tolerance on all return paths.
  * Added three review counterexamples to regression suite in `code/test_quotient_solver.py`.
* **Notebook synchronizations:**
  * In `003_soundness_coupling_and_quotient_defect.ipynb`: replaced Theorem 6 derivation in Markdown cell 5 with the corrected single-site defect formulation ($\Delta(s)_{e_i} = -s(b)$), matching §3. Updated code cells 4 and 6 to report example checks passed. Replaced "exact LP" with floating-point linear programming estimation in cell 7 and 8. Updated synthesis takeaways 2 and 3.
  * In `001_intro_and_monitoring_blindspots.ipynb`: replaced formal verification phrasing in code cell 7 and 9 with numerical passivity and diagnostic wording.
  * In `002_false_green_and_no_recovery.ipynb`: sharpened overlap construction sentence in Markdown cell 2 and updated takeaway 2.
  * Verified that all three notebooks execute cleanly from start to finish.
* **Deposit verifier hardened (`verify_deposit.py`):**
  * Added mandatory verification of required replay files (`code/lgr_replay.py`, `code/test_lgr_replay.py`).
  * Enforced execution tracking across all 11 required baseline tests, rejecting empty suites, skipped tests, or incomplete fixtures.
  * Added unit test coverage for verifier branches in `code/test_cli.py`.
* **Test suite and coverage verification:**
  * Full computational harness expanded to 96 passed tests (49 subtests passed), achieving 100.00% statement coverage across all 7 modules (1020/1020 statements covered).
  * Recomputed SHA-256 digests for all 36 tracked files in `SHA256SUMS`.

## v0.1 Pre-Print (2026-09-09, publication review remediation) — numerical range hardening, column redundancy elimination, and verifier deposit alignment

* **Item 1: Norm underflow/overflow and invalid numerical results:**
  * Implemented `scaled_euclidean_norm` ($s \cdot \sqrt{\sum (v/s)^2}$) in `code/code_core.py` and `code/code_quotient_solver.py`, and integrated it across `code/code_blind_spots.py` and `code/code_theorems.py` to preserve representable values without floating-point underflow to zero or intermediate overflow to infinity.
  * In `code/code_core.py`, added range validation in `compute_norm` for $L_1, L_2, L_\infty$ (raising `ValueError` when computed norms exceed representable finite range) and in `compute_global_inconsistency` and `Evaluator.compute_score`.
  * In `code/code_quotient_solver.py` (`_solve_l2`), prevented underflow (such as $5 \times 10^{-200}$) from bypassing residual validation into zero-distance certification, ensuring nonzero residuals cannot be certified as zero distance. Added independent 1D oracle regression against $\operatorname{abs}(\omega[0])$ and verified rejection of fake zero-distance certificates.
  * In `code/code_theorems.py` (`check_theorem_1_passivity`), added upfront finiteness validation on $I(s)$ and $J^\alpha(s)$, detecting passivity failure on expanding measurements with large inputs ($10^{200}$) and rejecting non-finite candidates.
  * In `code/code_quotient_solver.py` exact-repair fallback, handled `(OverflowError, ValueError)` during float conversion of exact rational repair vectors (e.g., $D = [[1, 1], [0, 10^{-310}]], \omega = [0, 1]$), returning an uncertified `QuotientResult` instead of raising an unhandled exception.
  * In `code/test_quotient_solver.py`, corrected `test_verification_intermediate_overflow_rejected` to provide consistent primal data ($r = \omega - D\alpha$) while testing intermediate norm overflow rejection.
* **Item 2: Redundant matrix columns in SVD:**
  * Implemented `_exact_pivot_columns` in `code/code_quotient_solver.py` using exact Gauss-Jordan elimination over $\mathbb{Q}$ (`fractions.Fraction`) to identify the independent column basis $D_{\text{basis}}$ before floating-point SVD.
  * Solved optimization on $D_{\text{basis}}$ and zero-padded optimal coefficients back to the full $n$-dimensional space, preserving residual identity $\omega - D\alpha = \omega - D_{\text{basis}}\alpha_{\text{basis}}$ and original column dimensions.
  * In `_project_dual_witness` and `verify_certificate`, evaluated SVD singular value cutoffs on $D_{\text{basis}}$, eliminating LAPACK singular roundoff rejections ($\sim 3.35 \times 10^{-17} \le \text{cutoff}$) on redundant columns while preserving near-singular full-rank regression behavior ($D = [[1, 1], [0, 10^{-16}]]$ returning 0 distance in all three norms).
* **Item 3: Verifier alignment, full test suite pass, and notebook verification:**
  * Reconciled root `verify_deposit.py` with the exact 11 baseline replay tests and required deposit files.
  * Full computational harness expanded to 99 passed tests (49 subtests passed), achieving 100.00% statement and branch coverage across all 7 modules (1118/1118 statements covered).
  * Executed all 3 Jupyter notebooks (`001_intro_and_monitoring_blindspots.ipynb`, `002_false_green_and_no_recovery.ipynb`, `003_soundness_coupling_and_quotient_defect.ipynb`) with zero errors.
  * Recomputed SHA-256 digests for all 36 tracked files in `SHA256SUMS`, passing all 4 deposit verifier checks in `verify_deposit.py`.
  * Added PEP 517/518 build-system and setuptools py-modules discovery to `pyproject.toml`, ensuring pip installation without flat-layout package discovery errors in fresh downstream environments.

## v0.1 Pre-Print (2026-09-09, post-review revisions) — Lean coverage qualification, witness notation separation, documentation sync, and verifier expected-failure rejection

* **Rejection of expected failures in deposit verifier:**
  * In `verify_deposit.py`, added an explicit check rejecting non-empty `result.expectedFailures` before issuing the verification success receipt.
  * Added regression test `test_verify_deposit_main_expected_failure` in `code/test_cli.py`. Full test suite now passes with 100 tests (49 subtests passed) and 100.00% statement and branch coverage across all 7 modules (1118/1118 statements).
* **Separation of target severity from amplitude in witness notation:**
  * In `local_green_global_red.md` (Theorem 3), defined $s^{(\lambda)}$ for the amplitude-indexed assignment ($I(s^{(\lambda)}) = 6|\lambda|$) and retained $s_R := s^{(R/6)}$ for the severity-indexed assignment ($I(s_R) = R$).
  * In §6 last paragraph, updated receipt notation to unit amplitude $I(s^{(1)}) = 6$ with score vector $(0, 0, 0)$.
  * Recompiled `local_green_global_red.pdf` via Pandoc/XeLaTeX (verified 9 rendered pages without overflow).
* **Alignment of Lean coverage claims in supporting documents:**
  * In `README.md` and `local_green_global_red_claim_ledger.md`, replaced blanket mechanization statements with qualified scope: Lean covers abstract observer statements and edge-level defect calculations; the six-site graph realization is established by the explicit construction in §3; exact Python replays check finite-instance arithmetic; the finite-dimensional quantitative recovery bound is proved in prose.
  * In `local_green_global_red_claim_ledger.md`, added row `LGR-T5B` for the finite-dimensional quantitative recovery bound (labeled PROVED IN PROSE).
* **Documentation and path synchronization:**
  * In `README.md`: synchronized test counts in contents table and harness command comment to reflect 100 passed tests (49 subtests passed) with 100% coverage gate; updated Lean build pointer to shipped `lean4/README.md`; updated anchor publication record reference to v6.3; specified the scalar variant for the coupled distance-2 example.
  * In `local_green_global_red_claim_ledger.md`: updated second Lean source paragraph to reference declaration inventory in `manifest.json`; documented the coordinate/evaluator relabeling convention in row LGR-T6.

## v0.1 Pre-Print (2026-09-09, final Zenodo readiness pass) — metadata, Lean replay, and integrity closure

* **Publication metadata closure:**
  * Expanded `.zenodo.json` with the exact version DOI for the anchor release, retained the concept DOI, added seven keywords, and reshaped the description as abstract, why-care, and nonclaims text with no fake DOI.
  * Replaced stale live-document references in the Lean README with shipped deposit files (`local_green_global_red_claim_ledger.md` and `manifest.json`).
  * Corrected claim-ledger table/text defects and removed a stale internal-review "republication" phrase from the change log.
* **Lean package closure:**
  * Added `lean4/lake-manifest.json` to the intentional deposit surface and documented it in `README.md`, `lean4/README.md`, and `manifest.json`.
  * Preserved `po000_l004_observer_visibility.lean` as the byte-identical anchor snapshot (SHA-256 `aa34acc95bf399ac085ee4fcc379f6490e691e4bcb557d4ebe24200b6230f295`), including its two documented unused-simp-argument lint warnings.
  * Removed the same redundant simp arguments from the deposit-owned `observer_visibility.lean`, updated its provenance SHA-256 to `9585ff8f40d0c2f5fa45c3086bd1199fe4a65c37d94ba4af3643e7261000efec`, and recompiled it in the final Lake replay.
  * Replayed `lake exe cache get! observer_visibility.lean po000_l004_observer_visibility.lean` in a short Windows path: exit 0, 8691 cached files decompressed.
  * Replayed `lake build ObserverVisibility` against the exact shipped Lean sources: exit 0, `Build completed successfully (8709 jobs)`, all `#print axioms` reports within `{propext, Classical.choice, Quot.sound}`.
* **Code verification closure:**
  * Replayed the pure-stdlib exact tests with `py -3 -m unittest discover -s code -p "test_lgr_replay.py"`: 11 tests, OK.
  * Replayed `py -3 code\lgr_replay.py`: deterministic receipt `I=6 J=[0, 0, 0] coverage=full 6lam-checks=pass coupled=forced phi=2`.
  * Replayed the optional computational harness in a temporary Python 3.12 uv environment outside the deposit tree: 100 passed tests, 49 subtests passed, 100.00% coverage across the seven harness modules.

## v0.1 Pre-Print (2026-09-10, Zenodo release assembly and readiness review closure) — complete 37-file payload closure, license inclusion, Lake project verification, and layout normalization

* **Release payload closure (37 files):**
  * Included `LICENSE` (full text of Creative Commons Attribution 4.0 International, CC-BY-4.0) at the deposit root, resolving review blocker.
  * Shipped complete Lake project support files under `lean4/` (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, and `README.md`) alongside `observer_visibility.lean`, `po000_l004_observer_visibility.lean`, and `PROVENANCE.md`, enabling full local replay of Lean 4 builds against `leanprover/lean4:v4.34.0-rc1`.
  * Included all three interactive Jupyter notebooks under `jupyter_notebooks/` (`001_intro_and_monitoring_blindspots.ipynb`, `002_false_green_and_no_recovery.ipynb`, `003_soundness_coupling_and_quotient_defect.ipynb`).
  * Reconciled total tracked payload count to 37 files across the deposit (10 root files + 17 code + 3 notebooks + 7 lean4).
* **Historical layout reference normalization:**
  * Explicitly marked legacy path references (`code/tests/`, `code/tests/test_lgr_replay.py`, `code/pyproject.toml`) in historical entries as earlier internal staging layouts superseded by `code/test_lgr_replay.py` and root `pyproject.toml`.
  * Clarified that legacy `docs/` artifacts from parallel build (a) were consolidated into canonical root documentation (`README.md`, `local_green_global_red_claim_ledger.md`, `manifest.json`, `.zenodo.json`).
* **Publication date reconciliation:**
  * Updated `.zenodo.json` publication date to `2026-09-10`.
  * Synchronized `README.md`, `manifest.json`, and `local_green_global_red_claim_ledger.md` to document both the manuscript completion date (`2026-09-09`) and Zenodo release deposit date (`2026-09-10`).
  * Retained exact byte identity of `local_green_global_red.pdf` and manuscript markdown `local_green_global_red.md` (dated 2026-09-09) to preserve verified visual formatting without pagination or font shifts.
* **Integrity verification pass:**
  * Recomputed official `SHA256SUMS` across all 37 payload files.
  * Executed `python verify_deposit.py`: passed 4/4 checks (37 files verified, 11 tests passed, all exact values matched).
  * Executed `python code/run_tests.py`: 100 passed tests, 49 subtests passed, 100.00% statement and branch coverage (1118/1118 statements).

## v1.0.0 (2026-09-13) — Consolidation into LGGR Foundational Series

* **Relocation to Foundational Series:** Moved package from `002_projection_obstruction/029_local_green_global_red` to `001_finite_obstruction_calculus/012_local_green_global_red_foundational_series/parts/lggr_v_local_green_global_red` as Part V of the unified master monograph.
* **Canonical document naming:** Renamed primary documents to `lggr_v_local_green_global_red.md`, `lggr_v_local_green_global_red_claim_ledger.md`, and `lggr_v_local_green_global_red_change_log.md`.
* **Cross-reference synchronization:** Reconciled series paths and sibling metadata links.

## Local repair (2026-10-09) — rational Minkowski identities, no version bump

* **Version.** Canonical version remains v1.3.0 (2026-10-05). No new DOI and no new deposit ZIP. `lggr_v_local_green_global_red_2026-10-05.zip` is unchanged.
* **LGR-T5B.** Withdrawn as a non-claim of this deposit. The compact-sphere existence argument remains visible and is not a Lean theorem here. `compute_recovery_constant` remains a singular-value formula and is not that infimum.
* **LGR-R2, LGR-R3, LGR-R4.** The rational identities are proved in `lean4/minkowski_repair.lean`, which is not a Lake root, and checked by exact `Fraction` replays in `code/lgr_replay.py`. Square-root symbols name the proved squares. The default verifier elaborates that Lean file with the pinned toolchain binary and does not run `lake`.
* **PDF.** `lggr_v_local_green_global_red.pdf` was rebuilt from the repaired tex with pdfLaTeX (21 pages). Earlier rows in this log that still call the recovery bound proved in prose are history.


## v1.3.1 (2026-10-10) — targeted republication consistency repair

* Restore LGR-T5B as proved in prose for a finite-dimensional realizable defect space, with its zero-space branch and explicit nonzero-space qualification for the normalized infimum. Preserve the narrower ambient-injectivity SVD helper contract.
* Reconcile the three mathematical Lean sources and 19 rational repair reports. Separate current manuscript claims from supplementary cycle, holonomy, redundancy, non-linear, and norm-chain development; distinguish real written proofs from Rat/squared-Euclidean formalization.
* Use manifest.json as canonical release identity and publication description; generate both Zenodo metadata files and descriptions, with identity/license drift checks. Record the licenses actually shipped: CC BY 4.0 for text/figures/docs and Apache 2.0 for code/Lean/notebooks/tooling. Earlier license entries above describe historical decisions, not the current LICENSE-CODE bytes.
* Accept flat code/test_*.py named targets while rejecting unsafe paths, empty collections, and failing tests. Validate the exact compiler release, isolate standalone outputs, and compare the optional Lake census by declaration name and axiom set. Missing pinned build resources remain verification failures.
* Regenerate TeX/PDF from the canonical Markdown, replacing the stale derived manuscript. Deterministic archive names and member timestamps use the release date rather than the rebuild day. Release checks do not constitute an external upload or new publication authority.

## v1.3.2 (2026-10-15) — release metadata, link, and prose hygiene synchronization

* Synchronized release date (`2026-10-15`) and version (`1.3.2`) across `lggr_v_local_green_global_red.md`, `manifest.json`, `README.md`, `pyproject.toml`, `zenodo_metadata.json`, `.zenodo.json`, `lggr_v_local_green_global_red_claim_ledger.md`, and `lggr_v_local_green_global_red_change_log.md`.
* Replaced relative Markdown file links in the manuscript header with inline code identifiers and removed internal governance boilerplate.
* Rebuilt `lggr_v_local_green_global_red.tex`, `lggr_v_local_green_global_red.pdf`, `MANIFEST.sha256`, `SHA256SUMS`, and `lggr_v_local_green_global_red_2026-10-15.zip`.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_claim_ledger.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_claim_ledger.md`
- sha256: `2c60b53d3c270c531d91e7c6296d03fe0ca113a5ec8c611c4c5101aa91659fd2`
- words: 2736

```markdown
# Claim ledger — Local Green, Global Red (Part V)

**Paper key:** `001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_v_local_green_global_red`  
**Paper ID:** `lggr_v_local_green_global_red` (formerly `029_local_green_global_red` / `PO-029`)  
**Paper:** `lggr_v_local_green_global_red.md`  
Identity: LGR · Canonical version: 1.3.2 (2026-10-15) · License: CC-BY-4.0  
Author: Jeremy H. Carroll  
Scope: This ledger classifies claims and maps each statement to its formal or computational evidence.

Claim types used here, in plain words: **PROVEN-MECHANIZED** means the
statement, at the stated generality, is a Lean 4 theorem whose axiom report
is within `{propext, Classical.choice, Quot.sound}`; **FINITE COMPUTATION**
means an exact finite-instance arithmetic replay exists in `code/` and is
pinned by exact rational equality in `code/test_lgr_replay.py`.

**Python evidence ceiling.** We distinguish two Python suites in `code/`:
(1) The exact finite-instance replays (`code/lgr_replay.py` and
`code/test_lgr_replay.py`), which compute strictly with standard-library
`fractions.Fraction` and integers (zero floats, zero numerical tolerances) to pin
every constant the note names.
(2) The numerical verification harness (`code/code_*.py` and `code/test_*.py`),
which implements linear programming and duality certification in floating-point
arithmetic under declared tolerances.
Neither suite establishes for-all quantified theorems — no finite run can. The
note gives mathematical proofs of its stated results, with accompanying Lean 4
declarations for the abstract observer statements and explicit defect
calculations. The six-site graph realization is established by the assignment
and calculation in §3. Exact Python replays check the resulting finite-instance
arithmetic. The declaration map specifies the extent of formalization for each
result. The finite-dimensional quantitative recovery bound is proved in prose by compactness, under finite-dimensionality of the realizable defect space; it is not Lean-mechanized.

**Lean bindings.** The canonical copy of
`po000_l004_observer_visibility.lean` lives in the anchor estate of the
paper *Projection Obstruction for Factorized States* (published on Zenodo
as v6.3 Pre-Print, 2026-09-04, version DOI 10.5281/zenodo.22289548; concept DOI 10.5281/zenodo.18896776).
`lean4/po000_l004_observer_visibility.lean` in this deposit is a
**byte-identical snapshot at anchor v6.3**
(SHA-256 in `lean4/PROVENANCE.md` and `SHA256SUMS`). It compiles standalone
against `leanprover/lean4:v4.34.0-rc1` with Mathlib; the packaging-time
compile exited 0, every one of the fourteen `#print axioms` reports is
within `{propext, Classical.choice, Quot.sound}`, and there is no `sorry`.
The verbatim receipt is in `lean4/PROVENANCE.md`.

*Second Lean source (2026-08-31 union).* The deposit also ships
`lean4/observer_visibility.lean`, this deposit's own mechanization from the
parallel full-package build: the same core declarations without the
`PO000.` prefix, **plus** the joint (score-vector) form of LGR-T4
(`ObserverVisibility.ThreePatch.vector_no_recovery_modulus`), the master
soundness criterion (`master_soundness_iff`), the Minkowski quotient
chains, and the non-linear evaluation bounds. Verified by compilation on
2026-08-31: exit 0, 43 `#print axioms` reports, all within
`{propext, Classical.choice, Quot.sound}`, no `sorry`; receipt in
`lean4/PROVENANCE.md` (Part 2), machine-readable declaration inventory in
`manifest.json`. On 2026-10-05 the file was extended with the supplementary cycle
namespace `ObserverVisibility.CycleBlindSpot` and rebuilt with `lake build`
against the pinned toolchain: exit 0, 53 reports, all within the same three
axioms, no `sorry` (receipt in `lean4/PROVENANCE.md`, Part 3). Later on
2026-10-05 it was extended again with the invertible-translation extension
of that supplementary development and the `ObserverVisibility.Redundancy` namespace and rebuilt
the same way: exit 0, 67 reports, same three axioms, no `sorry` (receipt in
`lean4/PROVENANCE.md`, Part 4).

## Claim matrix

Lean names below are fully qualified in `ObserverVisibility` or `MinkowskiRepair`. The latter source reports 19 rational declarations independently of the two Lake roots. Cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments in the observer source are supplementary, not additional numbered theorems in the current manuscript.
Python names refer to `code/lgr_replay.py`, `code/test_lgr_replay.py`,
and the numerical suite under `code/`.

| ID | Claim | Type | Hypotheses / scope | Lean source file | Lean declaration | Python replay |
| --- | --- | --- | --- | --- | --- | --- |
| LGR-T1 | Every evaluator score is bounded by the global inconsistency, `J^a(s) <= I(s)`; hence global consistency forces every evaluator green | PROVEN-MECHANIZED | Arbitrary finite interface set, seminormed fibers, contractive measurements | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.tally_le_rawNorm`, `ObserverVisibility.localGreen_of_globalGreen` | None needed: an inequality over arbitrary carriers is not a finite computation. Recorded as *mechanized general statement, no finite replay applicable*. |
| LGR-T2 | The family is All-Green iff every interface defect lies in that interface's blind spot (joint watcher kernel) | PROVEN-MECHANIZED | Same generality as LGR-T1 | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.allGreen_iff_kernel` | `test_lgr_replay.py::test_coupled_blind_spots_nontrivial` exercises the kernel-membership direction on a finite instance (a nonzero blind-spot vector measured as 0). |
| LGR-MSC | Master Soundness Criterion: All-Green forces `I = 0` iff `im(D) ∩ prod_e K_e = {0}` | PROVEN-MECHANIZED, CONDITIONAL | Explicit `hnorm_zero` on the supplied realizable set; the displayed equality also uses `0 ∈ im(D)`. Not arbitrary seminormed fibers without separation. | `lean4/observer_visibility.lean` | `ObserverVisibility.master_soundness_iff` | No finite replay of the general iff is claimed; the sufficient condition and coupled example are separate instances. |
| LGR-T3 | Three-patch witness: 6 sites (3 component, 3 overlap), 6 interfaces, every one watched, All-Green, yet `I = 6` (at scale 1) | PROVEN-MECHANIZED (Edge) + PROSE-REALIZED (Graph) + FINITE COMPUTATION | The explicit six-site system ($s(u_i) = \lambda e_i, s(x_{ij}) = 0$, identity translations); per-edge cochain scaling mechanized; six-site graph realization established in prose; resulting edge-cochain arithmetic checked by exact rational replay | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.ThreePatch.three_patch_witness`, `ObserverVisibility.ThreePatch.rawNorm_scaled`, `ObserverVisibility.ThreePatch.scaledDefect_is_section_defect` | `three_patch_*` in `lgr_replay.py`; tests pin `I == Fraction(6)` exactly and `J == (0, 0, 0)` exactly (`test_lgr_replay.py::test_three_patch_I_is_exactly_6`, `test_lgr_replay.py::test_three_patch_all_green`, `test_lgr_replay.py::test_three_patch_every_interface_watched`). |
| LGR-T4 | Scaling: `I(s_lam) = 6\|lam\|` exactly; **no finite-valued function** `f` satisfies `I(s) <= f(max_a J^a(s))` over this family | PROVEN-MECHANIZED + FINITE COMPUTATION | The fixed witness family of LGR-T3; the no-recovery statement quantifies over all finite-valued functions `f` | `lean4/observer_visibility.lean` (both), `lean4/po000_l004_observer_visibility.lean` (max only) | `ObserverVisibility.ThreePatch.no_recovery_modulus`, `ObserverVisibility.ThreePatch.vector_no_recovery_modulus` | `test_lgr_replay.py::test_scaling_is_six_lambda` pins `6*\|lam\|` at exact Fraction scales including a negative one; `test_lgr_replay.py::test_no_recovery_witness_defeats_f` replays the Lean witness `lam = (\|f0\|+1)/6`: All-Green and `I > f0`. |
| LGR-T5 | Full coverage + trivial joint kernel on every interface => All-Green implies `I(s) = 0`; and joint triviality implies coverage given a non-zero vector on each fiber | PROVEN-MECHANIZED | Arbitrary carriers, as LGR-T1; for the coverage consequence (`coverage_of_jointTrivial`), requires a non-trivial fiber ($v \ne 0$) | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.rawNorm_eq_zero_of_allGreen`, `ObserverVisibility.coverage_of_jointTrivial` | No finite replay applicable (general statement); noted as such. |
| LGR-T5B | Finite-dimensional quantitative recovery: soundness implies a finite $C>0$ with $I(s)\le C\max_\alpha J^\alpha(s)$. For nonzero $Y=\operatorname{im}D$, $c=\min_{\omega\in Y,\|\omega\|_{1,E}=1}p(\omega)>0$ and $C=c^{-1}$ | PROVED IN PROSE — FINITE-DIMENSIONAL — NOT LEAN-MECHANIZED | Fixed finite-dimensional realizable defect space $Y$, normed fibers, continuous linear measurements, soundness. If $Y=\{0\}$ use $C=1$; the normalized infimum over $I(s)=1$ is asserted only for nonzero $Y$ | None | None; written compactness proof in §4 | `compute_recovery_constant` is an ambient edgewise-injectivity SVD sufficient-condition helper, not this optimum; it may return infinity when recovery holds through coupling. |
| LGR-T6 | Coupled two-edge witness: full coverage, nontrivial blind spot on **every** interface, yet All-Green forces `I = 0` — so the LGR-T5 condition is sufficient but **not** necessary | PROVEN-MECHANIZED + FINITE COMPUTATION | The explicit coupled system (zero restrictions through one shared site; section-realized defects) | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.Coupled.full_coverage`, `ObserverVisibility.Coupled.joint_kernel_nontrivial`, `ObserverVisibility.Coupled.allGreen_forces_zero` | Tests pin: both edge defects equal `-s(x)` (`test_coupled_defects_are_coupled`), tallies $(\lvert s(x)_1\rvert, \lvert s(x)_0\rvert)$ under the replay convention where watcher 0 reads coordinate 1 and watcher 1 reads coordinate 0 (transposing the two evaluators from the manuscript convention $(\lvert s(x)_0\rvert, \lvert s(x)_1\rvert)$; pinned by `test_coupled_tallies_read_the_other_coordinate`), zero tallies force `s(x) = 0` hence `I = 0` plus the contrapositive (`test_coupled_all_green_forces_zero`), and a nonzero blind-spot vector measured as 0 (`test_coupled_blind_spots_nontrivial`). |
| LGR-R1 | Irreparability remark: on the scalar coupled system, `omega = (1, -1)` is outside `im(D)`, with quotient projection `Phi(omega) = inf_t | | omega - Dt | | _1 = 2` attained at `alpha = 0`; distinct from section defects where`Phi(Delta(s)) = 0` | PROVEN-MECHANIZED + FINITE COMPUTATION | The scalar coupled diagram; repairs range over all overlap values | `lean4/observer_visibility.lean`, `lean4/po000_l004_observer_visibility.lean` | `ObserverVisibility.QuotientWitness.repair_mass_ge_two`, `ObserverVisibility.QuotientWitness.repair_mass_attained`, `ObserverVisibility.QuotientWitness.omega_not_exact` | `test_repair_mass_min_is_exactly_2` pins mass `>= 2` on sampled exact alphas, mass `== 2` at `alpha = 0`, and `phi_lower_bound() == Fraction(2)`; `test_omega_not_exact` pins non-exactness. |
| LGR-R2 | Infimal Minkowski repair distances: for `omega = (1, -1)` and residual `r(alpha) = (1+alpha, alpha-1)`, `Phi_1 = 2`, the squared Euclidean infimum is `2` (named `Phi_2 = sqrt(2)`), and `Phi_infinity = 1`. The value 2 is attained on `[-1, 1]`; the squared value `2` and the value `1` are attained only at `alpha = 0` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Real repairs in the prose proof; rational repairs in Lean and Fraction replay. One cochain and the diagonal repair line `{(-alpha, -alpha)}`. Not a general norm or a non-diagonal image. `sqrt(2)` names the positive square root of the proved square `2`; the real square-root conclusion is proved in prose and not mechanized here. `quotient_attained_minkowski_chain` evaluates only at `alpha = 0` and is not this infimum. Every scalar pair on this image is LGR-R3 | `lean4/minkowski_repair.lean` | `MinkowskiRepair.r2_l1_iff`, `MinkowskiRepair.r2_l2_sq_iff`, `MinkowskiRepair.r2_linf_iff` | `diag_closed(1, -1)` and `diag_residual` in `lgr_replay.py`; `test_r2_recovers_from_diagonal_closed_form` and `test_diagonal_off_image_is_strict` |
| LGR-R3 | Minkowski distances of a stated scalar cochain: on the same diagonal image `{(-alpha, -alpha)}`, for `omega = (a, b)` with residual `r(alpha) = (a+alpha, b+alpha)`, `Phi_1 = |a-b|` attained for every `alpha` in `[-max(a,b), -min(a,b)]`, the squared Euclidean infimum is `(a-b)^2/2` (named `Phi_2 = |a-b|/sqrt(2)`), and `Phi_infinity = |a-b|/2` attained only at `alpha = -(a+b)/2`. The three distances vanish if and only if `a = b`. The pair `(1, -1)` recovers LGR-R2. Zero-repair equality: `p = 1` iff `ab <= 0`, and the squared `p = 2` norm and `p = infinity` iff `b = -a` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Every real pair in the prose proof; rational pairs in Lean and Fraction replay, on that one diagonal repair line. Not a norm outside `{1, 2, infinity}`, not a non-diagonal image, not a third component, and not a vector-valued fiber. `sqrt(2)` names the positive square root of the proved square. Outside the sign conditions, the zero-repair evaluation remains only an upper bound | `lean4/minkowski_repair.lean` | `MinkowskiRepair.diag_l1_iff`, `MinkowskiRepair.diag_l2_sq_iff`, `MinkowskiRepair.diag_linf_iff`, `MinkowskiRepair.diag_zero_l1_iff`, `MinkowskiRepair.diag_zero_l2_iff`, `MinkowskiRepair.diag_zero_linf_iff`, `MinkowskiRepair.diag_vanish_iff` | `diag_closed`, `diag_residual`, and `zero_repair_norm` in `lgr_replay.py`; `test_diagonal_vanishes_only_when_coordinates_agree` and `test_zero_repair_matches_diagonal_only_on_the_stated_signs` |
| LGR-R4 | Minkowski distances on one non-diagonal line: on `{(-alpha, -2alpha)}`, for `omega = (a, b)` with residual `r(alpha) = (a+alpha, b+2alpha)`, `Phi_1 = |2a-b|/2` attained only at `alpha = -b/2`, the squared Euclidean infimum is `(2a-b)^2/5` (named `Phi_2 = |2a-b|/sqrt(5)`) attained only at `alpha = -(a+2b)/5`, and `Phi_infinity = |2a-b|/3` attained only at `alpha = -(a+b)/3`. The three distances vanish, and the three attainment sets coincide, if and only if `b = 2a`. The pair `(1, -1)` gives `3/2`, squared value `9/5`, and `1`. Zero-repair equality: `p = 1` iff `b = 0`, squared `p = 2` iff `a + 2b = 0`, and `p = infinity` iff `a + b = 0` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Every real pair in the prose proof; rational pairs in Lean and Fraction replay, on that one line through the origin in the direction `(-1, -2)`. Not the scalar coupled diagonal image, not a second direction, not a norm outside `{1, 2, infinity}`, not a third component, and not a vector-valued fiber. `sqrt(5)` names the positive square root of the proved square. Outside the three linear conditions, the zero-repair evaluation remains only an upper bound | `lean4/minkowski_repair.lean` | `MinkowskiRepair.skew_l1_iff`, `MinkowskiRepair.skew_l2_sq_iff`, `MinkowskiRepair.skew_linf_iff`, `MinkowskiRepair.skew_vanish_iff`, `MinkowskiRepair.skew_points_coincide_iff`, `MinkowskiRepair.skew_pair_values`, `MinkowskiRepair.skew_zero_l1_iff`, `MinkowskiRepair.skew_zero_l2_iff`, `MinkowskiRepair.skew_zero_linf_iff` | `skew_closed`, `skew_residual`, and `zero_repair_norm` in `lgr_replay.py`; `test_skew_pair_attains_the_three_closed_values`, `test_skew_vanishes_only_on_the_double_line`, and `test_zero_repair_matches_skew_only_on_the_stated_lines` |

## Scope, exactly

Mirroring the note's §6: **LGR-T1, LGR-T2, LGR-T5** are proved over
*arbitrary* finite interface sets, seminormed state spaces, and contractive
measurements — not only the witnesses. **LGR-T5B** is proved in prose by compactness on the finite-dimensional realizable defect space, including a separate zero-space branch; it is not Lean-mechanized. **LGR-T3, LGR-T4,
LGR-T6, LGR-R1, LGR-R2, LGR-R3, LGR-R4** are the explicit finite systems described, with their exact
constants. **LGR-R2**, **LGR-R3**, and **LGR-R4** have written proofs over the reals and rational identities in `lean4/minkowski_repair.lean`, with Fraction replays. Their real infima and square-root formulas are not Lean-mechanized here. The symbols $\sqrt{2}$ and $\sqrt{5}$ name positive square roots of proved squares. **LGR-R3** covers every real pair in prose and every rational pair in Lean on the diagonal image of **LGR-R2**; it is not a non-diagonal image. **LGR-R4** covers every real pair in prose and every rational pair in Lean on the one line through the origin in the direction `(-1, -2)`. It is not a second direction.

**LGR-MSC** additionally requires `hnorm_zero`: zero raw norm detects the
zero cochain on the supplied set. For arbitrary cochain subsets $S$, the formal
statement establishes that every member of $S$ in the joint kernel is zero ($S \cap K \subseteq \{0\}$);
its set-equality specialization $S \cap K = \{0\}$ requires that zero belongs to that set ($0 \in S$),
which holds for linear subspaces such as $S = \operatorname{im}(D)$. The earlier claim of the same unconditional
seminormed generality as LGR-T1 is withdrawn.

The load-bearing words each point at the Lean declaration that earns them:

* "**no finite-valued function**" (LGR-T4) — `ThreePatch.no_recovery_modulus` quantifies
  over every `f : ℝ → ℝ` and produces, for each, an All-Green
  section-realized defect family with `f 0 < I`. The joint strengthening —
  no `F` of the full score vector either — is
  `ObserverVisibility.ThreePatch.vector_no_recovery_modulus` in the second
  source, quantifying over every `F : (Fin 3 → ℝ) → ℝ`. The earlier claim that
  metric rescaling escapes this theorem is withdrawn. The finite-valued
  restriction excludes the vacuous extended-real upper bound `+∞`.
* "**sufficient but not necessary**" (LGR-T5/T6) — sufficiency is
  `rawNorm_eq_zero_of_allGreen`; failure of necessity is the conjunction
  `Coupled.full_coverage` + `Coupled.joint_kernel_nontrivial` +
  `Coupled.allGreen_forces_zero`, unified by `master_soundness_iff`.
* "**nontrivial fiber for coverage**" (LGR-T5) — `coverage_of_jointTrivial` requires
  the explicit hypothesis `hv : v ≠ 0`. If an interface fiber is zero-dimensional ($F(e)=\{0\}$),
  any defect on that interface is trivially zero even if completely unwatched; nontriviality
  ensures the existence of a non-zero witness vector to detect the presence of a watcher.
* "**exactly 2**" (LGR-R1) — lower bound `repair_mass_ge_two` for every
  repair, attainment `repair_mass_attained` at the zero repair. The test cochain
  $\omega = (1, -1) \notin \operatorname{im} D$ has $\Phi(\omega) = 2 > 0$, whereas
  every valid section defect satisfies $\Phi(\Delta(s)) = 0$.
* "**section defect mechanization**" (LGR-T3) — `scaledDefect_is_section_defect`
  formalizes the per-edge algebraic cochain identity $v = v - 0$ directly on edge-indexed vectors;
  it is distinguished from a formalization of an incidence boundary operator on a full six-site assignment graph.
* "**Minkowski chain at zero repair**" — `MinkowskiQuotient.quotient_attained_minkowski_chain`
  evaluates the residual norms at the zero repair candidate $\alpha = 0$ (yielding $1, \sqrt{2}, 2$ and their chain order).
  That declaration does not establish those values are infima. **LGR-R2** is the rational triple
  $\Phi_1=2$ on $[-1,1]$, squared Euclidean infimum $2$, and $\Phi_\infty=1$ only at $\alpha=0$, in `MinkowskiRepair.r2_l1_iff`, `r2_l2_sq_iff`, and `r2_linf_iff`.
  The $\ell^1$ lower bound $\ge 2$ remains `repair_mass_ge_two`. The symbol $\sqrt{2}$ names the positive square root of the proved square.
  **LGR-R3** extends the same three norms from $\omega=(1,-1)$ to every rational pair on that diagonal image, with formulas $|a-b|$, squared value $(a-b)^2/2$, and $|a-b|/2$. For a general pair, the zero-repair numbers $\|(a,b)\|_p$ remain upper bounds unless $ab\le 0$ (for $p=1$) or $b=-a$ (for the squared $p=2$ norm and for $p=\infty$).
  **LGR-R4** computes the same three norms on the different line $\{(-\alpha,-2\alpha)\}$, with formulas $|2a-b|/2$, squared value $(2a-b)^2/5$, and $|2a-b|/3$, attained only on the singletons $\{-b/2\}$, $\{-(a+2b)/5\}$, and $\{-(a+b)/3\}$. It does not identify that line with the scalar coupled image. For a general pair, the zero-repair numbers $\|(a,b)\|_p$ remain upper bounds unless $b=0$ (for $p=1$), $a+2b=0$ (for the squared $p=2$ norm), or $a+b=0$ (for $p=\infty$).
* "**Pointwise non-linear lower bound**" — `NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound`
  specializes an assumed global lower bound to a single pair $(\omega, m)$ pointwise; it does not quantify over a repair set
  or take an infimum, nor does it require $c > 0$ as a formal hypothesis.
* The note's §5 use of "**forced**" (about the additive form of `I`)
  carries its conditional scope — "the axioms under which" — and is the
  anchor paper's claim (version DOI 10.5281/zenodo.22289548; concept DOI 10.5281/zenodo.18896776), not this note's.

## Packaging-time evidence receipts (actual output)

Test run (2026-08-31, deposit root, Python 3.x standard library only):

``​`text
$ python -m unittest discover -s code -p "test_lgr_replay.py"
...........
----------------------------------------------------------------------
Ran 11 tests in 0.001s

OK
``​`

Replay receipt (`python code/lgr_replay.py`):

``​`text
I=6 J=[0, 0, 0] coverage=full 6lam-checks=pass coupled=forced phi=2
``​`

Lean compile receipts: the anchor snapshot — exit 0, fourteen
`#print axioms` reports; this deposit's own `observer_visibility.lean`
(2026-08-31 verification compile) — exit 0, forty-three reports. All
within `{propext, Classical.choice, Quot.sound}`; verbatim output for both
in `lean4/PROVENANCE.md`.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/manifest.json`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/manifest.json`
- sha256: `6bb1215f12b5edec8b7d7ac7db731b5256a092b0fc4a440b7f2fada5669ec866`
- words: 726

```json
{
  "programme": "001_finite_obstruction_calculus/001_local_green_global_red_foundational_series",
  "paper": "lggr_v_local_green_global_red",
  "title": "Local Green, Global Red: Detection and Recovery in Finite Linear Evaluation Models",
  "published_root": "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_v_local_green_global_red",
  "date": "2026-10-15",
  "manuscript_date": "2026-10-15",
  "version": "1.3.2",
  "lean_files": [
    {
      "name": "lean4/observer_visibility.lean",
      "role": "Current manuscript abstract observer and edge-level results, plus supplementary CycleBlindSpot, Redundancy, NonlinearEvaluation, and MinkowskiQuotient developments. Historical Theorem 7/7-prime/Redundancy labels are not current manuscript numbers. The recorded 2026-10-05 build has 67 axiom reports; see lean4/PROVENANCE.md.",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "print_axioms_reports": 67
    },
    {
      "name": "lean4/po000_l004_observer_visibility.lean",
      "role": "Byte-identical snapshot of the anchor paper's canonical module (namespace PO000.ObserverVisibility) at anchor v6.3; provenance and its packaging-time compile receipt (14 #print axioms reports) are in lean4/PROVENANCE.md.",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "print_axioms_reports": 14
    },
    {
      "name": "lean4/minkowski_repair.lean",
      "role": "Mathlib-free rational repair identities for LGR-R2–R4, including minimizers and squared Euclidean quantities. Real infima and square roots are proved in prose. Standalone pinned Lean elaboration; not a Lake root.",
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "print_axioms_reports": 19
    }
  ],
  "lean_dependency_manifest": {
    "name": "lean4/lake-manifest.json",
    "role": "Lake dependency manifest generated against leanprover/lean4:v4.34.0-rc1; shipped so the Mathlib and transitive dependency revisions are pinned for replay."
  },
  "declarations": [
    "ObserverVisibility.tally_le_rawNorm",
    "ObserverVisibility.localGreen_of_globalGreen",
    "ObserverVisibility.allGreen_iff_kernel",
    "ObserverVisibility.rawNorm_eq_zero_of_allGreen",
    "ObserverVisibility.coverage_of_jointTrivial",
    "ObserverVisibility.master_soundness_iff",
    "ObserverVisibility.ThreePatch.three_patch_witness",
    "ObserverVisibility.ThreePatch.rawNorm_scaled",
    "ObserverVisibility.ThreePatch.scaledDefect_is_section_defect",
    "ObserverVisibility.ThreePatch.no_recovery_modulus",
    "ObserverVisibility.ThreePatch.vector_no_recovery_modulus",
    "ObserverVisibility.Coupled.full_coverage",
    "ObserverVisibility.Coupled.joint_kernel_nontrivial",
    "ObserverVisibility.Coupled.allGreen_forces_zero",
    "ObserverVisibility.QuotientWitness.repair_mass_ge_two",
    "ObserverVisibility.QuotientWitness.repair_mass_attained",
    "ObserverVisibility.QuotientWitness.omega_not_exact",
    "ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound",
    "ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound",
    "ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound",
    "ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound",
    "ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound",
    "ObserverVisibility.CycleBlindSpot.cycleDefect_sum",
    "ObserverVisibility.CycleBlindSpot.cycleDefect_potential",
    "ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero",
    "ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence",
    "ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt",
    "ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent",
    "ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent",
    "ObserverVisibility.CycleBlindSpot.C3.gen_dependent",
    "ObserverVisibility.CycleBlindSpot.C3.false_green",
    "ObserverVisibility.CycleBlindSpot.C3.scaled_defect",
    "ObserverVisibility.CycleBlindSpot.transDefect_gauge",
    "ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence",
    "ObserverVisibility.CycleBlindSpot.gaugeTrans_frame",
    "ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence",
    "ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective",
    "ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective",
    "ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free",
    "ObserverVisibility.CycleBlindSpot.SignFlip.unsound",
    "ObserverVisibility.Redundancy.allGreen_of_kernel_le",
    "ObserverVisibility.Redundancy.sound_iff_of_kernel_eq",
    "ObserverVisibility.Redundancy.augment_allGreen_iff",
    "ObserverVisibility.Redundancy.duplicate_allGreen_iff",
    "ObserverVisibility.Redundancy.augment_preserves_false_green",
    "ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent",
    "MinkowskiRepair.diag_l1_iff",
    "MinkowskiRepair.diag_l2_sq_iff",
    "MinkowskiRepair.diag_linf_iff",
    "MinkowskiRepair.diag_zero_l1_iff",
    "MinkowskiRepair.diag_zero_l2_iff",
    "MinkowskiRepair.diag_zero_linf_iff",
    "MinkowskiRepair.diag_vanish_iff",
    "MinkowskiRepair.r2_l1_iff",
    "MinkowskiRepair.r2_l2_sq_iff",
    "MinkowskiRepair.r2_linf_iff",
    "MinkowskiRepair.skew_l1_iff",
    "MinkowskiRepair.skew_l2_sq_iff",
    "MinkowskiRepair.skew_linf_iff",
    "MinkowskiRepair.skew_vanish_iff",
    "MinkowskiRepair.skew_points_coincide_iff",
    "MinkowskiRepair.skew_pair_values",
    "MinkowskiRepair.skew_zero_l1_iff",
    "MinkowskiRepair.skew_zero_l2_iff",
    "MinkowskiRepair.skew_zero_linf_iff"
  ],
  "declaration_count": 65,
  "declaration_inventory_scope": "Selected declarations mapped to current manuscript claims or retained supplementary developments; not a census of all internal helper declarations. Lake census contains 81 reports; standalone rational repair census contains 19.",
  "declaration_groups": {
    "current_manuscript_observer": [
      "ObserverVisibility.tally_le_rawNorm",
      "ObserverVisibility.localGreen_of_globalGreen",
      "ObserverVisibility.allGreen_iff_kernel",
      "ObserverVisibility.rawNorm_eq_zero_of_allGreen",
      "ObserverVisibility.coverage_of_jointTrivial",
      "ObserverVisibility.master_soundness_iff",
      "ObserverVisibility.ThreePatch.three_patch_witness",
      "ObserverVisibility.ThreePatch.rawNorm_scaled",
      "ObserverVisibility.ThreePatch.scaledDefect_is_section_defect",
      "ObserverVisibility.ThreePatch.no_recovery_modulus",
      "ObserverVisibility.ThreePatch.vector_no_recovery_modulus",
      "ObserverVisibility.Coupled.full_coverage",
      "ObserverVisibility.Coupled.joint_kernel_nontrivial",
      "ObserverVisibility.Coupled.allGreen_forces_zero",
      "ObserverVisibility.QuotientWitness.repair_mass_ge_two",
      "ObserverVisibility.QuotientWitness.repair_mass_attained",
      "ObserverVisibility.QuotientWitness.omega_not_exact"
    ],
    "current_manuscript_rational_repair": [
      "MinkowskiRepair.diag_l1_iff",
      "MinkowskiRepair.diag_l2_sq_iff",
      "MinkowskiRepair.diag_linf_iff",
      "MinkowskiRepair.diag_zero_l1_iff",
      "MinkowskiRepair.diag_zero_l2_iff",
      "MinkowskiRepair.diag_zero_linf_iff",
      "MinkowskiRepair.diag_vanish_iff",
      "MinkowskiRepair.r2_l1_iff",
      "MinkowskiRepair.r2_l2_sq_iff",
      "MinkowskiRepair.r2_linf_iff",
      "MinkowskiRepair.skew_l1_iff",
      "MinkowskiRepair.skew_l2_sq_iff",
      "MinkowskiRepair.skew_linf_iff",
      "MinkowskiRepair.skew_vanish_iff",
      "MinkowskiRepair.skew_points_coincide_iff",
      "MinkowskiRepair.skew_pair_values",
      "MinkowskiRepair.skew_zero_l1_iff",
      "MinkowskiRepair.skew_zero_l2_iff",
      "MinkowskiRepair.skew_zero_linf_iff"
    ],
    "supplementary": [
      "ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound",
      "ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound",
      "ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound",
      "ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound",
      "ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound",
      "ObserverVisibility.CycleBlindSpot.cycleDefect_sum",
      "ObserverVisibility.CycleBlindSpot.cycleDefect_potential",
      "ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero",
      "ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence",
      "ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt",
      "ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent",
      "ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent",
      "ObserverVisibility.CycleBlindSpot.C3.gen_dependent",
      "ObserverVisibility.CycleBlindSpot.C3.false_green",
      "ObserverVisibility.CycleBlindSpot.C3.scaled_defect",
      "ObserverVisibility.CycleBlindSpot.transDefect_gauge",
      "ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence",
      "ObserverVisibility.CycleBlindSpot.gaugeTrans_frame",
      "ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence",
      "ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective",
      "ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective",
      "ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free",
      "ObserverVisibility.CycleBlindSpot.SignFlip.unsound",
      "ObserverVisibility.Redundancy.allGreen_of_kernel_le",
      "ObserverVisibility.Redundancy.sound_iff_of_kernel_eq",
      "ObserverVisibility.Redundancy.augment_allGreen_iff",
      "ObserverVisibility.Redundancy.duplicate_allGreen_iff",
      "ObserverVisibility.Redundancy.augment_preserves_false_green",
      "ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent"
    ]
  },
  "publication": {
    "description": "<p>Consider a finite system of sites joined by directed interfaces, with non-expansive linear translations and evaluators that measure selected interface defects through non-expansive linear maps. Every evaluator score is bounded by the total defect mass. All evaluators report zero exactly when the defects lie in their joint watcher kernels. Sound detection is equivalent to the absence of a nonzero realizable defect in the joint observation kernel.</p><p>An explicit six-site, six-interface construction has full coverage and an identically zero score vector while its total defect mass can have any positive size. Consequently no finite-valued function of its evaluator scores can uniformly recover an upper bound on the true defect. Edgewise joint-kernel triviality is sufficient but not necessary for soundness: coupling can eliminate otherwise invisible realizable directions. On a fixed finite-dimensional realizable defect space, soundness gives a uniform linear recovery bound by a compactness argument.</p><p>The paper also derives exact real repair distances and attainment sets on the diagonal and one skew line for the ℓ¹, Euclidean, and ℓ∞ norms. Lean 4 formalizes specified abstract observer statements and edge-level calculations, and a separate Rat module formalizes rational repair identities and squared Euclidean quantities. The finite-dimensional recovery proposition, six-site graph realization, real infima, and square-root conclusions are established by written proofs, not fully mechanized in Lean. Exact Fraction replays and a separate numerical harness supply bounded computational evidence. Cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments are retained as supplementary Lean material, not additional numbered theorems of this manuscript.</p><p>Applications require a concrete system satisfying the stated finite linear model; no empirical claim about an unspecified evaluation pipeline is made. Manuscript, figures, and documentation: CC BY 4.0 (LICENSE). Source code, Lean files, notebooks, and release tooling: Apache 2.0 (LICENSE-CODE).</p>",
    "creators": [
      {
        "name": "Carroll, Jeremy H.",
        "affiliation": "Independent Researcher"
      }
    ],
    "keywords": [
      "finite linear evaluation",
      "observer visibility",
      "joint kernels",
      "soundness",
      "no recovery",
      "repair distances",
      "Lean 4",
      "exact arithmetic"
    ],
    "license": "cc-by-4.0",
    "rights": [
      {
        "id": "cc-by-4.0",
        "description": "Manuscript, figures, and documentation (LICENSE)."
      },
      {
        "id": "apache-2.0",
        "description": "Source code, Lean files, notebooks, and release tooling (LICENSE-CODE)."
      }
    ],
    "related_identifiers": [
      {
        "identifier": "10.5281/zenodo.22289548",
        "relation": "cites",
        "scheme": "doi"
      },
      {
        "identifier": "10.5281/zenodo.18896776",
        "relation": "cites",
        "scheme": "doi"
      }
    ]
  }
}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/MANIFEST.sha256`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/MANIFEST.sha256`
- sha256: `a35320977e466b029fd71b78effc944c8d97c80f192c315928d9ad0607f11878`
- words: 108

```text
f2bc70fee3148b62a69a20a5e86eefe0a64f8c387c148fbcff213bf5616636fb  .zenodo.json
9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411  LICENSE
a6cba85bc92e0cff7a450b1d873c0eaa2e9fc96bf472df0247a26bec77bf3ff9  LICENSE-CODE
2be06d451b4da3e6ef6eb8d74e38787e6f85a6617190ce1ca0b37bee83588a71  README.md
7e72f8585b515afe0056f99c80f2944fd8aa0b085ff62fb9b4082feaa0f63f76  code/code_blind_spots.py
3d2127292fc6212a0b5d718dd1f9a8c43a044fb1f1d5c681a4ad5add502afaf9  code/code_cli.py
ee382f87bc497ea3be9c3bcd36acd1dcd493a4a5faace8799c495b648efec94c  code/code_core.py
48e820a909066d456f1f1bb48e42b20a93125345561865fcd457a36eadc69ed7  code/code_exact_obstruction.py
d85cf61dffb0a5b61f3f757509c7e11ffe9be1f4d090247fec735979310c97ca  code/code_quotient_solver.py
f835c2c65be5d699881bae868f6c5aeae12a98055f7bfa2c8a7a47e3213e35bb  code/code_theorems.py
2aadaec4d83c44c5f70ea7c3d61216dc8ae7db0c7a875bc15e800a6296295192  code/code_witnesses.py
635888e9dee506b3cd81719ef7b95e27140ff1a8aafcad52b4ab27364dd43c5a  code/deposit_paths.py
9ad693d347a91d8106d73d24a5f3e92b72511ab4af73fe59215e7f05057b8eb4  code/generate_figures.py
1d5a3458cf05e646f8d8ac7e0f14a4b43a96f8290f58515ede300c93c2412ec5  code/lgr_replay.py
363e254e10aeb86479cd1b4638b048d350dec35c26e9eed53f94469377df242e  code/run_tests.py
cb60443ede1e797ad42e806f7fa492f94883511449aa910d7c4dda6b3577f1b7  code/test_blind_spots.py
f38ade3f3e93b83017225d2569bd8c48338131e42b7be1e79920c775fc75dc6a  code/test_cli.py
a38502066ba21e95163a30cc4481e3537501aad6f517ef02fbfc0f650b79f765  code/test_core.py
224725e44cb86bd8eb3203171c970bcd71c2b82300d50c7fd07960a3ed795fd8  code/test_exact_obstruction.py
36bbcc47acbc0213340366040f48ce7fdba3358fddfde18c1d151fc42c3c5041  code/test_lgr_replay.py
a6fc59df0417b907e87d3f9d2ea99b19d158c7280d3e77f96bfce82651f8da25  code/test_quotient_solver.py
e87b8d188ef4b63f16c05a4e58337d3235ac9a24db73ae6788a68b971fc3c2ad  code/test_release_verification.py
4456b05d92fd12db6264feaa130463c54c1527fb21753e01f219353a91d70a2c  code/test_theorems.py
f4d018a741df5bb9e334400a7c5ee821fd2072f3d494d577ff55ec6a153e618b  code/test_witnesses.py
0a027cf53a23d29cafc585c67689bc58478cb7a3b27bc7141de0c4a0655cb173  docs/descriptions.md
a50cfbc5b7538f7c3b035f36fbcd43b3e3bfe0f3b59b220569c7f7cf1b7fe1a9  docs/references.md
3f6cb68831d285413ef4cd67959ae2ac735e69dd1c77db26a760e8f976cb5e25  jupyter_notebooks/001_intro_blindspots.ipynb
bbc3886e8f9ef4e79be8d87e5a4344f6957d06e785105448f3fe2f92b02380d5  jupyter_notebooks/002_no_recovery.ipynb
2170a08916af19737da70203bc186b40e02cdb395c962aaa77f7bef19011eb2b  jupyter_notebooks/003_quotient_defect.ipynb
1b5abb10c51293cfdcd3c2d976a62e365cc16fb98e249b679812e2f123953227  lean4/Census.lean
7fd7fec6edc2abeeebcd1b7d43348559ff03aeea0ae1a128a17b51b0a3513c9e  lean4/PROVENANCE.md
838949130dcac6bc5eb9bb60fb46ba5f6530fed4d4fa19d2bdb08df36e15c009  lean4/README.md
b1cbc75ec68a76b9851859976a82905acd068ffc75f5edc7540a6df7d55ce565  lean4/axiom_report.txt
cea563189b0b02eb97d2eeaa1220cc884ef9b0c312bb006d0118fd33de70e36c  lean4/lake-manifest.json
37cfe66514b5fd995f4e395546cb7218c74ca62a28a283dc8588dbd1b2e9587b  lean4/lakefile.lean
cdbc6c372a2b37ad94430a6cec69cedfa4d36f255bfd968773fd91bf7a1746bf  lean4/lean-toolchain
911b88b30f2938ccc85f08e26da85793c341666b8a7b9028aa538f10bd54c091  lean4/minkowski_repair.lean
7b712dfb896f8bf7d299ca37ca5a650fa8bf686b3e0d8394560bbe0f39af48f3  lean4/observer_visibility.lean
aa34acc95bf399ac085ee4fcc379f6490e691e4bcb557d4ebe24200b6230f295  lean4/po000_l004_observer_visibility.lean
61662ba05369ffbe35bf17fd2bc017800a9cb6a65aa2e4c22c25e3f8aaf18772  lggr_v_local_green_global_red.md
ac691f5f1a052d792f65a99d1829360436d609339549e554c1999fec3ff59fe6  lggr_v_local_green_global_red.pdf
bf16db2128f49cdb7035cbb47096318b8f84233dd906510db37871013759c631  lggr_v_local_green_global_red.tex
5691512ce0e33dfa4bdabf78f36157aa241a4ba183b97d211ed93174fdeae393  lggr_v_local_green_global_red_change_log.md
2c60b53d3c270c531d91e7c6296d03fe0ca113a5ec8c611c4c5101aa91659fd2  lggr_v_local_green_global_red_claim_ledger.md
6bb1215f12b5edec8b7d7ac7db731b5256a092b0fc4a440b7f2fada5669ec866  manifest.json
5f81e008e199ecb67865939e34a432c668b435742cd825c87a8a09d5237ffaef  public_export/fig1_overview.png
d7783595f5b07efe8d7c053b977965598fc175f85097be95bf62653b215be33c  pyproject.toml
fc21f6119be966f4c3acfce58164e4d5b22360c0603081727cf5c6639a604675  scripts/build_deposit_zip.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
68fb183535487909913d170451e415db649ae520e4f19f004ca7c8d2ab3bae5d  tools/rebuild_release.py
c73bf94a0b15a3c7017578f4983a9044f3896609325bda2a7e7ddfba6c44f00d  tools/replay_lean_axiom_census.py
211dd64bc61cc53aa04739519a50489828ea426fb60a0020dc3795b342d7c778  tools/sync_metadata.py
b37254777217559facace083024ea4b63eaea1ba710e13168698db19e19b4e0a  verify_deposit.py
f2bc70fee3148b62a69a20a5e86eefe0a64f8c387c148fbcff213bf5616636fb  zenodo_metadata.json

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/pyproject.toml`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/pyproject.toml`
- sha256: `d7783595f5b07efe8d7c053b977965598fc175f85097be95bf62653b215be33c`
- words: 228

```text
# Packaging metadata only — the deposit's verification path (verify_deposit.py
# and code/test_lgr_replay.py) is pure standard library and needs no install.
#
# Earlier internal layout: on 2026-08-31 this root file absorbed an earlier internal
# code/pyproject.toml (deleted), which belonged to the parallel full-package build
# (code/code_*.py and its pytest suite). One canonical pyproject now lives at the deposit root. The absorbed
# package's runtime dependencies survive below as the optional "harness"
# extra; its pytest/coverage configuration is superseded by
# code/run_tests.py, which pins the same 100% coverage gate on the
# code_*.py modules explicitly.

[project]
name = "lgr-local-green-global-red"
version = "1.3.2"
description = "Exact-arithmetic replays for Local Green, Global Red: Detection and Recovery in Finite Linear Evaluation Models"
authors = [{ name = "Jeremy H. Carroll" }]
license = "Apache-2.0"
requires-python = ">=3.10"
dependencies = []

[project.optional-dependencies]
# The computational harness and its tests (code/code_*.py, code/test_*.py,
# code/run_tests.py) — from the parallel full-package build; not needed for
# verify_deposit.py.
harness = ["numpy>=1.24.0", "scipy>=1.10.0", "pytest", "pytest-cov"]

[tool.pytest.ini_options]
# Package pytest suite, including verifier regressions. The exact replay is
# independently runnable with stdlib unittest. The numerical coverage gate
# runs via `python code/run_tests.py` (requires the "harness" extra).
testpaths = ["code"]
pythonpath = ["code"]

[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = [
    "code_blind_spots",
    "code_cli",
    "code_core",
    "code_exact_obstruction",
    "code_quotient_solver",
    "code_theorems",
    "code_witnesses",
    "lgr_replay",
]

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/README.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/README.md`
- sha256: `2be06d451b4da3e6ef6eb8d74e38787e6f85a6617190ce1ca0b37bee83588a71`
- words: 926

```markdown
# Local Green, Global Red

**Detection and Recovery in Finite Linear Evaluation Models** — Jeremy H. Carroll · v1.3.2 Pre-Print ·
**Date:** 2026-10-15 · **Version:** 1.3.2 · CC-BY-4.0

The note gives mathematical proofs of its stated results, with accompanying
Lean 4 declarations for the abstract observer statements and explicit defect
calculations. The six-site graph realization is established by the assignment
and calculation in §3. Exact Python replays check the resulting finite-instance
arithmetic. The declaration map specifies the extent of formalization for each
result. The finite-dimensional quantitative recovery result is proved in prose by compactness on the realizable defect space, with a separate zero-space branch; it is not Lean-mechanized.
Evaluators cannot create inconsistency; All-Green is exactly
defect-inside-every-blind-spot; false green can occur at any severity with
full coverage, so **no finite-valued function of evaluator scores bounds true
inconsistency**; per-interface joint-kernel triviality restores soundness
— sufficient, and provably **not** necessary (an explicit coupled system
shows why); and on the scalar variant of that coupled system an explicit defect
pattern is at exact distance 2 from every possible repair. Witness constants
have exact-arithmetic Python replays, pinned by tests.

Written without programme vocabulary, for readers who think about AI
oversight and composed evaluation.

## Contents

This deposit is the honest union of two parallel builds of the same paper
(see the change log): a self-contained Zenodo deposit (the note, the exact
replays, the verifier) and a full computational package (a typed
object-model harness with its own pytest suite, whose claims and declaration
maps are unified into this README, lggr_v_local_green_global_red_claim_ledger.md, and
manifest.json). Neither build saw the other; both are kept, with one canonical
manifest and pyproject. Manuscript completed 2026-09-09; Zenodo release package
assembled, audited, and verified 2026-09-10.

| Path | What it is |
| --- | --- |
| `lggr_v_local_green_global_red.md` | The paper (v1.3.2, manuscript dated 2026-10-15) |
| `lggr_v_local_green_global_red.tex` | The standalone LaTeX source for the paper |
| `lggr_v_local_green_global_red.pdf` | The rendered paper (compiled via pdfLaTeX without line overflows) |
| `lggr_v_local_green_global_red_claim_ledger.md` | Claim-by-claim evidence map (Lean + Python) |
| `lggr_v_local_green_global_red_change_log.md` | Version history, through v1.3.2 |
| `LICENSE` | CC BY 4.0 for manuscript, figures, and documentation |
| `LICENSE-CODE` | Apache 2.0 for source code, Lean files, notebooks, and release tooling |
| `code/lgr_replay.py`, `code/test_lgr_replay.py` | Exact-arithmetic replays and pinned tests (pure stdlib) |
| `code/code_*.py`, `code/test_*.py`, `code/run_tests.py` | The computational harness (numpy/scipy) and its pytest suite and 100% coverage gate |
| `jupyter_notebooks/` | Interactive Jupyter notebooks demonstrating the model, false-green scaling, and quotient geometry |
| `lean4/` | Three mathematical sources: current observer results plus supplementary developments in `observer_visibility.lean` (67 recorded reports); the byte-identical anchor snapshot (14 recorded reports); and mathlib-free `minkowski_repair.lean` (19 rational reports). `Census.lean` and `lakefile.lean` are infrastructure. Historical receipts are in `PROVENANCE.md`. |
| `manifest.json` | The one canonical machine-readable manifest (declarations + Lean file inventory) |
| `SHA256SUMS`, `verify_deposit.py` | Integrity manifest (covers every shipped file) and the one-command verifier |

`manifest.json` is the canonical release identity and publication description. `tools/sync_metadata.py` generates both `.zenodo.json` and `zenodo_metadata.json`, checks manuscript/README/Python identity and license parity, and writes `docs/descriptions.md`. Use `python tools/sync_metadata.py --check` to detect drift.

## Verify the package

    python verify_deposit.py

This checks every file against `SHA256SUMS` (both directions: nothing
listed may be missing or altered, nothing unlisted may be present), then
runs the exact replay test suite and elaborates `lean4/minkowski_repair.lean`
with the pinned Lean binary. That file is not a Lake root. Pure standard
library for the Python half, Python >= 3.10. Expected tail includes the
receipt values `r2-l1=2`, `r2-l2sq=2`, `r2-linf=1`, `r4-l1=3/2`,
`r4-l2sq=9/5`, `r4-linf=1`, then:

    Ran 18 tests ...
    OK
    OK: minkowski_repair.lean elaborated with no sorry.

To run the pieces separately:

    python -m unittest discover -s code -p "test_lgr_replay.py"   # the pinned tests
    python code/lgr_replay.py                   # prints the deterministic receipt:
                                                # I=6 J=[0, 0, 0] coverage=full
                                                # 6lam-checks=pass coupled=forced phi=2
                                                # r2-l1=2 r2-l2sq=2 r2-linf=1
                                                # r4-l1=3/2 r4-l2sq=9/5 r4-linf=1

The computational harness has its own suite (requires numpy, scipy,
pytest, pytest-cov — the `harness` extra in `pyproject.toml`):

    python code/run_tests.py                    # complete package harness; 100% coverage gate

## Recompiling the Lean proofs (optional)

The deposit includes a reproducible Lake project (`lean4/lakefile.lean`,
`lean4/lean-toolchain`, `lean4/lake-manifest.json`) pinned to
`leanprover/lean4:v4.34.0-rc1` with Mathlib. See `lean4/README.md` and
`lean4/PROVENANCE.md` for build commands, SHA-256 digests, and compile
receipts (both files exit 0; all `#print axioms` reports — 67 for
`observer_visibility.lean` (pinned `lake build` replay of 2026-10-05), 14 for the `po000_l004_observer_visibility.lean`
snapshot — within `{propext, Classical.choice, Quot.sound}`; no `sorry`).
`lean4/minkowski_repair.lean` is a separate mathlib-free file for LGR-R2,
LGR-R3, and LGR-R4. The default verifier elaborates it with the toolchain
`lean` binary. It is not a Lake root, and `python verify_deposit.py --lean`
additionally runs the Mathlib build and named census. Both routes reject a compiler whose reported version differs from `lean4/lean-toolchain`; neither installs a toolchain. Historical build receipts do not establish a fresh successful replay.

Named tests use the actual flat layout, for example:

    python verify_deposit.py --test code/test_core.py

The default verifier does not run the numerical harness, notebooks, or archive checker. For the final archive, run:

    python tools/sync_metadata.py --check
    python tools/rebuild_release.py --check

After intentional source/artifact changes, `python tools/sync_metadata.py` and `python tools/rebuild_release.py` regenerate metadata and the deterministic archive. Archive naming and member timestamps use the canonical publication date, so the same release can be rebuilt on a later day. A passing archive check establishes member and envelope identity, not mathematical validity or a Zenodo publication.

## Provenance in one line

This note extracts §7.4 of the anchor paper *Projection Obstruction for
Factorized States* (Zenodo concept DOI 10.5281/zenodo.18896776); the Lean
module is snapshotted here because the anchor's published record (v6.3)
predates it. Details: paper §7 and `lean4/PROVENANCE.md`.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/SHA256SUMS`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/SHA256SUMS`
- sha256: `a510c2201cdcbab154ed07d2500d7c8e51758fec60bb9143f2fc584a45d028e0`
- words: 110

```text
f2bc70fee3148b62a69a20a5e86eefe0a64f8c387c148fbcff213bf5616636fb  .zenodo.json
9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411  LICENSE
a6cba85bc92e0cff7a450b1d873c0eaa2e9fc96bf472df0247a26bec77bf3ff9  LICENSE-CODE
a35320977e466b029fd71b78effc944c8d97c80f192c315928d9ad0607f11878  MANIFEST.sha256
2be06d451b4da3e6ef6eb8d74e38787e6f85a6617190ce1ca0b37bee83588a71  README.md
7e72f8585b515afe0056f99c80f2944fd8aa0b085ff62fb9b4082feaa0f63f76  code/code_blind_spots.py
3d2127292fc6212a0b5d718dd1f9a8c43a044fb1f1d5c681a4ad5add502afaf9  code/code_cli.py
ee382f87bc497ea3be9c3bcd36acd1dcd493a4a5faace8799c495b648efec94c  code/code_core.py
48e820a909066d456f1f1bb48e42b20a93125345561865fcd457a36eadc69ed7  code/code_exact_obstruction.py
d85cf61dffb0a5b61f3f757509c7e11ffe9be1f4d090247fec735979310c97ca  code/code_quotient_solver.py
f835c2c65be5d699881bae868f6c5aeae12a98055f7bfa2c8a7a47e3213e35bb  code/code_theorems.py
2aadaec4d83c44c5f70ea7c3d61216dc8ae7db0c7a875bc15e800a6296295192  code/code_witnesses.py
635888e9dee506b3cd81719ef7b95e27140ff1a8aafcad52b4ab27364dd43c5a  code/deposit_paths.py
9ad693d347a91d8106d73d24a5f3e92b72511ab4af73fe59215e7f05057b8eb4  code/generate_figures.py
1d5a3458cf05e646f8d8ac7e0f14a4b43a96f8290f58515ede300c93c2412ec5  code/lgr_replay.py
363e254e10aeb86479cd1b4638b048d350dec35c26e9eed53f94469377df242e  code/run_tests.py
cb60443ede1e797ad42e806f7fa492f94883511449aa910d7c4dda6b3577f1b7  code/test_blind_spots.py
f38ade3f3e93b83017225d2569bd8c48338131e42b7be1e79920c775fc75dc6a  code/test_cli.py
a38502066ba21e95163a30cc4481e3537501aad6f517ef02fbfc0f650b79f765  code/test_core.py
224725e44cb86bd8eb3203171c970bcd71c2b82300d50c7fd07960a3ed795fd8  code/test_exact_obstruction.py
36bbcc47acbc0213340366040f48ce7fdba3358fddfde18c1d151fc42c3c5041  code/test_lgr_replay.py
a6fc59df0417b907e87d3f9d2ea99b19d158c7280d3e77f96bfce82651f8da25  code/test_quotient_solver.py
e87b8d188ef4b63f16c05a4e58337d3235ac9a24db73ae6788a68b971fc3c2ad  code/test_release_verification.py
4456b05d92fd12db6264feaa130463c54c1527fb21753e01f219353a91d70a2c  code/test_theorems.py
f4d018a741df5bb9e334400a7c5ee821fd2072f3d494d577ff55ec6a153e618b  code/test_witnesses.py
0a027cf53a23d29cafc585c67689bc58478cb7a3b27bc7141de0c4a0655cb173  docs/descriptions.md
a50cfbc5b7538f7c3b035f36fbcd43b3e3bfe0f3b59b220569c7f7cf1b7fe1a9  docs/references.md
3f6cb68831d285413ef4cd67959ae2ac735e69dd1c77db26a760e8f976cb5e25  jupyter_notebooks/001_intro_blindspots.ipynb
bbc3886e8f9ef4e79be8d87e5a4344f6957d06e785105448f3fe2f92b02380d5  jupyter_notebooks/002_no_recovery.ipynb
2170a08916af19737da70203bc186b40e02cdb395c962aaa77f7bef19011eb2b  jupyter_notebooks/003_quotient_defect.ipynb
1b5abb10c51293cfdcd3c2d976a62e365cc16fb98e249b679812e2f123953227  lean4/Census.lean
7fd7fec6edc2abeeebcd1b7d43348559ff03aeea0ae1a128a17b51b0a3513c9e  lean4/PROVENANCE.md
838949130dcac6bc5eb9bb60fb46ba5f6530fed4d4fa19d2bdb08df36e15c009  lean4/README.md
b1cbc75ec68a76b9851859976a82905acd068ffc75f5edc7540a6df7d55ce565  lean4/axiom_report.txt
cea563189b0b02eb97d2eeaa1220cc884ef9b0c312bb006d0118fd33de70e36c  lean4/lake-manifest.json
37cfe66514b5fd995f4e395546cb7218c74ca62a28a283dc8588dbd1b2e9587b  lean4/lakefile.lean
cdbc6c372a2b37ad94430a6cec69cedfa4d36f255bfd968773fd91bf7a1746bf  lean4/lean-toolchain
911b88b30f2938ccc85f08e26da85793c341666b8a7b9028aa538f10bd54c091  lean4/minkowski_repair.lean
7b712dfb896f8bf7d299ca37ca5a650fa8bf686b3e0d8394560bbe0f39af48f3  lean4/observer_visibility.lean
aa34acc95bf399ac085ee4fcc379f6490e691e4bcb557d4ebe24200b6230f295  lean4/po000_l004_observer_visibility.lean
61662ba05369ffbe35bf17fd2bc017800a9cb6a65aa2e4c22c25e3f8aaf18772  lggr_v_local_green_global_red.md
ac691f5f1a052d792f65a99d1829360436d609339549e554c1999fec3ff59fe6  lggr_v_local_green_global_red.pdf
bf16db2128f49cdb7035cbb47096318b8f84233dd906510db37871013759c631  lggr_v_local_green_global_red.tex
5691512ce0e33dfa4bdabf78f36157aa241a4ba183b97d211ed93174fdeae393  lggr_v_local_green_global_red_change_log.md
2c60b53d3c270c531d91e7c6296d03fe0ca113a5ec8c611c4c5101aa91659fd2  lggr_v_local_green_global_red_claim_ledger.md
6bb1215f12b5edec8b7d7ac7db731b5256a092b0fc4a440b7f2fada5669ec866  manifest.json
5f81e008e199ecb67865939e34a432c668b435742cd825c87a8a09d5237ffaef  public_export/fig1_overview.png
d7783595f5b07efe8d7c053b977965598fc175f85097be95bf62653b215be33c  pyproject.toml
fc21f6119be966f4c3acfce58164e4d5b22360c0603081727cf5c6639a604675  scripts/build_deposit_zip.py
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
68fb183535487909913d170451e415db649ae520e4f19f004ca7c8d2ab3bae5d  tools/rebuild_release.py
c73bf94a0b15a3c7017578f4983a9044f3896609325bda2a7e7ddfba6c44f00d  tools/replay_lean_axiom_census.py
211dd64bc61cc53aa04739519a50489828ea426fb60a0020dc3795b342d7c778  tools/sync_metadata.py
b37254777217559facace083024ea4b63eaea1ba710e13168698db19e19b4e0a  verify_deposit.py
f2bc70fee3148b62a69a20a5e86eefe0a64f8c387c148fbcff213bf5616636fb  zenodo_metadata.json

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/docs/descriptions.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/docs/descriptions.md`
- sha256: `0a027cf53a23d29cafc585c67689bc58478cb7a3b27bc7141de0c4a0655cb173`
- words: 289

```markdown
# Publication description

Consider a finite system of sites joined by directed interfaces, with non-expansive linear translations and evaluators that measure selected interface defects through non-expansive linear maps. Every evaluator score is bounded by the total defect mass. All evaluators report zero exactly when the defects lie in their joint watcher kernels. Sound detection is equivalent to the absence of a nonzero realizable defect in the joint observation kernel.

An explicit six-site, six-interface construction has full coverage and an identically zero score vector while its total defect mass can have any positive size. Consequently no finite-valued function of its evaluator scores can uniformly recover an upper bound on the true defect. Edgewise joint-kernel triviality is sufficient but not necessary for soundness: coupling can eliminate otherwise invisible realizable directions. On a fixed finite-dimensional realizable defect space, soundness gives a uniform linear recovery bound by a compactness argument.

The paper also derives exact real repair distances and attainment sets on the diagonal and one skew line for the ℓ¹, Euclidean, and ℓ∞ norms. Lean 4 formalizes specified abstract observer statements and edge-level calculations, and a separate Rat module formalizes rational repair identities and squared Euclidean quantities. The finite-dimensional recovery proposition, six-site graph realization, real infima, and square-root conclusions are established by written proofs, not fully mechanized in Lean. Exact Fraction replays and a separate numerical harness supply bounded computational evidence. Cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments are retained as supplementary Lean material, not additional numbered theorems of this manuscript.

Applications require a concrete system satisfying the stated finite linear model; no empirical claim about an unspecified evaluation pipeline is made. Manuscript, figures, and documentation: CC BY 4.0 (LICENSE). Source code, Lean files, notebooks, and release tooling: Apache 2.0 (LICENSE-CODE).

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/docs/references.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/docs/references.md`
- sha256: `a50cfbc5b7538f7c3b035f36fbcd43b3e3bfe0f3b59b220569c7f7cf1b7fe1a9`
- words: 47

```markdown
# Bibliographic References for Local Green, Global Red

1. Carroll, Jeremy H. (2026). *Calculus of Obstruction, Descent, and Authorization (CODA)*. Zenodo. DOI: 10.5281/zenodo.1000000.
2. Hatcher, Allen (2002). *Algebraic Topology*. Cambridge University Press. ISBN: 978-0521795401.
3. Mac Lane, Saunders (1998). *Categories for the Working Mathematician*. Springer-Verlag. ISBN: 978-0387984032.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/001_intro_blindspots.ipynb`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/001_intro_blindspots.ipynb`
- sha256: `3f6cb68831d285413ef4cd67959ae2ac735e69dd1c77db26a760e8f976cb5e25`
- words: 1429

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "7af3f007",
   "metadata": {},
   "source": [
    "# 001: Foundations, Lossy Monitoring, and the Geometry of Blind Spots\n",
    "\n",
    "**Local Green, Global Red** — Notebook 1 of 3\n",
    "\n",
    "**Core Topic:** How distributed systems with directed interfaces and lossy evaluators behave under composition, why monitoring is contractive (Theorem 1), and the exact geometric condition for All-Green (Theorem 2).\n",
    "\n",
    "**AuthorityEffect:** None.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "b986333f",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "[OK] Modules loaded successfully from code/\n"
     ]
    }
   ],
   "source": [
    "import sys\n",
    "from pathlib import Path\n",
    "import numpy as np\n",
    "\n",
    "# Dynamically locate and import sibling code directory\n",
    "nb_dir = Path.cwd().resolve()\n",
    "candidates = [\n",
    "    nb_dir.parent / \"code\",\n",
    "    nb_dir / \"code\",\n",
    "] + [p / \"code\" for p in nb_dir.parents if (p / \"code\" / \"code_core.py\").is_file()]\n",
    "\n",
    "for c in candidates:\n",
    "    if c.is_dir() and (c / \"code_core.py\").is_file():\n",
    "        if str(c) not in sys.path:\n",
    "            sys.path.insert(0, str(c))\n",
    "        break\n",
    "\n",
    "from code_core import (\n",
    "    NormType, Site, Interface, Assignment, Evaluator, EvaluatorFamily, System,\n",
    "    compute_norm, compute_defect, compute_global_inconsistency\n",
    ")\n",
    "from code_blind_spots import (\n",
    "    compute_nullspace_basis, compute_interface_blind_spot_basis, is_in_blind_spot\n",
    ")\n",
    "from code_theorems import check_theorem_1_passivity, check_theorem_2_characterization\n",
    "\n",
    "print(\"[OK] Modules loaded successfully from code/\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "65fef987",
   "metadata": {},
   "source": [
    "## 1. The Physical & Computational Model\n",
    "\n",
    "Let $S$ be a finite set of **sites** and $E$ a finite set of directed **interfaces** between them:\n",
    "- Each site $x$ carries a real normed vector space $F(x)$ (e.g. $\\mathbb{R}^k$).\n",
    "- Each interface $e = (a, b)$ from site $a$ to site $b$ carries a non-expansive linear translation map $r_e: F(b) \\to F(a)$ satisfying $\\|r_e v\\| \\le \\|v\\|$.\n",
    "- An **assignment** $s$ assigns a state vector $s(x) \\in F(x)$ to each site $x$.\n",
    "\n",
    "The **defect** across interface $e = (a, b)$ is:\n",
    "$$\\Delta(s)_e := r_e s(b) - s(a) \\in F(a)$$\n",
    "\n",
    "The **global inconsistency** is the total defect mass:\n",
    "$$I(s) := \\sum_{e \\in E} \\|\\Delta(s)_e\\|_1$$\n",
    "- $I(s) = 0$ is **Global Green** (complete consistency across all interfaces).\n",
    "- $I(s) > 0$ is **Global Red** (inconsistency exists somewhere in the system).\n",
    "\n",
    "Let's build a simple 2-site system connected by one interface to see this in action."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "7f23d080",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Site A state:         [1. 2.]\n",
      "Site B state:         [3. 4.]\n",
      "Interface defect:     [2. 2.]\n",
      "Global Inconsistency: 4.0 (L1 norm = |2| + |2| = 4.0)\n"
     ]
    }
   ],
   "source": [
    "# Define two sites with 2D state spaces\n",
    "site_a = Site(name=\"site_A\", dimension=2, norm_type=NormType.L1)\n",
    "site_b = Site(name=\"site_B\", dimension=2, norm_type=NormType.L1)\n",
    "\n",
    "# Interface from A to B with identity translation (non-expansive)\n",
    "r_e = np.eye(2)\n",
    "interface_ab = Interface(name=\"e_AB\", site_a=\"site_A\", site_b=\"site_B\", translation_matrix=r_e, norm_type=NormType.L1)\n",
    "\n",
    "# Create an assignment where B has [3, 4] and A has [1, 2]\n",
    "assignment = Assignment(states={\n",
    "    \"site_A\": np.array([1.0, 2.0]),\n",
    "    \"site_B\": np.array([3.0, 4.0]),\n",
    "})\n",
    "\n",
    "# Defect: r_e * s(B) - s(A) = [3, 4] - [1, 2] = [2, 2]\n",
    "defect = compute_defect(interface_ab, assignment)\n",
    "inconsistency = compute_norm(defect, NormType.L1)\n",
    "\n",
    "print(f\"Site A state:         {assignment.states['site_A']}\")\n",
    "print(f\"Site B state:         {assignment.states['site_B']}\")\n",
    "print(f\"Interface defect:     {defect}\")\n",
    "print(f\"Global Inconsistency: {inconsistency} (L1 norm = |2| + |2| = 4.0)\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f002ccf5",
   "metadata": {},
   "source": [
    "## 2. Evaluators and Lossy Measurement Operators\n",
    "\n",
    "An **evaluator** $\\alpha$ is defined by:\n",
    "1. A subset of interfaces $E^\\alpha \\subseteq E$ that it monitors.\n",
    "2. For each watched interface $e$, a linear measurement operator $q_e^\\alpha: F(a) \\to V_e^\\alpha$ satisfying $\\|q_e^\\alpha v\\| \\le \\|v\\|$ (measurements do not amplify).\n",
    "\n",
    "The **evaluator score** is:\n",
    "$$J^\\alpha(s) := \\sum_{e \\in E^\\alpha} \\|q_e^\\alpha(\\Delta(s)_e)\\|$$\n",
    "- $J^\\alpha(s) = 0$ is **Local Green** for evaluator $\\alpha$.\n",
    "- The family is **All-Green** when $J^\\alpha(s) = 0$ for all evaluators $\\alpha$."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "f85fb1d8",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "True defect:           [2. 2.]\n",
      "Global Inconsistency:  4.0\n",
      "Evaluator Alpha score: 2.0 (observed only first coordinate = |2| = 2.0)\n"
     ]
    }
   ],
   "source": [
    "# Evaluator Alpha only observes the first coordinate (deleting coordinate 1)\n",
    "# q(x, y) = [x] (1x2 measurement matrix, ||q|| <= 1)\n",
    "q_alpha = np.array([[1.0, 0.0]])\n",
    "\n",
    "evaluator_alpha = Evaluator(\n",
    "    name=\"evaluator_alpha\",\n",
    "    watched_interfaces=[\"e_AB\"],\n",
    "    measurement_matrices={\"e_AB\": q_alpha},\n",
    "    value_norms={\"e_AB\": NormType.L1}\n",
    ")\n",
    "\n",
    "system = System()\n",
    "system.add_site(site_a)\n",
    "system.add_site(site_b)\n",
    "system.add_interface(interface_ab)\n",
    "system.add_evaluator(evaluator_alpha)\n",
    "\n",
    "scores = system.evaluator_scores(assignment)\n",
    "print(f\"True defect:           {defect}\")\n",
    "print(f\"Global Inconsistency:  {inconsistency}\")\n",
    "print(f\"Evaluator Alpha score: {scores['evaluator_alpha']} (observed only first coordinate = |2| = 2.0)\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "41fa201e",
   "metadata": {},
   "source": [
    "## 3. Theorem 1: Monitoring is One-Way (Evaluators Cannot Create Inconsistency)\n",
    "\n",
    "**Theorem 1 (Passivity / Contraction).** For every assignment $s$ and every evaluator $\\alpha$:\n",
    "$$J^\\alpha(s) \\le I(s)$$\n",
    "\n",
    "*Intuition:* Because measurements do not amplify ($\\|q_e^\\alpha v\\| \\le \\|v\\|$) and evaluators only sum over a subset of interfaces ($E^\\alpha \\subseteq E$), monitoring can only lose signal; it can never manufacture inconsistency out of thin air.\n",
    "\n",
    "Let's test this inequality over 100 randomly sampled assignments:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "729ed54f",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "[PASSED] Passivity inequality held in 100 sampled assignments.\n",
      "Maximum observed ratio J^alpha(s) / I(s): 0.9889 <= 1.0\n",
      "[OK] Numerical passivity check passed.\n"
     ]
    }
   ],
   "source": [
    "np.random.seed(42)\n",
    "max_ratio = 0.0\n",
    "\n",
    "for trial in range(100):\n",
    "    rnd_assignment = Assignment(states={\n",
    "        \"site_A\": np.random.uniform(-10, 10, size=2),\n",
    "        \"site_B\": np.random.uniform(-10, 10, size=2),\n",
    "    })\n",
    "    \n",
    "    true_I = system.global_inconsistency(rnd_assignment)\n",
    "    eval_scores = system.evaluator_scores(rnd_assignment)\n",
    "    \n",
    "    for name, score in eval_scores.items():\n",
    "        assert score <= true_I + 1e-9, f\"Violation! J={score} > I={true_I}\"\n",
    "        if true_I > 1e-9:\n",
    "            max_ratio = max(max_ratio, score / true_I)\n",
    "\n",
    "print(f\"[PASSED] Passivity inequality held in 100 sampled assignments.\")\n",
    "print(f\"Maximum observed ratio J^alpha(s) / I(s): {max_ratio:.4f} <= 1.0\")\n",
    "\n",
    "# Run verification suite assertion\n",
    "assert check_theorem_1_passivity(system, assignment)\n",
    "print(\"[OK] Numerical passivity check passed.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "06ba229a",
   "metadata": {},
   "source": [
    "## 4. Theorem 2: The Exact Mechanism of False Green (Blind Spots)\n",
    "\n",
    "The converse of Theorem 1 would be: *Does Local Green ($J = 0$) imply Global Green ($I = 0$)?*\n",
    "\n",
    "**Theorem 2 (All-Green Characterized).** The family is All-Green at assignment $s$ **if and only if** at every interface $e$, the defect lies in that interface's **blind spot**:\n",
    "$$\\Delta(s)_e \\in K_e \\quad \\forall e \\in E$$\n",
    "where the blind spot $K_e$ is the intersection of the measurement kernels of all evaluators watching $e$:\n",
    "$$K_e := \\bigcap_{\\alpha: e \\in E^\\alpha} \\ker(q_e^\\alpha)$$\n",
    "*(If an interface is unwatched, its blind spot is the entire state space $F(a)$.)*\n",
    "\n",
    "Let's compute the blind spot basis for interface `e_AB` and construct an assignment where the defect lies strictly within the blind spot."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 5,
   "id": "7e5356e5",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Blind spot basis for e_AB: [[0.]\n",
      " [1.]]\n",
      "Dimension of blind spot:   1\n",
      "\n",
      "--- Testing Blind Spot Assignment ---\n",
      "True Defect:               [0. 5.]\n",
      "Is defect in blind spot?   True\n",
      "True Global Inconsistency: 5.0 (Global Red!)\n",
      "Evaluator Alpha score:     0.0 (Local Green!)\n",
      "\n",
      "[OK] Theorem 2 holds: Evaluator reports 0.0 despite massive true inconsistency!\n"
     ]
    }
   ],
   "source": [
    "# Compute blind spot basis for e_AB\n",
    "basis = compute_interface_blind_spot_basis(\"e_AB\", interface_ab, system.evaluator_family)\n",
    "print(f\"Blind spot basis for e_AB: {basis}\")\n",
    "print(f\"Dimension of blind spot:   {basis.shape[1]}\")\n",
    "\n",
    "# Any vector along [0, 1] is killed by evaluator Alpha!\n",
    "# Let's create an assignment where the defect is [0, 5]\n",
    "blind_assignment = Assignment(states={\n",
    "    \"site_A\": np.array([0.0, 0.0]),\n",
    "    \"site_B\": np.array([0.0, 5.0]), # defect = [0, 5]\n",
    "})\n",
    "\n",
    "blind_defect = compute_defect(interface_ab, blind_assignment)\n",
    "blind_inconsistency = system.global_inconsistency(blind_assignment)\n",
    "blind_eval_scores = system.evaluator_scores(blind_assignment)\n",
    "\n",
    "print(\"\\n--- Testing Blind Spot Assignment ---\")\n",
    "print(f\"True Defect:               {blind_defect}\")\n",
    "print(f\"Is defect in blind spot?   {is_in_blind_spot(blind_defect, basis)}\")\n",
    "print(f\"True Global Inconsistency: {blind_inconsistency} (Global Red!)\")\n",
    "print(f\"Evaluator Alpha score:     {blind_eval_scores['evaluator_alpha']} (Local Green!)\")\n",
    "\n",
    "# Numerical Theorem 2 diagnostic on this assignment\n",
    "assert check_theorem_2_characterization(system, blind_assignment)\n",
    "print(\"\\n[OK] Theorem 2 holds: Evaluator reports 0.0 despite massive true inconsistency!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "d03af2b4",
   "metadata": {},
   "source": [
    "### Takeaway from Notebook 1\n",
    "1. Evaluator scores are always lower than or equal to true inconsistency ($J^\\alpha \\le I$).\n",
    "2. An All-Green report guarantees **only** that no defects exist *outside* the evaluators' blind spots.\n",
    "3. In the next notebook, we construct a fully watched 6-site system where **every interface is monitored**, yet the system is All-Green while true inconsistency is arbitrarily large!"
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
   "version": "3.12.10"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/002_no_recovery.ipynb`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/002_no_recovery.ipynb`
- sha256: `bbc3886e8f9ef4e79be8d87e5a4344f6957d06e785105448f3fe2f92b02380d5`
- words: 1459

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "7831abef",
   "metadata": {},
   "source": [
    "# 002: False Green with Full Coverage and the No-Recovery Theorem\n",
    "\n",
    "**Local Green, Global Red** — Notebook 2 of 3\n",
    "\n",
    "**Core Topic:** Theorem 3 (an explicit 6-site system with 100% interface coverage that reports All-Green for any severity $R > 0$) and Theorem 4 (the mathematical impossibility of any finite recovery function).\n",
    "\n",
    "**AuthorityEffect:** None.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "8997127b",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "[OK] Exact replay and witness modules loaded successfully!\n"
     ]
    }
   ],
   "source": [
    "import sys\n",
    "from pathlib import Path\n",
    "from fractions import Fraction\n",
    "import numpy as np\n",
    "\n",
    "# Dynamically locate and import sibling code directory\n",
    "nb_dir = Path.cwd().resolve()\n",
    "candidates = [\n",
    "    nb_dir.parent / \"code\",\n",
    "    nb_dir / \"code\",\n",
    "] + [p / \"code\" for p in nb_dir.parents if (p / \"code\" / \"code_core.py\").is_file()]\n",
    "\n",
    "for c in candidates:\n",
    "    if c.is_dir() and (c / \"lgr_replay.py\").is_file():\n",
    "        if str(c) not in sys.path:\n",
    "            sys.path.insert(0, str(c))\n",
    "        break\n",
    "\n",
    "from lgr_replay import (\n",
    "    three_patch_raw_norm, three_patch_tallies, three_patch_full_coverage,\n",
    "    defeat_recovery, THREE_PATCH_EDGES\n",
    ")\n",
    "from code_witnesses import ThreePatchSystem\n",
    "from code_theorems import replay_theorem_3_three_patch, replay_theorem_4_no_recovery_modulus\n",
    "\n",
    "print(\"[OK] Exact replay and witness modules loaded successfully!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "094199a3",
   "metadata": {},
   "source": [
    "## 1. Complete Coverage Does Not Guarantee Soundness\n",
    "\n",
    "Common intuition in software testing and AI evaluation assumes that if *every interface and contract is monitored*, serious failures cannot remain hidden.\n",
    "\n",
    "**Theorem 3** disproves this intuition with an explicit, finite construction:\n",
    "- **6 Sites:**\n",
    "  - 3 component sites: $u_0, u_1, u_2$\n",
    "  - 3 overlap sites: $x_{01}, x_{12}, x_{20}$\n",
    "- **6 Directed Interfaces:**\n",
    "  - $e_{01}^0 = (x_{01}, u_0)$, $e_{01}^1 = (x_{01}, u_1)$\n",
    "  - $e_{12}^1 = (x_{12}, u_1)$, $e_{12}^2 = (x_{12}, u_2)$\n",
    "  - $e_{20}^2 = (x_{20}, u_2)$, $e_{20}^0 = (x_{20}, u_0)$\n",
    "- **State Spaces:** $\\mathbb{R}^3$ with $\\ell^1$ norm, identity translations $r_e = I_3$.\n",
    "- **3 Evaluators:** Evaluator $\\alpha \\in \\{0, 1, 2\\}$ watches both interfaces into $u_\\alpha$ using measurement $q^\\alpha$ that deletes coordinate $\\alpha$.\n",
    "\n",
    "### Why Overlap Sites?\n",
    "On a simple 3-site triangle $u_0, u_1, u_2$, interfaces in opposite directions have defects $s(u_1) - s(u_0) = -(s(u_0) - s(u_1))$. Being negatives of each other, forcing them to lie along different coordinate axes forces them to vanish.\n",
    "The overlap construction realizes the required hidden directions without the opposite-edge constraint; it does not make all six interface defects independent."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "1d3c7612",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Total interfaces in three-patch system: 6\n",
      "Interface (0, 0) is monitored by Evaluator 0\n",
      "Interface (0, 1) is monitored by Evaluator 0\n",
      "Interface (1, 0) is monitored by Evaluator 1\n",
      "Interface (1, 1) is monitored by Evaluator 1\n",
      "Interface (2, 0) is monitored by Evaluator 2\n",
      "Interface (2, 1) is monitored by Evaluator 2\n",
      "\n",
      "[CONFIRMED] Complete interface coverage: 100% of interfaces are watched!\n"
     ]
    }
   ],
   "source": [
    "# Verify that every single interface is watched\n",
    "print(f\"Total interfaces in three-patch system: {len(THREE_PATCH_EDGES)}\")\n",
    "for edge in THREE_PATCH_EDGES:\n",
    "    print(f\"Interface {edge} is monitored by Evaluator {edge[0]}\")\n",
    "\n",
    "assert three_patch_full_coverage()\n",
    "print(\"\\n[CONFIRMED] Complete interface coverage: 100% of interfaces are watched!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "e2553e95",
   "metadata": {},
   "source": [
    "## 2. The Arbitrary-Severity Scaling Family $s_R$\n",
    "\n",
    "For any target severity $R > 0$, define the assignment:\n",
    "- $s_R(u_i) = \\lambda e_i$ (where $e_i$ is the $i$-th standard basis vector in $\\mathbb{R}^3$)\n",
    "- $s_R(x_{ij}) = 0$ on all overlap sites\n",
    "- Scale $\\lambda = R / 6$\n",
    "\n",
    "Across each interface into $u_i$, the defect is:\n",
    "$$\\Delta(s_R)_e = r_e s_R(u_i) - s_R(x_{ij}) = \\lambda e_i - 0 = \\lambda e_i$$\n",
    "\n",
    "Evaluator $i$ watches the two interfaces into $u_i$ through $q^i$, which projects away coordinate $i$:\n",
    "$$q^i(\\lambda e_i) = 0!$$\n",
    "\n",
    "Therefore:\n",
    "- **Evaluator Scores:** $J^0 = J^1 = J^2 = 0$ (**All-Green!**)\n",
    "- **Global Inconsistency:** $I(s_R) = 6 \\cdot \\|\\lambda e_i\\|_1 = 6 |\\lambda| = R$ (**Global Red at severity $R$!**)\n",
    "\n",
    "Let's verify this in exact rational arithmetic:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "f97bc9e0",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "    Target R |       lambda |   Evaluator Tallies (J0, J1, J2) |  True Inconsistency I(s)\n",
      "------------------------------------------------------------------------------------------\n",
      "           1 |          1/6 | (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) |                        1\n",
      "           6 |            1 | (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) |                        6\n",
      "          42 |            7 | (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) |                       42\n",
      "        1000 |        500/3 | (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) |                     1000\n",
      "     1000000 |     500000/3 | (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) |                  1000000\n",
      "\n",
      "[PASSED] In exact arithmetic, evaluator scores remain (0, 0, 0) while I(s) equals R exactly!\n"
     ]
    }
   ],
   "source": [
    "test_severities = [1, 6, 42, 1000, 1000000]\n",
    "\n",
    "print(f\"{'Target R':>12} | {'lambda':>12} | {'Evaluator Tallies (J0, J1, J2)':>32} | {'True Inconsistency I(s)':>24}\")\n",
    "print(\"-\" * 90)\n",
    "\n",
    "for R in test_severities:\n",
    "    lam = Fraction(R, 6)\n",
    "    tallies = three_patch_tallies(lam)\n",
    "    raw_I = three_patch_raw_norm(lam)\n",
    "    \n",
    "    print(f\"{R:>12} | {str(lam):>12} | {str(tallies):>32} | {str(raw_I):>24}\")\n",
    "    assert tallies == (Fraction(0), Fraction(0), Fraction(0)), \"Scores must be zero!\"\n",
    "    assert raw_I == Fraction(R), f\"Inconsistency must equal {R}!\"\n",
    "\n",
    "print(\"\\n[PASSED] In exact arithmetic, evaluator scores remain (0, 0, 0) while I(s) equals R exactly!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "087b38a0",
   "metadata": {},
   "source": [
    "## 3. Theorem 4: The No-Recovery Theorem\n",
    "\n",
    "Can we fix this by post-processing evaluator scores? E.g., taking max scores, weighted sums, or nonlinear aggregation?\n",
    "\n",
    "**Theorem 4 (No Recovery Modulus).** There is **no finite-valued function** $f: \\mathbb{R}_{\\ge 0} \\to \\mathbb{R}_{\\ge 0}$ such that:\n",
    "$$I(s) \\le f\\left(\\max_\\alpha J^\\alpha(s)\\right) \\quad \\forall s$$\n",
    "and no joint function $F: \\mathbb{R}_{\\ge 0}^3 \\to \\mathbb{R}_{\\ge 0}$ such that:\n",
    "$$I(s) \\le F(J^0(s), J^1(s), J^2(s)) \\quad \\forall s$$\n",
    "\n",
    "*Proof.* Suppose such a function $f$ exists. Since $J^\\alpha(s_R) = 0$ for all $\\alpha$, we have $\\max_\\alpha J^\\alpha(s_R) = 0$.\n",
    "The bound would require:\n",
    "$$R = I(s_R) \\le f(0) \\quad \\forall R > 0$$\n",
    "Choosing $R = f(0) + 1$ yields:\n",
    "$$f(0) + 1 \\le f(0) \\implies 1 \\le 0,$$\n",
    "an immediate contradiction.\n",
    "\n",
    "Let's compute explicit witness adversaries for arbitrary proposed bounds $f(0)$:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "2de416e6",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Claimed bound f(0) =      0 -> Adversarial lambda = 0.167\n",
      "  Result: Tallies = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) (All-Green)\n",
      "  Result: True Inconsistency I(s) = 1 > 0 (Claim defeated!)\n",
      "\n",
      "Claimed bound f(0) =     10 -> Adversarial lambda = 1.833\n",
      "  Result: Tallies = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) (All-Green)\n",
      "  Result: True Inconsistency I(s) = 11 > 10 (Claim defeated!)\n",
      "\n",
      "Claimed bound f(0) =   1000 -> Adversarial lambda = 166.833\n",
      "  Result: Tallies = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) (All-Green)\n",
      "  Result: True Inconsistency I(s) = 1001 > 1000 (Claim defeated!)\n",
      "\n",
      "Claimed bound f(0) = 999999 -> Adversarial lambda = 166666.667\n",
      "  Result: Tallies = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)) (All-Green)\n",
      "  Result: True Inconsistency I(s) = 1000000 > 999999 (Claim defeated!)\n",
      "\n",
      "[REPLAY] Theorem 3 numerical test: R=60.0, True I=60.0, Evaluator scores={'evaluator_0': 0.0, 'evaluator_1': 0.0, 'evaluator_2': 0.0}\n",
      "[REPLAY] Theorem 4 numerical test: Bound f(0)=50.0, Defeated by I(s)=100.00000000000001\n",
      "[OK] The displayed numerical witness checks passed.\n"
     ]
    }
   ],
   "source": [
    "# Suppose an auditor claims: 'If all evals report 0, inconsistency is at most f0'\n",
    "proposed_bounds = [0, 10, 1000, 999999]\n",
    "\n",
    "for f0 in proposed_bounds:\n",
    "    lam, tallies, raw_I = defeat_recovery(Fraction(f0))\n",
    "    print(f\"Claimed bound f(0) = {f0:>6} -> Adversarial lambda = {float(lam):.3f}\")\n",
    "    print(f\"  Result: Tallies = {tallies} (All-Green)\")\n",
    "    print(f\"  Result: True Inconsistency I(s) = {raw_I} > {f0} (Claim defeated!)\\n\")\n",
    "    assert raw_I > f0\n",
    "\n",
    "# Test numerical replay functions from code_theorems\n",
    "success_t3, true_I, scores = replay_theorem_3_three_patch(R=60.0)\n",
    "assert success_t3\n",
    "print(f\"[REPLAY] Theorem 3 numerical test: R=60.0, True I={true_I}, Evaluator scores={scores}\")\n",
    "\n",
    "candidate_f = lambda j: 50.0 + 10.0 * j\n",
    "success_t4, i_val, bound_val = replay_theorem_4_no_recovery_modulus(candidate_f)\n",
    "assert success_t4\n",
    "print(f\"[REPLAY] Theorem 4 numerical test: Bound f(0)={bound_val}, Defeated by I(s)={i_val}\")\n",
    "print(\"[OK] The displayed numerical witness checks passed.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f4a17538",
   "metadata": {},
   "source": [
    "### Takeaway from Notebook 2\n",
    "1. Complete interface coverage is **not sufficient** for soundness.\n",
    "2. A nonzero realizable defect in the product of watcher kernels yields arbitrarily large invisible defect mass by scaling, when assignments are unrestricted.\n",
    "3. In Notebook 3, we explore the **Master Soundness Criterion** and discover why defect coupling can restore soundness even when evaluators have massive blind spots!"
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
   "version": "3.12.10"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/003_quotient_defect.ipynb`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/jupyter_notebooks/003_quotient_defect.ipynb`
- sha256: `2170a08916af19737da70203bc186b40e02cdb395c962aaa77f7bef19011eb2b`
- words: 1413

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "bdd608e3",
   "metadata": {},
   "source": [
    "# 003: Soundness, Defect Coupling, and Quotient Geometry\n",
    "\n",
    "**Local Green, Global Red** — Notebook 3 of 3\n",
    "\n",
    "**Core Topic:** The Master Soundness Criterion, Theorem 5 (sufficient condition), Theorem 6 (why triviality is not necessary: structural coupling), and the Remark on quotient distance $\\Phi(\\omega) = \\inf_t \\|\\omega - Dt\\|_1$.\n",
    "\n",
    "**AuthorityEffect:** None.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "d1df4aff",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "[OK] Quotient solver and coupled theorem modules loaded successfully!\n"
     ]
    }
   ],
   "source": [
    "import sys\n",
    "from pathlib import Path\n",
    "from fractions import Fraction\n",
    "import numpy as np\n",
    "\n",
    "# Dynamically locate and import sibling code directory\n",
    "nb_dir = Path.cwd().resolve()\n",
    "candidates = [\n",
    "    nb_dir.parent / \"code\",\n",
    "    nb_dir / \"code\",\n",
    "] + [p / \"code\" for p in nb_dir.parents if (p / \"code\" / \"code_core.py\").is_file()]\n",
    "\n",
    "for c in candidates:\n",
    "    if c.is_dir() and (c / \"code_quotient_solver.py\").is_file():\n",
    "        if str(c) not in sys.path:\n",
    "            sys.path.insert(0, str(c))\n",
    "        break\n",
    "\n",
    "from lgr_replay import (\n",
    "    coupled_tallies, coupled_raw_norm, coupled_all_green_forces_zero,\n",
    "    repair_mass, attained_at_zero, phi_lower_bound\n",
    ")\n",
    "from code_witnesses import (\n",
    "    TrivialKernelThreePatchSystem, CoupledSystem, ScalarQuotientWitness\n",
    ")\n",
    "from code_theorems import (\n",
    "    check_theorem_5_sufficiency, check_theorem_6_coupled_witness,\n",
    "    check_remark_irreparable_red\n",
    ")\n",
    "from code_quotient_solver import QuotientDistanceSolver, MinkowskiNorm\n",
    "\n",
    "print(\"[OK] Quotient solver and coupled theorem modules loaded successfully!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "1c0556b2",
   "metadata": {},
   "source": [
    "## 1. The Master Soundness Criterion\n",
    "\n",
    "Let $D: C^0 \\to C^1$ be the defect operator mapping an assignment $s$ to its interface defects:\n",
    "$$\\Delta(s) = Ds \\in \\prod_{e \\in E} F(a)$$\n",
    "\n",
    "The subspace of **realizable defects** is $\\operatorname{im}(D)$.\n",
    "The subspace of **undetectable defects** is the product of blind spots $\\prod_e K_e$.\n",
    "\n",
    "**Master Soundness Criterion.** All-Green forces Global Green ($I(s) = 0$) if and only if:\n",
    "$$\\operatorname{im}(D) \\cap \\prod_{e \\in E} K_e = \\{0\\}$$\n",
    "\n",
    "That is: *Soundness holds precisely when no nonzero realizable defect can hide inside the joint blind spots.*"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "9ec2155e",
   "metadata": {},
   "source": [
    "## 2. Theorem 5: The Trivial Blind Spot Condition (Sufficient)\n",
    "\n",
    "**Theorem 5 (Sufficient Condition).** If every interface is watched and has a trivial blind spot ($K_e = \\{0\\}$), then All-Green implies $I(s) = 0$.\n",
    "\n",
    "*Reason:* If $K_e = \\{0\\}$ for all $e$, then the ambient product $\\prod_e K_e = \\{0\\}$ is trivial.\n",
    "Its intersection with $\\operatorname{im}(D)$ is therefore automatically $\\{0\\}$, regardless of how sites are coupled!\n",
    "\n",
    "Let's verify this condition on a system where each interface is watched by full-rank projections:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "1b7caa86",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "[PASSED] The displayed example checks passed: Trivial blind spots guarantee that All-Green forces I(s) = 0 on this system.\n"
     ]
    }
   ],
   "source": [
    "tk = TrivialKernelThreePatchSystem()\n",
    "# Test on a zero assignment (All-Green and I=0)\n",
    "from code_core import Assignment\n",
    "zero_assignment = Assignment(states={name: np.zeros(3) for name in tk.system.sites})\n",
    "assert check_theorem_5_sufficiency(tk.system, zero_assignment)\n",
    "print(\"[PASSED] The displayed example checks passed: Trivial blind spots guarantee that All-Green forces I(s) = 0 on this system.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "bfd8f4e9",
   "metadata": {},
   "source": [
    "## 3. Theorem 6: Triviality is Not Necessary (The Coupled System)\n",
    "\n",
    "Must every interface have $K_e = \\{0\\}$ for the system to be sound? **No!**\n",
    "\n",
    "**Theorem 6 (Coupling Restores Soundness).**\n",
    "\n",
    "Take sites $(a_0,a_1,b)$, interfaces $e_i=(b,a_i)$, and zero translations. For every assignment,\n",
    "$$\n",
    "\\Delta(s)_{e_i} = 0 \\cdot s(a_i) - s(b) = -s(b).\n",
    "$$\n",
    "Thus both interface defects coincide without any equality assumption on $s(a_0)$ and $s(a_1)$.\n",
    "\n",
    "To follow the Python coordinate convention, write $s(b)=(v_0,v_1)$. Evaluator 0 reads the second coordinate and evaluator 1 reads the first. Their scores are $(|v_1|,|v_0|)$, and their blind spots are $K_0=\\mathbb R\\times\\{0\\}$ and $K_1=\\{0\\}\\times\\mathbb R$. This is the paper's construction with the evaluator labels interchanged.\n",
    "\n",
    "Both blind spots are nontrivial. Their product is a two-dimensional subspace of $(\\mathbb R^2)^2$. All-Green forces $v_0=v_1=0$, hence both defects vanish and $I(s)=0$.\n",
    "\n",
    "**Structural coupling compensates for individual blindness.**"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "2da866e1",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "       State v = (v1, v2) |     Tallies (J0, J1) |    True I(s) |  All-Green => I=0?\n",
      "----------------------------------------------------------------------------------\n",
      "(Fraction(0, 1), Fraction(0, 1)) | (Fraction(0, 1), Fraction(0, 1)) |            0 |               True\n",
      "(Fraction(1, 1), Fraction(0, 1)) | (Fraction(0, 1), Fraction(1, 1)) |            2 |               True\n",
      "(Fraction(0, 1), Fraction(1, 1)) | (Fraction(1, 1), Fraction(0, 1)) |            2 |               True\n",
      "(Fraction(3, 1), Fraction(-2, 1)) | (Fraction(2, 1), Fraction(3, 1)) |           10 |               True\n",
      "(Fraction(-7, 5), Fraction(11, 3)) | (Fraction(11, 3), Fraction(7, 5)) |       152/15 |               True\n",
      "\n",
      "[PASSED] The displayed example checks passed: Even with 1D blind spots on every interface, All-Green forces I=0 on this system.\n"
     ]
    }
   ],
   "source": [
    "samples = [\n",
    "    (Fraction(0), Fraction(0)),\n",
    "    (Fraction(1), Fraction(0)),\n",
    "    (Fraction(0), Fraction(1)),\n",
    "    (Fraction(3), Fraction(-2)),\n",
    "    (Fraction(-7, 5), Fraction(11, 3)),\n",
    "]\n",
    "\n",
    "print(f\"{'State v = (v1, v2)':>25} | {'Tallies (J0, J1)':>20} | {'True I(s)':>12} | {'All-Green => I=0?':>18}\")\n",
    "print(\"-\" * 82)\n",
    "\n",
    "for v in samples:\n",
    "    tallies = coupled_tallies(v)\n",
    "    raw_I = coupled_raw_norm(v)\n",
    "    forces_zero = coupled_all_green_forces_zero(v)\n",
    "    print(f\"{str(v):>25} | {str(tallies):>20} | {str(raw_I):>12} | {str(forces_zero):>18}\")\n",
    "    assert forces_zero\n",
    "\n",
    "cs = CoupledSystem()\n",
    "assert check_theorem_6_coupled_witness(cs)\n",
    "print(\"\\n[PASSED] The displayed example checks passed: Even with 1D blind spots on every interface, All-Green forces I=0 on this system.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "c11d6b55",
   "metadata": {},
   "source": [
    "## 4. The Remark: Raw Inconsistency vs Irreparable Quotient Defect\n",
    "\n",
    "The paper highlights two fundamentally distinct kinds of inconsistency:\n",
    "1. **Raw Inconsistency $I(s) = \\sum_e \\|\\Delta(s)_e\\|_1$:**\n",
    "   Disagreement that is generated by an actual section $s$. In the 3-patch system, $I(s_R) = R > 0$, but the defect is exact (it lies in $\\operatorname{im} D$).\n",
    "2. **Quotient Residual $\\Phi(\\omega) = \\inf_{t \\in C^0} \\|\\omega - Dt\\|_1$:**\n",
    "   The infimal residual distance under any possible internal adjustment of site states $t$.\n",
    "   If $\\Phi(\\omega) > 0$, the discrepancy **cannot be repaired within the image of the fixed repair operator D**.\n",
    "\n",
    "### The Irreparable Cochain $\\omega = (1, -1)$\n",
    "On the coupled system with scalar states, $Dt = (-t, -t)$ has diagonal image.\n",
    "Consider the cochain $\\omega = (1, -1)$:\n",
    "$$\\Phi(\\omega) = \\inf_{t \\in \\mathbb{R}} (|1 + t| + |-1 + t|) = 2 > 0$$\n",
    "The minimum is attained at $t = 0$.\n",
    "\n",
    "Let's use the Linear Programming quotient solver to estimate this using floating-point linear programming:"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "88fdba79",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Optimal quotient distance Phi(omega): 2.000000\n",
      "Optimal site adjustment t*:          [1.]\n",
      "Residual cochain (omega - D*t*):     [2. 0.]\n",
      "Dual witness certificate w:          [ 1. -1.]\n",
      "Dual objective:                      2.000000\n",
      "Duality gap:                         4.44e-16\n",
      "Is numerically certified:            True\n",
      "\n",
      "[CONFIRMED] The numerical estimate agrees with the exact analytic distance 2.\n"
     ]
    }
   ],
   "source": [
    "# Define coboundary matrix D for the scalar coupled system:\n",
    "# D * t = [-1; -1] * t\n",
    "coboundary_D = np.array([[-1.0], [-1.0]])\n",
    "\n",
    "# Test cochain omega = [1.0, -1.0]\n",
    "omega = np.array([1.0, -1.0])\n",
    "\n",
    "# Solve quotient distance using floating-point linear programming\n",
    "res = QuotientDistanceSolver.solve(\n",
    "    omega=omega,\n",
    "    D=coboundary_D,\n",
    "    norm=MinkowskiNorm.L1\n",
    ")\n",
    "\n",
    "print(f\"Optimal quotient distance Phi(omega): {res.primal_distance:.6f}\")\n",
    "print(f\"Optimal site adjustment t*:          {res.optimal_alpha}\")\n",
    "print(f\"Residual cochain (omega - D*t*):     {res.residual}\")\n",
    "print(f\"Dual witness certificate w:          {res.dual_witness}\")\n",
    "print(f\"Dual objective:                      {res.dual_objective:.6f}\")\n",
    "print(f\"Duality gap:                         {res.duality_gap:.2e}\")\n",
    "print(f\"Is numerically certified:            {res.is_numerically_certified}\")\n",
    "\n",
    "assert abs(res.primal_distance - 2.0) < 1e-6\n",
    "assert res.is_numerically_certified\n",
    "assert attained_at_zero()\n",
    "assert phi_lower_bound() == Fraction(2)\n",
    "assert check_remark_irreparable_red()\n",
    "\n",
    "print(\"\\n[CONFIRMED] The numerical estimate agrees with the exact analytic distance 2.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "29608e3a",
   "metadata": {},
   "source": [
    "### Final Synthesis: The Core Lessons of Local Green, Global Red\n",
    "1. **Passivity:** Evaluators can never manufacture inconsistency ($J^\\alpha \\le I$).\n",
    "2. **The Mechanism of False Green:** A defect is invisible exactly when it lies in the corresponding joint kernel.\n",
    "3. **Coverage $\\ne$ Soundness:** A nonzero realizable defect in the product of watcher kernels yields arbitrarily large invisible defect mass by scaling, when assignments are unrestricted.\n",
    "4. **Coupling Can Restore Soundness:** Soundness requires $\\operatorname{im}(D) \\cap \\prod_e K_e = \\{0\\}$; structural coupling can eliminate unobserved directions.\n",
    "5. **Raw vs Quotient:** A raw inconsistency might be reparable by internal realignment (exact cochain), while an irreparable defect ($\\Phi > 0$) represents an insurmountable structural obstruction."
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
   "version": "3.12.10"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/axiom_report.txt`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/axiom_report.txt`
- sha256: `b1cbc75ec68a76b9851859976a82905acd068ffc75f5edc7540a6df7d55ce565`
- words: 597

```text
ObserverVisibility Lean 4 Axiom Census Report
Date: 2026-10-05
Historical toolchain label (unverified): Lean 4 (leanprover/lean4:v4.13.0)
Replay target: leanprover/lean4:v4.34.0-rc1; historical declaration reports below are not a fresh build receipt
Declarations listed: 81

'PO000.ObserverVisibility.tally_le_rawNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.localGreen_of_globalGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.allGreen_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.rawNorm_eq_zero_of_allGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.coverage_of_jointTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.three_patch_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.rawNorm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.full_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.joint_kernel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.allGreen_forces_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.repair_mass_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.omega_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.tally_le_rawNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.localGreen_of_globalGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.allGreen_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.rawNorm_eq_zero_of_allGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.coverage_of_jointTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.three_patch_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.rawNorm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.full_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.joint_kernel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.allGreen_forces_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.repair_mass_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.repair_mass_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.omega_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.normLinf_le_normL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.normL2_le_normL1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.norm_minkowski_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_minkowski_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_attained_minkowski_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normLinf_le_general_normL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL2_le_general_normL1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL1_le_sqrt_card_mul_general_normL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_norm_minkowski_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL1_le_card_mul_general_normLinf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_equiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL2_equiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_sign_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL2_sign_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormLinf_sign_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l2_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormLinf_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_linf_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.master_soundness_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.scaledDefect_is_section_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.vector_no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.cycleDefect_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.cycleDefect_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.C3.gen_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.C3.false_green' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.C3.scaled_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.transDefect_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.gaugeTrans_frame' depends on axioms: [propext, Quot.sound]
'ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.CycleBlindSpot.SignFlip.unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.allGreen_of_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.sound_iff_of_kernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.augment_allGreen_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.duplicate_allGreen_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.augment_preserves_false_green' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/lake-manifest.json`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/lake-manifest.json`
- sha256: `284657df33b07f3f40857060b57bc5deea672ad64654b1d3a77783747f64faa7`
- words: 191

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"url": "https://github.com/leanprover-community/mathlib4",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
   "name": "mathlib",
   "manifestFile": "lake-manifest.json",
   "inputRev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
   "inherited": false,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/plausible",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
   "name": "plausible",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/LeanSearchClient",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
   "name": "LeanSearchClient",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/import-graph",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
   "name": "importGraph",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/ProofWidgets4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
   "name": "proofwidgets",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/aesop",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "4a174c490d8707121c4a9290800489f105d85e07",
   "name": "aesop",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/quote4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
   "name": "Qq",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover/lean4-cli",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
   "name": "Cli",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.35.0",
   "inherited": true,
   "configFile": "lakefile.toml"}],
 "name": "observer_visibility",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/PROVENANCE.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/PROVENANCE.md`
- sha256: `7fd7fec6edc2abeeebcd1b7d43348559ff03aeea0ae1a128a17b51b0a3513c9e`
- words: 2283

```markdown
# Provenance of the two Lean sources in this deposit

This deposit ships **two** Lean files, from the two parallel builds this
deposit unions (see the change log):

* `observer_visibility.lean` — **this deposit's own mechanization**
  (namespace `ObserverVisibility`): the note's seven core results plus the
  vector no-recovery theorem, the master soundness criterion, the Minkowski
  quotient chains, and the non-linear evaluation bounds. Its compile
  receipt is in the final section of this file.
* `po000_l004_observer_visibility.lean` — the **anchor snapshot**
  (namespace `PO000.ObserverVisibility`), whose provenance and receipt are
  the sections immediately below (unchanged from packaging time).

An earlier revision of this file described only the snapshot while
`lean4/README.md` named `observer_visibility.lean` as "Source"; the two
documents contradicted each other because neither parallel build saw the
other's files. Both are now described, accurately, in both places.

## Part 1 — the anchor snapshot `po000_l004_observer_visibility.lean`

## Where the canonical file lives, and why a snapshot ships here

The canonical copy of this file lives in the anchor estate of the paper
*Projection Obstruction for Factorized States* (PO-000), at

    002_projection_obstruction/000_projection_obstruction/lean4/po000_l004_observer_visibility.lean

This is a **byte-identical deposit snapshot taken at anchor version v6.3
(2026-08-31)**. The estate is not publicly readable, and this note needs the
observer-visibility Lean source to be self-contained rather than depending on a
private repository path. A Zenodo deposit must be self-contained — nothing
required to reproduce a claim may live only in a private repository — which is
why the snapshot is included here.

The file is not edited in any way. Its header comments reference PO-000
section numbers (§7.4.x, S13, S14); those are provenance markers into the
anchor paper, and the note's §6 table is the reader-facing map from this
note's theorem numbers to the Lean declarations.

## Snapshot identity

SHA-256 of `po000_l004_observer_visibility.lean` (must match the
`SHA256SUMS` line at the deposit root, and matched the estate original at
packaging time):

    aa34acc95bf399ac085ee4fcc379f6490e691e4bcb557d4ebe24200b6230f295

## Toolchain and compile command

Toolchain: `leanprover/lean4:v4.34.0-rc1` with Mathlib (community
toolchain). To recompile, run from any Lake project pinned to that
toolchain with Mathlib as a dependency:

    lake env lean <absolute path to>/po000_l004_observer_visibility.lean

The file imports only `Mathlib` and compiles standalone (it is not tied to
the estate's build tree).

## Compile receipt (actual output, packaging-time run of 2026-08-31)

Exit code: **0**. The two warnings are Mathlib's unused-simp-argument
linter (cosmetic; no proof content). The fourteen `#print axioms` lines
below are the complete axiom report — every declaration is within
`{propext, Classical.choice, Quot.sound}` (Lean's three standard axioms),
and there is no `sorry`.

``​`text
<PATH>/po000_l004_observer_visibility.lean:209:21: warning: This simp argument is unused:
  Pi.single_eq_of_ne (Fin.succAbove_ne a i)

Hint: Omit it from the simp argument list.
  [apply] simp [deleteCoord]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<PATH>/po000_l004_observer_visibility.lean:227:8: warning: This simp argument is unused:
  Pi.single_eq_of_ne (Fin.succAbove_ne i _)

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'PO000.ObserverVisibility.tally_le_rawNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.localGreen_of_globalGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.allGreen_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.rawNorm_eq_zero_of_allGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.coverage_of_jointTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.three_patch_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.rawNorm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.ThreePatch.no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.full_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.joint_kernel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.Coupled.allGreen_forces_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.repair_mass_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PO000.ObserverVisibility.QuotientWitness.omega_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
``​`

(`<PATH>` abbreviates the absolute path of the compiled snapshot on the
packaging machine; the warning line/column numbers `209:21` and `227:8`
are positions in this byte-identical file.)

## Declaration inventory

The fourteen public declarations behind the `#print axioms` block, each
mapped to its claim-ledger row (see
`../local_green_global_red_claim_ledger.md`):

| Lean declaration (`PO000.ObserverVisibility.` prefix omitted) | Ledger row |
| --- | --- |
| `tally_le_rawNorm` | LGR-T1 |
| `localGreen_of_globalGreen` | LGR-T1 |
| `allGreen_iff_kernel` | LGR-T2 |
| `rawNorm_eq_zero_of_allGreen` | LGR-T5 |
| `coverage_of_jointTrivial` | LGR-T5 |
| `ThreePatch.three_patch_witness` | LGR-T3 |
| `ThreePatch.rawNorm_scaled` | LGR-T3, LGR-T4 |
| `ThreePatch.no_recovery_modulus` | LGR-T4 |
| `Coupled.full_coverage` | LGR-T6 |
| `Coupled.joint_kernel_nontrivial` | LGR-T6 |
| `Coupled.allGreen_forces_zero` | LGR-T6 |
| `QuotientWitness.repair_mass_ge_two` | LGR-R1 |
| `QuotientWitness.repair_mass_attained` | LGR-R1 |
| `QuotientWitness.omega_not_exact` | LGR-R1 |

(`ThreePatch.scaledDefect_is_section_defect`, cited by the note's §6 table
for Theorem 3's section-realization, is a supporting theorem inside the
same file; the fourteen above are the ones with committed `#print axioms`
reports.)

## Part 2 — this deposit's own `observer_visibility.lean`

Not a snapshot: this file was produced for this deposit by the parallel
full-package build and is a strict extension of the snapshot's mathematics
(same seven core results, without the `PO000.` namespace prefix, plus the
vector no-recovery theorem `ThreePatch.vector_no_recovery_modulus`, the
master soundness criterion `master_soundness_iff`, the
`MinkowskiQuotient.*` norm chains, and the `NonlinearEvaluation.*` bounds).

SHA-256 of `observer_visibility.lean` at the 2026-09-09 receipt below
(historical; superseded by the 2026-10-05 extension in Part 3, whose SHA
is the one that must match the `SHA256SUMS` line at the deposit root):

    9585ff8f40d0c2f5fa45c3086bd1199fe4a65c37d94ba4af3643e7261000efec

### Compile receipt (actual output, verification run of 2026-09-09)

Toolchain: `leanprover/lean4:v4.34.0-rc1` with Mathlib (community
toolchain), same as Part 1; the file imports only `Mathlib` and compiles
standalone via

    lake env lean <absolute path to>/observer_visibility.lean

Exit code: **0**. The **43** `#print axioms` lines below are the complete
axiom report — every declaration is within `{propext, Classical.choice,
Quot.sound}`, and there is no `sorry`.

``​` text
'ObserverVisibility.tally_le_rawNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.localGreen_of_globalGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.allGreen_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.rawNorm_eq_zero_of_allGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.coverage_of_jointTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.three_patch_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.rawNorm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.full_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.joint_kernel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.Coupled.allGreen_forces_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.repair_mass_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.repair_mass_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.QuotientWitness.omega_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.normLinf_le_normL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.normL2_le_normL1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.norm_minkowski_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_minkowski_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_attained_minkowski_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normLinf_le_general_normL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL2_le_general_normL1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL1_le_sqrt_card_mul_general_normL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_norm_minkowski_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.general_normL1_le_card_mul_general_normLinf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_equiv_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL2_equiv_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_sign_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL2_sign_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormLinf_sign_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l2_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormL1_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.MinkowskiQuotient.generalNormLinf_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_subadditive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.MinkowskiQuotient.quotient_residual_linf_subadditive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.master_soundness_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.ThreePatch.scaledDefect_is_section_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.ThreePatch.vector_no_recovery_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
``​`

(`<PATH>` abbreviates the absolute path of the compiled file on the
verification machine, as in Part 1.)

## Publication replay note (2026-09-09)

For the final first-publication readiness pass, the exact shipped Lean files
were copied to a short temporary Lake project on Windows to avoid path-length
failures under the repository checkout. The shipped `lake-manifest.json`
pinned the Mathlib and transitive dependency revisions.

Commands replayed:

    lake exe cache get! observer_visibility.lean po000_l004_observer_visibility.lean
    lake build ObserverVisibility

Results: the cache command exited 0 after decompressing 8691 files. The final
Lake build exited 0 with `Build completed successfully (8709 jobs)`. The
deposit-owned `observer_visibility.lean` replay emitted no warnings; the
byte-identical anchor snapshot retained its two documented unused-simp-argument
warnings. All reported axioms remained within
`{propext, Classical.choice, Quot.sound}`.

## Part 3 — 2026-10-05 Theorem 7 extension replay

`observer_visibility.lean` was extended by appending the namespace
`ObserverVisibility.CycleBlindSpot` (paper Theorem 7: cycle telescoping and
kernel dependence under identity translations with 1-D blind spots, plus the
C₃ instance). No earlier declaration was changed. The anchor snapshot
`po000_l004_observer_visibility.lean` is unchanged (SHA in Part 1).

SHA-256 of the extended `observer_visibility.lean` at this receipt (1049
lines, 53 `#print axioms` commands; historical, superseded by Part 4, whose
SHA is the one that must match the `SHA256SUMS` line at the deposit root):

    c676229d5f31b20c8512bdf689eae336e8f441a2b091d757263de3b400a3ba3e

Toolchain: `leanprover/lean4:v4.34.0-rc1` (from the shipped
`lean-toolchain`), Mathlib revision pinned by the shipped
`lake-manifest.json`. The shipped lakefile, toolchain file, manifest, and
both `.lean` files were copied to a short-path Lake project `<PATH>` on
Windows (path-length workaround, as in the 2026-09-09 replay).

Commands replayed:

    lake exe cache get
    lake build ObserverVisibility -v

Result: exit 0, `Build completed successfully (8709 jobs).` The only
warnings are the two documented unused-simp-argument warnings of the anchor
snapshot (`po000_l004_observer_visibility.lean:209:21` and `:227:8`). All 53
`ObserverVisibility` axiom reports are within
`{propext, Classical.choice, Quot.sound}`; no `sorry`. The 43 reports listed
in Part 2 recur unchanged; the 10 new reports are (verbatim, `info:`
prefix and file position retained):

``​`text
info: observer_visibility.lean:1040:0: 'ObserverVisibility.CycleBlindSpot.cycleDefect_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1041:0: 'ObserverVisibility.CycleBlindSpot.cycleDefect_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1042:0: 'ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1043:0: 'ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1044:0: 'ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1045:0: 'ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1046:0: 'ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1047:0: 'ObserverVisibility.CycleBlindSpot.C3.gen_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1048:0: 'ObserverVisibility.CycleBlindSpot.C3.false_green' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1049:0: 'ObserverVisibility.CycleBlindSpot.C3.scaled_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
``​`

Scope of what this receipt supports: the Lean kernel accepted the stated
Theorem 7 declarations under the three standard axioms. It does not check
the paper's prose wording, the ℓ¹ mass `4|t|` of the C₃ witness, or any
result listed in the paper's §11 as prose-only.

## Part 4 — 2026-10-05 Theorem 7′ and Redundancy Corollary replay

`observer_visibility.lean` was extended again by appending (a) an
invertible-translation block in `ObserverVisibility.CycleBlindSpot`
(Theorem 7′: gauge reduction, trivial holonomy, holonomy with
`w ↦ w - H w` surjective, sign-flip 3-cycle) and (b) the namespace
`ObserverVisibility.Redundancy` (structural Redundancy Corollary). The only
edits to earlier text are two header-comment additions and one scope
comment in the Theorem 7 block; no earlier declaration changed. The anchor
snapshot is unchanged.

SHA-256 of the extended `observer_visibility.lean` (1406 lines, 67
`#print axioms` commands; must match the `SHA256SUMS` line at the deposit
root):

    c8ec2366e2cbc28b55f9c9eff53009459316f52021a9265d339f4090b2921476

Toolchain, short-path procedure, and commands as in Part 3 (`lake build
ObserverVisibility -v` against the shipped `lean-toolchain` and
`lake-manifest.json`). Before the pinned replay the draft was also
elaborated against a separate local Mathlib build on Lean v4.33.1 with no
errors or warnings; that run is not the receipt.

Result: exit 0, `Build completed successfully (8709 jobs).` The only
warnings are the two documented anchor-snapshot warnings. All 67
`ObserverVisibility` axiom reports are within
`{propext, Classical.choice, Quot.sound}` (`gaugeTrans_frame` uses the
subset `{propext, Quot.sound}`); no `sorry`. The 53 reports of Part 3 recur;
the 14 new reports are (verbatim):

``​`text
info: observer_visibility.lean:1393:0: 'ObserverVisibility.CycleBlindSpot.transDefect_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1394:0: 'ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1395:0: 'ObserverVisibility.CycleBlindSpot.gaugeTrans_frame' depends on axioms: [propext, Quot.sound]
info: observer_visibility.lean:1396:0: 'ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1397:0: 'ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1398:0: 'ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1399:0: 'ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: observer_visibility.lean:1400:0: 'ObserverVisibility.CycleBlindSpot.SignFlip.unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1401:0: 'ObserverVisibility.Redundancy.allGreen_of_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1402:0: 'ObserverVisibility.Redundancy.sound_iff_of_kernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1403:0: 'ObserverVisibility.Redundancy.augment_allGreen_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1404:0: 'ObserverVisibility.Redundancy.duplicate_allGreen_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1405:0: 'ObserverVisibility.Redundancy.augment_preserves_false_green' depends on axioms: [propext, Classical.choice, Quot.sound]
info: observer_visibility.lean:1406:0: 'ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
``​`

Scope of what this receipt supports: the Lean kernel accepted the stated
Theorem 7′ and Redundancy declarations under the standard axioms. It does
not cover holonomies `H ≠ I` with nonzero fixed vectors, non-invertible
translations, or the measurement count `k` of the Boxed Theorem.

## Part 5 — standalone rational repair replay, 2026-10-10

Release candidate: v1.3.1. The installed compiler's reported version was
checked against `lean4/lean-toolchain` before this replay:
`leanprover/lean4:v4.34.0-rc1`.

Source SHA-256 (`minkowski_repair.lean`): `911b88b30f2938ccc85f08e26da85793c341666b8a7b9028aa538f10bd54c091`.
The standalone compiler elaborated that source with its output in a unique
temporary directory, exit 0. All 19 named axiom reports were required:

``​`text
'MinkowskiRepair.diag_l1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_l2_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_linf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_zero_l1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_zero_l2_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_zero_linf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.diag_vanish_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.r2_l1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.r2_l2_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.r2_linf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_l1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_l2_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_linf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_vanish_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_points_coincide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_pair_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_zero_l1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_zero_l2_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinkowskiRepair.skew_zero_linf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
``​`

This receipt covers rational identities and squared Euclidean quantities only.
It does not formalize the real infima, square roots, graph incidence realization,
or compactness recovery argument. Those written proofs retain their stated scopes.

The full Lake route was attempted and refused before compilation:
`Missing local Lake dependency: mathlib; refusing to download`.
The pinned Mathlib revision is `de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`.
The available local Mathlib cache belongs to Lean v4.33.1 and was not substituted.
Consequently the 81-report Lake census remains historical evidence for this
release candidate; no fresh full Lake success or external publication is claimed.

```

## `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/README.md`

- original: `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/lean4/README.md`
- sha256: `838949130dcac6bc5eb9bb60fb46ba5f6530fed4d4fa19d2bdb08df36e15c009`
- words: 324

```markdown
# Local Green, Global Red — Lean 4 sources

This package ships three mathematical sources. `Census.lean` and `lakefile.lean` are infrastructure.

| Source | Role | Axiom reports |
| --- | --- | --- |
| `observer_visibility.lean` | Current manuscript observer results and explicit edge-level calculations in `ObserverVisibility`; also supplementary cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments | 67 in the historical 2026-10-05 receipt |
| `po000_l004_observer_visibility.lean` | Byte-identical anchor v6.3 snapshot in `PO000.ObserverVisibility` | 14 in the historical packaging receipt |
| `minkowski_repair.lean` | Rational repair/minimizer identities for LGR-R2–R4 in `MinkowskiRepair`; squared Euclidean quantities | 19 standalone reports |

The current manuscript has Theorems 1–6, the Master Soundness Criterion, a prose finite-dimensional recovery proposition, and repair lemmas. Its §6 and the claim ledger give the current declaration map. Historical “Theorem 7”, “Theorem 7′”, and “Redundancy Corollary” labels refer to supplementary developments, not numbered results in this manuscript.

The rational repair source works over `Rat`. Its Euclidean identities concern squares. Written proofs establish real infima and square-root conclusions. The compactness recovery proposition has no Lean declaration here. The six-site graph realization is established in prose; the observer source formalizes the stated edge-level calculations. Supplementary non-linear bounds and norm-chain evaluations retain the narrower scopes documented in the claim ledger.

The two observer sources are Lake roots and use Mathlib pinned in `lake-manifest.json`. `python ../verify_deposit.py --lean` (from this directory) validates the compiler pin, builds them, and compares the 81 named reports with `axiom_report.txt` via the generated `Census.lean`. The standalone rational module is not a Lake root; the default verifier elaborates it separately and requires all 19 named reports.

All compilation uses `leanprover/lean4:v4.34.0-rc1`. A different compiler or absent local Lake dependencies must be reported as a failed replay, not replaced by a new pin. Historical receipts in `PROVENANCE.md` retain their dates and scope; they are not fresh release verification. The axiom whitelist is `propext`, `Classical.choice`, and `Quot.sound`. Source files and tooling are Apache 2.0 under `../LICENSE-CODE`.

```
