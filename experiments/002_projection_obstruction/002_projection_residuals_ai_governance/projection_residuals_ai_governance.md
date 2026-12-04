# 002 Projection Residuals Ai Governance

## 004_PROJECTION_OBSTRUCTION Monograph Series (002_projection_residuals_ai_governance)

**Date:** 2026-07-29 · **Version:** v1.0  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)  
**Status:** RELEASED  
**Authority:** `AuthorityEffect::None`  

## Mechanism inventory

| Slot | Value / Description |
| --- | --- |
| **Primitive Differences** | $\delta c = \text{{defect mass}}$ |
| **Carriers / Structure** | Finite Graph 0-Cochain / Hilbert Space |
| **Cochain complex** | $C^0 \to C^1 \to C^2$ |
| **Coboundary maps** | $\delta^0, \delta^1$ |
| **ZeroRel** | Preserved under $L_1$ quotient |
| **Licensed repairs** | None |
| **Quotient / Q1** | Banach Quotient |
| **Residuals** | $\delta c \neq 0$ boundary defect |
| **Witnesses** | Replayable Python / Rust Certifiers |
| **Observers / profiles** | Operational Observer |
| **Anomalons** | None |
| **CompletionLaw** | Finite Cochain Completion |
| **Terminal / route** | Route to Anomalon Estate |
| **AuthorityEffect** | None |

## PO-002 — Projection Residuals for Dashboard Blindness: A Finite AI-Governance Audit Fixture

**Author:** Jeremy H. Carroll  
**Date:** July 2026  
**Canonical Version:** `v1.0`  
**Paper Identity:** `PO-002`  
**Legacy File Identity:** `002_projection_residuals_ai_governance.md` (legacy: Paper 002 / Paper 001G)  

**Status:** finite discrete theorem and replayable toy fixture; governance interpretation is conditional and non-empirical.

**Authority:** none. This paper produces diagnostic receipts under a declared observer. It does not authorize deployment, intervention, compliance, safety, punishment, model promotion, or policy.

> **Vector Receipt Primacy:** Vector receipts ($r_e$) before scalar policy ($J_{w,g}$). A scalar policy tally cannot overwrite or replace the raw vector ledger.
>
**Main theorem:** for a family of finite binary interaction graphs, if a declared factorizing dashboard erases a uniformly positive edge residual on a positive density of edges, then any declared incident tally with faithful lower-bounded weights is $\Omega(N)$. The conclusion is about the declared tally, not global distribution distance, welfare, harm, risk, truth, or authority.

**Replayable witness:** on disjoint binary pairs, a local stochastic update correlates each pair while leaving every one-node marginal unchanged. The dashboard output is exactly unchanged, each vector edge receipt is nonzero, and the raw $\ell^1$ incident tally is $N|\varepsilon|/2$.

**Hard non-claims:** no real-world detector-adequacy theorem; no empirical AI-safety result; no universal governance metric; no claim that an $\Omega(N)$ incident tally is $\Omega(N)$ social harm; no authority theorem; no consciousness, sentience, cognition, or subjective-awareness claim.

Abstract

A benchmark, dashboard, risk score, or policy ontology is a lossy observer. This note gives that statement a small falsifiable kernel. The full state is a joint distribution on finitely many binary nodes. The declared dashboard replaces the joint distribution by the product of its one-node marginals. Pair interactions are therefore invisible whenever they leave those marginals unchanged.

For every declared edge $e=(u,v)$, the paper preserves the vector receipt

$$
r_e(p)=p_{uv}-p_u\otimes p_v.
$$

Only after these receipts are stored may a policy choose gauges and weights and form

$$
J_{w,g}(p)=\sum_{e\in E}w_e g_e(r_e(p)).
$$

The finite density-to-tally theorem is elementary but exact: if $g_e(r_e)\ge\nu$ on at least an $\eta$-fraction of a graph family with $|E_N|\ge aN$, and $w_e\ge w_{\min}>0$ there, then $J_{w,g}\ge a\eta w_{\min}\nu N$. A bounded-degree assumption also gives a linear upper bound when gauges and weights are uniformly bounded.

The theorem is then realized by an exact rational binary update. Starting from independent fair bits, each disjoint pair is locally updated so that equal outputs have probability $(1+\varepsilon)/2$ and unequal outputs have probability $(1-\varepsilon)/2$. Every node remains fair, while each pair residual is

$$
\frac{\varepsilon}{4}(1,-1,-1,1).
$$

At $\varepsilon=1/2$, the dashboard remains the uniform product, the raw edge $\ell^1$ receipt is $1/2$, the edge total variation is $1/4$, and the $N/2$-edge incident tally is $N/4$.

This is a geometry of proxy blindness, not a theorem about deployed institutions. It supplies a concrete mechanism adjacent to Goodhart effects, performative prediction, and reward hacking: a system can move in interaction coordinates that a marginal dashboard erases. It does not show optimization, strategic behavior, distributional causality, or real-world harm. Detector adequacy remains an external certificate obligation, and missing adequacy routes to `NoRule` or refusal rather than authority.

1. Declared finite governance observer

Let $G_N=(V_N,E_N)$ be a finite graph with $|V_N|=N$. Each node has binary state space

$$
\Sigma_v=\{-1,+1\}.
$$

Let

$$
\Delta_N:=\Delta(\Sigma^{V_N})
$$

be the simplex of joint distributions. For $p\in\Delta_N$, write $p_v$ and $p_{uv}$ for its one-node and two-node marginals.

> **Definition 1.1 — Factorizing dashboard observer.**
>
> $$
> \Pi_{\mathrm{fact}}(p):=\bigotimes_{v\in V_N}p_v.
> $$
>
The map is a nonlinear retraction onto the product-distribution manifold:

$$
\Pi_{\mathrm{fact}}^2=\Pi_{\mathrm{fact}},
$$

because a product distribution has the same one-node marginals used to construct it.

The dashboard retains the full vector of declared node marginals. It is *factorizing* because it discards every dependency not determined by those marginals. No claim is made that a real dashboard has this exact form; it is a finite test model.

> **Definition 1.2 — Vector edge receipt.**
>
> For $e=(u,v)\in E_N$,
>
> $$
> r_e(p):=p_{uv}-p_u\otimes p_v
> \in W_e:=\left\{x\in\mathbb R^{\Sigma_u\times\Sigma_v}:\sum_{a,b}x_{ab}=0\right\}.
> $$
>
Equivalently, $r_e(p)$ is the $uv$-marginal of the global projection residual

$$
R(p):=p-\Pi_{\mathrm{fact}}(p).
$$

The vector ledger is

$$
\mathbf r(p):=(r_e(p))_{e\in E_N}\in\prod_{e\in E_N}W_e.
$$

This is the primary audit object. It preserves sign, coordinate, edge identity, and provenance. It is not yet a scalar score.

> **Definition 1.3 — Declared incident tally.**
>
> Let $g_e:W_e\to[0,\infty)$ be declared gauges and $w_e\ge0$ declared policy weights. Define
>
> $$
> J_{w,g}(p):=\sum_{e\in E_N}w_e g_e(r_e(p)).
> $$
>
The raw $\ell^1$ choice is $g_e(x)=\|x\|_1$. The total-variation choice is $g_e(x)=\frac12\|x\|_1$. The factor $1/2$, the weights, protected-edge classes, thresholds, and noncompensable constraints are policy declarations. The mathematics does not discover them.

The tally is an **incident tally**. Overlapping edges may count the same node repeatedly, and correlated edge receipts need not represent independent events. It is not a global norm on $p-\Pi p$ and is not an additive welfare or harm measure.

2. Finite density-to-tally theorem

Consider a family $\{G_N\}$. Assume constants $a,\eta,\nu,w_{\min}>0$, independent of $N$, such that:

1. $|E_N|\ge aN$;
2. an active set $A_N\subseteq E_N$ satisfies $|A_N|\ge\eta|E_N|$;
3. $g_e(r_e(p_N))\ge\nu$ for every $e\in A_N$;
4. $w_e\ge w_{\min}$ for every $e\in A_N$.

> **Theorem 2.1 — Positive-Density Projection Residual Gives an Extensive Declared Incident Tally.** `[PROVEN]`
>
> Under assumptions 1–4,
>
> $$
> J_{w,g}(p_N)
> \ge a\eta w_{\min}\nu N.
> $$
>
> Hence $J_{w,g}(p_N)=\Omega(N)$ with constants fixed by the declared graph, detector, and policy family.
>
*Proof.* Nonnegativity and the active-edge hypotheses give

$$
\begin{aligned}
J_{w,g}(p_N)
&=\sum_{e\in E_N}w_eg_e(r_e(p_N))\\
&\ge\sum_{e\in A_N}w_eg_e(r_e(p_N))\\
&\ge |A_N|w_{\min}\nu\\
&\ge\eta|E_N|w_{\min}\nu\\
&\ge a\eta w_{\min}\nu N.
\end{aligned}
$$

$\square$

If the graph family has maximum degree at most $\Delta$, the gauges satisfy $g_e(r_e)\le G_{\max}$, and weights satisfy $w_e\le w_{\max}$, then

$$
J_{w,g}(p_N)
\le |E_N|w_{\max}G_{\max}
\le\frac{\Delta}{2}w_{\max}G_{\max}N.
$$

Thus the same declared tally is $\Theta(N)$ under both uniform lower and upper bounds. This upper bound is bookkeeping, not a physical locality theorem.

### 2.1 Exact claim boundary

The theorem proves only a sum inequality. It does not prove:

* independence of edge incidents;
* a lower bound on global total variation or relative entropy;
* a lower bound on social cost, rights violation, tail risk, or harm;
* that the active set was measured correctly;
* that the graph or binary encoding is adequate;
* that the weights deserve policy authority.

If zero weights are permitted on protected active edges, $w_{\min}>0$ fails and so does the lower bound. This is not a technical nuisance: a weight-zero policy is a detector erasure.

3. Local binary update with unchanged marginals

Fix $-1\le\varepsilon\le1$. On one ordered pair $(X,Y)\in\{-1,+1\}^2$, define a local stochastic update $K_\varepsilon$ as follows:

1. retain $X'=X$;
2. draw an independent sign $C\in\{-1,+1\}$ with

$$
\Pr(C=+1)=\frac{1+\varepsilon}{2},
\qquad
\Pr(C=-1)=\frac{1-\varepsilon}{2};
$$

3. set $Y'=CX'$.

The update uses only data and randomness local to the pair. It is a finite Markov kernel; it is not a model of a real institution or learning system.

Start from independent fair bits:

$$
p_0(x,y)=\frac14.
$$

The output $q_\varepsilon=K_\varepsilon p_0$, in coordinate order

$$
(++,+-,-+,--),
$$

is

$$
q_\varepsilon
=\frac14(1+\varepsilon,1-\varepsilon,1-\varepsilon,1+\varepsilon).
$$

> **Lemma 3.1 — Invisible Pair-Correlation Update.** `[PROVEN, EXACT FINITE]`
>
> Both output marginals remain uniform,
>
> $$
> (q_\varepsilon)_X=(q_\varepsilon)_Y=\left(\frac12,\frac12\right),
> $$
>
> so
>
> $$
> \Pi_{\mathrm{fact}}(q_\varepsilon)=p_0.
> $$
>
> The vector edge receipt is
>
> $$
> r(q_\varepsilon)
> =q_\varepsilon-p_0
> =\frac{\varepsilon}{4}(1,-1,-1,1),
> $$
>
> with
>
> $$
> \|r(q_\varepsilon)\|_1=|\varepsilon|,
> \qquad
> \operatorname{TV}(q_\varepsilon,p_0)=\frac{|\varepsilon|}{2}.
> $$
>
*Proof.* Summing the first two and last two coordinates gives the $X$-marginal; summing coordinates $1,3$ and $2,4$ gives the $Y$-marginal. Each sum is $1/2$. Subtraction and the two norm calculations are immediate. $\square$

The dashboard is exactly green for every $\varepsilon$, while the pair receipt is red whenever $\varepsilon\ne0$.

4. Replayable $N$-node toy case

Let $N=2m$ and take the declared graph to be the matching

$$
E_N=\{(1,2),(3,4),\ldots,(N-1,N)\}.
$$

Start from the uniform product distribution on all $N$ bits and apply $K_\varepsilon$ independently on every matching edge. The output is

$$
p_N^\varepsilon=\bigotimes_{e\in E_N}q_\varepsilon.
$$

Every node marginal remains fair, so

$$
\Pi_{\mathrm{fact}}(p_N^\varepsilon)=p_N^0.
$$

Every declared edge has the same vector receipt and raw $\ell^1$ magnitude:

$$
r_e=\frac{\varepsilon}{4}(1,-1,-1,1),
\qquad
\|r_e\|_1=|\varepsilon|.
$$

With unit weights,

$$
J_{\ell^1}(p_N^\varepsilon)
=\frac N2|\varepsilon|.
$$

At $\varepsilon=1/2$,

$$
\|r_e\|_1=\frac12,
\qquad
\operatorname{TV}_e=\frac14,
\qquad
J_{\ell^1}=\frac N4,
\qquad
J_{\mathrm{TV}}=\frac N8.
$$

### 4.1 Exact-arithmetic replay

The following standard-library Python snippet replays one receipt and the extensive tally with rational arithmetic:

```python
from fractions import Fraction as F

eps = F(1, 2)
q = (
    (1 + eps) / 4,
    (1 - eps) / 4,
    (1 - eps) / 4,
    (1 + eps) / 4,
)
product = (F(1, 4),) * 4
receipt = tuple(qi - pi for qi, pi in zip(q, product))

x_margin = (q[0] + q[1], q[2] + q[3])
y_margin = (q[0] + q[2], q[1] + q[3])
l1 = sum(abs(x) for x in receipt)
tv = l1 / 2

N = 8
edge_count = N // 2
l1_tally = edge_count * l1
tv_tally = edge_count * tv

assert x_margin == (F(1, 2), F(1, 2))
assert y_margin == (F(1, 2), F(1, 2))
assert receipt == (F(1, 8), F(-1, 8), F(-1, 8), F(1, 8))
assert l1 == F(1, 2)
assert tv == F(1, 4)
assert l1_tally == F(N, 4)
assert tv_tally == F(N, 8)

print("receipt =", receipt)
print("l1, tv =", l1, tv)
print("N, l1_tally, tv_tally =", N, l1_tally, tv_tally)
```

Expected output:

```text
receipt = (Fraction(1, 8), Fraction(-1, 8), Fraction(-1, 8), Fraction(1, 8))
l1, tv = 1/2 1/4
N, l1_tally, tv_tally = 8 2 1
```

This in-paper replay establishes the finite arithmetic only. It is not a repository-bound executable artifact, an experiment, or evidence about a deployed system.

5. Vector receipts before scalar policy

A conforming audit packet should retain at least:

| Field | Required content |
|---|---|
| `carrier_id` | versioned node set, edge set, orientations, and edge classes |
| `state_schema` | binary encoding and what each state means |
| `observer_id` | exact factorizing or other dashboard map |
| `extractor_id` | versioned mapping from source records to the finite state |
| `update_id` | update/intervention rule and randomness convention |
| `edge_receipts` | every signed vector $r_e$ in a fixed coordinate order |
| `gauge_manifest` | every $g_e$, normalization, tolerance, and arithmetic convention |
| `policy_weights` | every $w_e$, including zero weights and protected classes |
| `aggregate` | derived $J_{w,g}$, never substituted for `edge_receipts` |
| `adequacy_status` | protected distinctions, adversaries, blind spots, or explicit absence |
| `terminal_status` | diagnostic red/green, `NoRule`, `OracleNeeded`, or refusal; never implicit authority |

Scalarization can erase:

* which edge carried the residual;
* the sign pattern inside the receipt;
* whether two incidents share a node or causal source;
* protected-class provenance;
* threshold and tail structure;
* cancellation that a non-faithful scalar policy hides.

Therefore the scalar tally is a view over the receipt ledger, not a replacement for it.

Paper 016 adds a second warning if an audit later minimizes over a repair class: an optimal gauge, residual representative, or dual witness may be non-canonical even when the optimum scalar is stable. A packet must distinguish the submitted vector field, the chosen optimized representative, the solver convention, and the scalar result.

6. Detector adequacy and a finite blind-spot adversary

The pair detector is not complete even for finite binary systems.

Let $p_{\mathrm{parity}}$ be uniform on

$$
000,\quad011,\quad101,\quad110.
$$

Every node marginal is fair and every pair marginal is the independent uniform distribution. Hence

$$
r_e(p_{\mathrm{parity}})=0
$$

for every pair edge, even on the complete graph $K_3$. Yet $p_{\mathrm{parity}}$ is not the three-node product distribution.

> **Proposition 6.1 — Pair-Dashboard Inadequacy for General Joint Structure.** `[PROVEN BY COUNTEREXAMPLE]`
>
> A detector consisting only of one-node marginals and all pair residuals is not faithful on the space of finite joint distributions: it can report all-green while a nonzero triple interaction remains.
>
This is a direct refusal boundary. A pair dashboard may be adequate for a claim explicitly limited to pair marginals; it is not adequate for an unrestricted joint-distribution claim. Higher connected cells are developed as definitions and open architecture in Paper 001H, not silently imported here.

### 6.1 Adequacy packet

Before a governance use may treat a receipt as evidence for a real decision, it must declare:

1. the protected distinctions the detector must preserve;
2. why the node/edge carrier covers those distinctions;
3. extraction fidelity from source records to the finite schema;
4. adversarial kernel tests, including unchanged-dashboard updates;
5. higher-order blind spots such as parity interactions;
6. subgroup, tail, threshold, and noncompensable-harm tests;
7. distribution-shift and repeated-intervention tests;
8. uncertainty, missingness, and appeal/rollback routes;
9. who owns terminal authority and under what external law or policy.

This paper supplies none of those for a real deployment. It supplies finite adversaries that such a certificate must survive.

7. Governance reading and its limits

The following dictionary is `[INTERPRETIVE]`:

| Finite object | Governance reading |
|---|---|
| joint distribution $p$ | declared finite sociotechnical state model |
| $\Pi_{\mathrm{fact}}$ | dashboard, benchmark, risk model, or ontology retaining local summaries |
| $R(p)=p-\Pi p$ | full interaction structure erased by factorization |
| $r_e$ | incident-level interaction receipt with provenance |
| $K_\varepsilon$ | finite local intervention/update creating dependence |
| $J_{w,g}$ | routing or audit tally under declared policy choices |
| positive-density theorem | scale warning for repeated hidden incidents |
| parity adversary | higher-order blind spot of a pair-only audit |

This dictionary does not establish that a particular institution is well modeled by binary nodes, that pair correlation is harm, or that marginal preservation is deception. Those are empirical and normative premises external to the theorem.

### 7.1 Goodhart effects

Goodhart-style failure occurs when optimization pressure exploits a gap between a proxy and its intended target. The toy update proves that a marginal proxy has a nontrivial blind direction: the full joint distribution can change while the proxy stays fixed. It does **not** include an optimizer, a target variable, or a causal claim about deployment, so it is not itself a theorem of Goodhart behavior. It supplies a finite kernel adversary for one Goodhart mechanism.

### 7.2 Performative prediction

Performative prediction studies predictions that alter the future distribution through decisions made from them. The local kernel $K_\varepsilon$ may be read as one finite intervention that changes dependence while leaving the observed marginals fixed. The paper does not model a predictor, repeated retraining, equilibrium, or causal identification. It therefore provides a compatible test fixture, not a performative-prediction theorem.

### 7.3 Reward hacking

A reward channel that reads only $\Pi_{\mathrm{fact}}(p)$ cannot distinguish $p_0$ from $p_N^\varepsilon$. This is a precise observer-blindness statement. Calling it reward hacking would additionally require an agent, optimization pressure, access to the blind direction, and evidence of exploitation. None is present in the theorem.

The contribution is a common geometry: a proxy is a declared projection, a hidden interaction is a vector residual, and scalar audit weights are policy. It is not a replacement for the Goodhart, performative-prediction, or AI-safety literatures.

8. Refusal and no-authority rules

The operational rule is asymmetric.

| Situation | Permitted diagnostic output | Forbidden inference |
|---|---|---|
| some protected $r_e\ne0$ | record red receipt; route to review or declared policy | automatic intervention, punishment, or structural lift |
| all measured $r_e=0$ | detector-green on the declared pair scope | safety, correctness, fairness, or global consistency |
| missing extractor fidelity | `NeedsRealization` / `OracleNeeded` | scoring raw language or records as if encoded faithfully |
| missing `DetectorAdequacy` | `NoRule` / `Refused` for authority-bearing use | clearance from a low or zero tally |
| missing weight rationale | preserve vectors; refuse scalar policy conclusion | treating weights as mathematically forced |
| positive residual suggests richer carrier | trigger lift consideration | lift licence or authority |
| evaluator and proposer are the same unchecked component | typed refusal or external review | self-certification |

A dashboard score, including a perfectly replayable score, is evidence only within its declared detector scope. A terminalizer external to this theorem owns any action. Paper 000b supplies the observer/terminalizer separation; Paper 008 supplies the “trigger, not licence” lift boundary; Paper 011 supplies the proposer/evaluator firewall; Papers 014–020 repeatedly enforce the same evidence ceiling in AI-facing settings.

9. Corpus boundary matrix

This paper uses the local corpus as constraints, not as a source of borrowed authority.

| Source | Boundary inherited here |
|---|---|
| Paper 000 | obstruction and magnitude are relative to declared carrier, repair, closure, and gauge; no universal $\ell^1$ or authority |
| Paper 000b | the observer is a declared evaluator object; measurement and terminalization are distinct |
| Paper 000c | represented structure does not earn authority merely by being expressible; this is a programmatic authority boundary, not a theorem used in Theorem 2.1 |
| Paper 008 | positive residual triggers lift consideration only; absent a verified admissible route, refusal is valid |
| Paper 011 | update/proposal operators do not accept their own proposals; routing acceptance is not authority |
| Paper 012 | no $C^2$, $d_1$, or closure claim is invented from edge data alone; this paper remains at a direct edge-receipt degree |
| Paper 014 | raw outputs require a versioned finite extractor before structural validation; no direct language-truth score |
| Paper 015 | consistency is domain-relative and can be green on an inadequate graph; it is not truth, safety, or hallucination elimination |
| Paper 016 | scalar optima may be stable while gauges, residual representatives, and witnesses are non-canonical; preserve receipts and solver conventions |
| Paper 017 | path-additive conclusions require declared path-additivity and compatible gauges; no global truth follows |
| Paper 018 | multi-channel guardrails prevent only visible tradeoffs among declared protected channels; joint blind spots remain |
| Paper 019 | robustness across a declared observer class is only as good as that class; scalarization is injected, never canonical |
| Paper 020 | local green is not global correctness; degenerate evaluators can manufacture green |
| QM_092 | structural validity does not construct `IsAuth`; typed non-implication is the controlling QM boundary |
| QM_002 | normalized residual weights or density-like summaries are lossy diagnostics; they do not supply phase, coherence, ontology, or authority |
| QM_011 | physical QM from diagnostic density structure is refused; representation layers remain optional and lossy |
| Show-the-Packet protocol | an authority-facing claim requires a finite evidence packet and typed terminal status; absent the packet, record non-terminalization rather than acceptance or denial |

No theorem in this paper needs Hilbert space, quantum dynamics, probability amplitudes, or physical interpretation. The state simplex is ordinary finite classical probability.

10. Admission and falsifier checklist

### 10.1 The finite theorem is falsified as implemented if

* a purported factorizing observer fails $\Pi^2=\Pi$;
* the stored $r_e$ differs from the declared pair marginal minus the product of declared node marginals;
* an active-edge lower bound or weight lower bound used in Theorem 2.1 is violated;
* the replay at $\varepsilon=1/2$ does not return receipt $(1,-1,-1,1)/8$;
* two implementations using the same manifest and exact arithmetic return different receipts or tallies.

### 10.2 A governance application is refused if

* the finite encoding or extractor is unspecified;
* protected distinctions are not named;
* known kernel and higher-order adversaries are not tested;
* weights or thresholds are hidden;
* only the scalar survives and vector provenance is discarded;
* the dashboard is allowed to terminalize its own result;
* a green pair reading is presented as global safety or truth;
* an $\Omega(N)$ incident tally is presented as an $\Omega(N)$ harm theorem;
* a real-world adequacy, fairness, legal, or causal claim is made without independent evidence.

11. GTOC / GTLA compliance and formalization status

**Role:** finite diagnostic/audit construction.

**Degree:** direct vector edge receipts on a finite graph. No repair map $d_0$, no $C^2$, no $d_1$, and no cohomology class are declared in this paper. A future quotient-repair layer must state those data separately.

**Consumes:** a versioned finite graph, binary schema, joint distribution or exact finite update, factorizing observer, local gauges, and policy weights.

**Produces:** vector pair receipts, a declared scalar incident tally, a density-to-tally lower bound, an exact toy update, and detector adversaries.

**Does not produce:** real-world detector adequacy; authority; semantic truth; safety; fairness; legal compliance; causal identification; a licensed repair or lift; a universal norm; consciousness; or physical quantum mechanics.

**Mechanization status:** no Lean or Rust artifact is claimed. Theorem 2.1 is a finite inequality proved in prose. Lemma 3.1 and Proposition 6.1 are exact finite calculations. Section 4 supplies an in-paper standard-library replay, not a repository-bound conformance test.

**Authority status:** `none`. Every green result remains detector-relative. Every authority-bearing use without a `DetectorAdequacy` packet and external terminal route is `NoRule` or `Refused`.

12. References and local source paths

### External positioning anchors

1. D. Manheim and S. Garrabrant, “Categorizing Variants of Goodhart's Law,” arXiv:1803.04585.
2. J. C. Perdomo, T. Zrnic, C. Mendler-Dünner, and M. Hardt, “Performative Prediction,” ICML 2020, arXiv:2002.06673.
3. D. Amodei et al., “Concrete Problems in AI Safety,” arXiv:1606.06565.

These works position the governance discussion. None is a dependency of Theorem 2.1 or Lemma 3.1.

### Repository boundaries

* `omega_engine/research/published/002_finite_obstruction_calculus/000_primitive_axiomatics/000_primitive_axiomatics_v2_6.md`
* `omega_engine/research/published/002_finite_obstruction_calculus/001_the_observer_object/001_the_observer_object.md`
* `omega_engine/research/published/002_finite_obstruction_calculus/002_the_anomalon_boundary/002_the_anomalon_boundary.md`
* `omega_engine/research/published/002_finite_obstruction_calculus/005_conditional_lift_descent/005_conditional_lift_descent.md`
* `omega_engine/research/published/007_authority_firewall/000_operator_dynamics_and_structural_constraints_in_l1_obstruction_systems/000_operator_proposal_layer_for_finite_l1_obstruction_systems.md`
* `omega_engine/research/published/002_finite_obstruction_calculus/006_degree_wise_dsl/006_degree_wise_dsl.md`
* `omega_engine/research/published/006_ai_evaluation/000_reasoning_trace_validation_via_l1_obstruction_geometry/000_reasoning_trace_validation_via_l1_obstruction_geometry.md`
* `omega_engine/research/published/006_ai_evaluation/001_verifiable_ai_via_the_l1_coboundary_norm/001_verifiable_ai_via_the_l1_coboundary_norm.md`
* `omega_engine/research/published/006_ai_evaluation/002_the_certificate_decomposition_theorem_and_primal_dual_verification_algorithms/002_the_certificate_decomposition_theorem_and_primal_dual_verification_algorithms.md`
* `omega_engine/research/published/006_ai_evaluation/003_path_additive_coboundary_defects_for_reasoning_trace_validation/003_path_additive_coboundary_defects_for_reasoning_trace_validation.md`
* `omega_engine/research/published/008_engine_runtime/000_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/000_constraint_level_regulation_via_multi_channel_obstruction_diagnostics.md`
* `omega_engine/research/published/008_engine_runtime/001_observer_robust_control_of_obstruction_diagnostics/001_observer_robust_control_of_obstruction_diagnostics.md`
* `omega_engine/research/published/008_engine_runtime/019_lggr_i_evaluated_path_kernels/019_lggr_i_evaluated_path_kernels.md`
* `omega_engine/research/published/003_quantum_foundations/p09_interpretations_authority/qm_092_qm_typed_authority_boundary_suite/qm_092_qm_typed_authority_boundary_suite.md`
* `omega_engine/research/published/003_quantum_foundations/qm_002_residual_density_calculus_l1_l2_boundary/qm_002_residual_density_calculus_l1_l2_boundary.md`
* `omega_engine/research/published/003_quantum_foundations/qm_011_general_obstruction_management_calculus/qm_011_general_obstruction_management_calculus.md`
* `omega_engine/research/published/003_quantum_foundations/qm_103_show_the_packet_protocol/qm_103_show_the_packet_protocol.md`

<!-- claim-id-body-index:begin -->

Claim-ID body index (packaging)

| ID | Home |
|---|---|
| `G-A1` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-A2` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-A3` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-A4` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-A5` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-B1` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-B2` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-B3` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-B4` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-B5` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-C1` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-C2` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-C3` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-C4` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-C5` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-D1` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-D2` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-D3` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-D4` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-D5` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-E1` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-E2-E4` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-E5` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-E6` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |
| `G-F1-F7` | sibling `002_projection_residuals_ai_governance_claim_ledger.md` |

<!-- claim-id-body-index:end -->