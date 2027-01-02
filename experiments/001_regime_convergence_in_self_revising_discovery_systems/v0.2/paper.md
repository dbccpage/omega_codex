---
title: "Regime Convergence in Self-Revising Discovery Systems"
subtitle: "A Finite Obstruction-Calculus Formulation"
author: "Jeremy H. Carroll"
date: "June 2026"
version: "v0.3"
---

**Status:** preprint / expanded draft / response note

**Authority:** finite-dimensional rational obstruction complexes and finite-budget transition bounds under stated hypotheses

This paper supplies a finite residual terminalization layer for self-revising discovery systems: regime-transition residuals are routed to one of seven terminal statuses (ExactRepair, StabilizedSurvivor, OpenObstruction, LicensedLift, BudgetUnknown, NoRule, or Refused) under a declared finite budget. The Wang–Buehler categorical framework identifies residual content created by a regime transition but does not classify its finite terminal status; it is therefore a grammar of candidate discovery episodes, not by itself a certification theory of discovery.

## 0. Nonclaim box

```{=latex}
\begin{nonclaim}
This paper does not claim that the self-revising discovery system converges to an epistemically correct or optimal scientific theory, or that the Finite Obstruction Calculus resolves all logical contradictions in arbitrary scientific domains. It does not claim that the exact rational trichotomy carries over to real-valued physical domains without infinite-precision computation, or that the FOC homological structures represent or verify physical quantum-mechanical states. Global convergence is not the right default certification target under finite budgets, and we do not claim it is achieved.
\end{nonclaim}
```

**Falsifiability.** `[SCOPE FENCE]` This paper fails if any of: (i) a system satisfying H1–H9 of Theorem 1 exhibits a local obstruction episode that never reaches a terminal status; (ii) a finite linear-artifact instance satisfying conditions 1–5 of Theorem 2 is exhibited with $\Psi(\operatorname{coker}\bar{\rho}) \not\cong Q^1$; (iii) a finite rational instance is exhibited on which the $(\Phi_1,\Gamma_2)$ trichotomy of §5 is not exhaustive and mutually exclusive.

## 1. Wang–Buehler Regime Transition Grammar

We adopt the categorical transport grammar from Wang & Buehler (2026).

We work in a cocomplete abelian category $\mathcal{A}$ (e.g., the category of rational vector spaces $\mathbf{Vect}_{\mathbb{Q}}$ or abelian groups $\mathbf{Ab}$) in which the relevant Kan extensions and cokernels exist; all functor categories $\mathcal{A}^{\mathcal{S}}$ inherit the abelian structure objectwise.

* A *discovery regime* is a pair $(\mathcal{S}, I)$ where $\mathcal{S}$ is a small category (the *schema*) and $I\colon\mathcal{S}\to\mathcal{A}$ is a copresheaf (the *state*).
* The *provenance* of a regime is represented by the category of elements $\int_{\mathcal{S}} U I$, when $\mathcal{A}$ has a faithful underlying-set functor $U\colon\mathcal{A}\to\mathbf{Set}$.
* A *regime transition* $(\mathcal{S},I)\to(\mathcal{S}',I')$ consists of a functor $u\colon\mathcal{S}\to\mathcal{S}'$ (the *schema extension*) and a natural transformation $\rho\colon\operatorname{Lan}_{u} I\to I'$ (the *verification map*).

**Related work and positioning.** `[STANDARD — positioning]` The nearest neighbors, and how this paper differs:

* **Wang & Buehler (2026)** give the categorical transport grammar (discovery as Kan-transported regime transition). This paper supplies a finite *local terminalization/refusal* layer for the residuals that grammar produces; it does not re-derive the grammar.
* **Classical obstruction theory** locates the obstruction to extending a map in a single cohomology group. Here the obstruction quotient $Q^1$ is *budgeted and routed* (ExactRepair / StabilizedSurvivor / OpenObstruction / LicensedLift / Refused) across a *sequence of expanding schemas*, not read off one fixed space.
* **Sheaf-theoretic contextuality** (Abramsky–Brandenburger, 2011, *New Journal of Physics*) characterizes contextuality as a cohomological obstruction in a *fixed* measurement scenario; we track the obstruction *across regime transitions* under a finite budget and add operational meta-statuses (BudgetUnknown / NoRule / Refused).
* **Persistent homology / TDA** tracks homological features across a filtration of a *fixed* dataset; our "filtration" is a sequence of *schema revisions* and the tracked invariant is the augmented colimit with a provenance/terminal ledger (§8).
* **The FOC corpus (papers 000, 001)** defines $\Phi_1,\Gamma_2,Q^1$ and the trichotomy; this paper *applies* those definitions verbatim to Kan-transport residuals and contributes the application, not the definitions.

## 2. Why global convergence is the wrong finite certification target

For a sequence of transitions:
$$ (\mathcal{S}_{0},I_{0}) \xrightarrow{(u_{0},\rho_{0})} (\mathcal{S}_{1},I_{1}) \xrightarrow{(u_{1},\rho_{1})} (\mathcal{S}_{2},I_{2}) \to \cdots $$
we distinguish three levels of convergence:

1. **Global Fixed-Point Convergence**: The schema tower stabilizes. There exists an index $N \ge 0$ such that for all $n \ge N$, $u_n\colon\mathcal{S}_n\to\mathcal{S}_{n+1}$ is an equivalence of categories and $\rho_n$ induces an isomorphism $I_n \cong I_{n+1}$.
2. **Colimit/Provenance Convergence**: The transported evidence stabilizes. Let $\mathcal{S}_{\infty}=\operatorname{colim}_{n}\mathcal{S}_{n}$, and $J_{n} = \operatorname{Lan}_{v_{n}} I_{n}$. Colimit convergence means the canonical maps $J_{n}\to I_{\infty}$ are eventually isomorphisms on the evidence subobject.
3. **Local Terminalization Convergence**: For each regime $n$, the local obstruction episode starting at the residual reaches a terminal status after a finite number of resolution steps.

Global schema convergence is not the default finite target; local obstruction terminalization is. For researchers designing autonomous scientific discovery systems, demonstrating that a self-improving agent will not oscillate endlessly between equivalent hypotheses is a core system-safety requirement. While general category-theoretic models of agentic revision often target global fixed-point convergence (which is unachievable or unproductive in expanding search spaces), convergence should instead be tracked as the local terminalization of obstruction episodes.

## 3. Transport residuals: $\operatorname{coker}(\bar{\rho})$

The comparison map $\bar{\rho}_n\colon \operatorname{Lan}_{u_n} I_n \to I_{n+1}$ compares the transported state with the new state. The residual $R_n$ of the transition is the cokernel:
$$ R_n \;=\; \operatorname{coker}(\bar{\rho}_n)\;\in\;\mathcal{A}^{\mathcal{S}_{n+1}}. $$
Because $\mathcal{A}$ is abelian, $R_n$ exists and fits into the exact sequence:
$$ \operatorname{Lan}_{u_n} I_n \xrightarrow{\;\bar{\rho}_n\;} I_{n+1} \to R_n \to 0. $$
This residual represents content unexplained by the specified transport from the previous regime.

## 4. Realization into finite obstruction complexes

In the Finite Obstruction Calculus (FOC), the quotient space $Q^1 = C^1 / \mathrm{im}(d_0)$ measures the residual elements that cannot be explained by the current operators.

**Theorem 2 (Realization Compatibility for Finite Linear Artifact Ledgers).** `[PROVEN, CONDITIONAL; Lean-backed quotient bridge]`
Given:

1. a finite schema transition $u\colon \mathcal{S}_n \to \mathcal{S}_{n+1}$,
2. finite-dimensional rational artifact spaces,
3. a monic transported-evidence map $\bar{\rho}_n$,
4. a declared **exact** realization functor $\Psi_{n+1}$ sending artifact ledgers $I_{n+1}$ to $C^1$ (exactness is used in the proof and matches the §10.4 statement),
5. $\operatorname{im}(\bar{\rho}_n)$ mapped exactly to $\operatorname{im}(d_{0, n+1})$,

then:
$$ \Psi_{n+1}(\operatorname{coker}(\bar{\rho}_n)) \cong C_{n+1}^1 / \operatorname{im}(d_{0,n+1}) = Q_{n+1}^1. $$

*Proof.* By the definition of the cokernel in finite-dimensional rational vector spaces, $\operatorname{coker}(\bar{\rho}_n) \cong I_{n+1} / \operatorname{im}(\bar{\rho}_n)$. Applying the exact realization functor $\Psi_{n+1}$ and utilizing conditions 4 and 5, $\Psi_{n+1}(I_{n+1} / \operatorname{im}(\bar{\rho}_n)) \cong \Psi_{n+1}(I_{n+1}) / \Psi_{n+1}(\operatorname{im}(\bar{\rho}_n)) = C_{n+1}^1 / \operatorname{im}(d_{0, n+1})$. $\square$

Theorem 2 is an exact-realization compatibility lemma, not a general representation theorem. Its force is diagnostic: without exact realization and exact image matching, the categorical residual remains a transport residual and is not licensed as a FOC quotient class. Note that Lean mechanizes the quotient-identification bridge, not the external exact-functor construction.

## 5. FOC residual terminalizer

An *obstruction calculus* for transition $n$ is a 3-term cochain complex in $\mathcal{A}$:
$$ C_n^{\bullet}\colon\quad C_n^{0} \xrightarrow{d_{0,n}} C_n^{1} \xrightarrow{d_{1,n}} C_n^{2}, \quad d_{1,n}d_{0,n}=0. $$

We define the metrics on the quotient space $Q^1_n$:

* Obstruction mass: $\Phi_{1}([x]) = \inf_{\alpha \in C^0} \|x - d_0\alpha\|_{1,\omega}$.
* Closure defect: $\Gamma_{2}([x]) = \|d_{1}x\|_1$.

The *terminal status* of a residual element is determined by its projection into $Q^{1}$:

* **ExactRepair**: $\Phi_1 = 0$.
* **StabilizedSurvivor**: $\Phi_1 > 0$ and $\Gamma_2 = 0$.
* **OpenObstruction**: $\Phi_1 > 0$ and $\Gamma_2 > 0$.
* **LicensedLift**: Current regime cannot close the witness, but the next regime supplies a replayable transport certificate.
* **BudgetUnknown**, **NoRule**, **Refused**: Meta-statuses recording resource exhaustion, absence of rules, or policy violations.

## 6. Budgeted finite terminalization theorem

**Theorem 1 (Budgeted Finite Terminalization under a Total Terminalizer).** `[PROVEN, CONDITIONAL + H1–H9 below]` Let a self-revising discovery system satisfy:

1. **Finite Rational Carrier**: All cochain complexes are finite-dimensional over $\mathbb{Q}$.
2. **Exact Arithmetic**: $\Phi_1$ and $\Gamma_2$ are computed using exact rational solvers.
3. **Finite Residual Packetization**: The cokernel residuals $R_n$ are parsed into a finite number of local packets in $C_{n+1}^1$.
4. **Bounded Total Budget**: $B_{tot} < \infty$.
5. **Positive Cost Floor**: Every operation consumes at least $\delta_0 > 0$.
6. **Licensed Lifts Only**: Lifts are restricted to OpenObstruction classes, licensed by a replayable transport certificate.
7. **Finite Structural Capacity**: The maximum number of new operator or verifier additions is bounded by $K < \infty$.
8. **Append-Only Provenance**: The transported natural transformations $\bar{\rho}_n$ are monic.
9. **Total Terminalizer**: Every unresolved packet is deterministically routed to one of ExactRepair, StabilizedSurvivor, OpenObstruction, LicensedLift, BudgetUnknown, NoRule, or Refused whenever a solver, budget, registry, or policy boundary is reached.

Under finite rational carriers, exact arithmetic, finite residual packetization, bounded total budget, positive operation cost, licensed lifts, finite structural capacity, append-only provenance, and a total terminalizer, every local obstruction episode terminalizes and only finitely many regime transitions occur.

*Proof.*
Since the total budget $B_{tot} < \infty$ and each operation consumes at least $\delta_0 > 0$ budget, the total number of operations across all regimes is bounded by $\lfloor B_{tot}/\delta_0 \rfloor$. Thus, the sequence of transitions terminates at some finite index $N$. Within $\mathcal{S}_N$, exact rational solvers terminate in finite steps. By H9 (total terminalizer), every remaining local packet is routed to a terminal status — ExactRepair / StabilizedSurvivor / OpenObstruction when classified, or a meta-status (BudgetUnknown, NoRule, Refused) when a budget, registry, or policy boundary is reached. Bounded budget alone bounds the number of operations; H9 is what supplies a terminal status to each packet. $\square$

The theorem is not a discovery-convergence theorem. It is a bounded terminalization theorem: the budget and positive cost floor bound operation count, while H9 supplies terminal status for every unresolved packet.

## 7. Productive non-convergence vs oscillation vs ungoverned growth

**Definition-Proposition (Path Classification).** `[DEFINITION]` If the global budget constraint is removed, an infinite transition path is classified as:

1. **Productive non-convergence** exactly when for infinitely many $n$, the transition carries a verified witness of:
   * **(P1) Local certified residual decrease**: $\Phi_{1,n+1} < \Phi_{1,n}$ inside the episode.
   * **(P2) New admissible structure**: A new admissible operator/schema resolves a previously open obstruction.
   * **(P3) Replayable transport certificate**: A LicensedLift is successfully replayed.
2. **Unproductive oscillation** exactly when the system fails to converge and visits equivalent obstruction states in the directed system without containing infinitely many transitions that satisfy any of (P1)–(P3).
3. **Ungoverned growth** in all other cases.

If we assume a finite obstruction-state quotient, the system exhibits unproductive oscillation exactly when it fails to converge and does not contain infinitely many transitions satisfying any of (P1)–(P3) `[PROVEN, CONDITIONAL]` (under a finite obstruction-state quotient, an infinite non-convergent path revisits quotient states infinitely often by pigeonhole, so the "visits equivalent obstruction states" clause of the definition is automatic).

These failure modes motivate Paper 022a as a prediction program. They are not proved here.

## 8. Augmented colimit with residual/provenance/terminal ledger

The auditable record retained by this framework is not a plain colimit, but an augmented colimit:
$$ \left( \mathrm{colim}_n \mathrm{Lan}_{k_n} I_n, \, \{R_n, \operatorname{Tri}(R_n), \tau_n, \chi_n, L_n\}_{n \ge 0} \right) $$
where $L_n = \mathrm{im}(J_n \to I_\infty)$ is the provenance ledger. The augmented colimit contains the ledger $L_n$ which records the history of transitions, distinguishing productive non-convergence from oscillation.

`[DEFINITION]` for the augmented colimit; `[INTERPRETIVE]` for "the stable object" — the mathematics does not force the choice of stable object; the augmentation is what makes the history auditable.

## 9. Worked example mapped directly onto Wang–Buehler Builder/Breaker

Wang & Buehler's Builder/Breaker interaction discusses accepted symbolic regime revision under an MDL gate, with mode-conditioned compliance as a newly admitted interaction type rather than merely another term.

Here we map that explicitly onto the FOC framework:

| Wang–Buehler object | FOC/Omega object |
| :--- | :--- |
| schema $S_b$ | declared carrier / grammar |
| state $I \colon S_b \to \mathbf{Set}$ | artifact packet family |
| category of elements | provenance ledger |
| regime transition $u$ | licensed schema lift candidate |
| $\operatorname{Lan}_u I$ | transported old evidence |
| comparison map $\bar{\rho}$ | replay / verification map |
| $\operatorname{coker}(\bar{\rho})$ | residual packet $R_n$ |
| new content | quotient residual class $[r] \in Q^1$ |
| MDL/gate | verifier / compression signal (consumed by the terminalizer) |
| accepted regime | LicensedLift or ExactRepair |
| failed transition | Refused / NoRule / BudgetUnknown |

`[WORKED EXAMPLE — Builder/Breaker]`

### 9.1 High-school-calculus reduction

The Builder/Breaker case can be mathematically compressed to ordinary model selection:

```text
old features → transformed features → interaction feature → symbolic model → MDL gate
```

Specifically, letting $C_i$ be local compliance and $m_i$ be slow-mode participation:
* $\phi_i = z(\log(C_i + \varepsilon))$
* $\psi_i = [z(|m_i|) + \theta]_+$
* prediction_i = \alpha + \beta \phi_i \psi_i

The alleged regime shift is simply:

```text
x = transformed compliance
y = transformed slow-mode amplitude
new feature = x*y
accept if description length improves
```

Category theory organizes that event, but it does not turn it into a scientific discovery certificate. It is a feature-construction and model-selection episode unless the residual is terminalized.
Suppose the Builder attempts a transition by adding a new mode-conditioned interaction (new schema $S_{n+1}$). The old evidence is transported via $\operatorname{Lan}_u I_n$. The comparison map $\bar{\rho}$ verifies whether the transported evidence matches the breaker's states $I_{n+1}$. Any mismatch forms the residual $R_n = \operatorname{coker}(\bar{\rho})$.

Under Theorem 2, this residual realizes precisely as a quotient class $[r] \in Q^1$ in the finite obstruction calculus. The MDL gate can be modeled as one verifier or compression signal consumed by the terminalizer; it is not, by itself, a terminalizer or a discovery certificate. The terminalizer then classifies the residual: if the new schema efficiently closes the residual ($\Phi_1 = 0$), it is an $\mathsf{ExactRepair}$; if the structural capacity is exhausted or the operation violates policy, it is $\mathsf{Refused}$. The budget/progress witness ensures that the Builder cannot propose unproductive schema extensions indefinitely.

A model selected by MDL/AIC may be a valid working scientific discovery. Paper 022 does not deny that. It denies only the stronger claim that gate acceptance alone supplies a finite discovery certificate.

## 10. The Kan Residual Gap

### 10.1 Wang–Buehler gap

Their structure:

```text
regime b = (S_b, I_t)
u : S_b → S_b'
Lan_u I_t → I'_{t+1}
R_t := coker(Lan_u I_t → I'_{t+1})
```

This correctly defines **transport residual**.

Your insertion is:

```text
R_t → Ψ(R_t) ⊂ C^1
C^0 --d0--> C^1 --d1--> C^2
Q^1 = C^1 / im(d0)
```

Then classify:

```text
Φ1([r]) = inf_α ||r - d0 α||_1
Γ2([r]) = ||d1 r||_1
```

Terminal statuses:

```text
Φ1 = 0                  ExactRepair
Φ1 > 0, Γ2 = 0          StabilizedSurvivor
Φ1 > 0, Γ2 > 0          OpenObstruction
lift certificate exists LicensedLift
budget exhausted        BudgetUnknown
no admissible rule      NoRule
bad/missing packet      Refused
```

### 10.2 Core separation

Wang–Buehler gives:

```text
transport grammar + residual object
```

but not:

```text
finite residual terminalizer
```

Formally:

```text
R_t = coker(ρ_t)
```

is only an object in the target functor category.

It does not imply any of:

```text
R_t = 0
R_t ∈ im(d0)
d1 R_t = 0
Φ1([R_t]) = 0
Γ2([R_t]) = 0
Authority(R_t)
TerminalStatus(R_t)
```

So the missing theorem is:

```text
coker(ρ_t) exists
≠
coker(ρ_t) is resolved
```

Your paper supplies a conditional finite map:

```text
Ψ : residual artifact ledgers → finite obstruction complexes
```

such that under exact finite hypotheses:

```text
Ψ(coker ρ_t) ≅ C^1 / im(d0) = Q^1
```

That is the mathematical pressure point.

### 10.3 Smallest counterexample shape

Let:

```text
C^0 = Q
C^1 = Q^2
C^2 = Q
d0(a) = (a, 0)
d1(x, y) = y
```

Then:

```text
im(d0) = {(a,0)}
Q^1 ≅ Q
```

Take residual:

```text
r = (0,1)
```

Then:

```text
[r] ≠ 0
Φ1([r]) = 1
Γ2(r) = ||d1(r)|| = 1
```

So:

```text
r = OpenObstruction
```

Transport residual exists, but it is not repaired, not closed, and not terminally certified.

Take instead:

```text
r = (1,0)
```

Then:

```text
r ∈ im(d0)
Φ1([r]) = 0
```

So:

```text
r = ExactRepair
```

Same categorical residual mechanism. Different obstruction status.

That is the point: **Kan residual existence does not classify residual authority.**

### 10.4 Better theorem target

```text
Theorem:
Let ρ : Lan_u I → I' be a regime-transition comparison map in finite-dimensional rational artifact spaces.
Let R = coker(ρ).
Let Ψ be an exact realization into a finite cochain complex C^0 → C^1 → C^2 with Ψ(im ρ) = im d0.

Then Ψ(R) ≅ Q^1.

Moreover, Ψ(R) admits a finite trichotomy by (Φ1, Γ2), but the existence of R alone does not determine which branch holds.
```

That theorem is the knife. `[PROVEN]` — the displayed statement follows by the same cokernel computation as Theorem 2 (§4) (note Theorem 2's condition 3, monicity of $\bar{\rho}$, is not used by that computation, so its omission here is harmless), plus the §5 trichotomy; the final clause (existence of $R$ alone does not determine the branch) is witnessed by the §10.3 counterexample pair.

### 10.5 Central theorem-pressure statement

```text
Theorem-pressure:
In a self-revising discovery system, categorical transport identifies residual content relative to a regime transition. It does not terminalize that residual. Under finite rational realization, residuals admit distinct obstruction statuses with different authority consequences. Therefore any framework that treats verified regime transition as discovery without a finite residual terminalizer is incomplete.
```

### 10.6 Where the correction lands

The argument does **not** refute category theory. It targets this overreach:

```text
category-theoretic regime transition + gate
= verified scientific discovery
```

Replace with:

```text
category-theoretic regime transition + gate
= candidate discovery episode

candidate discovery episode + finite residual terminalization
= bounded certified status
```

That is the clean mathematical separation.

### 10.7 Discovery Certificate Packet (certification boundary summary)

`[DEFINITION + mechanized interface — see companion claim ledger §C10–C44 for the full mechanized-kernel inventory]`

A *Discovery Certificate Packet* is the finite object that supplies the missing terminalization layer identified in §10.2: it couples a regime transition and its residual to a realization payload, a replay handle, and a declared terminal status. Residual content alone does not determine which terminal status applies (§10.3). Gate acceptance alone does not supply a terminal status (§5). The Lean kernels for this certification boundary are listed in the §15 Lean note; claim ledger entries C10–C44 inventory each mechanized component, and D4–D6 record the three definitional separations.

## 11. The Finite Reduction Audit

### 11.1 The line-by-line reduction attack

If the categorical machinery reduces to finite sets, maps, ledgers, gates, and residuals, then it has represented the bookkeeping but has not yet certified the discovery episode. The following table maps the Wang–Buehler categorical objects to their ordinary finite implementations and identifies the hidden certification step:

| Wang–Buehler term | Plain finite reading | Audit question |
|---|---|---|
| `S_b` schema category | typed object/operation registry | Are the types and operations finite and explicit? |
| `I_t : S_b → Set` | artifact table indexed by type | Are the artifacts inspectable/replayable? |
| category of elements | provenance graph | Is this more than a DAG with typed edges? |
| `u : S_b → S_b'` | schema extension/refactor | What guarantees semantic preservation? |
| `Lan_u I_t` | transported old records | Is the transport computable and replayed? |
| `ρ̄` comparison map | verifier/check between old and new state | What exactly verifies it? |
| `coker(ρ̄)` | unexplained residual | What terminal status does it get? |

### 11.2 Detail-by-detail audit protocol

The confusion between representational admissibility and certified discovery requires a strict audit protocol against every major claim.

| Claim type | Reduction test | Failure mode |
|---|---|---|
| “schema category” | Can this be represented as a finite typed registry? | category language is decorative |
| “copresheaf state” | Is this just a type-indexed artifact database? | no new theorem |
| “category of elements” | Is this just provenance DAG/hypergraph? | provenance ≠ authority |
| “endofunctorial update” | Do they prove preservation of refinement maps? | update is only a program step |
| “Kan transport” | Is `Lan_u` actually computed/replayed? | formal existence ≠ implemented transport |
| “verified transition” | What is the verifier and its certificate? | gate score mistaken for proof |
| “residual content” | Is the residual terminalized? | novelty mistaken for discovery |
| “MDL accepted law” | Is MDL sufficient for scientific authority? | compression ≠ truth |
| “regime convergence” | Is convergence finite/budgeted? | continuous/asymptotic language hiding finite failure |

### 11.3 Redefining Discovery: Schema Lift vs Certified Discovery

Wang–Buehler defines discovery as changing the regime: introducing new types, morphisms, tools, or verifiers. However, changing the regime is not discovery; it is only a representational event. For the finite certification target considered here, a regime change becomes certificate-bearing only when the residual generated by that representational event receives a declared terminal status.

The replacement classification is:

```text
retrieval    = old representable artifact
search       = old-schema path
schema lift  = representational expansion
discovery    = schema lift + terminalized residual
```

### 11.3.1 Clarification — Schema Growth Is Not Itself Failure

This paper does not claim that schema growth is intrinsically bad. In empirical science, representational expansion is often necessary: new variables, new instruments, new feature families, new morphisms, and new verifiers may appear long before the final compression is visible.

The failure signature is narrower. Schema growth becomes suspect only when it repeatedly expands the representational vocabulary without terminalizing the residual that motivated the expansion. Productive schema growth must eventually supply at least one of the following: residual reduction, replayable transport, explanatory compression, a licensed lift, or a declared terminal status.

Thus the claim is not:

```text
schema growth = failure
```

The claim is:

```text
unterminated schema growth = unresolved residual debt
```

and, over repeated episodes,

```text
persistent schema growth without residual reduction, replay success, compression, or terminal status
= evidence of unproductive regime inflation
```

This distinction protects genuine exploratory science while still refusing a common failure mode: hiding an unresolved obstruction behind a larger vocabulary. Representation growth is productive only when it earns terminal status or measurable residual improvement.

### 11.4 When categorical notation can hide verification gaps

A category-theoretic formulation can hide a verification gap when it substitutes formal grammar for finite verification. Specifically, the notation hides a gap when it:
* uses existence of a universal construction as if it were an executable certificate;
* uses a commutative diagram as if it were empirical validation;
* uses transport as if it preserved meaning automatically;
* uses residual content as if novelty were discovery;
* uses a gate score as if it were terminal authority;
* uses asymptotic/global language while the system operates under finite budget;
* uses schema change to hide that the old evaluator failed.

## 12. The Continuum Realization Gap

Continuous or categorical mathematics may describe an ideal discovery process, but an implemented agentic discovery system executes on a finite substrate: finite artifacts, finite token strings, finite floating-point states, finite API calls, finite verifier outputs, and finite budgets.

Therefore a continuous or categorical existence theorem does not become an executable discovery certificate until four additional objects are declared:

1. a finite realization map from the ideal object to the implemented carrier;
2. a replay procedure that recomputes the claimed transition on that carrier;
3. an error or approximation bound connecting the ideal theorem to the finite trace;
4. a terminal status rule for residuals that remain after realization.

Without these objects, the theorem may justify a model, analogy, or design grammar, but it does not certify the executed discovery episode.

In Wang–Buehler form, the issue is not whether $\mathrm{Lan}_u I$ or $\mathrm{coker}(\bar{\rho})$ exists in an abstract category. The issue is whether the implemented residual has a finite terminal status. A residual that exists formally may still be $\mathsf{ExactRepair}$, $\mathsf{StabilizedSurvivor}$, $\mathsf{OpenObstruction}$, $\mathsf{LicensedLift}$, $\mathsf{BudgetUnknown}$, $\mathsf{NoRule}$, or $\mathsf{Refused}$ after finite realization.

### 12.1 Finite Conservative Reduction of Regime Transport

**Proposition — Finite Conservative Reduction.** `[PROVEN, CONDITIONAL + all episode data finite]`
For any implemented Wang–Buehler-style discovery episode whose schema, artifacts, operations, verifier outputs, and provenance records are finite, the categorical data
  $$S, I, \int I, u, \mathrm{Lan}_u I, \bar{\rho}, \mathrm{coker}(\bar{\rho})$$
reduce to a finite typed registry, artifact ledger, provenance graph, schema map, transported artifact table, comparison check, and residual table.

Therefore, unless an additional theorem maps the residual table into a finite terminalizer, the categorical construction is conservative over bookkeeping and does not certify discovery.

**Proof structure:**
* $S$ acts as a finite typed registry.
* $I : S \to \mathsf{Set}$ acts as a finite table of artifacts by type.
* $\int I$ acts as a finite provenance graph.
* $u$ acts as a registry map / schema extension.
* $\mathrm{Lan}_u I$ acts as computed transport/merge of old records.
* $\bar{\rho}$ acts as finite comparison/verifier output.
* $\mathrm{coker}(\bar{\rho})$ acts as a quotient/residual table.

No terminal status appears in that list. Therefore the categorical layer has not certified the episode; it has only represented it.

### 12.2 The Discovery Formula

`[INTERPRETIVE — conceptual summary of §12.1 Finite Conservative Reduction]`

```text
Discovery ≠ regime transition.

Discovery ≤ regime transition + residual terminalization.

Wang–Buehler provides the first term.
Paper 022 supplies the missing second term.
```

### 12.3 Real-Valued Shield Principle

`[INTERPRETIVE — design principle; abstract boundary mechanized in RealValuedShield.lean (claim ledger C14)]`

```text
The real-valued shield is not a rejection of empirical model selection. It is a
certification boundary: real-valued gates may guide discovery, but exact
terminal status requires replayable finite evidence, declared error bounds,
or an explicit approximation theorem.
```

### 12.4 Completion Statement

Wang–Buehler supplies a categorical grammar for candidate discovery episodes.
Paper 022 supplies a finite certification boundary for residuals produced by such episodes.

The result is not global convergence.
The result is not scientific truth.
The result is bounded terminal status under finite realization, replay, and total terminalization.

## 13. Literature-backed pressure points

`[STANDARD / POSITIONING]`

The critique in this paper is not that Wang-Buehler's categorical grammar is wrong. The critique is that verified regime transport is incomplete as a finite certification target unless the residuals of transport are terminalized under budget. Three nearby literatures sharpen that distinction.

### 13.1 Continuous-looking systems still admit finite combinatorial shadows

ReLU networks are continuous functions, but Liu, Cole, Peterson, and Kirby show that a ReLU network induces a finite polyhedral decomposition of input space together with a finite dual graph, which can be used with persistent homology to detect topological signals in data. This does not prove that every discovery system is a finite rational obstruction complex. It supports a narrower engineering point:

```text
common learned systems often expose finite combinatorial shadows,
and a certification layer should say which finite shadow it is auditing.
```

For Paper 022, the consequence is scope discipline. The finite obstruction calculus does not need to certify an entire continuum regime. It needs to certify a declared finite carrier, finite residual packet, finite solver, and finite budget. If a categorical discovery system ultimately acts through finite artifacts, finite schemas, finite gates, or finite polyhedral regions, the certification question can be asked locally on those finite shadows.

### 13.2 Homology can be a capacity signal, but only under declared hypotheses

Yang's homological theory of functions gives a concrete precedent for relating homological structure to computational complexity and VC-dimension-style capacity bounds in specific function-class settings. This is useful positioning for FOC because it prevents quotient residuals from being dismissed as bookkeeping.

The safe claim is:

```text
homological invariants can carry computational-capacity information in declared finite function-class settings.
```

The unsafe claim is:

```text
Q1 automatically bounds the learning capacity of every self-revising discovery system.
```

Paper 022 makes the safe move. The quotient $Q^1$ records what the current finite repair operators fail to explain. It becomes a capacity statement only after the artifact class, operator family, realization functor, and comparison theorem are declared. Until then, $Q^1$ is a residual classifier and terminalization input, not a universal VC-bound.

### 13.3 Open-ended discovery needs a myopia guard

PuzzleWorld studies open-ended, puzzlehunt-style multimodal reasoning where the problem structure itself must be discovered. Its reported failure modes include myopic reasoning and bottlenecks from missing problem-definition structure. This is not a theorem about scientific discovery, but it is a useful empirical warning for open-ended agent design:

```text
open-ended search without a hard terminalizer can spend effort on locally plausible moves
that do not improve global structural resolution.
```

That warning maps directly onto Section 7. Productive non-convergence requires a witness of local residual decrease, new admissible structure, or replayable transport. Without such a witness, non-convergent exploration is classified as unproductive oscillation or ungoverned growth.

### 13.4 Resulting response to Wang-Buehler

The resulting position is:

```text
Wang-Buehler supplies a provenance and transport grammar for regime revision.
Paper 022 supplies a finite residual terminalizer for what transport does not explain.
```

Equivalently:

```text
global convergence is too strong as a finite default target;
unbounded exploration is too weak as a certification rule;
local terminalization of declared residuals is the auditable middle.
```

## 14. Open limits

*(Obligations tracked in companion claim ledger D1–D3 and global proof ledger: items 1–2 are scope fences outside the finite theory by design; item 3 is a genuine open problem, PL-022-2.)*

1. **Banach and Continuum Limits** `[SCOPE FENCE]`: In continuous settings, $Q^1$ may not be Hausdorff, and exact dual certificates for $\Phi_1$ may fail to exist.
2. **Heuristic-to-Exact Gap** `[SCOPE — mechanized boundary]`: If exact linear programming certificates cannot be replayed, the terminalizer must return $\mathsf{Refused(NumericUndecidable)}$.
3. **Higher-Degree Coherence Transport** `[PL-022-2 — unresolved; companion ledger D3]`: The transport of degree-2 and degree-3 obstructions ($Q^2, Q^3$) across regime transitions remains unproved.

## 15. Claim-Type Ledger

Every substantive statement is typed.

| Result (location) | Type |
|---|---|
| Main claim — local terminalization is the finite target (front matter, §2) | finite-termination half `[PROVEN, CONDITIONAL]` (Thm 1); "correct default target" framing `[INTERPRETIVE]` |
| Three convergence notions (§2) | `[DEFINITION]` |
| Transport residuals (§3) | `[DEFINITION]` |
| **Theorem 2** — Realization Compatibility (§4) | `[PROVEN, CONDITIONAL; Lean-backed quotient bridge]` (Lean mechanizes the quotient-identification bridge, not the external exact-functor construction) |
| FOC residual terminalizer; $\Phi_1,\Gamma_2$; trichotomy statuses (§5) | `[DEFINITION]`, metrics `[STANDARD — corpus anchor]` |
| **Theorem 1** — budgeted finite termination (§6) | `[PROVEN, CONDITIONAL + H1–H9]` (H9 = total terminalizer) |
| **Definition-Proposition** — path classification (§7) | classification `[DEFINITION]`; oscillation⇔non-convergence-without-(P1)–(P3) under finite-quotient `[PROVEN, CONDITIONAL]` |
| Augmented colimit (§8) | construction `[DEFINITION]`; "stable object" framing `[INTERPRETIVE]` |
| Worked example mapped to Builder/Breaker (§9, §9.1) | `[WORKED EXAMPLE]` |
| Core separation (§10) | §10.3 counterexample `[PROVEN]` (finite computation); §10.4 target `[PROVEN, CONDITIONAL; Lean-backed quotient bridge]` (= Thm 2 + §5 + §10.3); §10.5–10.6 framing `[INTERPRETIVE]` |
| Discovery Certificate Packet (§10.7) | `[DEFINITION + mechanized interface]` |
| Residual certification requires terminalization (§10.7) | `[PROVEN / COUNTEREXAMPLE]` |
| Gate/verifier/terminalizer role separation (§10.7) | `[SCOPE FENCE]` |
| The finite reduction audit (§11) | `[INTERPRETIVE]` (audit protocol; reduction dictionary) |
| Finite Conservative Reduction (§12.1) | reduction `[PROVEN, CONDITIONAL + all data finite]` (definitional unwinding); "conservative over bookkeeping" reading `[INTERPRETIVE]` |
| The continuum realization gap (§12) | `[INTERPRETIVE]` (four declared objects = design requirement, not a theorem) |
| Literature-backed pressure points (§13) | `[STANDARD / POSITIONING]`; not load-bearing theorem support |
| What remains open (§14) | items 1–2: `[SCOPE FENCE / SCOPE — mechanized boundary]` (outside finite theory; companion ledger D1–D2); item 3: unresolved — PL-022-2 (companion ledger D3) |
| Lean proof kernels | `[PROVEN — mechanized]` |

---
*Note: Lean mechanizations in `omega_engine/lean4/Paper022/`, scoped to the component each file actually verifies: `RealizationCompatibility.lean` proves the quotient-identification step of Theorem 2 (condition 5's image equality ⇒ $W/\operatorname{im}\bar\rho = W/\operatorname{im}d_0$ — not the external exact-functor construction); `ExactRealizationCertificate.lean` packages the finite-linear realization payload and image-match witness required to consume that bridge; `ConcreteExactRealizationExamples.lean` supplies a checked two-coordinate finite-linear certificate witness; `TrichotomyTerminalizer.lean` proves the §5 status-routing logic on packet metrics; `BudgetBoundWrapper.lean`, `OperationCostModel.lean`, and `CostTraceCertificates.lean` prove budget-counting and trace-certificate kernels under a positive cost floor; `WangBuehlerKanTransport.lean`, `ResidualTerminalizerContract.lean`, `GateNotCertificate.lean`, `TerminalizedPromotion.lean`, `TerminalizerStateMachine.lean`, `DiscoveryCertificatePacket.lean`, `TerminalAuthorityFirewall.lean`, `ConcreteDiscoveryPacketExample.lean`, `EndToEndFailureExamples.lean`, `DomainTerminalizerPolicies.lean`, `NumericGateCertificates.lean`, `NumericGateProvenanceCertificate.lean`, `ApproximateSolverBoundary.lean`, `ProofCarryingArtifactCertificate.lean`, `ExperimentalReplicationCertificate.lean`, `LicensedLiftCertificate.lean`, `ConcreteTerminalizerPolicyExamples.lean`, and `RealValuedShield.lean` prove the component kernels for the §10.7 certification boundary; `FiniteArtifactCategory.lean` records the finite carrier interface and optional registry-certificate invariants; `FiniteCategoryLaws.lean` records the identity, composition-endpoint, and associativity law-certificate interface; `ConcreteRegistryExample.lean` supplies a tiny certified registry and category-law witness pattern; `TwoObjectRegistryExample.lean` supplies a nontrivial two-object certified registry with one non-identity arrow; `EndToEndRunCertificate.lean` bundles registry, category-law, cost, numeric-gate, exact-realization, and packet-promotion certificates into one finite run witness; `AuthorityBoundRunCertificate.lean` composes that finite run witness with a replayed terminal-authority certificate so the packet promotes under the authority firewall; `RunCertificateAudit.lean` proves the production audit gate passes only with every required component and blocks each missing component; `ProductionRunManifest.lean` adds the production-facing run manifest requiring nonempty run/component hashes and coupling a run bundle to numeric provenance; `RealizationFunctorPayload.lean` records the exactness/image-match/replay readiness interface.*

*Additional Lean composition note: `ProductionAuthorityRunCertificate.lean` requires the same finite run to carry production-manifest/provenance evidence, a matching manifest terminal-authority hash, and replayed terminal authority before authority-bound promotion is consumed.*
*Additional production evidence note: `ProductionEvidenceSuite.lean` composes the production-authority run with proof-carrying, experimental-replication, and licensed-lift certificates, proving the combined suite has present evidence, exposes every required external run/numeric/proof/experiment/lift handle, blocks each missing suite component, and promotes each domain route under its explicit certificate conditions.*
*Additional inventory-binding note: `ProductionEvidenceInventory.lean` adds a single external artifact inventory and proves that every inventory field matches the corresponding suite certificate field before suite-level promotion is consumed.*
**Remaining non-mechanized obligations:**
* concrete production `InventoryBoundEvidenceSuite` instances whose inventory hashes are backed by actual files, replay bundles, proof artifacts, experimental replication artifacts, and licensed-lift artifacts;
* production category-law certificates and exact-realization witnesses for real artifact categories;
* production `RegistryCertificate` witnesses for real artifact registries;
* production cost trace certificates for real runs;
* production instantiations of the domain terminalizer and numeric-gate certificate interfaces for concrete numerical, experimental, and proof-carrying artifacts.

## 16. Changelog

* **v0.3** (2026-06-12) — Stage 4 pre-flight pass. §14 open-limits `[OPEN]` standalone tag scrubbed; items 1–2 re-typed `[SCOPE FENCE]` / `[SCOPE — mechanized boundary]`, item 3 tagged `[PL-022-2 — unresolved]`; all open obligations confirmed in companion ledger D1–D3. §15 claim table "What remains open" row updated to itemize scope fences vs unresolved item. No theorems altered; proof sign-off APPROVED (stage-3 Lean audit 2026-06-12: `lake build Paper022` green, 0 sorry, standard axioms; ENC-0395/0396 encyclopedia repairs landed commit 48c07c80f).
* **v0.2** (2026-06-12) — Paper-hygiene pass (lead sentence reordered, exactness and H9 total terminalizer added to theorems, MDL-gate and noncanonical sweeper narrowing) and Lean-kernel integration (`lean4/Paper022/`). Companion claim ledger refreshed to v0.2 with §10.7 gap note resolved.
* **v0.1** (2026-06-09) — Initial draft (response note to Wang & Buehler 2026).

## References

* Wang, F. Y., & Buehler, M. J. (2026). *Self-Revising Discovery Systems for Science: A Categorical Framework for Agentic Artificial Intelligence*. arXiv:2606.01444.
* Abramsky, S., & Brandenburger, A. (2011). *The Sheaf-Theoretic Structure of Non-Locality and Contextuality*. New Journal of Physics, 13, 113036. arXiv:1102.0264.
* Mac Lane, S. (1971/1998). *Categories for the Working Mathematician* (2nd ed.). Springer.
* Liu, Y., Cole, C. M., Peterson, C., & Kirby, M. (2023). *ReLU Neural Networks, Polyhedral Decompositions, and Persistent Homology*. arXiv:2306.17418; PMLR 221, TAG-ML 2023.
* Yang, G. (2017). *A Homological Theory of Functions*. arXiv:1701.02302. Conference version: *A Homological Theory of Functions: Nonuniform Boolean Complexity Separation and VC Dimension Bound Via Algebraic Topology, and a Homological Farkas Lemma*, ITCS 2018.
* Li, H., Jiang, B., Naehu, A., Song, R., Zhang, J., Tjandrasuwita, M., Ekbote, C., Chen, S.-S., Balachandran, A., Dai, W., Chang, R., & Liang, P. P. (2025). *PuzzleWorld: A Benchmark for Multimodal, Open-Ended Reasoning in Puzzlehunts*. arXiv:2506.06211.
