# Virtual work from primitive difference

Start with two maps, $D:X\to X\to R$ and $Z:R\to\mathrm{Prop}$. They give a test for whether a comparison registers as zero. To get virtual work, we must also specify what varies, what is held fixed, and how a variation gives a signed scalar response. With those terms exposed, we can derive the discrete momentum equation, the Euler–Lagrange and Hamilton equations, and two forms of Hamilton–Jacobi. One form composes attained finite costs. The other differentiates the action of a smooth family of trajectories.

The source reading uses only the two requested archives, at checkout revision `390666474738618844c1e81340a08f6ebf44ee05`. The comparisons below reconstruct ideas from those archives. The variational and mechanical formulas are derivations in this note on the terms stated here.

| Source | What enters the reconstruction |
| --- | --- |
| U0 and early Genesis | The U0 Eschaton directory is a reserved slot in this edition. Genesis §1 distinguishes a missing input, an empty word, a mark and a supplied carrier. I use that boundary as the U0 reading here. Genesis §2 records the comparison, zero predicate and equivalence terms used for a report quotient. [Archive inventory](https://github.com/dbccpage/omega_codex/blob/390666474738618844c1e81340a08f6ebf44ee05/atlas/archive/000_genesis/README.md#L7-L20) · [Genesis §§1–2](../../atlas/archive/000_genesis/paper/paper.md#L28-L54) |
| U1 Genesis | An irreflexive asserted relation and one exhibited edge yield distinct endpoints. The oriented two-point fixture tests reversal separately. The later regime supplies forms, instances and contexts to make a distinction operationally available. [Irreflexivity and soundness](../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/PrimDiff.lean#L26-L66) · [Oriented edge](../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/PrimDiff.lean#L89-L116) · [Finite Genesis](../../atlas/archive/000_genesis/paper/paper.md#L56-L80) |
| Witnessed Difference Programme | Primitive difference and the carrier's comparison structure enter together. An oriented carrier and algebraic subtraction are separately supplied. The source's integer coboundaries telescope on paths, an algebraic precedent for additive comparison. [Programme §§1.1–1.4](../../atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md#L369-L452) · [Integer coboundaries](../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/SemiringTransport.lean#L45-L76) |

The atlas packets for `DER-01` and `DER-103` served as claim-routing checks. They distinguish formal endpoint inequality from reporting or performing a witness. Their warnings flag missing current Rust receipts for `DER-01` and the related `DER-705`. The archive passages in the table supply the source evidence for this reconstruction.

## 1. A zero test and a virtual comparison

**Statement**

Define $N(x,y):=Z(D(x,y))$ and $A(x,y):=\neg N(x,y)$. Supply $N(x,x)$ for every $x$. A witnessed $A(a,b)$ implies $a\ne b$ by substitution. For a base $x$, take an indexed family $v\mapsto x_v$ of counterfactual alternatives, with an explicitly allowed set $V_x$. The direct virtual null test is
$$
\mathsf{AllNull}(x)\quad\Longleftrightarrow\quad
\forall v\in V_x,\ Z(D(x,x_v)).
$$

**Holds On (Terms)**

- The parties agree which records constitute $X$, which residuals constitute $R$, and which residuals pass $Z$. A rest comparison passes $Z$ if the diagonal law is supplied.
- The alternatives are paired with the same base and agree on the observations held fixed. For a path this normally includes the fixed endpoints. For an instantaneous configuration variation it includes the time. An experiment would require a way to supply or recognize those alternatives.
- If a quotient is needed, supply reflexivity, symmetry and transitivity for its sameness relation. A response can be read from the quotient precisely when it is constant on the realized report fibers. [Genesis §2](../../atlas/archive/000_genesis/paper/paper.md#L42-L54)

**Discharges / Extends**

The map $v\mapsto D(x,x_v)$ is a virtual comparison. The pair $(D(x,x_v),Z(D(x,x_v)))$ records its residual and its zero verdict. At this level the relevant distinction is between the actual base and an allowed replacement. A Boolean verdict can be delivered directly if a decision for $Z$ is supplied. A signed virtual-work test becomes possible when the agreed residual is the value of a force or first variation on the replacement direction.

If $R$ carries displacement vectors, supply a scalar work carrier $W$ with its zero test $Z_W$ and a force covector $F_x:R\to W$. For a displacement comparison the paired work and test are

$$
\delta W_x(v)=F_x(D(x,x_v)),
\qquad
Z_{F,x}(r)=Z_W(F_x(r)).
$$

The original null test equals the work-null test on the exhibited displacements exactly when $Z(D(x,x_v))\iff Z_{F,x}(D(x,x_v))$ for each allowed $v$. If the supplied $Z$ tests zero displacement, this agreement can fail. A nonzero vertical displacement gives zero work against a horizontal force. The choice of $F_x$ determines which differences matter for this work comparison. If $D$ already compares scalar response records, $Z$ can instead be used directly on their residual.

For one explicit algebraic bridge, supply an integer-valued comparison with $D(x,z)=D(x,y)+D(y,z)$. At any supplied anchor $o$, put $c(x)=D(o,x)$. Then $D(x,y)=c(y)-c(x)$. Changing the anchor translates every coordinate by the same integer. This comparison law yields additive displacement on its image. A vector space of directions, a covector and its physical units are further terms.

**Counterexamples / Excluded Scope**

With $D(x,y)=y-x$ and $Z(r)\iff r=0$, changes from $0$ to $1$ and from $0$ to $-1$ give the same zero verdict and opposite signed residuals. The same report value would have to decode to both $1$ and $-1$. This blocks recovery of signed work from the zero verdict even in an additive model. The Genesis oriented edge also blocks inference of a reverse comparison from a forward witness alone. The type of $D$ supplies no agreement about which changes count as virtual, and universal nullity is vacuous for an empty allowed family.

**Lean / Rust / Receipt Pointers**

Lean checks the diagonal argument, the report-fiber obstruction, the two signed alternatives and the anchored-coordinate identity. [VirtualWork.lean](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)

## 2. First variation and discrete Lagrangian mechanics

**Statement**

Supply configurations $q$ in a finite-dimensional real coordinate domain, a time-indexed edge Lagrangian $K_k(q_k,q_{k+1})$, and variations $v_0=v_n=0$. Define the action $\mathcal A(q)=\sum_{k=0}^{n-1}K_k(q_k,q_{k+1})$. On differentiability terms its first variation is
$$
\delta \mathcal A(q)[v]=\sum_{k=1}^{n-1}
\underbrace{\big(\partial_2K_{k-1}(q_{k-1},q_k)+\partial_1 K_k(q_k,q_{k+1})\big)}_{r_k}[v_k].
$$

**Holds On (Terms)**

The allowed paths share fixed end configurations and fixed time labels. Each $K_k$ is a differentiable scalar cost on an open set of configurations. Independent interior variations are supplied for the unconstrained equation. If only a subspace of variations is allowed, the condition holds on that subspace. Use a defined first derivative and the scalar comparison $D(a,b)=b-a$, $Z(r)\iff r=0$.

**Discharges / Extends**

Each $v_k$ enters only edges $k-1$ and $k$, which gives the displayed sum by the chain rule. A single interior direction isolates one $r_k$, so $\delta\mathcal A=0$ on all allowed interior variations exactly when all $r_k=0$ in the unconstrained model. This matches the incoming and outgoing discrete momenta.
$$
p_k^{\mathrm{in}}=\partial_2K_{k-1}(q_{k-1},q_k)
\quad=\quad -\partial_1K_k(q_k,q_{k+1})=p_k^{\mathrm{out}} .
$$
At either endpoint the uncancelled derivative is $-p_0\,\delta q_0+p_n\,\delta q_n$ on a stationary path. With a smooth stationary branch and locally invertible endpoint momentum map, the on-shell discrete action is a generating function $G$. Its differential is $-p_0\,dq_0+p_n\,dq_n$. Applying $d$ again gives equality of the endpoint two-forms $\sum_i dq_0^i\wedge dp_{0i}=\sum_i dq_n^i\wedge dp_{ni}$ on the graph of the resulting map, with $G$ twice differentiable.

The zero test from §1 now acts on the first-order action change. For a variation $q_\varepsilon=q+\varepsilon v$, compare $\mathcal A(q)$ and $\mathcal A(q_\varepsilon)$, then take the linear coefficient in $\varepsilon$. Evaluating $Z$ on this coefficient gives the stationarity verdict. A supplied force $F$ evaluated on a direction $v$ gives physical virtual work $F[v]$ under the additional force and displacement terms. These two scalar evaluations meet in the forced action equation in §4.

**Counterexamples / Excluded Scope**

For $K(a,b)=(b-a)^2$, the action of $a,q,b$ is $(q-a)^2+(b-q)^2$. Replacing $q$ by $q+s$ changes it by
$$
[2(q-a)-2(b-q)]s + 2s^2 .
$$
At $a=q=b=0$, the first-order work vanishes in every direction but the shift $s=1$ changes the action by $2$. Raw equality with every nearby action value would demand substantially more than stationarity. The coefficient pair $(1,0)$ also vanishes on all directions $(0,v)$ while its first coefficient survives. This blocks inference of an unconstrained equation from a restricted test family.

**Lean / Rust / Receipt Pointers**

Lean proves that `AllNull` for the integer work comparison is equivalent to vanishing of every coordinate residual. It also checks the restricted-direction counterexample, the two-edge momentum test and the quadratic increment identity. The real derivative and symplectic statements have the derivations above. [VirtualWork.lean](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)

## 3. Finite Hamilton–Jacobi by appending an edge

**Statement**

In a time-layered comparison system, let $S_k(x)$ be an attained least action among allowed histories from a supplied start to $x$ at layer $k$. If $K_k(x,y)$ is the cost of an allowed edge, then
$$
S_{k+1}(y)=\min_{x:\,x\to y}\big(S_k(x)+K_k(x,y)\big),
$$
with the minimum over reachable allowed predecessors. This is the finite optimal-action form of Hamilton–Jacobi.

**Holds On (Terms)**

The task is to minimize the cost of reaching $y$ at layer $k+1$. The comparison class consists of all allowed histories from the given start with that endpoint and time label. Cost is the sum of edge costs. The recurrence requires that edge legality and incremental cost depend on information retained at the predecessor, and that histories to $x$ can be extended by any allowed $x\to y$. The inner and outer minima must be attained. These terms hold for a finite layered graph with finitely many histories and at least one allowed history to the requested endpoint. An unreachable endpoint can be left outside the value's domain.

**Discharges / Extends**

Split any allowed history into its prefix and last edge. At a fixed predecessor, replacing the prefix by its least-cost representative can only lower the sum. Taking the least candidate over predecessors therefore bounds every full history below. Concatenating an attaining prefix and an attaining last edge realizes that bound. The exact report handed forward is the least cost at the predecessor together with the state needed to test the next edge. It is unnecessary to retain a particular minimizing history to compute the next value. A path witness can be retained separately.

**Counterexamples / Excluded Scope**

Suppose two prefixes give the same report $x$ with costs $0$ and $1$, but only the second permits the edge to $y$ of cost $0$. Keeping the report and its least cost $0$ predicts total $0$ while every allowed full history costs $1$. Refine the report to preserve the extension test, or retain the relevant history. A stationary branch may also fail to minimize, so the least-cost recurrence and the stationary endpoint action in §5 require different selection terms.

**Lean / Rust / Receipt Pointers**

Lean proves `best_append` for integer costs and arbitrary indexed history types with attained witnesses. This formalizes lower-bounding every eligible continuation and producing an attaining continuation. [VirtualWork.lean](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)

## 4. Continuous Lagrange and Hamilton on smooth terms

**Statement**

On a fixed time interval $[a,b]$, take $\mathcal A[q]=\int_a^b L(t,q,\dot q)\,dt$, where $L$ is a supplied Lagrangian. Write $v=\dot q$, $p=L_v$, and let $\eta$ be a virtual displacement vanishing at the endpoints. The actual path is stationary if its first variation vanishes for every such $\eta$.

**Holds On (Terms)**

Use an open real coordinate domain, $L\in C^2$, and a $C^2$ path. Allow smooth compactly supported interior variations staying in the domain for sufficiently small amplitudes. These terms allow differentiation under the integral on the compact interval, the chain rule and integration by parts. For the Hamiltonian step, supply a local smooth solution $v=v(t,q,p)$ of $p=L_v(t,q,v)$. Invertibility of $L_{vv}$ at the chosen point suffices locally by the inverse function theorem.

**Discharges / Extends**

Differentiating the action and integrating the velocity term by parts gives
$$
\delta\mathcal A[q](\eta)
= [p\cdot\eta]_a^b + \int_a^b (L_q-\dot p)\cdot\eta\,dt .
$$
The boundary term vanishes at fixed endpoints. If a component of the continuous residual were nonzero at an interior time, it would retain one sign on a short neighborhood. A nonnegative smooth bump in that component, supported there, would make the integral nonzero. Thus stationarity is equivalent to the Euler–Lagrange equation $\dot p=L_q$. If a force covector $f(t,q,v)$ is separately supplied, the Lagrange–d'Alembert condition is $\delta\mathcal A+\int f\cdot\eta\,dt=0$ for every allowed $\eta$. It gives $\dot p=L_q+f$ with the same independent variations.

For $f=0$, define $H(t,q,p)=p\cdot v(t,q,p)-L(t,q,v(t,q,p))$. Its differential is
$$
dH=v\cdot dp-L_q\cdot dq-L_t\,dt
$$
because the coefficient $p-L_v$ of $dv$ vanishes on the selected branch. Hence $\dot q=H_p$, $\dot p=-H_q$. Conversely $H_p=v(t,q,p)$ and $-H_q=L_q$ recover the Euler–Lagrange equations on the same branch. Along such a solution $\dot H=H_t$ by cancellation, giving energy conservation when $H_t=0$ for the chosen $H$.

**Counterexamples / Excluded Scope**

The same ordered comparison of positions and the same null predicate work with $L_m=m v^2/2$ for any $m>0$. They leave $m$ undetermined. The corresponding $H_m=p^2/(2m)$ and speed $p/m$ at a prescribed momentum vary with $m$. Thus even full access to that comparison cannot select the Hamiltonian. With $L=0$ every path is stationary and the Legendre map sends every velocity to $p=0$, blocking the step to the displayed Hamilton equations on an open phase-space branch.

**Lean / Rust / Receipt Pointers**

The derivation here is on paper. The integer coordinate tests in §2 check the finite analogue of isolating a residual. [VirtualWork.lean](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)

## 5. Continuous Hamilton–Jacobi from endpoint comparison

**Statement**

From a fixed initial event $(a,q_0)$, suppose a single smooth branch of stationary paths reaches each nearby terminal event $(t,x)$ with $t>a$. Define $S(t,x)$ as the action along that branch. The differential of this endpoint report is $dS=p(t)\cdot dx-H(t,x,p(t))\,dt$, so
$$
\partial_t S+H(t,x,\nabla_x S)=0 .
$$

**Holds On (Terms)**

Use the unforced smooth terms and local Legendre inversion of §4. Supply paths smooth in the terminal data and in the running time, with enough regularity to differentiate the moving-endpoint integral. The selected branch gives a single action value. The characteristic calculation below additionally uses $S\in C^2$.

**Discharges / Extends**

A terminal change $(\delta t,\delta x)$ gives fixed-running-time variation at the old endpoint $\eta(t)=\delta x-\dot q(t)\delta t$. The moving integration limit contributes $L(t)\delta t$. The interior first variation vanishes on a stationary path, and the varied initial endpoint is fixed. The remaining boundary expression is
$$
\delta S = L(t)\delta t + p(t)\cdot(\delta x-\dot q(t)\delta t)
         = p(t)\cdot\delta x - H(t)\delta t.
$$
Conversely on a smooth solution $S$ of the displayed equation, put $p=\nabla_x S(t,x)$ and follow $\dot x=H_p(t,x,p)$. Differentiating the Hamilton–Jacobi equation in $x$ gives $S_{xt}+S_{xx}H_p+H_x=0$ at $(t,x,p)$. The chain rule then gives $\dot p=-H_x$. Along the characteristic $\dot S=p\cdot\dot x-H$, recovering the action increment on the selected branch.

For a one-dimensional free particle of mass $m>0$ starting at $x_0$ at time $0$, the stationary path is straight. Its endpoint action is $S(t,x)=m(x-x_0)^2/(2t)$. Thus $S_x=m(x-x_0)/t$ and $S_t=-m(x-x_0)^2/(2t^2)$, which cancel against $H(S_x)=S_x^2/(2m)$.

There is also a local consistency calculation for §3. Supply a compact fixed velocity set $V$, a $C^1$ function $S$, and a one-step cost $h L(t,x,v)+o(h)$ uniform for $v\in V$, for an edge from $(t-h,x-hv)$ to $(t,x)$. Expanding $S(t-h,x-hv)$ uniformly gives $S(t,x)-h(S_t+\nabla S\cdot v)+o(h)$. If the Bellman update reproduces $S(t,x)$ to $o(h)$, division by $h>0$ gives
$$
S_t+\sup_{v\in V}(\nabla S\cdot v-L(t,x,v))=0.
$$
Where the velocity selected by the smooth Legendre branch attains the supremum, that restricted Hamiltonian agrees with the one in §4. This calculation checks the sign and local equation of the finite update.

**Counterexamples / Excluded Scope**

Distinct stationary paths can reach the same endpoint with different momenta and actions. If two smooth action branches agree at an endpoint and have distinct gradients there, their pointwise minimum fails to be differentiable where they exchange order. The fiber test from Genesis identifies the selection problem before a derivative is taken. Existence of a globally smooth branch, convergence of the finite updates, and an interpretation of non-smooth solutions remain open in this reconstruction.

**Lean / Rust / Receipt Pointers**

The moving-endpoint calculation, the characteristic equations and the consistency calculation are on paper. The checked finite part is §3. No physical trial of a force or virtual displacement was performed. [VirtualWork.lean](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean)

## Reproduce the finite checks

From the repository root with its pinned Lean 4.33.0 toolchain, run

```sh
lean fm/lean/Math/MathematicalPhysics/VirtualWork.lean
```

The file uses only Lean's core imports and prints the dependencies of all twelve public theorems. Four use none, one uses `propext` only, three use `propext` and `Quot.sound`, and four use `propext`, `Classical.choice` and `Quot.sound`.
