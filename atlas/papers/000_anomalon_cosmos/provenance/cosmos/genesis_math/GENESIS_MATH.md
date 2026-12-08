# Genesis — mathematical condensation

**P** = proved in [GenesisExamples.lean](GenesisExamples.lean), for the displayed models.  
**R** = source-reported; original definitions/proofs absent. **O** = open or unspecified.

Host: Lean 4.33.0 / `Init`. Types, equality, functions, tests, demands, and costs are supplied.

\(\mathbb B=\{\alpha,\omega\}\), with \(\alpha=\mathrm{false}\), \(\omega=\mathrm{true}\) in Lean.

## 1. Observation, collapse, demand — P

\[
r:X\times T\to\mathbb B,\qquad
x\sim_r y\iff\forall t\in T,\ r(x,t)=r(y,t).
\]

\[
T=\varnothing\Longrightarrow\forall x,y,\ x\sim_r y.
\]

\[
\operatorname{Obstr}_D(x,y):=D(x,y)\land x\sim_r y.
\]

\[
D=\bot\Longrightarrow\neg\operatorname{Obstr}_D(x,y),
\qquad x\ne y\text{ may still hold}.
\]

For \(X=\{\alpha,\omega\}\):

\[
r_0:X\times\varnothing\to\mathbb B,
\quad\alpha\ne\omega,
\quad\alpha\sim_{r_0}\omega;
\qquad
r_1(x,\star)=x\Longrightarrow\alpha\not\sim_{r_1}\omega.
\]

Lean: `Progress.distinct_and_collapsed`, `unary_mark_separates`, `quiescent_with_distinct_collapsed_pair`.

## 2. Asserted relation ≠ endpoint inequality — P

\[
R(a,b)\land\neg R(a,a)\Longrightarrow a\ne b.
\]

```lean
example {X : Type} {r : X → X → Prop} {a b : X}
    (hab : r a b) (haa : ¬ r a a) : a ≠ b := by
  intro h
  subst b
  exact haa hab
```

Countermodels:

| Carrier | Relation | Conclusion |
| --- | --- | --- |
| \(X=\{\star\}\) | \(R=\top\) | \(R(\star,\star)\), but no unequal endpoints. |
| \(X=\mathbb B\) | \(R=\bot\) | \(\alpha\ne\omega\), but \(\neg R(\alpha,\omega)\). |

Protected transport:

\[
R(a,b),\quad
R(x,y)\Rightarrow S(fx,fy),\quad
\forall z\,\neg S(z,z)
\quad\Longrightarrow\quad f(a)\ne f(b).
\]

Lean: `Difference.ne_of_local_refusal`, `singleton_assertion`, `host_ne_without_relation`, `preserved_edge_ne`.

## 3. Report obstruction and operational support — P

\[
\pi(a)=\pi(b),\quad n(a)\ne n(b)
\Longrightarrow
\neg\exists g\;\forall x,\ g(\pi x)=n(x).
\]

\[
\operatorname{run}=g\circ\sigma
\Longrightarrow
\bigl[\operatorname{run}(a)\ne\operatorname{run}(b)
\Rightarrow\sigma(a)\ne\sigma(b)\bigr].
\]

Without factorization:

\[
\sigma:\mathbb B\to\{\star\},\quad\sigma(x)=\star,
\quad\operatorname{run}(x)=x;
\qquad
\sigma(\alpha)=\sigma(\omega),\quad
\operatorname{run}(\alpha)\ne\operatorname{run}(\omega).
\]

Lean: `Difference.no_decoder`, `changed_result_requires_changed_support`, `output_can_escape_support`.

## 4. Same collapse, different symmetry — P

\[
D_2=\{(\alpha,\omega)\},\qquad
S_2=\{(\alpha,\omega),(\omega,\alpha)\},\qquad
s(\alpha)=\omega,\ s(\omega)=\alpha.
\]

\[
\operatorname{Collapses}(R,q):=\exists x,y,\ R(x,y)\land q(x)=q(y).
\]

\[
\operatorname{Collapses}(D_2,q)
\iff q(\alpha)=q(\omega)
\iff\operatorname{Collapses}(S_2,q).
\]

\[
s\text{ preserves }S_2,\qquad s\text{ does not preserve }D_2,
\qquad f\text{ preserves }D_2\Rightarrow f=\mathrm{id}.
\]

\[
f\circ s=f\Longrightarrow f(\alpha)=f(\omega),
\qquad\neg\exists x,\ s(x)=x.
\]

Deterministic equivariance remains possible:

\[
\mathrm{id}\circ s=s\circ\mathrm{id},\qquad
\mathrm{id}(\alpha)\ne\mathrm{id}(\omega).
\]

Lean: `Difference.same_collapse_test`, `D2_preserving_rigid`, `S2_swap`, `swap_invariant_cannot_separate`, `deterministic_id_equivariant`.

## 5. Minimums require a comparison class

\[
\mathcal A:=\{A\mid\operatorname{Admissible}(A)\land\operatorname{Resolves}(A)\},
\]

\[
\operatorname{Min}_{\mu}(A):=
A\in\mathcal A\land\forall B\in\mathcal A,\ \mu(A)\preceq\mu(B).
\]

**R:** item count \(\mu_1\); an arity-sensitive refinement \(\mu_2\).

\[
\min_{A\in\mathcal A}\mu_1(A)=2,\qquad
|\arg\min\mu_1|=\aleph_0,
\qquad
(\arg\min\mu_2)/{\cong}=\{\text{unary mark + instance}\}.
\]

Missing: exact \(\mathcal A\), cost order, \(\mu_2\), and \(\cong\). No minimum theorem is imported here.

## 6. Finite progress bound — P

\[
u:\mathbb N\to\mathbb N,\qquad
\forall t<k,\ u_{t+1}<u_t
\Longrightarrow
k+u_k\le u_0.
\]

\[
u_0\le\frac{N(N-1)}2
\Longrightarrow
k\le\frac{N(N-1)}2.
\]

The initial pair budget and strict progress are hypotheses. This is an upper bound, not an exact duration.

Lean: `Progress.strict_decrease_budget`, `rounds_le_supplied_pair_budget`.

## 7. Boundary data do not supply a filler — P

In the supplied triangle record:

\[
\partial K=\partial L=(1,1,1),\qquad
\mathrm{face}(K)=0,\quad\mathrm{face}(L)=1.
\]

\[
\neg\forall K,\ \mathrm{CompleteBoundary}(K)\Rightarrow\mathrm{face}(K)=1.
\]

Chosen integer chains:

\[
\partial_2(n)=(n,-n,n),\qquad
\partial_1(a,b,c)=(-(a+b),a-c,b+c).
\]

\[
\partial_1\partial_2(n)=0,
\qquad\partial_1\partial_2(-n)=0.
\]

| Admitted cells | Supplied face counts | Proved alternating sum |
| --- | --- | --- |
| \(K_4\) graph | \((4,6)\) | \(4-6=-2\) |
| Tetrahedral boundary | \((4,6,4)\) | \(4-6+4=2\) |
| Filled tetrahedron | \((4,6,4,1)\) | \(4-6+4-1=1\) |

**R:** a dimension-indexed ladder. Its boundary, filler, and admissibility definitions are absent.

Lean: `Boundary.complete_boundary_does_not_force_face`, `boundary_squared_zero`, `tetrahedron_euler_counts`.

## 8. Nested addresses — P

\[
\mathrm{Address}:=\mathrm{List}\{\alpha,\omega\},\qquad
\mathrm{down}(a,s):=a\mathbin{+\!+}[s].
\]

\[
\mathrm{down}([\alpha],\omega)=[\alpha,\omega],\quad
\mathrm{parent}([\alpha,\omega])=\mathrm{some}[\alpha],\quad
\mathrm{parent}([])=\mathrm{none}.
\]

This is a partial operation in a chosen syntax. “No outside exists” does not follow.

Lean: `Boundary.nested_address_example`.

## 9. Frozen edge example, reconstructed — P

\[
e=(\alpha,\omega),\quad\bar e=(\omega,\alpha),\quad
\rho(x,y)=(s(x),s(y)).
\]

\[
\rho(e)=\bar e\ne e,\qquad\rho^2(e)=e.
\]

For lists of assertions, with two fixed labels:

\[
\rho_* A:=\mathrm{map}(\rho,A),\qquad c(A):=2+|A|,\qquad
c([e])=3,\quad c([e,\bar e])=4.
\]

\[
\rho_*(A\mathbin{+\!+}[\bar e])=
\rho_*A\mathbin{+\!+}[\rho(\bar e)]\quad\text{for }A=[e],
\]

\[
c(\rho_*[e,\bar e])-c(\rho_*[e])=1,
\qquad c([e])=c([\bar e])\ \land\ e\ne\bar e.
\]

**O:** the original general carrying-map/reachability equivalence, including merges. These computations do not establish it.

Lean: `EdgeReplay.one_swap_changes`, `two_swaps_return`, `append_reverse_commutes_with_swap`, `concrete_gap`, `swapped_gap`.

## 10. Retained unresolved claims

| Status | Claim | Missing specification/evidence |
| --- | --- | --- |
| R | Inert seed; `supply_no_op` | Original transition and admission definitions. |
| R | Unique \(\mu_2\) optimum | Admissible grammar, cost order, isomorphism. |
| R | Nested-boundary recording costs two capabilities | Costed operation grammar. |
| O | Arbitrary/infinite continuation | Progress construction beyond reported finite runs. |
| O | F1 choice-cost conservation | Group action, allowed operations, invariant cost measure. |
| O | General carrying criterion | Exact reach/map types and both proof directions. |

## Verification and source map

**41/41 named theorems compiled**, Lean 4.33.0, warnings as errors. Dependency audit: 38 empty; one uses `propext`; two use `propext` and `Quot.sound`. No `sorryAx`, `Classical.choice`, or custom axiom declarations.

```bash
lean -DwarningAsError=true GenesisExamples.lean
```

All Lean namespaces start `GenesisExamples.`. The inline proof above is the same argument as `Difference.ne_of_local_refusal`.

| Source | Retained content |
| --- | --- |
| Audio tracks 01–02 | Collapse, unary separation, relative costs, progress bound, boundary examples. |
| Audio tracks 03–04 | Relation/refusal, preservation, support, symmetry, addresses, F1. |
| `prompt(1).md`, Astra, Nemotron | Concrete edge swaps/counts; unresolved carrying direction. |
| README and three generation receipts | Input provenance only; excluded from the mathematical body. |

Fresh examples replace unexecutable theorem `#eval` claims. Historical source proofs were not replayed. Input hashes and the fresh audit are in [verification.json](verification.json).
