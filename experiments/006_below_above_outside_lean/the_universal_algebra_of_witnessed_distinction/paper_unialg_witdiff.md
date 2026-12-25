# The Universal Algebra of Witnessed Distinction — v003 Rewrite

Status: scoped rewrite (`paper_unialg_witdiff.md`). Supersedes the previous
compilation of unadjudicated model responses (eliminated). `UAWD003` Lean
artifact compiled under pinned Lean `4.33.0` (`exit 0`; `13/19` zero-axiom,
`6/19` `[propext]`).

## Abstract

Starting from one witnessed distinction and the uninterpreted names Lift and
Forget, no nontrivial calculus is determined in the declared finite pointed
relational class. Two finite non-isomorphic interpretations have different
observational kernels and different recovery behavior. A conditional positive
result exists only after adding an explicit separation demand: if the public
image collapses the two roles, exact recovery requires a residual carrier with
at least two codes, and two codes suffice. Several finite countermodels separate
join from meet, pure-contrast homomorphism verdicts from homomorphism counts,
incidence separation from provenance retention, and demand-profile preorder from
structural extension. No universal operad, category, semiring, quotient, or
normal form is derived.

## 1. Scope and non-claims

This paper does not claim:

- a universal object;
- an absolute primitive floor;
- a universal impossibility theorem outside a declared model class;
- a compiler-verified Lean development;
- a universal raw intermediate representation;
- that Aleph IR or One satisfies any contract not independently specified.

## 2. Admissible class and underdetermination

### 2.1 Finite pointed relational interpretations

A model is
$$M=(X,O,F,L,w_0,w_1),$$
with finite $X,O$, relations $F\subseteq X\times O$ and $L\subseteq O\times X$,
and metatheoretic role labels $w_0,w_1\in X$. No functionality, totality,
surjectivity, inverse law, or adjunction is assumed.

The observational kernel is
$$x\sim_F y \iff \forall o\in O,\; F(x,o)\leftrightarrow F(y,o).$$
Recovery is
$$\operatorname{Recovers}(M)\iff w_0\not\sim_F w_1.$$

### 2.2 Underdetermination theorem

There exist finite non-vacuous non-isomorphic models $M_\bullet$ and
$M_{\mathrm{id}}$ over the same initial data with opposite recovery behavior.

- $M_\bullet$: $O=\{\ast\}$, both roles map to $\ast$, $L=\varnothing$.
- $M_{\mathrm{id}}$: $O=X$, $F$ and $L$ are identity.

Thus the initial data do not determine a nontrivial calculus, a kernel, or a
law for Lift. Raw carrier size two is minimal for two role-designated points in
this pointed class.

## 3. Conditional recovery branch

Assume independently:

- $D_{\mathrm{pres}}$: `Forget` separates the two roles;
- $C$: both roles have the same sole public token.

Under $C$ and $D_{\mathrm{pres}}$, exact recovery requires a residual carrier
$R$, a map $\rho:X\to R$, and partial readback $\ell:R\to\mathrm{Option}(X)$
with
$$\ell(\rho(s))=\operatorname{some}s$$
for both roles. Then $\rho$ is injective on the two roles, so $|R|\ge2$.
Two codes suffice. No zero- or one-code repair is possible.

This is a conditional finite theorem. It does not claim that every recovery
problem needs a residual, nor that a public-separation model is unavailable.

## 4. Required distinctions

The following remain separate unless a theorem identifies them:

1. inscription, assertion, and witnessed distinction;
2. distinction, agreement, and recognition under a criterion;
3. recognition receipt and permission/authority to substitute;
4. incidence role and reusable named object;
5. occurrence distinction, multiplicity, provenance, and cross-presentation transport;
6. obstruction, demand, continuation, and selection of continuation;
7. demand-profile preorder and structural extension;
8. join, intersection, and common refinement of equivalence relations;
9. pure-contrast homomorphism verdict, homomorphism count, and structured witness retention.

## 5. Finite countermodel suite

| ID | Witness | Size | Refutes |
| --- | --- | ---: | --- |
| A1 | Collapse/split models | 2 | Initial data determine recovery |
| A2 | One public token, two roles | 2 roles | Public-only readback |
| A3 | Residual lower bound | 2 roles | Zero/one-code repair under C |
| A4 | Unary signature | 2 inputs | Deriving pairing from unary names |
| A5 | Universal reachability | 2 states | Persistent obstruction without refusal |
| A6 | Z/4 injective maps | 2 -> 4 | Kernel determines additive image closure |
| A7 | CHSH ceiling | 16 strategies | All local classical joint models |
| A8 | Specker 3-cycle | 3 variables | Global joint distribution with those marginals |
| A9 | Three-point safe quotient | 3 | Greatest safe quotient in empty signature |
| A10 | Two safe identifications | 4 incidences | Safety closed under transitive closure |
| A11 | P/Q meet-join | 4 incidences | Join is the unique combined quotient |
| A12 | Alternative supplement S | 4 incidences | Component contrast preservation is necessary |
| A13 | K2 vs C4 | 2 vs 4 | Pure verdicts determine graph |
| A14 | C6 vs 2K3 | 6 | K1/K2 counts reconstruct graphs |
| A15 | Path vs disjoint edges | 3 vs 4 | Demand profile determines structure |
| A16 | Ternary 2-section | 3 poles | Binary projection determines ternary witness |
| A17 | Relation reification | 2 poles | Relation instance preserves multiplicity |
| A18 | Occurrence without provenance | 4 poles, 2 occurrences | Occurrence distinction determines what is witnessed |
| A19 | Token-continuity twins | 1 source, 2 targets | Local structure selects continuation |

Every row is a countermodel in its stated class, not a universal negative.

## 6. Conditional algebraic results

### 6.1 Contextual core

Let $\Sigma$ be an admitted finitary signature on $A$, and let $K$ be an
equivalence relation. Define
$$C_\Sigma(K)(x,y)\iff
\forall p\in\mathrm{Ctx}_1(\Sigma,A),\;K(p(x),p(y)).$$
Then $C_\Sigma(K)$ is the greatest $\Sigma$-congruence contained in $K$.

### 6.2 Terminal stable factor

If quotients, surjective homomorphisms, and map composition are admitted, then
$A/C_\Sigma(K)$ is terminal among normalized algebraic factorizations below
$K$. This is relative to that factorization class; it is not a universal claim.

### 6.3 Protected distinctions and greatest safe congruence

For a positive protected set $D$, define
$$\mathcal R_\Sigma(K,D)=
\{\theta:\theta\text{ is a }\Sigma\text{-congruence},\;
\theta\subseteq K,\;
D\cap\theta=\varnothing\}.$$
In a finite presentation let $J$ be the congruence generated by all admissible
$\theta$. A greatest admissible congruence exists iff $J$ avoids $D$; then it
is $J$. In the three-point empty-signature universal-kernel model protecting
$0\#1$, no greatest safe quotient exists.

### 6.4 Graph and homomorphism scope

For finite simple graphs, pure contrast adequacy is graph homomorphism
$H\to T$. $K_2$ and $C_4$ are homomorphically equivalent, so they have the same
pure-contrast verdicts, but their homomorphism counts differ. Equality of all
finite homomorphism counts determines isomorphism of finite simple graphs only.
It does not reconstruct typed, multi-sorted, multi-relational, hypergraph, or
occurrence-bearing structures.

### 6.5 Meet, join, and joint retention

For $X=\{a,b,c,d\}$ with
$$P=\{\{a,c\},\{b,d\}\},\qquad Q=\{\{a,d\},\{b,c\}\},$$
we have $P\cap Q=\Delta_X$ and $P\vee Q=X\times X$. Two individually lossy
recognitions can jointly separate all incidences while their join collapses.
This is pairwise incidence separation, not recovery of original contrasts or
provenance.

### 6.6 Demand-profile preorder

For a fixed admitted demand family $\mathcal D$,
$$P\preceq_{\mathcal D}Q\iff
\forall\delta\in\mathcal D,\;P\models\delta\Rightarrow Q\models\delta.$$
This is a preorder. It is coarse: a path and a disjoint union of two edges can
have the same profile. It does not determine structural extension or a unique
continuation.

## 7. Operadic and compositional structures

No operad is derived from the initial data. The following are conditional or
non-operadic compositional structures:

| Structure | Status | What would be required |
|---|---|---|
| Free semicategory of nonempty unary paths | Conditional | Admitted unary sequential composition |
| Free category with identities | Conditional | Certified idle programs |
| Nonunital colored multicategory/operad | Conditional | Admitted multi-input substitution |
| Free operad on repair generators | Conditional | Admitted generator graph and semantics |
| Endomorphism operad/term clone of Sigma | Conditional | Admitted signature and carrier |
| Symmetric monoidal category/GPT | Conditional, not an operad | Admitted parallel composition, no-signalling |
| Category of finite simple graphs and homomorphisms | Established within class | Finite simple graph class |
| Presheaf category over contexts | Conditional, not an operad | Admitted context poset/category |
| Demand-profile preorder | Derived thin category | Admitted demand family |
| Congruence/equivalence lattice | Conditional | Admitted quotient lattice |
| Partition/coloring graph | Derived diagnostic | Unrestricted partition model |
| Incidence hypergraph/bipartite graph | Conditional | Admitted occurrence/incidence poles |

## 8. Lean and raw IR status

The displayed Lean artifact (`UAWD003` in `003_univ_alg_wit_diff_response.md`
§1.7) is `CHECKED` under pinned Lean `4.33.0` (`exit 0`, zero errors, zero
warnings): `13/19` theorems depend on zero axioms and `6/19` raw-IR
`eval`/`observe` theorems depend strictly on `[propext]`. No `sorry`, `admit`,
`native_decide`, `unsafe`, `Classical.choice`, `Quot.sound`, or new axiom is
used. The raw IR is a shallow finite fragment with representable stuck terms,
separate WF, partial eval, and lowering on the certified fragment. It is not a
universal below-Lean IR.

## 9. Four final lists

1. Derived structure: none nontrivial from initial data; conditional residual
   lower bound; conditional contextual core and terminal factor; finite
   obstruction suite; demand preorder.
2. Independently admitted structure: role labels; relational Forget/Lift;
   separation demand; public-collapse constraint; residual carrier/readback;
   signature/quotient/composition when conditional theorems are invoked.
3. Proved obstructions: two-model underdetermination; public non-readback;
   residual lower bound; unary arity; no greatest safe quotient; two-safe
   identification collapse; P/Q join collapse; K2/C4 pure-verdict equivalence;
   demand-profile coarseness; token-continuity non-uniqueness.
4. Forgotten structure: role distinction under collapse; source identity under
   public observation; join loses incidence distinctions; pure homomorphism
   verdicts lose incidence and counts; demand profiles lose structural
   extension; local structure loses token continuity.

## 10. Next boundary

The next task is an explicit antibody/operad audit: enumerate every finite
obstruction certificate, every compositional structure, and every operad law;
prove or refute each law in a stated class; and determine whether any operad is
forced by an admitted demand. No new primitive should be admitted before that
audit.
