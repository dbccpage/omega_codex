# Research Responses


## Prompt 1 — Incremental stable normalization

- Model: `fugu-max-v1.0`
- Input characters: 1521

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** An algebra of normalizers rather than another normal form.

Given a finite partial transition system T, let \(N_T(q)\) be the greatest stable equivalence contained in the kernel of observation q.

We have the candidate composition law:

\[
N_T(q,p)=N_T(q)\cap N_T(p).
\]

Determine whether stable normalization forms an interior operator on the lattice of equivalence relations. Characterize its fixed points, preserved meets, failure to preserve joins, and incremental computational complexity.

Can adding one protected demand be normalized without revisiting unaffected equivalence classes?

Prove the strongest incremental update theorem possible.

### Response

## Assumptions and definitions

**ASSUMED.** Let \(T=(S,\delta)\) be a finite, single-successor partial transition system: \(\delta:S\rightharpoonup S\). An observation is an explicit function \(q:S\to O\); no implicit observations or contexts are used.

An equivalence relation \(E\) on \(S\) is **stable** if related states have matching transition definedness, and, when defined, their successors are \(E\)-related:
\[
xEy\ \Longrightarrow\
\begin{cases}
\delta(x),\delta(y)\text{ are both undefined},\quad\text{or}\\
\delta(x),\delta(y)\text{ are both defined and }\delta(x)E\delta(y).
\end{cases}
\]
Write \(\ker(q)=\{(x,y):q(x)=q(y)\}\). Define
\[
F_T(R)=\text{the greatest stable equivalence contained in }R,
\qquad
N_T(q)=F_T(\ker q).
\]
For a pair of observations, \(N_T(q,p)\) means \(F_T(\ker q\cap\ker p)\).

**PROVED.** This greatest equivalence exists. Starting from an equivalence \(R_0=R\), repeatedly refine each current class by the signature
\[
\bigl(\text{transition definedness},\ \text{current class of the successor}\bigr).
\]
Each step is an equivalence refining the previous one. A strict step increases the number of classes, so on \(n=|S|\) states the process terminates after at most \(n-1\) strict steps. Its fixed point is stable. Every stable equivalence contained in \(R_0\) is contained in every refinement step, so the fixed point is the greatest one.

## Algebra of normalization

**PROVED.** For equivalences \(R,R_i\):

1. \(F_T(R)\subseteq R\) (deflationary).
2. \(R\subseteq R'\) implies \(F_T(R)\subseteq F_T(R')\) (monotone).
3. \(F_T(F_T(R))=F_T(R)\) (idempotent).
4. For every **nonempty** family,
   \[
   F_T\!\left(\bigcap_i R_i\right)=\bigcap_i F_T(R_i).
   \]
   In particular, \(F_T\) preserves binary and finite nonempty meets.

For the meet law, the intersection of stable equivalences is stable. Also, \(\bigcap_i F_T(R_i)\subseteq\bigcap_iR_i\), so it is a stable equivalence below the intersection and hence is contained in its greatest stable subequivalence.

Consequently, the proposed composition law is **PROVED**:
\[
\boxed{N_T(q,p)=N_T(q)\cap N_T(p).}
\]
Indeed, \(\ker(q,p)=\ker q\cap\ker p\), and \(F_T\) preserves this binary meet.

### Is this an interior operator?

Under the common convention, an interior operator on a lattice must also preserve the top element. Here
\[
F_T(\top)=\text{the greatest stable equivalence on }T,
\]
which need not be \(\top\). Thus the unconditional claim that \(F_T\) is an interior operator on \(\mathrm{Eq}(S)\) is **REFUTED**.

The exact condition for top preservation is that all states have the same transition definedness. If that holds, \(\top\) is stable; if definedness is mixed, \(\top\) is not stable. Therefore \(F_T\) is an interior operator under the common convention **iff** definedness is uniform.

The empty-meet case is exactly this issue:
\[
F_T\!\left(\bigcap\varnothing\right)=F_T(\top)
\quad\text{need not equal}\quad
\bigcap\varnothing=\top.
\]
So the meet-preservation result above is for nonempty meets, with nullary meet preservation iff \(\top\) is stable.

The fixed points are characterized exactly:
\[
\boxed{F_T(R)=R\iff R\text{ is stable}.}
\]
Stable equivalences are closed under joins as well as nonempty meets: the join of stable equivalences is their equivalence closure, and stability propagates along finite chains of related states. Thus they form a complete lattice in their own right; its top is \(F_T(\top)\). Viewed as a map into that fixed-point lattice, \(F_T\) is the greatest fixed point below its argument.

## Joins are not preserved

**REFUTED.** In general,
\[
F_T(R\vee U)\ne F_T(R)\vee F_T(U).
\]
There is always an inclusion
\[
F_T(R)\vee F_T(U)\ \subseteq\ F_T(R\vee U),
\]
because the join of stable equivalences is stable and is contained in \(R\vee U\). Equality holds exactly when every pair in \(F_T(R\vee U)\) is connected by a finite chain whose adjacent pairs each belong to \(F_T(R)\) or \(F_T(U)\).

A smallest counterexample has three states \(a,b,c\), with the total transition cycle
\[
\delta(a)=c,\qquad \delta(c)=b,\qquad \delta(b)=a.
\]
Let \(R\) have blocks \(\{a,b\},\{c\}\), and \(U\) have blocks \(\{a\},\{b,c\}\). The only possible nontrivial pair in \(R\) is not stable, since \(a,b\) transition to \(c,a\), respectively. Likewise, \(b,c\) is not stable under \(U\), since their successors are \(a,b\). Hence
\[
F_T(R)=F_T(U)=\Delta.
\]
But \(R\vee U=\top\), and \(\top\) is stable because every transition is defined. Therefore
\[
F_T(R\vee U)=\top\ne\Delta=F_T(R)\vee F_T(U).
\]
Three states are minimal: on at most two states, the equivalence lattice is a chain, so monotonicity forces binary join preservation.

Top preservation can fail even smaller: on two states \(a,b\), let \(\delta(a)\) be undefined and \(\delta(b)=a\). Then \(F_T(\top)=\Delta\ne\top\).

## Incremental normalization theorem

Let \(P\) be the existing normalized equivalence, so \(P\) is stable, and let \(p:S\to O_p\) be a new demand. The exact update is
\[
\boxed{P'=F_T(P\cap\ker p)=P\cap F_T(\ker p).}
\]
This follows from meet preservation and \(F_T(P)=P\). It is an exact update theorem, but it does **not** say that one can merely split each \(P\)-class according to \(p\): that split may not be stable.

For example, take four states \(x,y,u,v\) with
\[
\delta(x)=u,\quad \delta(y)=v,\quad \delta(u)=u,\quad \delta(v)=v.
\]
With a constant old observation, \(P=\top\) is stable. Add \(p\) with \(p(x)=p(y)=p(u)=0\), \(p(v)=1\). The direct split \(P\cap\ker p\) still relates \(x\) and \(y\), but their successors \(u,v\) are separated. The normalized result is
\[
\{x,u\},\quad \{y\},\quad \{v\}.
\]

### Locality of the update

Form the quotient graph whose vertices are the \(P\)-classes. This is a well-defined partial graph because \(P\) is stable: each class either has no outgoing transition or has a transition to one quotient class.

Call a quotient block a **seed** if \(p\) is nonconstant on it. Let \(C\) be the set of quotient blocks that can reach a seed by following zero or more quotient transitions—that is, the reverse-reachable closure of the seeds.

**PROVED.** No \(P\)-class outside \(C\) splits in \(P'\). Therefore its class membership can be left untouched.

Reason: a block outside \(C\) is homogeneous for \(p\), and its successor block, if any, is also outside \(C\). Inductively, every refinement step leaves such blocks intact: all their successors remain in a single unchanged block.

This gives the strongest general locality guarantee: only the reverse dependency cone can be affected. Blocks inside that cone need not actually split, but in general the cone cannot be reduced in advance without examining the relevant transitions and demand values.

### Computational cost and limits

With class membership, quotient successors, and reverse-transition indexes maintained:

- The simple iterative refinement algorithm examines only states in classes of \(C\). Since there are at most \(n_C-1\) strict refinements, where \(n_C\) is the number of states in those classes, it uses \(O(n_C^2)\) transition/signature work in the worst case.
- A smaller-half splitter worklist gives \(O((n_C+m_C)\log(n_C+1))\) refinement work, where \(m_C\) is the number of transitions out of states in \(C\). Here \(m_C\le n_C\). This bound assumes the usual indexed-partition implementation; it is not a claim about a particular Lean container’s runtime.
- Finding the seeds for an arbitrary dense observation \(p\) requires reading its values on all states in the worst case: \(O(n)\) demand-input work. If the demand is supplied sparsely relative to a known default value, seed detection can instead use per-class counts and the sparse support.
- There is no uniform sublinear update guarantee. On an \(n\)-state directed cycle, the old universal equivalence is stable. A demand distinguishing one state makes every state behaviorally distinguishable, so the new partition has \(n\) singleton blocks. The update itself has size \(\Omega(n)\).

Thus **yes**, unaffected classes can be left alone, provided the quotient and reverse dependencies are maintained and the demand’s seed blocks are known. **No**, one cannot promise sublinear work for arbitrary demands or systems.

## Lean 4 algebraic formalization

The following `Std` snippet formalizes the operator laws for any supplied greatest-stable-core implementation. It proves the algebraic consequences constructively; it does **not** itself implement the finite partition-refinement algorithm or prove that a particular implementation satisfies the interface.

```lean
import Std

universe u v w

namespace StableNormalizer

abbrev Rel (α : Type u) := α → α → Prop

def Sub {α : Type u} (r s : Rel α) : Prop :=
  ∀ ⦃x y⦄, r x y → s x y

def Meet {α : Type u} (r s : Rel α) : Rel α :=
  fun x y => r x y ∧ s x y

/-- `admissible` is intended to mean “stable equivalence”. -/
structure CoreModel (α : Type u) where
  admissible : Rel α → Prop
  run : Rel α → Rel α
  below : ∀ r, Sub (run r) r
  admissible_run : ∀ r, admissible (run r)
  greatest : ∀ r e, admissible e → Sub e r → Sub e (run r)
  admissible_meet : ∀ r s, admissible r → admissible s →
    admissible (Meet r s)

theorem mono {α : Type u} (C : CoreModel α)
    {r s : Rel α} (hrs : Sub r s) :
    Sub (C.run r) (C.run s) := by
  intro x y hxy
  exact C.greatest s (C.run r) (C.admissible_run r)
    (fun hab => hrs (C.below r hab)) hxy

theorem idempotent {α : Type u} (C : CoreModel α)
    (r : Rel α) :
    Sub (C.run r) (C.run (C.run r)) ∧
    Sub (C.run (C.run r)) (C.run r) := by
  constructor
  · exact C.greatest (C.run r) (C.run r)
      (C.admissible_run r) (fun h => h)
  · exact C.below (C.run r)

theorem meet_law {α : Type u} (C : CoreModel α)
    (r s : Rel α) :
    Sub (C.run (Meet r s)) (Meet (C.run r) (C.run s)) ∧
    Sub (Meet (C.run r) (C.run s)) (C.run (Meet r s)) := by
  constructor
  · intro x y hxy
    exact ⟨mono C (fun h => h.1) hxy,
           mono C (fun h => h.2) hxy⟩
  · intro x y hxy
    have hsub :
        Sub (Meet (C.run r) (C.run s)) (Meet r s) := by
      intro a b hab
      exact ⟨C.below r hab.1, C.below s hab.2⟩
    exact C.greatest (Meet r s) (Meet (C.run r) (C.run s))
      (C.admissible_meet _ _ (C.admissible_run r)
        (C.admissible_run s)) hsub hxy

def Ker {α : Type u} {β : Type v} (q : α → β) : Rel α :=
  fun x y => q x = q y

def PairKer {α : Type u} {β : Type v} {γ : Type w}
    (q : α → β) (p : α → γ) : Rel α :=
  fun x y => q x = q y ∧ p x = p y

theorem pair_kernel_eq {α : Type u} {β : Type v} {γ : Type w}
    (q : α → β) (p : α → γ) :
    PairKer q p = Meet (Ker q) (Ker p) := rfl

end StableNormalizer
```

**UNVERIFIED.** The Lean snippet has not been executed. Its core interface is an explicit assumption: a concrete formalization must instantiate `admissible` with stable equivalences and supply `run` with the finite refinement construction.

## Intermediate representation consequence

For an IR that explicitly stores the partial transition graph and current stable partition, normalization can be represented as quotient classes rather than as a chosen normal-form syntax. Adding an observation can then preserve class identities outside the reverse-reachable seed cone and refine only the affected region. The theorem also gives a checkable update target: the new partition must refine the old one, respect the new observation, and be stable. It does not justify skipping the affected cone or treating the initial observation split as already normalized.

**PROVED:** operator laws, fixed-point characterization, composition law, join counterexample, and reverse-cone locality under the stated transition model.  
**REFUTED:** unconditional interior-operator claim and unconditional join preservation.  
**ASSUMED:** finite deterministic single-successor partial transitions, explicit observations, and the stated computational data structures for runtime bounds.  
**CONJECTURE:** none.

### Receipt

- Response ID: resp-b5392bfcb405
- Status: completed
- Duration: 162.1s
- Usage: ResponseUsage(input_tokens=390, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=25918, output_tokens_details=OutputTokensDetails(reasoning_tokens=22528, orchestration_output_tokens=0), total_tokens=26308)


## Prompt 2. Minimal distinguishing language

- Model: `fugu-max-v1.0`
- Input characters: 1386

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Compress the entire future observation space.

Given a finite partial automaton with protected observations, refusals and exact rational transition costs, construct the smallest family of distinguishing words sufficient to recover its stable quotient.

Investigate:

- Minimum cardinality.
- Minimum total word length.
- Computational complexity.
- Canonical versus noncanonical distinguishing families.

Is there a normal form for the distinguishing language itself?

Find the smallest counterexample to uniqueness.

### Response

# Result

## ASSUMED: semantics and structural hypotheses

I use the following explicit model. Let \(Q\) be a finite state set, \(A\) a finite input alphabet, \(O\) a set of protected state observations, and \(\mathbb Q\) the exact rationals. A partial deterministic automaton consists of
\[
o:Q\to O,\qquad
\delta:Q\times A\rightharpoonup Q,\qquad
c:\operatorname{dom}(\delta)\to\mathbb Q.
\]

A refusal is observable as a refusal of the input symbol attempted. It terminates that run, so the rest of the word is ignored. The response to a word records, in order, the protected observations, successful transition costs, and any refusal. Costs are observed transition by transition, not merely as a final sum.

Write \(\operatorname{Obs}(q,w)\) for this response. Define
\[
q\sim r
\quad\Longleftrightarrow\quad
\forall w\in A^*,\ \operatorname{Obs}(q,w)=\operatorname{Obs}(r,w).
\]
This is the stable quotient relation in this answer. The model is deterministic; observations and costs are compared by exact equality.

## PROVED: stable quotient and short separators

The relation \(\sim\) is the largest relation \(R\subseteq Q\times Q\) satisfying, whenever \(qRr\):

1. \(o(q)=o(r)\);
2. for every \(a\in A\), either both \(q,r\) refuse \(a\), or both enable it with equal costs and their successor states are related by \(R\).

**Proof.** Equality of responses on \(\epsilon\) gives equality of protected observations. Equality on the one-symbol word \(a\) determines whether both states refuse or both enable \(a\), and, if enabled, compares their costs. Equality on all words \(aw\) then gives equality of all responses from the two successors. Conversely, the stated conditions imply response equality by induction on word length.

There is also a finite witness bound. For \(k\geq 0\), let \(P_k\) relate states whose responses agree on all words of length at most \(k\). Then \(P_0\) is equality of protected observations, and
\[
qP_{k+1}r
\]
holds exactly when their protected observations agree and, for every input symbol, they either both refuse, or both enable it with equal costs and \(P_k\)-related successors. Thus \(P_{k+1}\) refines \(P_k\). A strict refinement increases the number of partition blocks, so there can be at most \(n-1\) strict refinements, where \(n=|Q|\). Once a refinement is stable, it is stable under every later refinement. Hence
\[
q\not\sim r\quad\Longrightarrow\quad
\exists w,\ |w|\leq n-1,\ 
\operatorname{Obs}(q,w)\ne\operatorname{Obs}(r,w).
\]

In particular, choosing one such word for each inequivalent unordered pair gives a sufficient family of at most \(\binom n2\) words, with total length at most \(\binom n2(n-1)\).

## PROVED: exact optimization is set cover

Let
\[
U=\{\{q,r\}:q\ne r,\ q\not\sim r\}
\]
be the set of inequivalent state pairs. Each word \(w\) covers
\[
C_w=\bigl\{\{q,r\}\in U:
\operatorname{Obs}(q,w)\ne\operatorname{Obs}(r,w)\bigr\}.
\]

A finite family \(F\) recovers the stable quotient exactly when
\[
\bigcup_{w\in F}C_w=U.
\]
Equivalently, the response signatures
\[
q\longmapsto \bigl(\operatorname{Obs}(q,w)\bigr)_{w\in F}
\]
identify exactly the \(\sim\)-classes.

Consequently, the two optimization questions are precisely:

- **Minimum cardinality:** minimum number of sets \(C_w\) covering \(U\).
- **Minimum total word length:** minimum \(\sum_{w\in F}|w|\) among such covers.

These are different objectives. For either objective, selecting one separator per inequivalent pair gives a finite feasible solution.

### A finite candidate bound, including for cardinality optimization

The length-\((n-1)\) witness bound shows that short words suffice to separate every inequivalent pair individually. It does **not** by itself show that a minimum-cardinality family can be restricted to words of length at most \(n-1\): a longer word could cover several pairs particularly efficiently.

An exact finite bound for optimizing either objective is obtained as follows. Let
\[
N=\binom n2.
\]
For each original unordered pair \(\{q,r\}\), track one of these statuses while reading a word:

- \(M\): the responses have already differed;
- \(T\): both runs refused identically, so the rest of the word is ignored;
- \(L(p,r)\): the runs have matched so far and are both still live at states \(p,r\).

On reading a symbol, a live pair becomes \(M\) if protected observations, refusal status, or exact transition costs differ; becomes \(T\) if both refuse; otherwise it becomes the live successor pair. The statuses \(M,T\) are absorbing. At the end of a word, a live pair is distinguished exactly when its current protected observations differ.

There are at most \(n^2+2\) statuses per original pair, hence at most
\[
B=(n^2+2)^N
\]
global configurations. This is a deterministic finite-state machine over \(A\). If two prefixes reach the same global configuration, deleting the intervening loop preserves the final covered-pair set. Therefore every covered-pair profile has a representative word of length at most \(B-1\).

For each reachable covered-pair profile, keep a shortest representative. The original optimization is now an ordinary finite set-cover problem over at most \(B\) profiles; for the total-length objective, use the shortest representative length as the set’s weight.

## PROVED: complexity bounds

Both optimization problems are decidable by the finite construction above. A direct algorithm:

1. explores the reachable global configurations and records a shortest word for each covered-pair profile;
2. solves set cover by dynamic programming over subsets of \(U\).

Since \(B=2^{O(n^2\log n)}\) and \(2^{|U|}\leq 2^{O(n^2)}\), this gives a deterministic \(2^{O(n^2\log n)}\)-time upper bound, up to polynomial factors in the explicit input size. Exact rational costs are compared exactly; no floating-point approximation is needed.

Both objectives are **NP-hard**, even with all transition costs zero. Here is a reduction from feasible Set Cover. Given a universe \(E\) and subsets \(S_1,\ldots,S_k\) whose union is \(E\), create an alphabet
\[
\{\#,\sigma_1,\ldots,\sigma_k\}.
\]
For each \(e\in E\), create two states \(x_e,y_e\), with the same protected observation. On \(\#\), both go to a state \(z_e\), where the \(z_e\) have pairwise distinct protected observations. On \(\sigma_j\):

- if \(e\in S_j\), send \(x_e,y_e\) to states with different protected observations;
- if \(e\notin S_j\), send both to the same state.

Add two further states \(r,s\), also with the same protected observation. Every selector sends \(r,s\) to the same state, while \(\#\) sends them to differently observed states. Give every auxiliary state its own protected observation, so auxiliary states and all cross-element pairs are already distinguished by the empty word or by \(\#\). All transitions can have cost \(0\).

For each designated pair \(x_e,y_e\), a word distinguishes it exactly when its first symbol is some \(\sigma_j\) with \(e\in S_j\). A word beginning with \(\#\) never distinguishes this pair. Meanwhile, separating \(r,s\) requires at least one word beginning with \(\#\). Thus, if the Set Cover optimum is \(\tau\), then in the constructed automaton:
\[
\text{minimum family cardinality}=\tau+1,
\qquad
\text{minimum total word length}=\tau+1.
\]
The reduction is polynomial in the Set Cover instance size.

This establishes NP-hardness, not NP-completeness. The finite-state algorithm supplies the stated deterministic upper bound.

## PROVED: distinguishing languages have a canonical representation

For a fixed pair \(q,r\), define its separator language
\[
L_{q,r}=\{w:\operatorname{Obs}(q,w)\ne\operatorname{Obs}(r,w)\}.
\]
The pair-status machine above, restricted to that pair, is a finite automaton recognizing \(L_{q,r}\). Hence each \(L_{q,r}\) is regular. So is the language
\[
D=\bigcup_{q,r\in Q}L_{q,r},
\]
of words distinguishing at least one pair.

The minimal deterministic automaton for \(D\) is a canonical representation up to isomorphism. If the alphabet is ordered, its states can be canonically numbered, for example by breadth-first traversal. This is a normal form for the **language**, not for an optimal distinguishing family. An optimal family is a set-cover solution, and can be nonunique.

A canonical optimum can be selected after fixing an ordering of the alphabet and a tie-break rule, such as lexicographic order among the finite candidate profiles. In general there is no alphabet-isomorphism-invariant choice of an optimal family; the counterexample below demonstrates this.

## REFUTED: uniqueness of optimal distinguishing families

The smallest cardinality counterexample has **two states and one input symbol**. Let both states have the same protected observation, let \(a\) be the only input, and let both states self-loop, with costs
\[
c(p,a)=0,\qquad c(q,a)=1.
\]
The pair is inequivalent, and every word \(a^k\) with \(k\geq1\) distinguishes it. Thus every singleton family \(\{a^k\}\) is minimum-cardinality. One state cannot be a counterexample because there are no inequivalent pairs and the empty family is the unique minimum-cardinality family. This is therefore smallest by number of states, and also uses the smallest nonempty alphabet.

For a nonunique **minimum-total-length** family, use the same two states with two input symbols \(a,b\), and give both symbols costs \(0\) at \(p\) and \(1\) at \(q\). Then \(\{a\}\) and \(\{b\}\) are distinct minimum-total-length families. The automaton has an alphabet symmetry swapping \(a,b\); neither optimal singleton is invariant under that symmetry.

For the unary example, if redundant words are permitted, \(\{a\}\) and \(\{\epsilon,a\}\) also have the same total length because \(\epsilon\) has length zero. Removing redundant words, or breaking ties by minimum cardinality, makes \(\{a\}\) the unique minimum-total-length family in that example.

**CONJECTURE:** None is needed for the stated finite model.  
**REFUTED:** Uniqueness of minimum distinguishing families in general.

## UNVERIFIED: Lean 4 core formalization

The following uses only generic exact equality on observations and words. `C` can be instantiated with an exact rational type. The first definition makes the response semantics executable; the theorem formalizes the general “sufficient iff every inequivalent pair is hit” criterion. The Lean has not been run.

```lean
import Std

inductive Trace (O A C : Type)
  | stop    : O → Trace O A C
  | refuse  : O → A → Trace O A C
  | pay     : O → A → C → Trace O A C → Trace O A C

structure PartialAutomaton (Q A O C : Type) where
  out  : Q → O
  step : Q → A → Option (Q × C)

def observe {Q A O C : Type}
    (M : PartialAutomaton Q A O C) (q : Q) :
    List A → Trace O A C
  | [] => Trace.stop (M.out q)
  | a :: rest =>
      match M.step q a with
      | none => Trace.refuse (M.out q) a
      | some (q', c) => Trace.pay (M.out q) a c (observe M q' rest)

def FullEq {Q W O : Type}
    (obs : Q → W → O) (q r : Q) : Prop :=
  ∀ w, obs q w = obs r w

def FamilyEq {Q W O : Type}
    (obs : Q → W → O) (family : List W) (q r : Q) : Prop :=
  ∀ w, w ∈ family → obs q w = obs r w

def Hits {Q W O : Type}
    (obs : Q → W → O) (pairs : List (Q × Q))
    (family : List W) : Prop :=
  ∀ p, p ∈ pairs →
    (∃ w, obs p.1 w ≠ obs p.2 w) →
    ∃ w, w ∈ family ∧ obs p.1 w ≠ obs p.2 w

def RecoversOn {Q W O : Type}
    (obs : Q → W → O) (pairs : List (Q × Q))
    (family : List W) : Prop :=
  ∀ p, p ∈ pairs →
    (FullEq obs p.1 p.2 ↔ FamilyEq obs family p.1 p.2)

theorem recoversOn_iff_hits
    {Q W O : Type} (obs : Q → W → O)
    (pairs : List (Q × Q)) (family : List W) :
    RecoversOn obs pairs family ↔ Hits obs pairs family := by
  classical
  constructor
  · intro h p hp hdist
    by_contra hno
    have hfam : FamilyEq obs family p.1 p.2 := by
      intro w hw
      by_contra hneq
      exact hno ⟨w, hw, hneq⟩
    have hfull : FullEq obs p.1 p.2 := (h p hp).2 hfam
    rcases hdist with ⟨w, hneq⟩
    exact hneq (hfull w)
  · intro h p hp
    constructor
    · intro hfull w hw
      exact hfull w
    · intro hfam w
      by_contra hneq
      have hdist : ∃ v, obs p.1 v ≠ obs p.2 v := ⟨w, hneq⟩
      rcases h p hp hdist with ⟨v, hv, hvneq⟩
      exact hvneq (hfam v hv)
```

The automaton definition is constructive. The cover theorem is stated for arbitrary observation functions, so its proof uses classical proposition-level reasoning; it does not define a noncomputable optimizer.

## What this permits below Lean

Given an explicitly admitted finite state set, alphabet, protected observation table, and partial transition table:

- store exact costs as normalized rational pairs, with positive denominators;
- build the finite pair-status configuration graph;
- attach to each reachable configuration its covered-pair bitset;
- retain shortest, optionally lexicographically least, representative words for each profile;
- compute the stable quotient by refinement, then solve either exact set-cover objective by dynamic programming.

The selected family then gives a finite signature for each quotient state, injective on quotient classes. This compresses the infinite future-word observation space to a finite quotient plus a finite set of exact distinguishing tests. No external carrier, observer, or context is required beyond the explicitly supplied states, symbols, protected observations, and transition data.

### Receipt

- Response ID: resp-69cf07db9e88
- Status: completed
- Duration: 184.9s
- Usage: ResponseUsage(input_tokens=351, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=28413, output_tokens_details=OutputTokensDetails(reasoning_tokens=24862, orchestration_output_tokens=0), total_tokens=28764)


## Prompt 3. The inverse problem of Aleph IR

- Model: `fugu-max-v1.0`
- Input characters: 1433

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Determine exactly what an IR has forgotten.

Given only a finite observational kernel K, characterize all finite algebraic structures and transition systems compatible with K.

Which additional finite invariants are necessary and sufficient to reconstruct:

- The realized report.
- The additive image.
- The multiplication table.
- Partial dynamics.
- Admitted decoder expressibility.

Construct a hierarchy of increasingly informative IRs and prove strict separation between adjacent levels.

Do not assume literal reconstruction from observational equivalence.

### Response

## Scope and status

**ASSUMED.** The prompt does not specify the signature, the kernel’s queries, or the axioms imposed on candidate structures. Consequently, there is no single kernel-independent list of compatible structures. Below is an exact parameterized answer, followed by one explicit finite signature in which the requested hierarchy is strictly separated.

**REFUTED.** A finite observational kernel, by itself, need not determine a compatible structure, even up to isomorphism. The precise reconstruction test is separation of compatible models by the additional invariant.

**PROVED.** The completion and reconstruction criteria below hold under the stated definitions.

**CONJECTURE.** None.

## 1. Definitions and exact characterization

Fix a finite signature and explicit axioms \(\Gamma\). A candidate consists of finite carriers and total tables for the operations in that signature, together with any explicitly admitted observations and contexts. A context is an admitted query \(q_i\) with a specified domain and codomain; no contexts other than the listed ones are implicitly available.

A finite observational kernel is
\[
K=(n,(k_i)_{i\in Q}),
\]
where \(n\) specifies the carrier size and \(Q\) is a finite list of admitted queries with recorded values \(k_i\). For a labeled carrier \(A=[n]\), define
\[
\operatorname{Comp}_n(K,\Gamma)
=
\{S:\ S\models\Gamma\ \text{and}\ q_i(S)=k_i\text{ for every }i\in Q\}.
\]
Thus **all** compatible labeled structures are precisely the table assignments in this set. If carrier labels are not part of the representation, take the quotient by bijections preserving the admitted data. If \(K\) does not specify carrier size, the compatible finite structures are the union over all \(n\ge 1\) of these sets, modulo isomorphism.

For fixed finite carriers, this is a finite completion problem: enumerate all full tables, retain those satisfying \(\Gamma\) and the kernel equations. With unknown carrier size, the answer is instead an unbounded union of finite completion problems. A finite kernel alone does not bound the carrier size.

This is an exact characterization, not a claim that the missing entries are independent: the axioms \(\Gamma\) can constrain one another. Without the actual \(K\), signature, and \(\Gamma\), no more specific compatible-model list is determined.

### Reconstruction criterion

Let \(C=\operatorname{Comp}_n(K,\Gamma)\), and let \(t:C\to T\) be the target to reconstruct. An additional invariant \(j:C\to J\) suffices to reconstruct \(t\) **if and only if**
\[
\forall S,S'\in C,\qquad
j(S)=j(S')\ \Longrightarrow\ t(S)=t(S').
\tag{1}
\]
Equivalently, on \(C\), there is a lookup map \(g\) such that \(t=g\circ j\). For a finite \(C\), this map is constructible by enumerating the compatible tables and storing one target value for each value of \(j\).

**Proof.** If \(t=g\circ j\), equal \(j\)-values imply equal \(t\)-values. Conversely, if (1) holds, assign to each attained value \(j(S)\) the common value \(t(S)\); (1) makes this assignment well-defined. Extend it arbitrarily off the attained values. ∎

The coarsest target-sufficient invariant is the quotient of \(C\) by \(S\sim_t S'\) iff \(t(S)=t(S')\). For reconstruction of the whole structure up to isomorphism, use isomorphism classes as the target. Thus “necessary and sufficient information” is exact only relative to a specified target and a specified compatible-model fiber.

## 2. An explicit hierarchy

**ASSUMED structural signature.** Use a finite commutative monoid \((A,+,0)\), a finite commutative monoid \(B\), and an additive homomorphism \(\alpha:A\to B\). Also admit:
- a report table \(r:A\to R\), for finite \(R\);
- a binary multiplication table \(\mu:A\times A\to A\);
- a partial dynamics function \(d:A\rightharpoonup A\);
- a finite decoder universe \(U\), with explicit semantics \(\llbracket-\rrbracket:U\to Y^R\), and a model-specific admitted subset \(P\subseteq U\).

Here multiplication is an admitted binary operation; no distributivity or ring law is assumed unless included in \(\Gamma\). The extensional decoder expressibility is
\[
E(S)=\{\llbracket p\rrbracket:p\in P\}\subseteq Y^R.
\]
This definition records expressible functions, not program syntax or the number of programs expressing a function.

Define the target invariants
\[
\begin{aligned}
T_r(S)&=r,\\
T_+(S)&=\alpha[A]\subseteq B,\\
T_\times(S)&=\text{the full table }((a,b)\mapsto\mu(a,b)),\\
T_d(S)&=\operatorname{graph}(d),\\
T_E(S)&=E(S).
\end{aligned}
\]
The report target is the full realized report table. Its value set and output frequencies can be derived from this table. If the intended target is only the set \(r[A]\), that is a weaker target.

The nested IR levels are
\[
\begin{aligned}
I_0&=K,\\
I_1&=(K,T_r),\\
I_2&=(I_1,T_+),\\
I_3&=(I_2,T_\times),\\
I_4&=(I_3,T_d),\\
I_5&=(I_4,T_E).
\end{aligned}
\]
Each level reconstructs the components explicitly included in it. An invariant \(J\) can replace any component only if it satisfies (1) for that component on the compatible-model fiber. The additive image does not reconstruct \(\alpha\); the decoder function set does not reconstruct program syntax; and a table on an unlabeled carrier reconstructs at most up to isomorphism.

For a carrier of size \(n\), report alphabet size \(q\), and \(m\) distinct decoder functions, the unrestricted ambient table counts are \(q^n\) reports, \(n^{n^2}\) multiplication tables, \((n+1)^n\) partial functions, and \(2^m\) extensional decoder sets. Axioms and kernel equations can reduce these counts.

## 3. Strict separation

Take \(A=B=R=\{0,1\}\), with addition XOR, and let \(K\) record the labeled carrier and the full XOR table, but none of \(r,\alpha,\mu,d,E\). Use \(U=\{p_0,p_1\}\), where \(p_b\) denotes the constant function with value \(b\).

The following pairs are compatible with the same \(K\). In each row, every earlier target is equal, while the newly added target differs.

| Adjacent levels | Same earlier data | Difference at the new level |
|---|---|---|
| \(I_0,I_1\) | Same \(K\) | \(r_0(a)=0\) versus \(r_1(a)=a\) |
| \(I_1,I_2\) | Same constant-zero report | \(\alpha_0(a)=0\) versus \(\alpha_1(a)=a\); images \(\{0\}\) and \(\{0,1\}\) |
| \(I_2,I_3\) | Same report and same \(\alpha=\alpha_0\) | \(\mu_0(a,b)=0\) versus \(\mu_1(a,b)=a\land b\); they differ at \((1,1)\) |
| \(I_3,I_4\) | Same report, image, and multiplication | \(d_0\) nowhere defined versus \(d_1(0)=0\), \(d_1(1)\) undefined |
| \(I_4,I_5\) | Same preceding data | \(E_0=\varnothing\) versus \(E_1=\{\llbracket p_0\rrbracket\}\) |

Both \(\alpha\) maps are additive. The multiplication examples are also nonunital commutative semiring multiplications on the XOR monoid, if those extra laws are desired. In the stated signature, no such multiplication axiom is needed.

These are **strict separations**: equality at each lower level does not imply equality at the next. They also show why the claimed invariants are needed for these targets in this model class. The multiplication example is a two-element counterexample to literal reconstruction from \(K\); one element is minimal for varying a binary operation, since its binary table is unique.

More generally, the exact information forgotten at level \(I_i\) is the fiber relation
\[
S\equiv_i S'
\quad\Longleftrightarrow\quad
I_i(S)=I_i(S')
\]
on compatible structures. Observational equivalence does not assert literal reconstruction.

## 4. Lean 4 formalization

The following code defines a finite model, the nested IR levels, and witnesses separating each adjacent pair. It uses `Bool` as the two-element carrier and `Finset Bool` for decoder admission.

**UNVERIFIED:** This Lean 4 code has not been executed.

```lean
import Std

def xor2 : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => false

def alphaZero (_ : Bool) : Bool := false
def alphaId (x : Bool) : Bool := x

theorem homZero :
    ∀ x y, alphaZero (xor2 x y) =
      xor2 (alphaZero x) (alphaZero y) := by
  intro x y
  cases x <;> cases y <;> rfl

theorem homId :
    ∀ x y, alphaId (xor2 x y) =
      xor2 (alphaId x) (alphaId y) := by
  intro x y
  cases x <;> cases y <;> rfl

structure Candidate where
  report   : Bool → Bool
  alpha    : Bool → Bool
  alphaAdd : ∀ x y, alpha (xor2 x y) =
    xor2 (alpha x) (alpha y)
  mul      : Bool → Bool → Bool
  dyn      : Bool → Option Bool
  admitted : Finset Bool

def mkCandidate
    (r a : Bool → Bool)
    (ha : ∀ x y, a (xor2 x y) = xor2 (a x) (a y))
    (m : Bool → Bool → Bool)
    (d : Bool → Option Bool)
    (e : Finset Bool) : Candidate :=
  ⟨r, a, ha, m, d, e⟩

def mulZero (_ _ : Bool) : Bool := false
def mulAnd (x y : Bool) : Bool := x && y

def dynNone (_ : Bool) : Option Bool := none
def dynLoop : Bool → Option Bool
  | false => some false
  | true  => none

def reportConst : Bool → Bool := fun _ => false
def reportId : Bool → Bool := fun x => x
def noDecoders : Finset Bool := ∅
def oneDecoder : Finset Bool := Finset.singleton false

-- Same fixed K at every level: this first component is constant.
def L0 (_ : Candidate) : Unit := ()
def alphaImage (m : Candidate) : Finset Bool :=
  Finset.univ.image m.alpha
def L1 (m : Candidate) := (L0 m, m.report)
def L2 (m : Candidate) := (L1 m, alphaImage m)
def L3 (m : Candidate) := (L2 m, m.mul)
def L4 (m : Candidate) := (L3 m, m.dyn)
def L5 (m : Candidate) := (L4 m, m.admitted)

def sReport0 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone noDecoders
def sReport1 :=
  mkCandidate reportId alphaZero homZero mulZero dynNone noDecoders

def sImage0 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone noDecoders
def sImage1 :=
  mkCandidate reportConst alphaId homId mulZero dynNone noDecoders

def sMul0 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone noDecoders
def sMul1 :=
  mkCandidate reportConst alphaZero homZero mulAnd dynNone noDecoders

def sDyn0 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone noDecoders
def sDyn1 :=
  mkCandidate reportConst alphaZero homZero mulZero dynLoop noDecoders

def sDec0 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone noDecoders
def sDec1 :=
  mkCandidate reportConst alphaZero homZero mulZero dynNone oneDecoder

-- Each theorem gives equality of the preceding IR level and
-- a concrete difference at the newly added component.

theorem separate_01 :
    L0 sReport0 = L0 sReport1 ∧
    sReport0.report false ≠ sReport1.report false := by
  constructor
  · rfl
  · decide

theorem separate_12 :
    L1 sImage0 = L1 sImage1 ∧
    alphaImage sImage0 ≠ alphaImage sImage1 := by
  constructor
  · rfl
  · decide

theorem separate_23 :
    L2 sMul0 = L2 sMul1 ∧
    sMul0.mul true true ≠ sMul1.mul true true := by
  constructor
  · rfl
  · decide

theorem separate_34 :
    L3 sDyn0 = L3 sDyn1 ∧
    sDyn0.dyn false ≠ sDyn1.dyn false := by
  constructor
  · rfl
  · decide

theorem separate_45 :
    L4 sDec0 = L4 sDec1 ∧
    sDec0.admitted ≠ sDec1.admitted := by
  constructor
  · rfl
  · decide
```

## 5. What this permits below Lean

A finite IR can store the listed tables and invariants directly, or store a finite set of compatible table completions. For fixed carrier sizes and explicit finite axioms, it can support exhaustive compatibility checks, exact inverse fibers, and proofs that a requested reconstruction is impossible from a given level.

It cannot recover a table entry merely because compatible models agree on the admitted observations. If the IR stores only \(I_i\), the exact remaining uncertainty is the set of compatible structures in that \(I_i\)-fiber. Literal reconstruction requires that the fiber contain one structure (or one isomorphism class, if labels are intentionally forgotten).

### Receipt

- Response ID: resp-a3a13e28bc3a
- Status: completed
- Duration: 133.1s
- Usage: ResponseUsage(input_tokens=359, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=21431, output_tokens_details=OutputTokensDetails(reasoning_tokens=18120, orchestration_output_tokens=0), total_tokens=21790)


## Prompt 4. Universal finite obstruction certificates

- Model: `fugu-max-v1.0`
- Input characters: 1404

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted. 

**Target:** Unify obstruction representation across the existing normal forms.

Consider five failures:

- Fiber collision.
- Failure of additive image membership.
- Failure of positive semiring generation.
- Failure of transition descent.
- Failure of admitted decoder construction.

Determine whether these admit a common finite certificate calculus with independently replayable positive and negative witnesses.

Find the weakest common certificate language.

Prove where such unification fails if a universal certificate system is impossible.

### Response

## Scope and result

The five phrases do not specify carriers, representations, or what counts as an “admitted” decoder. The answer therefore depends on those choices. I fix explicit meanings below.

**REFUTED:** There is no uniform, finite, independently replayable certificate calculus that is sound and complete for both truth values of all five failures over arbitrary computably presented structures. Failure of additive image membership alone rules this out.

**PROVED:** If the carriers and admitted decoder candidates are finite and given by exact tables, all five predicates have a common finite certificate format. Its checker can recompute the answer by exhaustive finite search.

**Qualification on “weakest”:** There is no representation-independent weakest syntax for certificates. Operationally, however, the exact boundary is decidability: a predicate has sound and complete finite certificates for both answers with a decidable checker if and only if the predicate is decidable. A single tagged format can combine any finite collection of such predicates.

## Definitions and structural assumptions

For each instance, the carrier, operations, and any decoder candidates are part of the input. No implicit observer or ambient operation is used.

Let the five failure predicates be:

1. **Fiber collision.** Given \(f:X\to Y\),
   \[
   \operatorname{Coll}(f)\;:\Longleftrightarrow\;
   \exists x,y\in X,\quad x\ne y\ \land\ f(x)=f(y).
   \]

2. **Additive image failure.** Given abelian groups \(G,H\), a homomorphism \(A:G\to H\), and \(b\in H\),
   \[
   \operatorname{Out}(A,b)\;:\Longleftrightarrow\;
   b\notin\{A(g):g\in G\}.
   \]

3. **Positive semiring generation failure.** Given a unital semiring \(S\), a finite list \(K\subseteq S\), and \(b\in S\), let \(\langle K\rangle_{+}\) be the least subset of \(S\) containing \(0,1,K\) and closed under \(+\) and \(\cdot\). Define
   \[
   \operatorname{NotGen}(S,K,b)\;:\Longleftrightarrow\;
   b\notin\langle K\rangle_{+}.
   \]

4. **Transition descent failure.** Given \(X\), a relation \(R\subseteq X\times X\), and \(T:X\to X\),
   \[
   \operatorname{NoDesc}(R,T)\;:\Longleftrightarrow\;
   \exists x,y\in X,\quad xRy\ \land\ \neg(Tx\,R\,Ty).
   \]
   Requiring \(R\) to be an equivalence relation is optional for this definition.

5. **Admitted decoder construction failure.** Given \(e:X\to Y\), \(q:X\to O\), and an explicitly supplied candidate set \(D\subseteq(Y\to O)\), define
   \[
   \operatorname{NoDec}(e,q,D)\;:\Longleftrightarrow\;
   \forall d\in D,\ \exists x\in X,\quad d(e(x))\ne q(x).
   \]
   Thus “admitted” means “in the supplied set \(D\),” not an unspecified global class of functions.

For the finite result, assume:

- each carrier is supplied with an exhaustive finite enumeration;
- each operation, relation, and function is supplied by an exact table;
- \(D\) is a finite, explicitly enumerated set;
- semiring arithmetic is exact.

These are structural assumptions, not consequences of the definitions.

## Finite common-certificate theorem

**Theorem (PROVED).** Under the finite assumptions above, each of the five failure predicates has sound and complete, independently replayable finite certificates for both answers. They can all use one tagged certificate format.

A certificate contains a task tag, a claimed answer, and a finite replay trace. The checker verifies the trace against the input tables. For finite instances, the trace can simply record the exhaustive search or closure computation; the checker can also recompute it directly.

Examples of the underlying witnesses are:

- \(\operatorname{Coll}\): a pair \(x,y\); its negation is certified by checking every pair.
- \(\operatorname{Out}\): a list of every \(g\in G\) with \(A(g)\ne b\); its negation is witnessed by one \(g\) with \(A(g)=b\).
- \(\operatorname{NotGen}\): a finite closure computation establishing the generated subset and showing \(b\) is absent; its negation is a finite expression for \(b\) in \(K\).
- \(\operatorname{NoDesc}\): a violating pair; its negation is certified by checking every related pair.
- \(\operatorname{NoDec}\): one counterexample \(x\) for each \(d\in D\); its negation is a candidate \(d\) together with checks for every \(x\in X\).

**Proof.** All relevant quantifiers range over finite enumerations. The image is obtained by evaluating \(A\) on every element of \(G\). The generated semiring subset is obtained by repeatedly adjoining sums and products until a fixed point is reached; termination follows because the carrier is finite and the subsets increase. All other checks are finite table lookups and exhaustive loops. A replay checker verifies the claimed answer by repeating these finite computations. ∎

This theorem provides a uniform *format*, not a uniquely weakest syntax. For finite tables, a checker can perform the whole decision itself, so minimizing certificate length does not identify a canonical “weakest” language.

## Why no such system exists in general

Use the following exact effective setting. Let \(F_E\) denote the free abelian group on a countable basis \(E\), whose elements are finite-support integer vectors. Fix an effective enumeration of Turing machines. Write \(H(e,t)\) when machine \(e\) halts within \(t\) steps.

Define an additive homomorphism
\[
\phi:F_{\mathbb N\times\mathbb N}\longrightarrow F_{\mathbb N}
\]
on basis elements by
\[
\phi(u_{e,t})=
\begin{cases}
v_e,&H(e,t),\\
0,&\neg H(e,t).
\end{cases}
\]
This is computable: for each basis element, the defining bounded simulation takes finitely many steps. Extend it linearly to finite-support vectors. For each \(e\),
\[
v_e\in\operatorname{Im}(\phi)
\quad\Longleftrightarrow\quad
\exists t\,H(e,t)
\quad\Longleftrightarrow\quad
\text{machine }e\text{ halts}.
\]
The forward implication holds because if machine \(e\) never halts, every domain basis vector maps to either \(0\) or a basis vector \(v_j\) with \(j\ne e\), so no finite linear combination maps to \(v_e\). The reverse implication follows from the basis vector \(u_{e,t}\) for any halting time \(t\).

**Theorem (PROVED, for effective presentations).** No sound and complete two-sided finite certificate system with a decidable replay checker exists uniformly for arbitrary computable additive maps and targets.

**Proof.** Apply such a system to the fixed map \(\phi\) and target \(v_e\). A certificate for image membership gives one answer; a certificate for image failure gives the other. Enumerate all finite strings and run the decidable checker on them. Soundness prevents accepting the wrong answer, and completeness ensures that some certificate for the correct answer is eventually found. This decides whether machine \(e\) halts, contradicting undecidability of the halting problem. ∎

Consequently, no common system for the five failures over this broad class can exist: additive image failure is already one of its required tasks. In particular, a finite counterexample is not generally available for the assertion \(b\notin\operatorname{Im}(A)\). The same obstruction can arise in an unbounded decoder class; the finite decoder result above relies on the explicit finiteness assumption on \(D\).

## Exact boundary for a common language

For a fixed effective class of inputs, define a two-sided certificate system to have:

- finite strings as certificates;
- a total, decidable replay checker;
- soundness for both labels;
- completeness: every true answer has a certificate with its label.

**Characterization (PROVED).** Such a system exists for a predicate exactly when the predicate is decidable.

The forward direction is dovetailing over all finite certificates, as in the halting reduction. For the reverse direction, run a total decision algorithm and include its finite execution trace and answer; a checker replays the trace. For a finite family of predicates, tag the task and use the corresponding checker.

Thus the weakest common *computational requirement* is uniform decidability, not a particular proof syntax. The finite-table assumptions ensure it; arbitrary computable additive maps do not. **No additional conjecture is asserted.**

## Constructive Lean 4 core

The following formalizes the common finite existential-certificate pattern over an explicitly enumerated list. It uses only basic Lean types and `List`. It does not formalize the halting reduction or the five table encodings.

```lean
universe u

structure PosCert {α : Type u} (xs : List α) (p : α → Bool) where
  witness : α
  in_domain : witness ∈ xs
  accepted : p witness = true

structure NegCert {α : Type u} (xs : List α) (p : α → Bool) where
  reject : ∀ x, x ∈ xs → p x = false

theorem posCert_iff {α : Type u}
    (xs : List α) (p : α → Bool) :
    Nonempty (PosCert xs p) ↔
      ∃ x, x ∈ xs ∧ p x = true := by
  constructor
  · intro h
    rcases h with ⟨c⟩
    exact ⟨c.witness, c.in_domain, c.accepted⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨⟨x, hx, hp⟩⟩

theorem negCert_iff {α : Type u}
    (xs : List α) (p : α → Bool) :
    Nonempty (NegCert xs p) ↔
      ∀ x, x ∈ xs → p x = false := by
  constructor
  · rintro ⟨c⟩ x hx
    exact c.reject x hx
  · intro h
    exact ⟨⟨h⟩⟩
```

**Lean status: UNVERIFIED.** The code gives kernel-checkable positive and negative certificates for a finite enumerated search predicate; the application to each of the five cases additionally requires the stated finite tables and encodings.

## What this enables below Lean

An intermediate representation can use one tagged obstruction node with a replay rule rather than five unrelated proof formats. Under the finite assumptions, the node can carry a local witness or an exhaustive finite trace, and a small checker can replay it without trusting the producer. Outside those assumptions, the representation must retain an explicit decidability/termination argument or accept that some negative claims—already additive non-membership in the example above—cannot have a sound, complete finite replay calculus.

### Receipt

- Response ID: resp-52ab20a54d43
- Status: completed
- Duration: 61.0s
- Usage: ResponseUsage(input_tokens=352, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=9253, output_tokens_details=OutputTokensDetails(reasoning_tokens=6746, orchestration_output_tokens=0), total_tokens=9605)


## Prompt 5. The minimal extension of unary lift-and-forget

- Model: `fugu-max-v1.0`
- Input characters: 1433

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Discover the next genuinely necessary operation below Mark.

Consider the free unary algebra generated by L and F subject only to:

\[
FL=1.
\]

Unary terms cannot combine two independent inputs.

Investigate the weakest extension permitting witnessed binary interaction without assuming an ambient product type, global equality, or completed carrier.

Is a partial binary cut sufficient?

Which additional equations force pairing, associativity, exchange, or composition?

Construct finite independence models showing which laws cannot be derived from the others.

### Response

## Result

**PROVED.** For a result-bearing binary interaction, the weakest useful extension is a *partial cut relation*
\[
C(a,b;c),
\]
read “cutting \(a\) with \(b\) has the witnessed result \(c\).” It is a ternary relation on an explicitly admitted carrier \(A\), not a total operation \(A\times A\to A\). A proof of \(C(a,b;c)\) is the witness. No result is assumed to exist for an arbitrary pair, and no new result token is silently added to the carrier.

This is sufficient for a witnessed binary interaction. It does **not** by itself imply totality, recoverable pairing, associativity, exchange, or compatibility with unary contexts. There is no unique “weakest extension” without specifying which of those properties is wanted.

If “interaction” need not have a result, an even weaker binary relation \(I(a,b)\) suffices. The ternary cut is minimal relative to requiring the result \(c\) to be part of the witness.

## Unary baseline

Interpret \(FL=1\) as \(F\circ L=\mathrm{id}\). A unary term in a variable \(x\) is a word in \(L,F\) applied to \(x\). Rewriting
\[
FL\longrightarrow \varepsilon
\]
terminates, and the rewrite has no overlaps. Its normal forms are
\[
L^iF^j x\qquad (i,j\in\mathbb N).
\]
Thus unary terms preserve one input branch: there is no term that combines independent inputs \(x\) and \(y\). Adding more equations among \(L,F\) cannot create such a term; a binary interaction requires an added relation or operation.

The equation \(FL=1\) does not imply \(LF=1\). For example, on \(\mathbb N\), let \(L(n)=n+1\), \(F(0)=0\), and \(F(n+1)=n\). Then \(F(L(n))=n\), but \(L(F(0))=1\ne0\).

## What “pairing” would require

There are two different properties that should not be conflated.

1. **Total cut:** every pair has some cut result:
   \[
   T:\quad \forall a\,b,\ \exists c,\ C(a,b;c).
   \]
   This is an existence axiom, not an equation.

2. **Recoverable pairing through \(L,F\):**
   \[
   P:\quad \forall a\,b,\ \exists z,\ Lz=a\ \land\ Fz=b.
   \]
   This says \(L,F\) are projections from a paired result.

**PROVED obstruction.** Under \(FL=1\), \(P\) forces the carrier to be subsingleton. Indeed, if \(Lz=a\), then
\[
z=F(Lz)=Fa.
\]
So a result whose \(L\)-projection is \(a\) is forced to be \(Fa\); its \(F\)-projection cannot independently encode arbitrary \(b\). The bound is sharp: a singleton carrier satisfies both \(FL=1\) and \(P\).

Consequently, to add pairing, use a distinct constructor and projections, for example
\[
\operatorname{pair}(a,b),\quad \pi_1,\quad \pi_2,
\]
with equations \(\pi_1(\operatorname{pair}(a,b))=a\) and \(\pi_2(\operatorname{pair}(a,b))=b\). Reusing \(L,F\) as those projections is impossible on a nontrivial carrier. Also, a total recoverable pairing on a finite carrier of size \(n\) induces an injection \(A^2\to A\), requiring \(n^2\le n\); hence a finite carrier supporting it has at most one element.

## Exact cut laws

For a possibly nondeterministic partial cut relation \(C\), define:

\[
\begin{aligned}
T(C) &:\quad \forall a\,b,\ \exists c,\ C(a,b;c),\\
X(C) &:\quad \forall a\,b\,z,\ C(a,b;z)\leftrightarrow C(b,a;z),\\
A(C) &:\quad \forall a\,b\,c\,z,\ 
  \bigl(\exists u,\ C(a,b;u)\land C(u,c;z)\bigr)\\
&\hspace{42mm}\leftrightarrow
  \bigl(\exists v,\ C(b,c;v)\land C(a,v;z)\bigr).
\end{aligned}
\]

The associativity formulation compares both bracketings at the *same witnessed output* \(z\); it does not posit a global observation operation on outputs.

“Composition” has no unique extra equation in the given signature. One precise, useful interpretation is closure under the admitted unary context \(L\):
\[
K_L(C):\quad C(a,b;c)\ \Longrightarrow\ C(La,Lb;Lc).
\]
It says a cut witness can be transported through \(L\). A separate \(K_F\) can be stipulated for \(F\). Neither follows from \(FL=1\). If “composition” instead means sequentially gluing cuts, \(A(C)\) is the corresponding reassociation law.

## Finite independence models

The following models all use the two-element carrier \(\{0,1\}\), with \(C\) the graph of a total binary operation unless noted. In the table, \(T,A,X,K_L\) refer to the definitions above.

| Model | \(T\) | \(A\) | \(X\) | \(K_L\) |
|---|---:|---:|---:|---:|
| Nowhere-defined cut; \(L=F=\mathrm{id}\) | false | true | true | true |
| \(a\star b=a\); \(L=F=\mathrm{id}\) | true | true | false | true |
| \(a\star b=\neg(a\lor b)\); \(L=F=\mathrm{id}\) | true | false | true | true |
| \(a\star b=a\land\neg b\); \(L=F=\mathrm{id}\) | true | false | false | true |
| Constant operation \(a\star b=0\); \(L=F=\neg\) | true | true | true | false |

The first row has no witnesses, so \(A,X,K_L\) hold vacuously. For the third row, exchange holds, but
\[
(0\star0)\star1=0\ne1=0\star(0\star1).
\]
For the fourth row, exchange fails since \(1\star0=1\ne0=0\star1\), and associativity fails since
\[
(1\star0)\star1=0\ne1=1\star(0\star1).
\]
In the last row, \(FL=1\) holds because \(\neg\neg x=x\); the cut is total, associative, and exchange-invariant, but \(K_L\) fails at \(a=b=c=0\).

These models show that each of \(T,A,X,K_L\) is independent of the other three. They also show why a cut relation alone does not entail any of these laws.

## Lean 4 formalization

The following is **UNVERIFIED**; it is constructive and uses `Std`. It formalizes the partial relation, the pairing obstruction, the laws, and small countermodels.

```lean
import Std

structure UnaryCut (α : Type) where
  L   : α → α
  F   : α → α
  cut : α → α → α → Prop
  FL  : ∀ x, F (L x) = x

def Pairable {α : Type} (M : UnaryCut α) : Prop :=
  ∀ a b, ∃ z, M.L z = a ∧ M.F z = b

theorem pairable_subsingleton {α : Type} (M : UnaryCut α)
    (h : Pairable M) : Subsingleton α := by
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, hLu, hFu⟩ := h x x
  obtain ⟨v, hLv, hFv⟩ := h x y
  have hu : u = M.F x := by
    calc
      u = M.F (M.L u) := (M.FL u).symm
      _ = M.F x := congrArg M.F hLu
  have hv : v = M.F x := by
    calc
      v = M.F (M.L v) := (M.FL v).symm
      _ = M.F x := congrArg M.F hLv
  calc
    x = M.F u := hFu.symm
    _ = M.F (M.F x) := congrArg M.F hu
    _ = M.F v := (congrArg M.F hv).symm
    _ = y := hFv

def TotalCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b, ∃ z, C a b z

def ExchangeCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b z, C a b z ↔ C b a z

def AssocCut {α : Type} (C : α → α → α → Prop) : Prop :=
  ∀ a b c z,
    (∃ u, C a b u ∧ C u c z) ↔
    (∃ v, C b c v ∧ C a v z)

def ContextL {α : Type} (M : UnaryCut α) : Prop :=
  ∀ a b c, M.cut a b c →
    M.cut (M.L a) (M.L b) (M.L c)

def nowhere {α : Type} (_a _b _c : α) : Prop := False

example : ExchangeCut (@nowhere Bool) := by
  intro a b z
  simp [nowhere]

example : AssocCut (@nowhere Bool) := by
  intro a b c z
  simp [nowhere]

example : ¬ TotalCut (@nowhere Bool) := by
  intro h
  obtain ⟨z, hz⟩ := h false false
  exact hz

def leftOp (a b : Bool) : Bool := a
def norOp (a b : Bool) : Bool := !(a || b)
def andNotOp (a b : Bool) : Bool := a && !b

def Associative (op : Bool → Bool → Bool) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

def Exchange (op : Bool → Bool → Bool) : Prop :=
  ∀ a b, op a b = op b a

theorem left_assoc : Associative leftOp := by
  intro a b c
  rfl

theorem left_not_exchange : ¬ Exchange leftOp := by
  intro h
  have h' := h false true
  change false = true at h'
  cases h'

theorem nor_exchange : Exchange norOp := by
  intro a b
  cases a <;> cases b <;> rfl

theorem nor_not_assoc : ¬ Associative norOp := by
  intro h
  have h' := h false false true
  change false = true at h'
  cases h'

theorem andNot_not_exchange : ¬ Exchange andNotOp := by
  intro h
  have h' := h true false
  change true = false at h'
  cases h'

theorem andNot_not_assoc : ¬ Associative andNotOp := by
  intro h
  have h' := h true false true
  change false = true at h'
  cases h'

def flipBad : UnaryCut Bool where
  L := fun x => !x
  F := fun x => !x
  cut := fun _ _ z => z = false
  FL := by
    intro x
    cases x <;> rfl

theorem flipBad_total : TotalCut flipBad.cut := by
  intro a b
  exact ⟨false, rfl⟩

theorem flipBad_not_context : ¬ ContextL flipBad := by
  intro h
  have h' := h false false false rfl
  change true = false at h'
  cases h'
```

## Structural assumptions and status

- **ASSUMED:** a carrier \(A\), unary maps \(L,F:A\to A\), and the law \(F(Lx)=x\).
- **ASSUMED:** the cut relation \(C\), when discussing a model of witnessed interaction. No totality or closure of the carrier is presumed.
- **PROVED:** unary normal forms have only one variable branch; a cut relation supplies a result-bearing binary witness; recoverable pairing through \(L,F\) forces a subsingleton carrier.
- **REFUTED:** deriving totality, associativity, exchange, or unary-context composition from the cut relation and \(FL=1\) alone. The finite models above are counterexamples.
- **CONJECTURE:** none.

In an intermediate representation below a total binary operation, the cut relation can record a witnessed interaction among already admitted tokens without requiring a product type, a completed carrier, or an operation defined on every pair. Adding totality, determinism, pairing projections, reassociation, exchange, or context closure should be a separate explicit design choice.

### Receipt

- Response ID: resp-e1ef6a8d6ada
- Status: completed
- Duration: 151.8s
- Usage: ResponseUsage(input_tokens=362, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=24978, output_tokens_details=OutputTokensDetails(reasoning_tokens=21992, orchestration_output_tokens=0), total_tokens=25340)


## Prompt 6. Canonical residuals of forgetting

- Model: `fugu-max-v1.0`
- Input characters: 1423

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Make loss itself mathematical.

Given a forgetful map \(F:X\to Y\), seek a residual representation \(R\) such that the original distinctions can be recovered from the report and residual.

Investigate when a decomposition of the form

\[
x\mapsto(F(x),R(x))
\]

is injective, minimal and canonical.

Determine whether residuals compose under successive forgetting operations.

Can the residual of \(GF\) be reconstructed from the residuals of F and G?

Prove the strongest composition theorem and identify the obstruction to canonical residual selection.

### Response

## Definitions

Let \(X,Y,Z\) be sets and let \(F:X\to Y\) be a total function. Define the loss relation of \(F\) by
\[
x\sim_F x' \quad\Longleftrightarrow\quad F(x)=F(x').
\]
Thus \(\sim_F\) records exactly which distinctions the report \(F(x)\) forgets.

A map \(R:X\to A\) is a **residual for \(F\)** if it separates every pair that \(F\) identifies:
\[
F(x)=F(x')\ \land\ R(x)=R(x')\quad\Longrightarrow\quad x=x'.
\]
Equivalently, \(x\mapsto(F(x),R(x))\) is injective. Residual values need not distinguish points in different \(F\)-fibers: the report already does that.

Two residuals \(R,S\) for the same \(F\) have the same equality behavior *within each fiber*: whenever \(F(x)=F(x')\),
\[
R(x)=R(x')\quad\Longleftrightarrow\quad x=x'
\quad\Longleftrightarrow\quad S(x)=S(x').
\]
Their values, however, need not be interchangeable without the report.

## PROVED: exact composition theorem

Let \(F:X\to Y\) and \(G:Y\to W\). Suppose \(R_F:X\to A\) is a residual for \(F\), and \(R_G:Y\to B\) is a residual for \(G\). Define
\[
R_{GF}(x)=\bigl(R_G(F(x)),R_F(x)\bigr)\in B\times A.
\]
Then \(R_{GF}\) is a residual for \(G\circ F\). In fact,
\[
\bigl(G(F(x))=G(F(x'))\ \land\ R_{GF}(x)=R_{GF}(x')\bigr)
\quad\Longleftrightarrow\quad x=x'.
\]

**Proof.** Suppose the two reports and the two residual pairs are equal. The first component of residual-pair equality gives
\(R_G(F(x))=R_G(F(x'))\). Together with \(G(F(x))=G(F(x'))\), the residual property of \(R_G\) gives \(F(x)=F(x')\). The second component gives \(R_F(x)=R_F(x')\), so the residual property of \(R_F\) gives \(x=x'\). The reverse implication follows by substitution. ∎

This construction is exact as an information-preservation result, but its label set \(B\times A\) need not be minimal.

### A sharper finite-set composition law

For finite \(X,Y\), define the fiber capacity
\[
c_F(y)=|F^{-1}(y)|,\qquad
m(F)=\max_{y\in F(X)}c_F(y),
\]
with \(m(F)=0\) if \(X=\varnothing\). Then:

1. The smallest possible cardinality of a residual alphabet for \(F\) is exactly \(m(F)\).
2. For finite \(X,Y,W\),
   \[
   c_{GF}(w)=\sum_{\substack{y\in Y\\G(y)=w}}c_F(y),
   \qquad
   m(GF)=\max_{w\in (GF)(X)}
              \sum_{\substack{y\in Y\\G(y)=w}}c_F(y).
   \]

For the first claim, any residual restricts to an injection on each fiber, so its alphabet must have at least \(m(F)\) elements. Conversely, each finite fiber can be injected into an alphabet of size \(m(F)\); choosing such injections for the finitely many nonempty fibers gives a residual. For the second claim, \((GF)^{-1}(w)\) is the disjoint union of the fibers \(F^{-1}(y)\) for \(G(y)=w\), which gives the sum formula.

This shows why composing *minimal alphabet sizes* is not generally multiplication. For example, let \(G\) have fibers of sizes \(2\) and \(1\), and let the corresponding \(F\)-fibers have sizes \(1,1\) and \(2\). Then \(m(F)=m(G)=2\), while \(m(GF)=2\), not \(4\).

## What can and cannot be reconstructed

The pair \(R_{GF}\) above is always a valid residual for \(GF\). Moreover, the full map
\[
x\longmapsto\bigl(G(F(x)),R_G(F(x)),R_F(x)\bigr)
\]
is injective. Consequently, any particular residual \(S\) for \(GF\) is uniquely a function of these three reported values **on their image**. This is ordinary factorization through an injective map; it requires no choice.

**REFUTED:** the residual pair alone need not determine every particular residual \(S\) globally, without the report. Take \(X=Y=W=\{0,1\}\), with \(F=G=\mathrm{id}\), and take \(R_F,R_G\) both constant. These are residuals because identity reports have singleton fibers. Their composite residual is constant. But \(S=\mathrm{id}_X\) is also a residual for \(GF=\mathrm{id}_X\) and is not a function of that constant pair. The report \(GF(x)\) supplies the missing distinction.

## Canonical selection obstruction

There is a canonical residual that retains the original point together with its fiber membership; it is injective but is usually far from minimal. Minimal residuals instead require labels within each fiber.

Here is a precise obstruction to selecting such labels canonically. Call a residual \(R:X\to A\) **invariant under report-preserving symmetries** if
\[
F\circ\sigma=F\quad\Longrightarrow\quad R\circ\sigma=R
\]
for every bijection \(\sigma:X\to X\), with \(A\) given no nontrivial relabeling action. Let \(X=\{0,1\}\) and let \(F\) be constant. The transposition preserves \(F\), so invariance forces \(R(0)=R(1)\), contradicting the residual condition. Yet a minimal residual into a two-element alphabet exists. Thus the minimal labeling exists, but cannot be invariant under all report-preserving symmetries with fixed, unacted-on labels.

This obstruction depends on the stated meaning of “canonical.” If labels are allowed to transform under symmetries, or if an ordering or other structure on each fiber is supplied, the obstruction can disappear.

## Constructive Lean 4 core

The following formalizes the injectivity criterion and the composition theorem. It uses only ordinary types, functions, products, and equality. **UNVERIFIED:** this code has not been run in Lean.

```lean
import Std

universe u v w a b

def IsInjectiveMap {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∀ ⦃x x' : α⦄, f x = f x' → x = x'

def FiberSeparates
    {X : Type u} {Y : Type v} {A : Type w}
    (F : X → Y) (R : X → A) : Prop :=
  ∀ ⦃x x' : X⦄, F x = F x' → R x = R x' → x = x'

def reportPair
    {X : Type u} {Y : Type v} {A : Type w}
    (F : X → Y) (R : X → A) : X → Y × A :=
  fun x => (F x, R x)

theorem reportPair_injective_iff
    {X : Type u} {Y : Type v} {A : Type w}
    (F : X → Y) (R : X → A) :
    IsInjectiveMap (reportPair F R) ↔ FiberSeparates F R := by
  constructor
  · intro hinj x x' hF hR
    apply hinj
    exact Prod.ext hF hR
  · intro hsep x x' hpair
    exact hsep hpair.1 hpair.2

def compositeResidual
    {X : Type u} {Y : Type v} {W : Type w}
    {A : Type a} {B : Type b}
    (F : X → Y) (RG : Y → B) (RF : X → A) : X → B × A :=
  fun x => (RG (F x), RF x)

theorem composite_residual_separates
    {X : Type u} {Y : Type v} {W : Type w}
    {A : Type a} {B : Type b}
    (F : X → Y) (G : Y → W) (RF : X → A) (RG : Y → B)
    (hF : FiberSeparates F RF)
    (hG : FiberSeparates G RG) :
    FiberSeparates (fun x => G (F x)) (compositeResidual F RG RF) := by
  intro x x' hGF hR
  have hFx : F x = F x' := hG hGF hR.1
  exact hF hFx hR.2
```

## Assumptions and intermediate representation

**ASSUMED:** The general setup admits the maps \(F,G\) and their codomains explicitly; no global observer or implicit context is used. The composition theorem needs no finiteness, choice, or order. The finite minimal-alphabet result assumes finite sets. For arbitrary infinite cardinalities, obtaining a common alphabet of size \(\sup_y |F^{-1}(y)|\) with simultaneously chosen fiber injections is valid under the axiom of choice.

An intermediate representation below Lean can store a report map \(F\), a residual map \(R\), and the proof obligation `FiberSeparates F R`. Sequential forgetting can then emit the pair residual \((R_G\circ F,R_F)\), with the composition proof as a local certificate. The report remains explicit, so equal residual labels across different report fibers are harmless. No **CONJECTURE** is needed for these results.

### Receipt

- Response ID: resp-f619fdce42f6
- Status: completed
- Duration: 64.1s
- Usage: ResponseUsage(input_tokens=380, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=10372, output_tokens_details=OutputTokensDetails(reasoning_tokens=8124, orchestration_output_tokens=0), total_tokens=10752)


## Prompt 7. Normal forms of normal forms

- Model: `fugu-max-v1.0`
- Input characters: 1544

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Compress the existing NF inventory mathematically.

Let each normal form be represented by a canonicalization operation together with its preserved observations, reconstruction contract and loss relation.

Construct a mathematical classification of normal forms under:

- Composition.
- Refinement.
- Mutual factorization.
- Commutation.
- Idempotence.
- Preservation of operations.

Determine whether two noncommuting normalizers admit a least common refinement.

Under what hypotheses does alternating normalization terminate?

Find finite counterexamples.

The objective is to reduce many named normal forms to a small number of genuinely distinct mathematical mechanisms.

### Response

## Definitions and scope

Let \(X\) be an explicitly admitted carrier. A **normalizer** is a map \(N:X\to X\) satisfying
\[
N(Nx)=N(x)\qquad(x\in X).
\]
Thus \(N\) is a retraction onto its fixed-point set.

Admit a family of observations \(O_i:X\to Y_i\). The normalizer **preserves** these observations if
\[
O_i(Nx)=O_i(x)\qquad\text{for every }i,x.
\]
Define its **loss relation** by
\[
x\sim_N y\quad\Longleftrightarrow\quad N(x)=N(y).
\]
A reconstruction contract may specify a decoder \(D:N(X)\to X\) and an admitted equivalence \(\approx\), requiring \(D(Nx)\approx x\). Exact reconstruction is the special case \(\approx\) equal to equality.

For normalizers \(A,B\), write
\[
A\preceq B
\quad\Longleftrightarrow\quad
A=h\circ B\text{ for some }h:X\to X.
\]
Thus \(B\) is at least as refined as \(A\). A common refinement \(R\) of \(P,Q\) satisfies \(P\preceq R\) and \(Q\preceq R\); it is **least** if \(R\preceq S\) for every common refinement \(S\).

An operation-preservation requirement must also be explicit: for an admitted algebraic signature on \(X\), a normalizer preserves the operations when it is an endomorphism of that algebra.

## Classification theorem

**PROVED.** For idempotent maps \(A,B:X\to X\),
\[
A\preceq B\quad\Longleftrightarrow\quad \sim_B\ \subseteq\ \sim_A.
\]
Consequently,
\[
A\preceq B\text{ and }B\preceq A
\quad\Longleftrightarrow\quad
\sim_A=\sim_B.
\]

So mutual factorization classifies normalizers by their loss partitions, not by their chosen representatives. Different normalizers can have the same loss relation while returning different canonical representatives.

For an observation \(O:X\to Y\),
\[
O(Nx)=O(x)\text{ for every }x
\quad\Longleftrightarrow\quad
\bigl(Nx=Ny\Rightarrow O(x)=O(y)\bigr).
\]
Thus the observations preserved by \(N\) are precisely those that are constant on its loss classes.

If \(D(Nx)=x\) exactly and \(N\) is idempotent, then \(N\) must be the identity. Indeed, applying the decoder contract to \(x\) and \(Nx\), and using \(N(Nx)=Nx\), gives \(x=Nx\). Exact full-state reconstruction is therefore incompatible with nontrivial loss.

**PROVED.** If \(P,Q\) commute and are idempotent, then \(P\circ Q\) is idempotent. If they both preserve an admitted observation family or are endomorphisms of an admitted algebra, their composition preserves it as well. Commutation is sufficient for idempotence of the composite, but not necessary; and without commutation, the composite need not be idempotent.

These statements compress a normalizer into three pieces of data: its loss partition, its choice of representatives for that partition, and any extra contracts—observations, reconstruction, or operations—that constrain those representatives.

## Least common refinement

Put
\[
\theta=\sim_P\cap\sim_Q.
\]
This is the joint loss relation: \(x\mathrel\theta y\) exactly when \(Px=Py\) and \(Qx=Qy\).

**PROVED, unrestricted finite carrier.** If \(X\) is finite and admits an enumeration, \(P,Q\) always have a least common refinement among all idempotent maps \(X\to X\), whether or not they commute.

Choose one representative from each \(\theta\)-class and map every element to its class representative. Call the resulting map \(R\). Then \(R\) is idempotent and \(\sim_R=\theta\). Every common refinement \(S\) has \(\sim_S\subseteq\theta\), so \(R\preceq S\). The enumeration is an explicit structural assumption used to choose representatives; no external observer is involved.

**PROVED, algebra-preserving case.** Suppose \(P,Q\) are endomorphisms of an explicitly admitted algebra. Their kernels are congruences, so \(\theta\) is a congruence and the quotient \(X/\theta\) is defined. An operation-preserving idempotent \(R:X\to X\) with \(\sim_R=\theta\) exists exactly when the quotient map
\[
\pi:X\to X/\theta
\]
has an operation-preserving section \(s:X/\theta\to X\) with \(\pi s=\mathrm{id}\). In that case \(R=s\pi\) is the least operation-preserving common refinement. A set-theoretic representative selection need not be an algebra endomorphism.

This split-quotient condition is the exact obstruction to realizing the joint loss partition as an operation-preserving normalizer. If it fails, that rules out a least refinement **with exactly** the joint loss relation; it does not alone rule out a different least refinement in a restricted class.

**Finite operation-preservation counterexample to exact realization.** Let \(X\) be the disjoint union of directed cycles \(C_{12},C_2,C_3,C_1\), with the successor map as its unary operation. Define \(P\) by mapping \(C_{12}\) to \(C_2\) by index modulo \(2\), fixing \(C_2\), mapping \(C_3\) to \(C_1\), and fixing \(C_1\). Define \(Q\) by mapping \(C_{12}\) to \(C_3\) by index modulo \(3\), fixing \(C_3\), mapping \(C_2\) to \(C_1\), and fixing \(C_1\).

Both are idempotent endomorphisms. On \(C_{12}\), their joint kernel identifies indices exactly modulo \(6\), so the quotient contains a \(C_6\). But \(X\) has no \(C_6\) subcycle. Hence no operation-preserving idempotent \(R:X\to X\) has kernel \(\theta\). This illustrates why the quotient’s abstract existence does not guarantee an operation-preserving representative inside \(X\).

With arbitrary additional admissibility contracts, even existence of *some* least common refinement is not guaranteed:

**Finite restricted-family counterexample.** Let \(X=\{0,1,2,3,4\}\), and admit as normalizers only the following five maps:
\[
\begin{array}{c|ccccc}
x&0&1&2&3&4\\\hline
I(x)&0&1&2&3&4\\
A(x)&0&0&0&0&4\\
B(x)&0&0&0&3&3\\
R(x)&0&0&2&3&4\\
S(x)&0&1&1&3&4
\end{array}
\]
All five maps are idempotent, and \(A,B\) do not commute: \((A\circ B)(4)=0\), while \((B\circ A)(4)=3\).

The common refinements of \(A,B\) within the admitted family are exactly \(I,R,S\). The kernels of \(R\) and \(S\) are incomparable: \(R\) identifies \(0,1\), whereas \(S\) identifies \(1,2\). Any least common refinement would have to identify all of \(0,1,2\), while also refining both \(A\) and \(B\). None of the admitted common refinements does so. Hence there is **no least common refinement in this restricted family**.

The restriction to this family is an explicit contract assumption, not an assertion about all endomaps or all algebra-preserving maps. The contrast is important: in the unrestricted finite endomap category, the representative construction always gives a least common refinement.

## Composition and alternating normalization

**REFUTED:** Idempotence of two normalizers does not imply idempotence of their composite.

For a finite counterexample, let \(X=\{a,b,c,d\}\) and define
\[
\begin{array}{c|cccc}
x&a&b&c&d\\\hline
P(x)&a&b&b&a\\
Q(x)&c&d&c&d
\end{array}
\]
Both maps are idempotent. But \(P\circ Q\) swaps \(a\) and \(b\), so it is not idempotent.

**REFUTED:** Alternating idempotent normalizers need not terminate at a common fixed point. The smallest counterexample has two elements. On \(X=\{0,1\}\), let \(P\) be constantly \(0\) and \(Q\) constantly \(1\). Both are idempotent, but alternating \(P,Q\) from \(0\) gives
\[
0\ \xrightarrow{P}\ 0\ \xrightarrow{Q}\ 1\
\xrightarrow{P}\ 0\ \xrightarrow{Q}\ 1\ \longrightarrow\cdots.
\]
There is no common fixed point.

**PROVED, commuting case.** If \(P,Q\) are commuting idempotents, then after applying \(P\) and then \(Q\), the result \(y=Q(Px)\) is fixed by both. Thus fair alternation terminates after at most those two applications.

**PROVED, potential condition.** Alternation also terminates if there is a well-founded rank that strictly decreases whenever either normalizer changes its input. Each operation can then change the state only finitely many times; under fair alternation, the eventual stable state is fixed by both. Finiteness of the carrier alone guarantees only eventual periodicity, not convergence to a fixed point.

## Lean 4 core formalization

The following uses `Std` and gives constructive proofs of the factorization/kernel criterion, observation criterion, commuting-composition lemma, and exact-decoder result. It is **UNVERIFIED**: it has not been run through Lean.

```lean
import Std

namespace NF

universe u v

def Idem {α : Type u} (n : α → α) : Prop :=
  ∀ x, n (n x) = n x

def Commutes {α : Type u} (p q : α → α) : Prop :=
  ∀ x, p (q x) = q (p x)

def Compose {α : Type u} (p q : α → α) : α → α :=
  fun x => p (q x)

def Preserves {α : Type u} {β : Type v}
    (o : α → β) (n : α → α) : Prop :=
  ∀ x, o (n x) = o x

def KernelContained {α : Type u} {β : Type v}
    (f g : α → β) : Prop :=
  ∀ x y, f x = f y → g x = g y

def FactorsThrough {α : Type u} (a b : α → α) : Prop :=
  ∃ h : α → α, ∀ x, a x = h (b x)

theorem preserves_iff_kernel
    {α : Type u} {β : Type v}
    (o : α → β) (n : α → α) (hn : Idem n) :
    Preserves o n ↔ KernelContained n o := by
  constructor
  · intro hp x y hxy
    calc
      o x = o (n x) := (hp x).symm
      _ = o (n y) := by rw [hxy]
      _ = o y := hp y
  · intro hk x
    exact hk (n x) x (hn x)

theorem factors_iff_kernel
    {α : Type u} (a b : α → α) (hb : Idem b) :
    FactorsThrough a b ↔ KernelContained b a := by
  constructor
  · rintro ⟨h, hh⟩ x y hxy
    calc
      a x = h (b x) := hh x
      _ = h (b y) := by rw [hxy]
      _ = a y := (hh y).symm
  · intro h
    refine ⟨a, ?_⟩
    intro x
    exact (h (b x) x (hb x)).symm

theorem compose_idem
    {α : Type u} (p q : α → α)
    (hp : Idem p) (hq : Idem q) (hc : Commutes p q) :
    Idem (Compose p q) := by
  intro x
  change p (q (p (q x))) = p (q x)
  calc
    p (q (p (q x))) = p (p (q (q x))) :=
      congrArg p (hc (q x)).symm
    _ = p (q x) := by rw [hp (q (q x)), hq x]

theorem exact_decoder_forces_identity
    {α : Type u} (n d : α → α)
    (hn : Idem n)
    (hd : ∀ x, d (n x) = x) :
    ∀ x, n x = x := by
  intro x
  calc
    n x = d (n (n x)) := (hd (n x)).symm
    _ = d (n x) := by rw [hn x]
    _ = x := hd x

end NF
```

## Consequence for an intermediate representation

An intermediate representation below Lean can encode a normalizer as:

- its admitted carrier and executable map;
- an idempotence certificate;
- its observation-preservation and reconstruction contracts;
- its loss relation, or a proof identifying that relation with a known partition;
- an admitted operation signature and an endomorphism certificate, when required.

This supports collapsing mutually factorizing normalizers into one loss-partition class while retaining representative-selection differences as separate data. Composition can be accepted as a new normalizer only with an idempotence proof—commutation is one sufficient certificate. A finite joint refinement can be built from the paired key \((P(x),Q(x))\) and an explicitly admitted representative selector. For operation-preserving refinement, the representation must additionally carry the quotient-section certificate; absent that certificate, it should retain the quotient as a distinct representation rather than assert that it reifies to an operation-preserving normalizer on \(X\).

**Status summary:** The classification, factorization criterion, finite unrestricted refinement result, and convergence conditions above are **PROVED**. The counterexamples **REFUTE** unconditional composition idempotence and alternating termination. The restricted-family example depends on its explicitly **ASSUMED** admissibility contract. No unproved mathematical conjecture is needed here. The Lean code is **UNVERIFIED**.

### Receipt

- Response ID: resp-66b0060ed37f
- Status: completed
- Duration: 193.7s
- Usage: ResponseUsage(input_tokens=377, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=30648, output_tokens_details=OutputTokensDetails(reasoning_tokens=27300, orchestration_output_tokens=0), total_tokens=31025)


## Prompt 8. Contextual equivalence beyond unary continuations

- Model: `fugu-max-v1.0`
- Input characters: 1462

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** Generalize stable future kernels to genuine composition.

Replace unary transition words with finite typed contexts containing multiple interacting ports.

Define equivalence by indistinguishability under every admitted context.

Determine when this equivalence is:

- A congruence.
- Computable on finite presentations.
- Finitely generated.
- Recoverable through bounded-depth contexts.

Does the finite stabilization bound for unary automata generalize to multi-port contexts?

Construct the smallest counterexample where unary continuation equivalence fails to preserve binary composition.

### Response

## Result and scope

**PROVED.** For a finite typed algebra with all one-hole contexts admitted, context indistinguishability is a congruence. It is computable by finite partition refinement and stabilizes after at most \(N-c_0\) strict refinements, where \(N\) is the total number of carrier elements and \(c_0\) is the number of classes under direct observation.

**REFUTED.** Indistinguishability under unary transition words alone need not respect an additional binary operation. The smallest counterexample has three elements.

**ASSUMED.** The positive theorem uses an explicitly given finite signature, finite carrier tables, observation maps, and permission to use any carrier element as a fixed port filler. A restricted context language need not yield a congruence.

**CONJECTURE.** None is needed for the results below. No priority claim is made.

## Definitions

Let \(S\) be a finite set of sorts. Each sort \(s\) has a finite carrier \(A_s\). Let \(\Sigma\) be a finite typed signature of finite-arity operations, each supplied as a table
\[
f:A_{s_1}\times\cdots\times A_{s_r}\longrightarrow A_t.
\]
For each sort, supply an observation map \(o_s:A_s\to B_s\), where \(B_s\) is an explicitly given finite set. These maps are the only observations used.

Admit typed terms built from \(\Sigma\), with each element of a carrier available as a fixed ground value. A **one-hole context** has one distinguished port occurring once; all other inputs are fixed ground values. Its depth is the number of operations on the path from the port to the output. Multi-port terms are also admitted: fixing all but one of their ports gives one-hole contexts.

For elements \(x,y\in A_s\), define
\[
x\equiv_d y
\quad\Longleftrightarrow\quad
o_t(C[x])=o_t(C[y])
\text{ for every admitted one-hole context }C:s\to t
\text{ of depth at most }d.
\]
Thus \(\equiv_0\) is equality of direct observations. Write \(\equiv_\infty\) for indistinguishability under all finite-depth contexts.

## Theorem: finite contextual kernel

Let
\[
N=\sum_{s\in S}|A_s|,
\qquad
c_0=\sum_{s\in S}\#(A_s/{\equiv_0}).
\]
Under the assumptions above:

1. Each \(\equiv_d\) is an equivalence relation, and the relations refine monotonically.
2. \(\equiv_\infty\) is a congruence: replacing any operation input by an equivalent element preserves equivalence of the result.
3. \(\equiv_\infty\) is the **greatest congruence contained in direct observation equality**.
4. Stabilization occurs by depth \(N-c_0\):
   \[
   \equiv_{N-c_0}=\equiv_\infty.
   \]
   In particular, the bound is at most \(N-1\).
5. The relation is computable from the finite tables. As a congruence on this finite algebra, it is generated by at most \(N-c_\infty\) pairs, where \(c_\infty\) is its total number of classes across the sorts.

### Proof

Contexts of depth at most \(d+1\) are obtained either from a depth-zero context or by placing a depth-at-most-\(d\) context in one input of an operation and fixing the other inputs. This gives the finite refinement rule
\[
x\equiv_{d+1}y
\quad\Longleftrightarrow\quad
x\equiv_0y
\ \text{and}\
f(\ldots,x,\ldots)\equiv_d f(\ldots,y,\ldots)
\]
for every operation \(f\), every input position of the appropriate sort, and every choice of the other inputs.

Each strict refinement increases the total number of equivalence classes by at least one. There are at most \(N\) classes, starting from \(c_0\), so there are at most \(N-c_0\) strict refinements. Once a stage is unchanged, the refinement rule makes all later stages unchanged as well.

At the stable stage, the rule gives compatibility with changing one input of an operation. Changing several inputs one at a time and using transitivity gives compatibility in all arguments, hence congruence. Conversely, any congruence contained in direct observation equality remains contained in every \(\equiv_d\), by induction on context depth. Thus the stable relation is the greatest such congruence.

The refinement rule uses only finite table lookups, so it gives a terminating computation. Finally, choose one representative in each \(\equiv_\infty\)-class and pair it with every other element of that class. These \(N-c_\infty\) pairs generate the congruence: they connect every class internally, and the generated congruence cannot merge distinct classes because \(\equiv_\infty\) is itself a congruence.

### Sharpness of the depth bound

For \(N\ge 2\), take one sort with elements \(0,\ldots,N-1\), unary operation
\[
\tau(i)=\min(i+1,N-1),
\]
and observation true only at \(N-1\). Then \(c_0=2\). At depth \(d\), states whose first visit to \(N-1\) occurs at different times \(0,\ldots,d\) are distinguished, while states not yet reaching it are still grouped. There is one additional split at each depth through \(N-2\), when all states are separated. Thus \(N-c_0=N-2\) strict refinements can be necessary.

## What changes for multiple ports?

A multi-port context may combine ports before observation; it is not merely a word of unary transitions. For **element equivalence**, allowing arbitrary fixed values at the other ports makes these interactions part of the one-hole contexts above. The \(N-c_0\) bound therefore continues to apply, regardless of operation arity.

Alternatively, one can compare whole assignments to \(k\) ports. Their configuration carrier is
\[
P=A_{s_1}\times\cdots\times A_{s_k},
\qquad
|P|=\prod_{i=1}^k |A_{s_i}|.
\]
For a context grammar that is closed under its stipulated nesting operation, refinement on assignments has the finite-state bound \(|P|-c_0^P\), hence at most \(|P|-1\), where \(c_0^P\) is the initial number of assignment classes. This is a bound in terms of the **configuration space**, not necessarily the individual carrier size. The conclusion requires that closure assumption; an arbitrary restricted collection of contexts need not stabilize by this refinement argument.

For a restricted admitted context family \(K\), the exact congruence test is: whenever \(x\mathrel K y\), for every operation, input position, and choice of the other inputs, the two resulting elements must again be \(K\)-equivalent. Closure under composing an admitted observation context with such an operation context is a sufficient way to ensure this condition. Without it, congruence is not guaranteed.

## Smallest counterexample: unary continuation equivalence is not enough

Take \(A=\{a,b,c\}\), observation
\[
o(a)=o(b)=0,\qquad o(c)=1,
\]
and unary transition \(\tau(x)=x\). Define unary continuation equivalence by
\[
x\sim_u y
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N,\quad o(\tau^n x)=o(\tau^n y).
\]
Its classes are \(\{a,b\}\) and \(\{c\}\).

Admit also the binary operation with table
\[
\begin{array}{c|ccc}
\star & a&b&c\\\hline
a&a&a&a\\
b&c&b&b\\
c&c&c&c
\end{array}
\]
Then \(a\sim_u b\), but
\[
a\star a=a\not\sim_u c=b\star a.
\]
So unary continuation equivalence does not preserve binary composition when the binary operation’s contexts were not admitted in defining that equivalence.

This is smallest possible. On a two-element set, every equivalence relation is either equality or the universal relation; both are compatible with every binary operation. The three-element example therefore has minimum carrier size.

If the binary contexts are admitted, the context \(\square\star a\) distinguishes \(a\) from \(b\), since \(o(a\star a)=0\) but \(o(b\star a)=1\). The failure is thus specifically the omission of composition contexts.

## Constructive Lean 4 check

The following formalizes the three-element counterexample. **UNVERIFIED:** the code has not been executed here.

```lean
import Std

abbrev X := Fin 3

def obs (x : X) : Bool :=
  decide (x = (2 : X))

def step (x : X) : X := x

def run : Nat → X → X
  | Nat.zero, x   => x
  | Nat.succ n, x => run n (step x)

theorem run_eq (n : Nat) (x : X) : run n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [run, step, ih]

def unaryEq (x y : X) : Prop :=
  ∀ n, obs (run n x) = obs (run n y)

def mul (x y : X) : X :=
  if x = (1 : X) ∧ y = (0 : X) then (2 : X) else x

theorem zero_unaryEq_one : unaryEq (0 : X) 1 := by
  intro n
  rw [run_eq n (0 : X), run_eq n (1 : X)]
  norm_num [obs]

theorem binary_composition_breaks :
    ¬ unaryEq (mul (0 : X) 0) (mul (1 : X) 0) := by
  intro h
  have h0 :=
    h 0
  norm_num [unaryEq, run, step, obs, mul] at h0
```

## Finite presentations and intermediate representations

The computability claim is for a **finite carrier and finite operation/observation tables**. A finite carrier alone is not enough if the admitted context language is an arbitrary, separately specified infinite language. For the full term language above, the refinement algorithm avoids enumerating all contexts.

For a finite carrier, the quotient has both:

- a finite set of congruence generators, as proved above; and
- finitely many distinguishing contexts: choose one witness context for each pair of inequivalent elements. Every inequivalent pair has a witness of depth at most \(N-c_0\).

A lower-level IR can represent the typed signature, carrier tables, observation maps, port assignments, and contexts as finite data. It can also carry a refinement partition and verify the local operation-compatibility checks. Such a certificate makes quotienting by contextual equivalence checkable below Lean, while keeping the admitted observations and port fillers explicit.

### Receipt

- Response ID: resp-32fb93950571
- Status: completed
- Duration: 105.8s
- Usage: ResponseUsage(input_tokens=365, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=16807, output_tokens_details=OutputTokensDetails(reasoning_tokens=14312, orchestration_output_tokens=0), total_tokens=17172)


## Prompt 9. Minimal semantic proof representation below Lean

- Model: `fugu-max-v1.0`
- Input characters: 1491

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.

**Target:** A proof IR, not merely a Lean expression archive.

Given a finite collection of typed proofs, define an intermediate representation retaining exactly the information necessary for independent reconstruction and kernel verification.

Distinguish:

- Syntactic sharing.
- Definitional equality.
- Propositional equality.
- Proof irrelevance.
- Semantic equivalence.
- Dependency preservation.

Determine which forms of proof compression are decidable under explicit restrictions.

Construct a minimal finite proof calculus supporting certified compression and reconstruction.

Prove what information cannot safely be erased.

### Response

## Status

- **PROVED**: The finite kernel-factorization theorem and the irreducibility counterexamples below, relative to the explicitly admitted signature assumptions.
- **ASSUMED**: The finite type-deterministic signature, the canonical proof-irrelevance stub, and the rooted finite DAG convention.
- **REFUTED**: “Semantic equivalence is sufficient for exact proof compression.”
- **CONJECTURE**: None used.
- **UNVERIFIED**: The Lean 4 code at the end has not been executed.

---

## 1. Explicit structural assumptions

An admitted finite signature is

\[
\Sigma=(T,R,\operatorname{prem},\operatorname{concl},\operatorname{prop},\star)
\]

where

- \(T\subset \mathbb N\) is a finite set of type codes;
- \(R\subset \mathbb N\) is a finite set of rule codes, disjoint from a distinguished stub code \(\star\);
- \(\operatorname{prem}:R\to T^*\) gives the ordered premise type list of a rule;
- \(\operatorname{concl}:R\to T\) gives the conclusion type;
- \(\operatorname{prop}:T\to\{\mathsf{true},\mathsf{false}\}\) marks propositional types;
- for every \(\tau\in T\) with \(\operatorname{prop}(\tau)=\mathsf{true}\), the stub \(\star_\tau\) is admitted as a canonical proof of \(\tau\).

Assumptions:

1. **A1.** All type and rule codes are finite natural-number codes with decidable equality.
2. **A2.** The signature is type-deterministic: a live rule \(\rho\) determines its ordered premise types and conclusion type.
3. **A3.** Proofs are finite rooted DAGs with unique node ids, acyclic child pointers, and exported roots.
4. **A4.** Proof irrelevance is admitted only through the explicit stub rule: every propositional type has a canonical childless proof \(\star_\tau\).
5. **A5.** No other conversion, propositional equality reflection, or semantic identification is admitted unless explicitly added as a normalizing relation.
6. **A6.** Verification is local to the finite artifact. No global observer, external container, or privileged context is used.

---

## 2. Definitions

### 2.1 Typed proof DAG

A node is a quadruple

\[
n=(v,\kappa,\tau,\mathrm{ch})
\]

where \(v\in\mathbb N\) is an id, \(\kappa\in R\cup\{\star\}\) is either a live rule or the stub, \(\tau\in T\), and \(\mathrm{ch}\in\mathbb N^*\) is an ordered child-id list.

A typed proof DAG is

\[
C=(V,\mathrm{roots})
\]

with finite node list \(V\) and root-id list \(\mathrm{roots}\).

Local acceptance \(\operatorname{acc}_\Sigma(C,n)\) holds iff:

- if \(\kappa=\star\), then \(\operatorname{prop}(\tau)=\mathsf{true}\) and \(\mathrm{ch}=[]\);
- if \(\kappa=\rho\in R\), then
  \[
  \tau=\operatorname{concl}(\rho),\qquad
  |\mathrm{ch}|=|\operatorname{prem}(\rho)|,\qquad
  \operatorname{types}(\mathrm{ch})=\operatorname{prem}(\rho).
  \]

Here \(\operatorname{types}(\mathrm{ch})\) is the list of child node types in order.

Verification:

\[
\operatorname{Verify}_\Sigma(C)=\mathsf{true}
\]

iff every node is locally accepted and every root id occurs in \(V\).

### 2.2 Minimal untyped proof IR

Because the signature is type-deterministic, the type field of a live node is redundant:

\[
\operatorname{ty}(\text{live }\rho)=\operatorname{concl}(\rho).
\]

Stub types are also recoverable from the incoming live parent positions and from exported root types, if those are retained. Therefore define the minimal skeleton

\[
\mu(C)=(V,\kappa,\mathrm{ch},\mathrm{roots},\mathrm{rootTy}_\star)
\]

where:

- each node is marked either \(\text{live}(\rho)\) with \(\rho\in R\), or \(\text{stub}\);
- live nodes retain their ordered child-id list \(\mathrm{ch}\);
- stub nodes have no children;
- roots retain their ids;
- a root type \(\mathrm{rootTy}_\star(v)\) is retained only for stub roots.

Type reconstruction from \(\mu(C)\) is a finite equality-constraint problem:

1. For every live node \(v\) with rule \(\rho\), assign \(\operatorname{ty}(v)=\operatorname{concl}(\rho)\).
2. For every live node \(v\) with rule \(\rho\) and child list \(i_1,\dots,i_k\), impose constraints
   \[
   \operatorname{ty}(i_j)=\operatorname{prem}(\rho)_j.
   \]
3. For every stub root \(v\), impose \(\operatorname{ty}(v)=\mathrm{rootTy}_\star(v)\).
4. For every stub node, all imposed type constraints must agree; otherwise reject.
5. Every remaining unconstrained stub is unreachable and is pruned.

This reconstruction is deterministic when it succeeds: live types are fixed by rules, and stub types are forced by parent positions or root annotations.

---

## 3. Main theorem

### Theorem 1 — Finite kernel factorization

Let \(\Sigma\) satisfy A1–A6. Let \(C,D\) be finite accepted typed proof DAGs. Define \(\pi(C)\) to be the DAG obtained by replacing every node whose type \(\tau\) satisfies \(\operatorname{prop}(\tau)=\mathsf{true}\) by the stub \(\star_\tau\), deleting its children. Let \(\mu\) be the minimal skeleton above, after pruning unreachable nodes.

Then:

1. **Sufficiency.** \(\mu(C)\) is well-formed and reconstructs a proof \(R(\mu(C))\) with
   \[
   \operatorname{Verify}_\Sigma(R(\mu(C)))=\mathsf{true}
   \]
   and with the same exported root types as \(C\).
2. **Proof-irrelevance invariance.** \(R(\mu(C))\) is equal to \(\pi(C)\) up to id renaming and replacement of propositional bodies by their canonical stubs.
3. **Maximality.** If \(\mu(C)\neq\mu(D)\) up to id renaming, then no compressor that retains only the information in \(\mu\) can reconstruct both \(C\) and \(D\) exactly modulo proof irrelevance. Hence every field present in \(\mu\) is necessary in general.
4. **Type erasure is safe.** No node type field is needed in \(\mu\). All types are uniquely determined by live rule conclusions, parent premise positions, and stub-root annotations.

**Proof.**

Sufficiency: live node types are fixed by \(\operatorname{concl}\). For a stub node, every accepted incoming live edge forces its type to equal the corresponding premise type. If two such forces disagree, the original \(C\) could not have been accepted. A stub root is forced by its root annotation. Thus reconstruction assigns exactly the original type to every reachable node. Child-type checks for live nodes then hold by the imposed constraints. Unreachable nodes do not affect roots or local checks and are pruned.

Proof irrelevance: replacing a propositional body by \(\star_\tau\) preserves the node id and type. Parent checks depend only on the child type, not the child body. The stub is accepted by A4. Therefore \(\operatorname{Verify}\) is preserved.

Maximality: Suppose a compressor identifies \(C,D\) with \(\mu(C)\neq\mu(D)\). A reconstructor must output one artifact. Exact reconstruction modulo proof irrelevance would require that artifact to reconstruct both \(\mu(C)\) and \(\mu(D)\), impossible. The irreducibility of each retained field is shown by the finite counterexamples in §4.

Type erasure: as above, every type is forced by retained data. Thus type fields may be omitted.

---

## 4. What cannot safely be erased

The following finite counterexamples use exact natural-number codes.

### 4.1 Live rule label cannot be erased in general

Let

\[
A=10,\quad B=11,\quad \operatorname{prem}(A)=\operatorname{prem}(B)=[],\quad
\operatorname{concl}(A)=\operatorname{concl}(B)=1.
\]

Two accepted one-node proofs:

\[
C:\ v_0=(0,A,1,[]),\quad \mathrm{roots}=[0],
\]
\[
D:\ v_0=(0,B,1,[]),\quad \mathrm{roots}=[0].
\]

Both verify. If the live rule label is erased and replaced by a canonical rule among \(\{A,B\}\), then \(C\) and \(D\) collide. Exact reconstruction is impossible. Therefore the live rule label is irreducible unless rule labels with identical premise and conclusion lists are explicitly declared equivalent.

### 4.2 Ordered child list cannot be erased when premise types repeat

Let

\[
A=10,\quad B=11,\quad \operatorname{prem}(A)=\operatorname{prem}(B)=[],\quad
\operatorname{concl}(A)=\operatorname{concl}(B)=1,
\]

and

\[
P=20,\quad \operatorname{prem}(P)=[1,1],\quad \operatorname{concl}(P)=0.
\]

Two accepted proofs:

\[
C_1:\quad
v_0=(0,P,0,[1,2]),\quad
v_1=(1,A,1,[]),\quad
v_2=(2,B,1,[]),
\]
\[
C_2:\quad
v_0=(0,P,0,[2,1]),\quad
v_1=(1,A,1,[]),\quad
v_2=(2,B,1,[]).
\]

Both verify because both children have type \(1\). If the ordered child list is erased to a multiset \(\{1,2\}\), then \(C_1\) and \(C_2\) collide. Thus order is necessary when premise types repeat. If all premise types in a position are distinct, the matching is forced by type and the order can be safely inferred.

### 4.3 Stub versus live marker cannot be erased

Let

\[
A=10,\quad \operatorname{prem}(A)=[],\quad \operatorname{concl}(A)=1,\quad
\operatorname{prop}(1)=\mathsf{true}.
\]

Two accepted one-node proofs:

\[
C:\ v_0=(0,A,1,[]),
\]
\[
D:\ v_0=(0,\star,1,[]).
\]

Both verify. If the live/stub distinction is erased, exact reconstruction cannot distinguish a real rule application from a proof-irrelevant stub. Therefore the live/stub marker is necessary.

### 4.4 Exported root id cannot be erased

Using the same \(A,B\) with both concluding \(1\), consider the two-node set

\[
v_0=(0,A,1,[]),\quad v_1=(1,B,1,[]).
\]

Proofs \(C\) with \(\mathrm{roots}=[0]\) and \(D\) with \(\mathrm{roots}=[1]\) both verify and are not id-renaming equivalent. If root ids are replaced by only the type multiset \([1]\), they collide. Therefore root ids are necessary for exact reconstruction of exported proofs.

### 4.5 Stub-root type cannot be erased

Let \(\operatorname{prop}(1)=\operatorname{prop}(2)=\mathsf{true}\). Consider

\[
C:\ v_0=(0,\star,1,[]),\quad \mathrm{roots}=[(0,1)],
\]
\[
D:\ v_0=(0,\star,2,[]),\quad \mathrm{roots}=[(0,2)].
\]

Both verify. If the root type annotation is erased, both become a single stub root with no type. Exact reconstruction of the exported theorem type is impossible. Thus a stub-root type is necessary.

### 4.6 Propositional equality is not conversion

A proof of an internal equality proposition is data unless its type is explicitly marked propositional and erased by A4. It cannot be used to identify two live nodes or two types. In the minimal IR, equality proofs are just ordinary nodes whose type is inferred; their bodies may be erased only if the equality type is marked \(\operatorname{prop}\). Otherwise erasing them destroys kernel reconstruction.

### 4.7 Semantic equivalence is strictly coarser than kernel equivalence — REFUTED

Under the trivial semantic model in which every proof of the same proposition has the same denotation, the swapped-child proofs \(C_1,C_2\) of §4.2 are semantically equal but kernel-inequivalent. Therefore semantic equivalence alone cannot certify exact proof compression.

---

## 5. Decidability of compression forms

| Form | Decidable under explicit restriction? | Safe compression |
|---|---|---|
| Syntactic sharing | Yes. Hash-consing/canonical labeling is linear in the DAG size. | Safe for kernel verification. Exact sharing is retained only if reconstruction is required to preserve sharing rather than unfold it. |
| Definitional equality | Yes if the admitted conversion is terminating and confluent with decidable normal forms. Otherwise not assumed. | Collapse to normal forms; retain normal-form equality certificate only if the checker does not recompute normal forms. |
| Propositional equality | Not decidable in general. Decidable only for restricted finite closed equality types with canonical representatives. | Not safe as conversion. Safe only when the equality type is marked propositional and replaced by a stub. |
| Proof irrelevance | Yes, given decidable \(\operatorname{prop}\). | Replace any propositional node by its canonical stub; retain the node id and inferred type constraints. |
| Semantic equivalence | Not decidable in general. Finite model checking is decidable only after explicitly admitting a finite model. | Unsafe unless the semantic relation is proved to refine kernel equivalence. |
| Dependency preservation | Yes. Reachability, arity, and child matching are finite decidable checks. | Prune unreachable nodes. Erase an edge only if its parent is propositional or if the edge is uniquely forced by the parent premise list and remaining child types. |
| Type annotation erasure | Yes. Type inference is a finite equality-constraint problem. | Always safe for type-deterministic signatures: all node types are recoverable. |

The minimal certified pipeline is therefore:

\[
\text{typed DAG}
\longrightarrow
\text{prune unreachable}
\longrightarrow
\text{erase propositional bodies to stubs}
\longrightarrow
\text{drop all node type fields}
\longrightarrow
\text{hash-cons live subgraphs if sharing is not part of the exact target}.
\]

The result is a finite untyped skeleton plus root ids and stub-root type annotations.

---

## 6. Lean 4 formalization

The following code formalizes the typed kernel and the proof-irrelevance erasure. It is **UNVERIFIED** because it was not executed. The two `sorry`s are explicit proof obligations, not additional axioms.

```lean
import Init
import Std

structure Sig where
  prem : Nat -> List Nat
  concl : Nat -> Nat
  prop : Nat -> Bool
  stubOp : Nat

structure Node where
  id : Nat
  ty : Nat
  op : Nat
  kids : List Nat
deriving DecidableEq, Repr

structure Proof where
  nodes : List Node
  roots : List Nat
deriving Repr

def findNode? (p : Proof) (i : Nat) : Option Node :=
  p.nodes.find? (fun n => n.id == i)

def childTypes? (p : Proof) : List Nat -> Option (List Nat)
  | [] => some []
  | i :: is =>
      match findNode? p i, childTypes? p is with
      | some n, some ts => some (n.ty :: ts)
      | _, _ => none

def matchTypes : List Nat -> List Nat -> Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && matchTypes as bs
  | _, _ => false

def localOK (s : Sig) (p : Proof) (n : Node) : Bool :=
  if n.op == s.stubOp then
    s.prop n.ty && (n.kids == [])
  else
    match childTypes? p n.kids with
    | some ts =>
        matchTypes (s.prem n.op) ts && (n.ty == s.concl n.op)
    | none => false

def verify (s : Sig) (p : Proof) : Bool :=
  p.nodes.all (localOK s p) &&
  p.roots.all (fun i => (findNode? p i).isSome)

def eraseIrrel (s : Sig) (p : Proof) : Proof :=
  { p with
    nodes := p.nodes.map (fun n =>
      if s.prop n.ty then
        { n with op := s.stubOp, kids := [] }
      else n) }

theorem eraseIrrel_idem (s : Sig) (p : Proof) :
    eraseIrrel s (eraseIrrel s p) = eraseIrrel s p := by
  -- UNVERIFIED; follows by simp [eraseIrrel]
  sorry

theorem verify_eraseIrrel (s : Sig) (p : Proof) :
    verify s p = true -> verify s (eraseIrrel s p) = true := by
  -- UNVERIFIED.
  -- Proof obligation: childTypes? depends only on node.ty, and eraseIrrel
  -- preserves every node.ty.  Propositional nodes become accepted stubs;
  -- non-propositional nodes are unchanged.
  sorry
```

The minimal untyped IR is obtained by deleting every `Node.ty` field and replacing it with the finite constraint inference described in §2.2.

---

## 7. What the IR enables below Lean

The certified IR is a small finite artifact:

```text
live(ruleCode, [child ids])
stub
root(id)
rootStubType(id, typeCode)
```

A tiny checker can:

1. infer live types from `concl`;
2. propagate premise-type constraints along ordered child lists;
3. solve equality constraints on stub types;
4. replace propositional bodies by canonical stubs;
5. reconstruct a kernel-verifiable proof DAG.

This makes possible independent reconstruction and kernel verification without storing a Lean expression archive. The retained information is exactly the live rule labels, ordered dependencies, live/stub distinction, root ids, and stub-root types. All other type fields are recoverable; propositional proof bodies are safely erasable; live dependency order and rule identity are not safely erasable in general.

### Receipt

- Response ID: resp-32c0e7285eb1
- Status: completed
- Duration: 162.6s
- Usage: ResponseUsage(input_tokens=387, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=32886, output_tokens_details=OutputTokensDetails(reasoning_tokens=28877, orchestration_output_tokens=0), total_tokens=33273)


## Prompt 10. The obstruction algebra of Omega Engine

- Model: `fugu-max-v1.0`
- Input characters: 1607

### Input

#### Common instructions for all ten prompts

Append this to each request:

Act as an independent mathematical researcher.

Seek genuinely new mathematical results rather than restating established theory.

Provide:

1. Exact definitions.
2. The strongest theorem you can establish.
3. Proof or smallest counterexample.
4. Constructive Lean 4 formalization, preferably using Init and Std.
5. Explicit structural assumptions.
6. What this result makes possible in an intermediate representation below Lean.

Distinguish PROVED, CONJECTURE, ASSUMED and REFUTED. Mark unexecuted Lean as UNVERIFIED.

Use exact arithmetic. Avoid literature surveys, architectural speculation and unnecessary abstractions.

Do not assume an external container or privileged global observer. Any carrier, operation, observation or context introduced must be explicitly admitted.
**Target:** Give the two-rule engine a mathematical semantics.

Let an engine state consist of admitted structure, protected demands and witnessed obstructions.

The engine has two rules:

1. Remove an obstruction within the admitted structure.
2. Otherwise extend the admitted structure.

Investigate whether these rules induce a partial order, rewriting system, category, or another minimal algebraic object.

Determine sufficient conditions for:

- Preservation of previous distinctions.
- Progress.
- Termination on finite instances.
- Independence from repair order.
- Confluence.
- Minimal structural extension.

Prove which properties are independent.

Do not assume that failure to discover a repair constitutes exhaustion of the repair space.

### Response

## 1. Explicit semantics

**ASSUMED — admitted input.** Fix finite types `K`, `X`, and `E`.

- `K` is the admitted vocabulary of structural atoms. An admitted structure is a set `A ⊆ K`.
- `X` is the vocabulary of distinctions. An engine state carries a fixed set of protected demands `D ⊆ X`.
- `E` is a vocabulary of *witness-bearing obstruction tokens*. `O ⊆ E` is the set of obstruction tokens currently witnessed by the engine. It is not assumed to contain every obstruction that might exist.
- An admitted observation map `Obs : P(K) → P(X)` specifies which distinctions a structure supports.
- Admitted relations `Rep` and `Ext` specify, respectively, the available internal repair certificates and extension certificates, including their effects on `O`.

Thus a state is `s = (A,D,O)`. No carrier, observation, repair space, or context is implicit: each is part of the input.

For the results below, an internal repair certificate for `e ∈ O` produces `O'` satisfying
`O' ⊊ O` and leaves `A,D` unchanged. It may remove other witnessed obstructions as well, but it may not add witnessed obstructions.

An extension certificate for `e ∈ O` produces `A' ⊋ A` and `O' ⊆ E` with `e ∉ O'`; it leaves `D` unchanged, and it may introduce other witnessed obstructions.

I interpret “otherwise extend” as a **global priority rule**:

1. **Repair:** any available repair may be taken.
2. **Extension:** an extension may be taken only if there is no available internal repair anywhere in the current state.

The extension rule resolves its selected token `e`; it need not resolve every token in `O`. A per-token fallback is another possible semantics, but it is not the one formalized here.

“Repair unavailable” has an exact meaning:
\[
\neg\exists e\in O,\ O',\ r,\quad r:\mathrm{Rep}(A,D,O,e,O').
\]
Failure to find a repair is not this proof. In a constructive implementation, exhaustion requires either a proof of this negation or a complete finite search procedure whose completeness is proved.

## 2. Main theorem

**PROVED — finite safety, termination, and normal forms.** Suppose:

1. `K` and `E` are finite.
2. Every repair leaves `A` unchanged and strictly decreases `O`.
3. Every extension strictly increases `A` and removes its selected token from `O`.
4. `Obs` is isotone: `A ⊆ A'` implies `Obs(A) ⊆ Obs(A')`.
5. Initially, `D ⊆ Obs(A)`.

Then:

- **Preservation:** every reachable state satisfies `D ⊆ Obs(A)`.
- **Termination:** there is no infinite rewrite sequence.
- If, additionally, every state with `O ≠ ∅` has an enabled rule, then every maximal rewrite sequence ends with `O = ∅`.

**Proof.**

For preservation, a repair leaves `A` unchanged. An extension replaces `A` by `A' ⊇ A`; isotonicity gives `Obs(A) ⊆ Obs(A')`. In both cases `D` remains fixed, so its satisfaction is preserved.

For termination, write
\[
r(A)=|K\setminus A|,\qquad o(O)=|O|.
\]
Order the rank pair lexicographically, with the first coordinate primary. A repair keeps `r` fixed and strictly decreases `o`. An extension strictly increases `A`, so it strictly decreases `r`; its effect on `o` is immaterial. Thus every rewrite strictly decreases the well-founded rank
\[
(r(A),o(O))\in\mathbb N\times\mathbb N.
\]
Hence no infinite sequence exists. If every nonempty `O` enables a step, a maximal sequence cannot stop while `O ≠ ∅`. Termination then implies it ends at `O = ∅`. ∎

The conditions are structural assumptions, not consequences of the two rule names. In particular, finiteness alone is not enough if repairs may introduce witnesses: on `E={p,q}`, repairs `O={p} → {q}` and `O={q} → {p}` give an infinite sequence. If repair steps can add tokens, termination instead needs a separate well-founded rank that decreases despite those additions.

## 3. Preservation, progress, and minimal extension

### Preservation of distinctions

**PROVED — sufficient condition.** Isotonicity of the admitted observation map, fixed demands, and nondecreasing admitted structure suffice for preservation.

This condition is not automatic merely because an operation is called an extension. For example, let `K={a}`, `D={d}`, `Obs(∅)={d}`, and `Obs({a})=∅`. A terminating extension `∅ → {a}` destroys the protected distinction. So preservation is **REFUTED** without an assumption on the observation map or an equivalent step-safety condition.

### Progress

Define progress to mean: every state with `O ≠ ∅` has an enabled rule. Under the global priority semantics, a sufficient and exact availability condition is:
\[
O\ne\varnothing
\ \Longrightarrow\
\bigl(\text{some repair is enabled}\bigr)
\ \lor\
\bigl(\text{no repair is enabled and some extension is enabled}\bigr).
\]

**PROVED — progress plus finite termination.** With this condition, every maximal run on a finite instance ends with `O=∅`.

Progress and termination are independent:

- **REFUTED — termination does not imply progress.** A finite state with `O={e}`, no repair, and no extension has no infinite run, but is stuck with a witnessed obstruction.
- **REFUTED — progress does not imply termination.** On `K=E=ℕ`, let
  \[
  A_n=\{0,\ldots,n-1\},\qquad O_n=\{n\},
  \]
  with no repairs and the unique extension `(A_n,O_n) → (A_{n+1},O_{n+1})`. Every active state has a step, but the run is infinite.

### Minimal structural extension

At a state with no available repair, define the candidate structures for a selected `e∈O` to be
\[
\mathcal C(A,D,O,e)
=\{B\subseteq K:\ A\subsetneq B
\text{ and some valid extension certificate uses }B\}.
\]
An extension is **inclusion-minimal** if its resulting `B` has no proper subset in `\mathcal C(A,D,O,e)`.

**PROVED — existence.** If this candidate family is nonempty and finite, it has an inclusion-minimal member. In particular, finite `K` suffices for existence once a candidate exists.

This does not require the engine to choose a minimal candidate. On `K={a,b}`, candidates `{a}` and `{a,b}` may both resolve the selected obstruction; choosing `{a,b}` is nonminimal. Nor does minimality imply termination: on an infinite carrier, an engine may have only one minimal next extension at each step and still extend forever. Minimality is relative to the admitted candidate relation; it does not select a unique least extension.

## 4. Rewriting, order, and category

The transition relation is an **abstract rewriting system** on engine states. Its one-step relation need not be transitive or reflexive.

**PROVED — reachability is a partial order.** Under the specified step shapes, define `s ⪯ t` iff `t` is reachable from `s` in zero or more steps. Then `⪯` is reflexive and transitive by definition, and antisymmetric:

- admitted structures never decrease;
- an extension strictly increases the admitted structure;
- if two states reach each other, neither path can contain an extension;
- every remaining step is a strict decrease of the witnessed-obstruction set, which cannot form a cycle.

Thus mutual reachability implies the states are equal. This argument does not require finiteness.

The **one-step** relation is not generally a partial order: it need not be transitive. There is a natural path category whose objects are states and whose morphisms are finite rewrite paths. If paths are identified whenever they have the same endpoints, the resulting thin category is the category of the reachability partial order. The rules alone do not identify different paths as the same morphism.

## 5. Repair-order independence and confluence

For the internal repair subrelation, define **repair-order independence** to mean that all maximal repair-only runs from a state end in the same repair-normal form.

A sufficient condition is local confluence of the repair subrelation. Since repairs strictly decrease finite `O`, that subrelation terminates; local confluence then implies confluence and a unique repair-normal form. A particularly direct sufficient condition is that repairs delete exactly their selected token, repairability depends only on `(A,D,e)` rather than the current `O`, and repairability persists while `e` remains present. In that case deleting two repairable tokens in either order gives the same result.

For the **full** rewrite system:

**PROVED — confluence criterion.** Termination plus local confluence implies confluence. The proof is well-founded induction on the source rank: join the two first steps using local confluence, then apply the induction hypothesis to the resulting lower-rank peaks. Consequently, each state has at most one normal form.

Progress is still needed if that normal form is to be guaranteed to have `O=∅`.

The two-rule semantics does not itself guarantee either repair-order independence or confluence. For example, with fixed `A` and `O={p,q}`, allow the repairs
\[
\{p,q\}\xrightarrow{\text{repair }p}\{q\},
\qquad
\{p,q\}\xrightarrow{\text{repair }q}\{p\},
\]
and allow no repairs from either singleton. Both steps are valid strict removals, but their repair-normal forms differ. This finite system terminates and is not confluent.

The following counterexamples establish independent properties:

- **REFUTED — termination does not imply confluence.** From `A=∅, O={e}`, with no repairs, allow two extensions to `(A={a},O=∅)` and `(A={b},O=∅)`. These are distinct terminal states. The system is finite and terminating, but not confluent.
- **REFUTED — confluence does not imply termination.** The infinite chain `(A_n,O_n) → (A_{n+1},O_{n+1})` above is deterministic and confluent: any two descendants of a state lie on the same chain and have a common later descendant. It does not terminate.
- **REFUTED — minimal extension does not imply confluence.** The two incomparable terminal extensions `{a}` and `{b}` in the finite example are both inclusion-minimal.
- **REFUTED — confluence does not force a particular chosen extension to be minimal.** From an initial obstruction `e`, allow an extension to `{a}` that leaves a new token `f`, or an extension directly to `{a,b}` with no tokens. Then allow the state `(A={a},O={f})` to extend to `(A={a,b},O=∅)`. The system terminates and is confluent, but the direct `{a,b}` extension is not minimal among candidates resolving `e`.
- Repair-order independence of the repair-only subsystem does not imply full confluence: extensions can still branch to distinct terminal structures. Conversely, confluence of the full system only guarantees joining using full-system steps; it need not give repair-only joining.

These examples also show why finite termination, repair-order independence, confluence, progress, preservation, and extension minimality must not be conflated.

## 6. Exhaustion is a proof obligation

**PROVED — semantic distinction.** The extension guard is the negation of existence over the *admitted repair relation*. A failed search is not evidence for that negation.

Even if `K` and `E` are finite, the repair-certificate space may be infinite or the validity test may be undecidable. A search that has not found a repair cannot justify extension. A constructive engine can justify extension when, for example, it has a finite candidate list, a decidable validity test, and a proved completeness theorem for that list. Otherwise the “otherwise extend” branch requires an explicit exhaustion certificate or remains unavailable.

Also, `O` contains only witnessed obstruction tokens. Nothing here asserts that all possible obstructions have been discovered.

## 7. Lean 4 termination kernel

The following Lean fragment formalizes the ranking argument’s essential transition shape. The first coordinate is remaining structural capacity; the second is the number of witnessed obstructions. A repair keeps the first coordinate fixed and decreases the second. An extension decreases the first coordinate; its new obstruction count may differ. The finite-set facts mapping states to these coordinates are the mathematical cardinality arguments above.

**UNVERIFIED — not executed.**

```lean
import Std

def Lex (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexAcc : ∀ p : Nat × Nat, Acc Lex p := by
  intro p
  have main : ∀ a b : Nat, Acc Lex (a, b) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ihA =>
      intro b
      induction b using Nat.strong_induction_on with
      | h b ihB =>
        apply Acc.intro
        intro q hq
        rcases q with ⟨qa, qb⟩
        change qa < a ∨ (qa = a ∧ qb < b) at hq
        rcases hq with hfirst | ⟨heq, hsecond⟩
        · exact ihA qa hfirst qb
        · subst qa
          exact ihB qb hsecond
  exact main p.1 p.2

inductive Move (E : Nat) : Nat × Nat → Nat × Nat → Prop where
  | repair {r o o'} (h : o' < o) :
      Move E (r, o) (r, o')
  | extend {r o r' o'} (h : r' < r) (hbound : o' ≤ E) :
      Move E (r, o) (r', o')

theorem moveDecreases {E : Nat} {p q : Nat × Nat}
    (h : Move E q p) : Lex q p := by
  cases h with
  | repair hlt =>
      exact Or.inr ⟨rfl, hlt⟩
  | extend hlt _ =>
      exact Or.inl hlt

theorem accOfSubrelation
    {α : Type} {r s : α → α → Prop} {x : α}
    (hsub : ∀ {a b}, r a b → s a b)
    (hs : Acc s x) : Acc r x := by
  induction hs with
  | intro x hrec =>
      apply Acc.intro
      intro y hyr
      exact hrec y (hsub hyr)

theorem moveTerminates (E : Nat) (p : Nat × Nat) :
    Acc (Move E) p := by
  exact accOfSubrelation
    (r := Move E) (s := Lex)
    (fun {a b} h => moveDecreases h)
    (lexAcc p)
```

The Lean fragment formalizes termination after the finite instance has been reduced to the two rank coordinates. It does not decide whether a repair exists: the semantic exhaustion guard remains an explicit proof obligation, not a failed search. ∎

### Receipt

- Response ID: resp-c6c0b2228ddf
- Status: completed
- Duration: 170.9s
- Usage: ResponseUsage(input_tokens=395, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=0, orchestration_input_tokens=0), output_tokens=27566, output_tokens_details=OutputTokensDetails(reasoning_tokens=24129, orchestration_output_tokens=0), total_tokens=27961)
