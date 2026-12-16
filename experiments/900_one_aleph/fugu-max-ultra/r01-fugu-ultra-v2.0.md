# Round 1 — destructive baseline

## 1. Metatheoretical quarantine

**ASSUMED.** This investigation uses an external metatheory containing finite sets, functions, equality, finite words, cardinality, and ordinary proof. These are tools for constructing models and countermodels; they have not been derived inside the proposed calculus.

The raw data

\[
a\mathrel{\#}b,\qquad L,\qquad F
\]

is not yet a mathematical theory. It does not specify:

- whether \(\#\) is inequality, apartness, an observation, or a proof-relevant witness;
- whether witnesses are states, a separate sort, or metatheoretic judgments;
- whether \(L,F\) are endomaps or maps between levels;
- any equation such as \(F L=1\);
- which future witnesses or contexts are admissible;
- what “least” means or which morphisms compare candidates.

**OPEN.** Until these choices are fixed, there is no uniquely defined object whose leastness can be proved.

---

## 2. Three inequivalent meanings of “no distinction is lost”

### 2.1 Open, transformational reading

Assume states form a set \(A\), every unequal pair may eventually be witnessed, and an operation \(f:A\to B\) replaces its input.

Then no-loss means

\[
f(x)=f(y)\Longrightarrow x=y,
\]

so \(f\) must be injective.

**PROVED, relative to this reading.** A noninjective \(f\) identifies some \(x\ne y\); if that pair may later be witnessed, its distinction has been lost. Conversely, an injective map loses no inequality.

On a finite carrier every lawful endomap is therefore a permutation.

**PROVED.** Finite injective endomaps are bijective. Thus genuine irreversible forgetting is impossible in a finite open-future system.

### 2.2 Closed-witness reading

Suppose only a declared relation \(\#\) matters. Preservation requires merely

\[
y_1\#_Y y_2\Longrightarrow F(y_1)\#_X F(y_2).
\]

This need not make \(F\) injective.

Take

\[
X=\{0,1\},\qquad Y=\{0,1,2\},
\]
\[
L(0)=0,\quad L(1)=1,
\qquad
F(0)=0,\quad F(1)=1,\quad F(2)=0.
\]

Declare \(0\#1\) to be the only witnessed pair at each level. Every declared witness is preserved, but \(F(0)=F(2)\).

**CHECKED.** The displayed tables directly satisfy \(FL=1_X\), preserve the declared witness, and collapse \(0\ne2\).

**REFUTED.** Preservation of an incomplete witness relation does not imply injectivity. Equality reflection follows only if future witnessability is complete, or if the apartness relation is suitably tight and exhaustive.

### 2.3 Observational reading

If \(Lx\) and \(Fx\) coexist as two views, no-loss may require only joint injectivity of

\[
x\longmapsto (Lx,Fx).
\]

On \(A=\{0,1,2\}\), let

\[
L=(0,0,1),\qquad F=(0,1,1).
\]

The paired outputs are

\[
0\mapsto(0,0),\qquad
1\mapsto(0,1),\qquad
2\mapsto(1,1).
\]

Thus the pair map is injective although neither component is.

**CHECKED.**

This example is minimal: on two states a noninjective endomap is constant, so two noninjective components yield a constant pair map.

**PROVED.** Per-operation injectivity and joint observational faithfulness are inequivalent semantics.

---

## 3. Recovery does not follow from the operation names

The law

\[
F\circ L=\mathrm{id}
\tag{R}
\]

is often suggested by “lift” and “forget”, but it is independent of no-loss.

Let \(A=\{0,1\}\), \(L=\mathrm{id}\), and \(F\) be the transposition \(0\leftrightarrow1\). Both operations are injective, but

\[
F(L(0))=1\ne0.
\]

**CHECKED.**

**PROVED.** Even the strongest transformational no-loss condition does not derive \(FL=1\). Any calculus using (R) must record it as an additional axiom.

---

## 4. The no-forgetting theorem

Now assume typed maps

\[
L:X\to Y,\qquad F:Y\to X
\]

and admit the recovery law

\[
F\circ L=\mathrm{id}_X.
\tag{1}
\]

### Theorem 4.1

If \(F\) reflects equality, then

\[
L\circ F=\mathrm{id}_Y.
\]

**PROVED.** For \(y\in Y\),

\[
F(L(F(y)))=F(y)
\]

by (1) applied to \(F(y)\). Injectivity of \(F\) gives \(L(F(y))=y\).

Thus \(L\) and \(F\) are inverse bijections. Categorically, a split epimorphism that is also monic is an isomorphism.

### Consequence

Under open-ended future witnessability, recovery plus no-loss permits only reversible representation change. It does not permit genuine erasure.

Nontrivial forgetting requires at least one of:

1. restricting admissible future witnesses;
2. retaining provenance or a side record;
3. keeping multiple jointly faithful views;
4. using a relational or nondeterministic denotation;
5. abandoning complete no-loss.

### Smallest split-but-lossy examples

If the witnessed distinction may occur at the lifted level, take

\[
X=\{*\},\qquad Y=\{0,1\},
\]
\[
L(*)=0,\qquad F(0)=F(1)=*.
\]

Then \(FL=1_X\), while \(0\ne1\) is erased.

If the original distinction must already live in \(X\), then \(|X|\ge2\), and the smallest finite example is the \(2\to3\) table of §2.2.

**PROVED.** For finite sets, \(FL=1_X\) makes \(L\) injective. If \(|X|=|Y|\), \(L\) is bijective and \(F=L^{-1}\); hence a noninjective \(F\) requires \(|Y|>|X|\).

The two minimality statements answer different typing conventions and must not be conflated.

---

## 5. “Least” already has incompatible answers

Consider the strong flat endomap theory

\[
a\ne b,\qquad FL=LF=1.
\]

On \(A=\{0,1\}\), both

\[
M_{\mathrm{id}}:\quad L=F=\mathrm{id}
\]

and

\[
M_{\mathrm{swap}}:\quad L=F=(0\;1)
\]

are models. Both have minimum possible cardinality, but they are nonisomorphic: the first operation has fixed points and the second does not.

**PROVED.** Minimum cardinality does not select a unique structure.

If morphisms must preserve all distinctions and hence be embeddings, there is no initial object. An initial object would embed into \(M_{\mathrm{id}}\), forcing it to have two elements and identity operations; it could not then embed homomorphically into \(M_{\mathrm{swap}}\).

**PROVED.**

With ordinary, possibly collapsing homomorphisms, an initial model does exist:

\[
A_{\mathrm{free}}=\{a,b\}\times\mathbb Z,
\]
\[
L(c,n)=(c,n+1),\qquad F(c,n)=(c,n-1).
\]

For any inverse model \(M\), the unique homomorphism sends

\[
(c,n)\longmapsto L_M^n(c_M),
\]

using \(F_M\) for negative exponents.

**PROVED.** Initiality gives a countably infinite object, while cardinal minimization gives nonunique two-element objects, and embedding-initiality gives no object.

Therefore “least” must specify its preorder or universal property.

---

## 6. Contextual forgetting

To permit genuine forgetting, fix externally:

- a state set \(A\);
- observations \(o:A\to D_o\);
- a monoid \(\mathcal C\) of admissible future contexts \(c:A\to A\), containing the identity.

Define

\[
x\approx y
\iff
\forall c\in\mathcal C\,\forall o,\quad
o(c(x))=o(c(y)).
\tag{2}
\]

### Theorem 6.1 — contextual quotient

1. \(\approx\) is an equivalence relation.
2. It is a congruence for every \(d\in\mathcal C\).
3. Every \(o\circ c\) factors uniquely through \(A/{\approx}\).
4. It is the largest equivalence relation that may be erased while preserving all declared contextual observations.

**PROVED.**

For congruence, if \(x\approx y\), then for every \(c,o\),

\[
o(c(d(x)))=o((c\circ d)(x))
          =o((c\circ d)(y))
          =o(c(d(y))),
\]

because \(c\circ d\in\mathcal C\).

For maximality, any permitted equivalence \(E\) must satisfy

\[
xEy\Longrightarrow o(c(x))=o(c(y))
\]

for every \(c,o\), hence \(E\subseteq\approx\).

### Smallest future-context obstruction

Let

\[
A=\{0,1,2\},\qquad o=(0,0,1),
\]
\[
g=(0,2,2).
\]

With only the identity context, \(0\approx1\). After admitting \(g\),

\[
o(g(0))=0\ne1=o(g(1)).
\]

Moreover \(g^2=g\), so \(\{\mathrm{id},g\}\) is already composition-closed.

**CHECKED.**

Thus quotienting by current observations alone is insufficient; future contexts must be included or explicitly forbidden.

If every unequal pair may later receive a separating observation, then (2) reduces to equality.

**PROVED.** Open-future contextual forgetting is the identity quotient.

### Quotient classification

For a fixed policy, lawful deterministic quotient kernels are precisely the equivalence relations

\[
\Delta_A\subseteq E\subseteq\approx.
\]

**PROVED.** An observation factors through \(A/E\) exactly when it is constant on every \(E\)-class.

When \(\approx=A\times A\), all quotient kernels form the partition lattice \(\Pi(A)\). This is a conditional metatheoretic construction, not a structure forced by the primitive distinction.

A quotient class is canonical, but a representative need not be. For \(\{0,1\}\to\{*\}\), the transposition fixes the quotient and fixes no possible representative.

**PROVED.** Canonical representative normal forms require additional order, rewriting, choice, or symmetry breaking.

---

## 7. Exact information cost

Let \(f:E\to X\) be finite, and retain a record \(r:E\to R\) such that

\[
e\longmapsto(f(e),r(e))
\]

is injective.

Then

\[
|R|\ge \max_{x\in X}|f^{-1}(x)|.
\tag{3}
\]

Conversely, a record set of that size suffices.

**PROVED.** On each fibre \(f^{-1}(x)\), \(r\) must be injective. Conversely, label each finite fibre injectively using a common set of maximum fibre size.

Thus a fibre of size \(m\) costs at least \(\lceil\log_2m\rceil\) bits. An internal record means the total state never forgot the distinction; an external record introduces a container.

### Relational alternative

For a relation \(R\subseteq Y\times X\), define

\[
R^*(y)=\{x:yRx\}.
\]

If the entire relational denotation \(R^*(y)\) is observable, no-loss is exactly injectivity of

\[
R^*:Y\to\mathcal P(X).
\]

Hence

\[
|Y|\le2^{|X|},
\]

or \(2^{|X|}-1\) if every state must have at least one output.

**PROVED.**

For \(X=\{0,1\}\), the three nonempty subsets

\[
\{0\},\qquad \{1\},\qquad \{0,1\}
\]

encode three distinct source states although no injective function from three states to \(X\) exists.

**CHECKED.**

This construction gains capacity by importing the power object \(\mathcal P(X)\). It is therefore not a solution to a literal prohibition on external containers.

---

## 8. Algebra of lift and forget

### 8.1 No admitted equations

With two generators and unary constructors, the free term representation is

\[
\{a,b\}\times\{L,F\}^*.
\]

A normal form is simply \((c,w)\), where \(w\) is a finite word. Unary-context composition is concatenation.

**PROVED.** This is the initial term algebra under ordinary homomorphisms. It is countably infinite and validates no equation between \(L\) and \(F\).

### 8.2 One-sided recovery

If \(FL=1\) is admitted, orient it as

\[
FL\longrightarrow\varepsilon.
\]

Length strictly decreases. There are no self-overlapping critical pairs, so reductions are confluent. Every word has a unique normal form

\[
L^mF^n,\qquad m,n\in\mathbb N.
\]

Composition is

\[
(L^mF^n)(L^pF^q)=
\begin{cases}
L^{m+p-n}F^q,&n\le p,\\[1mm]
L^mF^{n-p+q},&n\ge p.
\end{cases}
\]

**PROVED.**

But \(FL=1\) alone is lossy. On \(\mathbb N\), let

\[
L(n)=n+1,\qquad
F(0)=0,\qquad F(n+1)=n.
\]

Then \(FL=1\), while \(0\ne1\) and \(F(0)=F(1)\).

**CHECKED.**

### 8.3 Complete no-loss

Adding equality reflection for \(F\) derives \(LF=1\) by Theorem 4.1. Words then reduce to a single integer exponent:

\[
L^k,\qquad k\in\mathbb Z,
\]

and composition is integer addition.

**PROVED.** The representation \(\{a,b\}\times\mathbb Z\) is the free inverse-word model.

It is not the minimum-cardinality model and does not prove that the ontology is infinite; periodic and finite quotient models remain possible.

---

## 9. Conditional internalization of witnesses

A witnessed distinction does **not** itself supply a same-carrier binary operation. The following is a separate branch.

**ASSUMED.** Let every unordered unequal pair have an internal witness

\[
w:[X]^2\to X,
\]

with:

- injectivity: different pairs have different witnesses;
- weak freshness: \(w(\{x,y\})\notin\{x,y\}\).

These assumptions answer a possible obstruction—retaining the identity of witnesses—but alternatives include a separate witness sort or proof-relevant judgments.

### Theorem 9.1 — finite cap

If \(X\) is finite and \(|X|=n\), then

\[
\binom n2\le n,
\]

so \(n\le3\).

**PROVED.**

Weak freshness excludes \(n=2\). For \(n=3\), the witness is forced:

\[
w(0,1)=2,\qquad
w(0,2)=1,\qquad
w(1,2)=0.
\]

**PROVED.** Under these additional assumptions, the three-state model is unique up to isomorphism.

This does not refute the two-element flat models; it is a different theory.

### Recoverability and Steiner systems

Add the further axiom

\[
w(x,w(x,y))=y
\tag{4}
\]

for distinct \(x,y\), interpreting \(w\) symmetrically.

**ASSUMED.** Equation (4) is not derived from the original brief.

Then the triples

\[
\{x,y,w(x,y)\}
\]

form a Steiner triple system: every pair occurs in exactly one triple.

**PROVED.** Freshness makes the three elements distinct; (4) recovers the remaining endpoint from either endpoint and the witness; functionality gives uniqueness.

For a finite carrier with \(n\ge2\), each point belongs to \((n-1)/2\) triples, and the total number of triples is \(n(n-1)/6\). Therefore

\[
n\equiv1\ \text{or}\ 3\pmod6.
\]

**PROVED, conditional on the internalization and recoverability axioms.**

It would be invalid to promote this congruence to a theorem about witnessed distinction alone.

### Directed witnesses

If witnesses are assigned injectively to ordered pairs, a finite \(n\)-state model requires

\[
n(n-1)\le n.
\]

Thus \(n\le2\), while weak freshness requires at least three states.

**PROVED.** Under directed, injective, weakly fresh internal witnessing, no finite model exists. A countable finite-term witness algebra supplies a model, so the minimum cardinality in the external classical metatheory is \(\aleph_0\).

Again, direction, internality, totality, and freshness are assumptions—not consequences of the original witness.

---

## 10. Mathematical and physical boundaries

### Formal mathematics

In the flat signature containing only constants and unary \(L,F\), every term depends on at most one free variable.

**PROVED.** Structural induction on terms: a constant depends on none, a variable on itself, and applying a unary constructor introduces no new variable.

Therefore no term-definable operation can depend independently on two inputs. Pairing, application, substitution, and tensoring require new constructors or external coding.

The internal-witness branch adds a binary operation, but only after substantial assumptions, and a Steiner operation does not derive:

- variables or binding;
- substitution;
- inference judgments;
- induction or recursion;
- arithmetic;
- proof correctness or semantics.

**REFUTED.** Formal mathematics is not forced by witnessed distinction, lift, and forget.

A free word calculus may externally encode countable syntax, but the encoder, decoder, inference rules, and interpretation are additional structure.

### Finite-dimensional quantum mechanics

“Finite-dimensional” does not mean finitely many states. A qubit already has uncountably many pure states:

\[
z\longmapsto[1:z]\in\mathbb{CP}^1
\]

is injective.

Finite terms over a finite or countable alphabet form a countable set, and a quotient of a countable set remains countable.

**PROVED.** No finite-term calculus of this kind can give a distinct internal finite term to every standard qubit ray.

Allowing arbitrary complex constants, infinite streams, or a completion imports precisely the scalar continuum or external container that was not derived.

The quotient lattice also does not automatically supply quantum logic:

- \(\Pi(3)\cong M_3\) is non-distributive but has no orthocomplementation: an orthocomplement would induce a fixed-point-free involution on its three atoms.
- \(\Pi(4)\) contains \(N_5\), hence is nonmodular, whereas finite-dimensional vector-space subspace lattices are modular.

**PROVED.** Non-distributivity of an erasure lattice is not sufficient evidence of quantum structure.

This only defeats the identification of the natural quotient lattice with quantum logic; it does not prohibit adding quantum structure by postulate.

Still required mathematically are scalars, addition, linearity, an inner product or dagger/positivity structure, tensor products, normalization, admissible dynamics, and phase equivalence. Still required physically are preparation/effect identifications, the Born rule, composition postulates, and empirical validation.

**REFUTED.** Standard finite-dimensional quantum mechanics is forced by the primitive calculus.

**OPEN.** “Without an external container” has no general mathematical meaning yet. Under the precise interpretation “only finite terms over a countable alphabet”, the qubit cardinality obstruction is conclusive.

---

## 11. Provisional round-1 deliverables

### ONE

There is no unconditional unique ONE.

The smallest defensible raw presentation is only

\[
(a,b,\delta:a\#b,L,F),
\]

with no derived equation, closure rule, witness policy, or leastness order.

Under the open transformational reading plus admitted recovery:

\[
FL=1,\quad F\text{ injective}
\quad\Longrightarrow\quad
LF=1.
\]

Thus \(F=L^{-1}\), one operation symbol is eliminable, and no genuine forgetting remains.

The three-element internal-witness structure is a valid conditional ONE only after admitting totality, same-carrier internalization, injectivity, symmetry, and freshness.

### ALEPH

No single representation survives every interpretation. Three conditional representations do:

1. **Free-word ALEPH**
   \[
   \{a,b\}\times\{L,F\}^*
   \]
   with concatenation and literal word equality.

2. **Inverse-word ALEPH**
   \[
   \{a,b\}\times\mathbb Z
   \]
   with exponent addition, conditional on recovery and complete no-loss.

3. **Contextual ALEPH**
   \[
   A/{\approx_{\mathcal C,\mathcal O}}
   \]
   with equality of all future contextual observations. It is the coarsest faithful quotient for the fixed policy, but changing the policy may invalidate it.

### COSMOS

| Stage | Obstruction | Smallest witness | Repair | What may be forgotten | What must survive |
|---|---|---:|---|---|---|
| Primitive witness | Meaning of witness unspecified | One judgment \(a\#b\) | Choose a semantics | Nothing established | The admitted judgment |
| Repetition | Need terms such as \(L(F(a))\) | Two nested operations | Free term closure | Parentheses only after laws | Operation order |
| Recovery | Names do not imply \(FL=1\) | Two-state identity/swap model | Admit a retraction law | Nothing from the law alone | Source state after \(FL\) |
| Open no-loss | A split forget can collapse a lifted pair | \(1\to2\), or \(2\to3\) if source is distinguished | Require \(F\) injective | Only reversible presentation | Every unequal lifted state |
| Joint observation | Individual views may be lossy | Three-state paired-view model | Joint monicity | Per-view distinctions | Combined view |
| Fixed future | Current quotient may be split later | Three-state \(o,g\) model | Contextual congruence | Contextually invisible distinctions | Every \(o\circ c\) result |
| Dynamic future | Later policies refine earlier ones | A two-state collapsed fibre | Provenance or version history | Old views | Refinement data |
| Internal witnesses | Witness identity must itself survive | Three states | Witness sort or constructor | Arbitrary witness labels | Endpoint incidence |
| Recoverable witnesses | Witness must recover its pair | Three-state triple | Steiner operation | Orientation under symmetry | Pair/block incidence |
| Formal mathematics | Unary terms cannot combine inputs | Any genuinely binary constructor | Syntax, binding, inference, recursion | Presentation details | Derivability |
| Quantum mathematics | Qubit rays exceed finite-term cardinality | One qubit | Scalars, completion, dagger, tensor | Gauge-equivalent descriptions | Probabilities and composition |

---

## 12. Formal artifacts

The following Lean 4 artifact is a proposed formalization. It has not been compiled, so its artifact status is **OPEN**.

```lean
import Mathlib

theorem split_injective_is_inverse
    {X Y : Type*}
    (L : X → Y) (F : Y → X)
    (hFL : Function.LeftInverse F L)
    (hF : Function.Injective F) :
    Function.RightInverse F L := by
  intro y
  apply hF
  exact hFL (F y)
```

The following Python checker is exact source but unexecuted here; execution status is **OPEN**.

```python
from itertools import product, combinations

def injective(f):
    return len(set(f)) == len(f)

# Exhaustive finite check of:
# F ∘ L = id and injective F  ==>  L ∘ F = id.
for nx in range(1, 4):
    for ny in range(1, 4):
        for L in product(range(ny), repeat=nx):
            for F in product(range(nx), repeat=ny):
                split = all(F[L[x]] == x for x in range(nx))
                if split and injective(F):
                    assert all(L[F[y]] == y for y in range(ny))

# Smallest target-level split-but-lossy example.
L12 = (0,)
F12 = (0, 0)
assert F12[L12[0]] == 0
assert F12[0] == F12[1]

# Source-distinguished 2-to-3 example.
L23 = (0, 1)
F23 = (0, 1, 0)
assert all(F23[L23[x]] == x for x in range(2))
assert F23[0] == F23[2]

# Recovery is independent of injectivity.
identity = (0, 1)
swap = (1, 0)
assert injective(identity) and injective(swap)
assert swap[identity[0]] != 0

# Joint monicity is strictly weaker than componentwise monicity.
L = (0, 0, 1)
F = (0, 1, 1)
assert not injective(L)
assert not injective(F)
assert injective(tuple(zip(L, F)))

# Three-state future-context obstruction.
o = (0, 0, 1)
g = (0, 2, 2)
assert o[0] == o[1]
assert o[g[0]] != o[g[1]]
assert all(g[g[x]] == g[x] for x in range(3))

def reduce_FL(word):
    """Unique normal form for the rule FL -> empty."""
    stack = []
    for s in word:
        if stack and stack[-1] == "F" and s == "L":
            stack.pop()
        else:
            stack.append(s)
    return "".join(stack)

for n in range(9):
    for w in map("".join, product("LF", repeat=n)):
        nf = reduce_FL(w)
        assert "FL" not in nf
        assert nf == "L" * nf.count("L") + "F" * nf.count("F")

# FL=id does not prevent loss: c and LF(c) remain distinct,
# while applying F makes them equal.
assert reduce_FL("") != reduce_FL("LF")
assert reduce_FL("F") == reduce_FL("FLF")

def internal_witness_count(n, fresh):
    pairs = list(combinations(range(n), 2))
    count = 0
    for values in product(range(n), repeat=len(pairs)):
        if len(set(values)) != len(values):
            continue
        if fresh and any(v in pair for pair, v in zip(pairs, values)):
            continue
        count += 1
    return count

assert internal_witness_count(2, False) == 2
assert internal_witness_count(3, False) == 6
assert internal_witness_count(4, False) == 0
assert internal_witness_count(2, True) == 0
assert internal_witness_count(3, True) == 1
```

```ledger
{
  "admitted_primitives": [
    "External metatheory with finite sets, functions, equality, finite words, cardinal arithmetic, and ordinary proof; none is claimed to be derived internally.",
    "A raw presentation consisting of endpoint expressions a and b, a primitive judgment a#b, and operation symbols L and F.",
    "For the open transformational branch, every unequal pair is assumed potentially witnessable and lawful maps are interpreted as equality-reflecting.",
    "For the recovery branch, F composed with L equals the identity is admitted rather than derived.",
    "For the contextual branch, a set of observations and a composition-closed monoid of future contexts are externally specified.",
    "For the internal-witness branch, same-carrier totality, symmetry, injectivity, and freshness of the witness operation are additional assumptions.",
    "Recoverability w(x,w(x,y))=y is an additional assumption used only for the Steiner-system result."
  ],
  "derived_structures": [
    {
      "structure": "Inverse lift/forget pair",
      "derivation": "A split forget map that reflects equality is an isomorphism."
    },
    {
      "structure": "Finite permutation dynamics",
      "derivation": "Open-future transformational no-loss makes every finite lawful endomap injective and hence bijective."
    },
    {
      "structure": "Jointly faithful views",
      "derivation": "Under an observational semantics, injectivity of x mapped to (Lx,Fx) is sufficient and is strictly weaker than componentwise injectivity."
    },
    {
      "structure": "Contextual equivalence",
      "derivation": "Closure under future contexts is required to prevent a later context from distinguishing an erased pair."
    },
    {
      "structure": "Interval of lawful quotient kernels",
      "derivation": "For a fixed contextual policy, lawful deterministic kernels are exactly the equivalence relations between equality and contextual equivalence."
    },
    {
      "structure": "Free word algebra",
      "derivation": "With no equations, unary contexts are finite words in L and F and compose by concatenation."
    },
    {
      "structure": "One-sided normal-form calculus",
      "derivation": "Under FL=1, words have unique normal forms L^m F^n."
    },
    {
      "structure": "Inverse-word calculus",
      "derivation": "Complete no-loss plus FL=1 derives LF=1, giving integer-exponent normal forms."
    },
    {
      "structure": "Finite provenance lower bound",
      "derivation": "A side record must distinguish every member of each fibre of a forgetful map."
    },
    {
      "structure": "Conditional Steiner triple system",
      "derivation": "Same-carrier symmetric fresh witnessing plus endpoint recoverability makes every pair belong to a unique triple."
    }
  ],
  "necessity_witnesses": [
    "The one-to-two split map L(*)=0 and F(0)=F(1)=* is the smallest target-level split-but-lossy example.",
    "If the initial distinction must be in the source, X={0,1}, Y={0,1,2}, L=(0,1), F=(0,1,0) is the smallest finite split-but-lossy example.",
    "L=id and F=swap on two states shows that no-loss does not derive FL=id.",
    "The three-state maps L=(0,0,1) and F=(0,1,1) have an injective paired view although neither component is injective.",
    "The observation o=(0,0,1) and idempotent context g=(0,2,2) show that current observational equivalence need not survive future contexts.",
    "A fibre of size m requires at least m record labels.",
    "The quotient of two swapped points to one point has no symmetry-invariant representative.",
    "Six unordered pairs cannot inject into a four-state carrier, giving the finite internal-witness cap.",
    "A qubit has uncountably many rays while a finite-term language over a countable alphabet is countable."
  ],
  "successful_erasures": [
    "Cancellation of FL after the recovery equation has been admitted.",
    "Cancellation of both FL and LF after complete no-loss derives invertibility.",
    "Erasure of contextual-equivalence representatives for a fixed composition-closed future policy.",
    "Elimination of F from the signature when it is provably the inverse of L.",
    "Erasure of deterministic functionality by relational denotation, provided a power object is introduced."
  ],
  "rejected_erasures": [
    "Any noninjective transformational forget operation under open-ended future witnessability.",
    "A quotient based only on present observations when admissible future contexts may expand.",
    "Discarding provenance while demanding arbitrary later refinement of a collapsed fibre.",
    "Selecting a canonical representative for every quotient without extra order, rewriting, choice, or symmetry breaking.",
    "Treating same-carrier internal witnesses, symmetry, freshness, or recoverability as consequences of the primitive witnessed distinction.",
    "Treating minimum cardinality, ordinary initiality, and embedding-initiality as interchangeable meanings of least."
  ],
  "counterexamples": [
    "The two nonisomorphic two-state models with identity operations and transposition operations refute uniqueness of a minimum-cardinality inverse model.",
    "There is no initial object among distinction-preserving embeddings into both the identity and transposition models.",
    "The identity/swap model refutes derivability of FL=id from injectivity.",
    "The selective-witness two-to-three model refutes the implication from preservation of declared witnesses to injectivity.",
    "The natural-number successor and clipped predecessor satisfy FL=id but collapse 0 and 1.",
    "The three-state joint-view model refutes the assertion that every individually lossy view destroys total information.",
    "The three-state observation/context model refutes quotienting by present observations alone.",
    "The relational three-to-two example refutes the assertion that every lossless denotation must be an injective function, while explicitly importing a power object.",
    "The two-element flat models refute any unconditional claim that an internal three-state witness algebra is forced.",
    "The finite models and countability argument refute forced emergence of formal mathematics or standard qubit mechanics."
  ],
  "surviving_conjectures": [],
  "unresolved_metatheoretical_commitments": [
    "Whether a witness is a proposition, proof object, observation, morphism, token, or state.",
    "Whether witnessed distinction entails metatheoretic inequality and whether apartness is tight, symmetric, or decidable.",
    "Whether lift and forget are transformations, simultaneous views, typed maps between levels, relations, or rewrite steps.",
    "Which future witnesses, observations, and contexts are admissible.",
    "Whether witnesses inhabit the state carrier, a separate sort, or only the metatheory.",
    "Which notion of least is intended: cardinal minimum, initial object, embedding-initial object, minimum signature, or resource optimum.",
    "What internal, external, and container mean.",
    "Whether faithful reconstruction means syntactic encoding, internal interpretation, or one-representation-per-semantic-state extensionality.",
    "Which meaning of finite quantum mechanics is intended.",
    "Whether dynamic witness expansion has a canonical optimal provenance construction.",
    "Whether the proposed Lean code compiles and the Python checker executes successfully."
  ],
  "claims": [
    {
      "statement": "The raw language does not specify enough structure to define a unique least model.",
      "status": "OPEN"
    },
    {
      "statement": "Under open transformational future witnessability, no-loss is exactly injectivity.",
      "status": "PROVED"
    },
    {
      "statement": "Every lawful endomap on a finite open-future carrier is a permutation.",
      "status": "PROVED"
    },
    {
      "statement": "Preservation of an incomplete declared witness relation implies injectivity.",
      "status": "REFUTED"
    },
    {
      "statement": "Joint observational faithfulness is strictly weaker than componentwise injectivity, with a minimal three-state separator.",
      "status": "PROVED"
    },
    {
      "statement": "F composed with L equals the identity follows merely from no-loss or from the operation names.",
      "status": "REFUTED"
    },
    {
      "statement": "A split forget map that reflects equality is an isomorphism.",
      "status": "PROVED"
    },
    {
      "statement": "Recovery plus complete open-future no-loss permits genuine erasure.",
      "status": "REFUTED"
    },
    {
      "statement": "The displayed one-to-two and two-to-three split-loss tables satisfy their stated equations and collisions.",
      "status": "CHECKED"
    },
    {
      "statement": "Minimum cardinality does not determine a unique inverse lift/forget model.",
      "status": "PROVED"
    },
    {
      "statement": "There is no initial inverse model under distinction-preserving embeddings.",
      "status": "PROVED"
    },
    {
      "statement": "Under ordinary homomorphisms, the free inverse model on two named generators is {a,b} times the integers.",
      "status": "PROVED"
    },
    {
      "statement": "Contextual equivalence is the coarsest quotient preserving a fixed composition-closed family of future observations.",
      "status": "PROVED"
    },
    {
      "statement": "The three-state future-context table invalidates a quotient based only on current observations.",
      "status": "CHECKED"
    },
    {
      "statement": "A side record making a finite forgetful view injective needs at least the maximum fibre size, and this bound is tight.",
      "status": "PROVED"
    },
    {
      "statement": "Lossless relational denotation is equivalent to injectivity into a power set, with capacity at most 2 to the power |X|.",
      "status": "PROVED"
    },
    {
      "statement": "Without equations, the free unary calculus has finite-word normal forms and concatenation composition.",
      "status": "PROVED"
    },
    {
      "statement": "Under FL=1, words have unique normal forms L^m F^n with the displayed composition law.",
      "status": "PROVED"
    },
    {
      "statement": "FL=1 alone prevents loss of all future distinctions.",
      "status": "REFUTED"
    },
    {
      "statement": "Under complete no-loss and FL=1, integer-exponent normal forms are valid.",
      "status": "PROVED"
    },
    {
      "statement": "Same-carrier injective witnessing of every unordered pair is forced by the primitive witnessed distinction.",
      "status": "ASSUMED"
    },
    {
      "statement": "A finite carrier with an injective internal witness for every unordered pair has at most three elements.",
      "status": "PROVED"
    },
    {
      "statement": "Under internality, injectivity, symmetry, and weak freshness, the unique finite model has three elements.",
      "status": "PROVED"
    },
    {
      "statement": "Under symmetric fresh endpoint-recoverable internal witnessing, finite cardinalities are congruent to 1 or 3 modulo 6.",
      "status": "PROVED"
    },
    {
      "statement": "The modulo-6 restriction follows from witnessed distinction alone.",
      "status": "REFUTED"
    },
    {
      "statement": "Under directed injective weakly fresh internal witnessing, no finite model exists.",
      "status": "PROVED"
    },
    {
      "statement": "In the flat unary signature every term depends on at most one free variable.",
      "status": "PROVED"
    },
    {
      "statement": "Formal mathematics is forced by witnessed distinction, lift, and forget.",
      "status": "REFUTED"
    },
    {
      "statement": "A finite-term countable calculus can assign a distinct internal term to every standard qubit ray.",
      "status": "REFUTED"
    },
    {
      "statement": "The partition lattice of candidate erasures automatically supplies finite-dimensional quantum logic.",
      "status": "REFUTED"
    },
    {
      "statement": "Standard finite-dimensional quantum mechanics is forced by the primitive calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "The no-external-container requirement has a sufficiently precise general mathematical definition in the present brief.",
      "status": "OPEN"
    },
    {
      "statement": "The Lean and Python artifacts have been executed successfully.",
      "status": "OPEN"
    }
  ]
}
```