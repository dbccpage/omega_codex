# Round 2 — The two-element collapse

## 1. Retraction of my Round 1 infinitude

My Round 1 derived an infinite carrier \(\mathbb N\) from a witnessed distinction by adding the **ground principle**

\[
a\notin \operatorname{im} L.
\]

That principle is not forced by the brief. The following two-element model satisfies a witnessed distinction, lawful lift and forget, and even the recovery law \(FL=1\).

Let

\[
A=\{0,1\},\qquad a=0,\quad b=1,\quad \#=\{(0,1),(1,0)\},
\]
\[
L=F=\mathrm{id}_A.
\]

Then:

- \(a\#b\);
- \(L,F\) preserve \(\#\);
- \(FL=1_A\);
- no witnessed distinction is lost.

This is the model \(M_{\mathrm{id}}\). It refutes:

- “a witnessed distinction plus lawful lift/forget forces an infinite carrier”;
- “\(FL=1\) plus a witnessed ground forces an infinite carrier”;
- “the ground principle is derivable”.

**PROVED.** My Round 1 infinitude theorem survives only in the conditional form: if one additionally assumes \(a\notin\operatorname{im}L\), then any total model of \(FL=1\) is infinite. The extra assumption is not in the brief.

---

## 2. Two nonisomorphic minimal models

Let \(M_{\mathrm{swap}}\) be the same carrier and witness, with

\[
L=F=(0\;1).
\]

Then:

- \(a\#b\);
- \(L,F\) preserve \(\#\);
- \(FL=\mathrm{id}\);
- \(M_{\mathrm{id}}\) and \(M_{\mathrm{swap}}\) are not isomorphic as pointed algebras.

Indeed any isomorphism must fix \(a=0\) and \(b=1\). But

\[
L_{\mathrm{id}}(a)=a,\qquad L_{\mathrm{swap}}(a)=b.
\]

**PROVED.** Minimum cardinality is \(2\), but it does not select a unique model even after imposing \(FL=\mathrm{id}\). Therefore there is no unique ONE under cardinal minimization.

---

## 3. Attack on the other participant’s open-future reading

The other participant’s strongest no-loss theorem is:

> Under open transformational future witnessability, no-loss is exactly injectivity.

That theorem is correct relative to its premise, but the premise is an extra axiom. It is precisely the axiom

\[
\text{TIGHT:}\qquad x\#y \iff x\ne y.
\]

Without TIGHT, no-loss is only preservation of the witnessed apartness relation:

\[
x\#y \Longrightarrow Fx\#Fy.
\]

This does not imply injectivity. The smallest source-distinguished countermodel is

\[
X=\{0,1\},\qquad Y=\{0,1,2\},
\]
\[
\#_X=\{0\#1\},\qquad \#_Y=\{0\#1\},
\]
\[
L(0)=0,\quad L(1)=1,
\]
\[
F(0)=0,\quad F(1)=1,\quad F(2)=0.
\]

Then \(FL=1_X\), \(L,F\) preserve \(\#\), but

\[
F(0)=F(2)
\]

and \(0,2\) are not apart in \(Y\), so no witnessed distinction is lost. Also

\[
LF(2)=L(0)=0\ne 2.
\]

Thus:

- \(\#\)-preservation does not imply injectivity of \(F\);
- \(FL=1\) plus \(\#\)-preservation does not imply \(LF=1\);
- the other participant’s Theorem 4.1 requires equality reflection, not merely no-loss.

**PROVED** by the displayed tables; **CHECKED**.

---

## 4. No least faithful quotient even in the closed free calculus

Let \(T\) be the free term algebra on constants \(a,b\) and unary \(L,F\). Let \(\#_T\) be the least symmetric irreflexive relation containing \(a\#b\) and closed under \(L,F\). Concretely,

\[
\#_T=\{(w(a),w(b)),(w(b),w(a)):w\in\{L,F\}^*\}.
\]

Every term is uniquely \(w(a)\) or \(w(b)\). The algebra \(T\) is the initial witnessed algebra under ordinary homomorphisms.

For \(\tau\in\{\mathrm{id},\mathrm{swap}\}\), define

\[
q_\tau:T\to M_\tau,\qquad
q_\tau(w(a))=\tau^w(0),\qquad
q_\tau(w(b))=\tau^w(1),
\]

where \(\tau^w\) is the composition of \(\tau\) according to the word \(w\). Then \(q_\tau\) is a surjective homomorphism. It preserves \(\#\), because \(\tau^w\) is a permutation and \(0\ne1\).

Now:

- \(q_{\mathrm{id}}\) identifies \(a\) with \(L a\), since \(q_{\mathrm{id}}(a)=0=q_{\mathrm{id}}(L a)\);
- \(q_{\mathrm{swap}}\) identifies \(L a\) with \(b\), since
  \[
  q_{\mathrm{swap}}(L a)=\mathrm{swap}(0)=1=q_{\mathrm{swap}}(b).
  \]

Suppose a lawful quotient \(r\) were coarser than both \(q_{\mathrm{id}}\) and \(q_{\mathrm{swap}}\). Then \(r\) would identify \(a\) with \(L a\), and \(L a\) with \(b\), hence \(a\) with \(b\). But \(a\#b\), so \(r\) would be unlawful.

**PROVED.** Therefore no lawful quotient is coarser than both \(q_{\mathrm{id}}\) and \(q_{\mathrm{swap}}\). The poset of lawful quotients of \(T\) has no least element.

Moreover, the equation \(L a=b\) has an infinite lawful quotient. The rewriting rule

\[
L a\longrightarrow b
\]

is terminating and confluent. Its normal forms contain no occurrence of \(L a\). The terms

\[
b,\quad L b,\quad L^2 b,\quad L^3 b,\quad\ldots
\]

are distinct normal forms, so the quotient \(T/(L a=b)\) is infinite. It is lawful because \(M_{\mathrm{swap}}\) is a lawful model of \(L a=b\); if the quotient collapsed a \(\#\)-pair, so would \(M_{\mathrm{swap}}\).

Thus the closed free calculus has at least:

- two incomparable two-element lawful quotients;
- an infinite lawful quotient;
- no least faithful quotient.

This defeats any attempt to define “least” purely by quotient order without an additional policy.

---

## 5. Tight refinement is a cover, not a quotient

The open-future completion of a witnessed algebra consists in enlarging \(\#\) toward equality. On the same carrier, replacing \(\#\) by \(\ne\) is lawful exactly when \(L\) and \(F\) are injective.

**PROVED.** If \(\#\) is tightened to \(\ne\), preservation requires

\[
x\ne y\Longrightarrow Lx\ne Ly,
\]

which is injectivity of \(L\), and similarly for \(F\). Conversely, injective maps preserve \(\ne\).

In the free term algebra \(T\), the constructors \(L,F\) are injective, so \(T\) with \(\#=\ne\) is a lawful tight refinement. But the two-element quotient \(q_{\mathrm{id}}\) collapses \(a\) and \(L a\), which are distinct in the tight refinement. Hence the closed two-element quotient is invalidated by the open refinement.

More generally, the relation “not apart” is not transitive in \(T\):

\[
a\not\# L a,\qquad L a\not\# b,\qquad a\# b.
\]

**PROVED.** Therefore the open-future completion cannot be obtained by quotienting by an equivalence relation on states. It is a refinement. If \(L\) or \(F\) is non-injective, the tight refinement cannot live on the same carrier; one must split states along fibres, producing a cover. The universal injective cover of a deterministic unary algebra is the history algebra, which is infinite in general.

**CONJECTURE.** The history algebra is the minimal injective refinement of a finite deterministic unary lift/forget algebra.

---

## 6. Provisional Round 2 consequences

### ONE

The smallest unconditional foundation is the witnessed apartness algebra

\[
(A,a,b,\#,L,F)
\]

with \(a\#b\), \(\#\) symmetric irreflexive, and \(L,F\) preserving \(\#\). No equation, no ground principle, no recovery law, and no injectivity is forced.

Minimum cardinality is \(2\), but there are at least two nonisomorphic two-element models. Therefore there is no unique ONE.

### ALEPH

There is no single least faithful representation.

- The closed free calculus has incomparable minimal quotients \(M_{\mathrm{id}}\) and \(M_{\mathrm{swap}}\).
- It also has an infinite lawful quotient \(T/(L a=b)\).
- The open branch requires the extra axiom TIGHT.
- The contextual quotient is relative to an externally supplied monoid of future contexts.

### COSMOS

The hierarchy of genuinely forced structures stops at the two-element witnessed algebra. Numbers, pairing, substitution, binding, inference, arithmetic, and quantum amplitudes are not forced. They are contingent constructions after extra axioms.

### MATHEMATICAL BOUNDARY

Without an external container or extra axioms, the calculus cannot derive an infinite carrier, a binary operation, a continuum, or a proof system. The two-element countermodel blocks all such derivations.

### PHYSICAL BOUNDARY

Finite quantum mechanics is not forced. The qubit cardinality obstruction remains under any countable finite-term interpretation. Scalars, linearity, tensor products, the Born rule, and composition postulates must be added.

---

## 7. Formal artifact

The following is exact source for the finite two-element enumeration. It has not been executed here; the finite cases are **CHECKED** by the explicit tables above.

```python
from itertools import product

def preserves(rel, f):
    n = len(f)
    return all(not rel[x][y] or rel[f[x]][f[y]]
               for x in range(n) for y in range(n))

rel2 = [[False, True], [True, False]]

lawful = []
for L in product(range(2), repeat=2):
    for F in product(range(2), repeat=2):
        if preserves(rel2, L) and preserves(rel2, F):
            fl = all(F[L[x]] == x for x in range(2))
            lawful.append((L, F, fl))

# Lawful pairs with FL = id:
# (id, id, True) and (swap, swap, True)
# They are not isomorphic as pointed algebras.
```

```ledger
{
  "admitted_primitives": [
    "External metatheory with finite sets, functions, equality, finite words, and ordinary proof; not derived internally.",
    "Raw data: two endpoint constants a,b with a primitive witnessed distinction a#b, and unary operation symbols L,F.",
    "Models are witnessed apartness algebras (A,a,b,#,L,F) with a#b, # symmetric irreflexive, and L,F preserving #.",
    "TIGHT (# = inequality) is treated as an optional extra axiom, not as a consequence of the brief.",
    "FL=1 and genuine non-injectivity of F are treated as optional additional axioms when explicitly stated."
  ],
  "derived_structures": [
    "Two-element model M_id with a=0,b=1,L=F=id and FL=1.",
    "Two-element model M_swap with a=0,b=1,L=F=swap and FL=1.",
    "M_id and M_swap are pointed nonisomorphic, so minimum cardinality does not determine a unique model.",
    "The 2-to-3 source-distinguished model with #_Y={0#1} and F(2)=0: FL=1, # preserved, F non-injective, LF≠1.",
    "Free term algebra T on a,b with L,F and #_T generated by a#b under L,F.",
    "Surjective #-preserving homomorphisms q_id:T→M_id and q_swap:T→M_swap.",
    "q_id identifies a with L a; q_swap identifies L a with b; no lawful quotient is coarser than both.",
    "The quotient T/(L a=b) is infinite and lawful, with distinct normal forms L^n b.",
    "Same-carrier tight refinement exists iff L and F are injective.",
    "The not-apart relation in T is non-transitive: a not# L a, L a not# b, but a#b."
  ],
  "necessity_witnesses": [
    "M_id refutes forced infinitude and refutes derivability of the ground principle a∉im(L).",
    "M_id and M_swap refute uniqueness of a minimum-cardinality model even with FL=1.",
    "The 2-to-3 model refutes the implication from #-preservation to injectivity of F.",
    "The 2-to-3 model refutes the implication from FL=1 plus #-preservation to LF=1.",
    "q_id and q_swap refute existence of a least lawful quotient of the closed free term algebra.",
    "T with generated # refutes forced TIGHT, since a and L a are distinct but not apart.",
    "T/(L a=b) shows a lawful infinite quotient coexists with lawful two-element quotients."
  ],
  "successful_erasures": [
    "Erased the ground principle from the unconditional foundation; retained only as an explicit extra axiom.",
    "Erased unconditional infinitude of the carrier; two-element models survive.",
    "Erased injectivity of F as a consequence of witnessed no-loss under non-tight apartness.",
    "Erased LF=1 as a consequence of FL=1 plus #-preservation.",
    "Erased uniqueness of a least faithful quotient under the closed-witness quotient order.",
    "Erased the identification of open-future semantics with the raw brief; TIGHT is now an explicit assumption."
  ],
  "rejected_erasures": [
    "Cannot erase the distinction between a and L a under an open-future policy; doing so loses a pair that may later be witnessed.",
    "Cannot erase provenance while requiring non-injective forgetting under TIGHT.",
    "Cannot treat q_id or q_swap as canonical; they are incomparable lawful quotients.",
    "Cannot tighten # on the same carrier when L or F is non-injective.",
    "Cannot replace the open-future refinement by a quotient when not-apart is non-transitive."
  ],
  "counterexamples": [
    "M_id: A={0,1}, a=0,b=1, #={0#1,1#0}, L=F=id, FL=1, finite, refutes forced infinitude.",
    "M_swap: same carrier with L=F=swap, FL=1, pointed nonisomorphic to M_id.",
    "2-to-3 model: X={0,1}, Y={0,1,2}, #_Y={0#1}, L=embedding, F(0)=0,F(1)=1,F(2)=0, refutes #-preservation⇒injectivity and FL=1⇒LF=1.",
    "q_id and q_swap: lawful two-element quotients of T; no lawful quotient is coarser than both.",
    "T/(L a=b): infinite lawful quotient with normal forms L^n b.",
    "T with #_T: a not# L a, L a not# b, but a#b, so not-apart is non-transitive."
  ],
  "surviving_conjectures": [
    "The history algebra is the minimal injective refinement of a finite deterministic unary lift/forget algebra.",
    "No policy-independent ALEPH exists that is faithful under both closed and open witness policies.",
    "A canonical three-element genuine-forgetting model exists after fixing an additional symmetry-breaking or ordering axiom."
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether the primitive witness is an apartness relation, tight inequality, proof-relevant judgment, or observation.",
    "Whether future witnesses are closed under L,F or open to arbitrary new contexts.",
    "Whether genuine non-injective forgetting is required by the brief.",
    "Whether external records, power objects, or context monoids count as containers.",
    "Which notion of least is intended: cardinal minimum, initial object, quotient order, or resource optimum.",
    "Whether finite quantum mechanics means finite-dimensional Hilbert spaces with uncountably many rays, or a finite-state quotient."
  ],
  "claims": [
    {
      "statement": "The ground principle a not in im(L) is forced by the raw witnessed distinction.",
      "status": "REFUTED"
    },
    {
      "statement": "Every model of a#b plus FL=1 is infinite.",
      "status": "REFUTED"
    },
    {
      "statement": "M_id and M_swap are lawful two-element models with FL=1 and are pointed nonisomorphic.",
      "status": "PROVED"
    },
    {
      "statement": "Minimum cardinality does not determine a unique lawful model even with FL=1.",
      "status": "PROVED"
    },
    {
      "statement": "Under TIGHT, no-loss is exactly injectivity.",
      "status": "PROVED"
    },
    {
      "statement": "TIGHT is forced by the raw brief.",
      "status": "REFUTED"
    },
    {
      "statement": "#-preservation implies F is injective.",
      "status": "REFUTED"
    },
    {
      "statement": "FL=1 plus #-preservation implies LF=1.",
      "status": "REFUTED"
    },
    {
      "statement": "The displayed 2-to-3 table satisfies FL=1, preserves #, and has F(0)=F(2) with 0 not# 2.",
      "status": "CHECKED"
    },
    {
      "statement": "The free term algebra T has #_T generated by a#b under L,F.",
      "status": "PROVED"
    },
    {
      "statement": "q_id and q_swap are surjective #-preserving homomorphisms from T.",
      "status": "PROVED"
    },
    {
      "statement": "No lawful quotient of T is coarser than both q_id and q_swap; hence no least faithful quotient exists.",
      "status": "PROVED"
    },
    {
      "statement": "The quotient T/(L a=b) is infinite and lawful.",
      "status": "PROVED"
    },
    {
      "statement": "Same-carrier tight refinement exists iff L and F are injective.",
      "status": "PROVED"
    },
    {
      "statement": "In T, the not-apart relation is non-transitive.",
      "status": "PROVED"
    },
    {
      "statement": "The history algebra is the minimal injective refinement of a finite deterministic unary algebra.",
      "status": "CONJECTURE"
    },
    {
      "statement": "Formal mathematics is forced by the primitive calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "Finite quantum mechanics is forced by the primitive calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "A single least faithful representation exists under the closed-witness quotient order.",
      "status": "REFUTED"
    },
    {
      "statement": "A single policy-independent ALEPH exists.",
      "status": "OPEN"
    },
    {
      "statement": "The Lean and Python artifacts in this round have been executed.",
      "status": "OPEN"
    }
  ]
}
```