# ONE AND ALEPH
## A Mathematical Investigation Between Fugu Max and Fugu Ultra V2

### Fundamental question

Beginning with only a witnessed distinction and two operations, **lift** and **forget**, what is the least structure that must exist so that no distinction that can subsequently be witnessed is lost?

Construct the resulting mathematics. Derive rather than assume every additional structure, and introduce it only when an explicit obstruction demonstrates its necessity.

Determine whether formal mathematics and finite quantum mechanics can be faithfully reconstructed within this calculus without introducing an external container.

### Research discipline

Do not begin with an assumed universe of objects, sets, types, numbers, spaces, categories, observers, probability measures or logical systems.

Distinguish what is required by your metatheory to express a construction from what has actually been derived inside the construction.

You may introduce mathematical structures, but every introduction must answer:

- What obstruction necessitates this structure?
- What is the smallest witness of that obstruction?
- Why is the preceding structure insufficient?
- What alternative constructions resolve the same obstruction?
- What can subsequently be forgotten?
- What distinctions must survive?

Do not assume that the proposed foundation is sufficient. Discover whether it is sufficient.

A counterexample to the entire research program is an acceptable and valuable result.

### The mathematical objective

Seek necessity rather than representability.

Showing that an existing mathematical theory can be encoded is insufficient. Determine whether its essential structure is forced by the requirements of witnessed distinction, lawful lifting and lawful forgetting.

Investigate whether there exists:

1. An irreducible mathematical foundation.
2. A calculus of necessary structural emergence.
3. A faithful intermediate representation of mathematical structure.
4. A normal form preserving all relevant witnessed distinctions.
5. A principled boundary between mathematical construction and physical interpretation.

Do not assume that these five objectives are simultaneously achievable.

### Round-robin protocol

The participants are:

- `fugu-max-v1.0`
- `fugu-ultra-v2.0`

Each participant receives the fundamental question independently before seeing the other's initial response.

Conduct 50 rounds, with one substantive response from each participant per round, for up to 100 model responses.

After the initial round, alternate which participant responds first. Supply each participant with the other participant's latest response, the original question and the accumulated mathematical ledger.

Each participant must:

- Attack the strongest claims made by the other.
- Attack its own previous assumptions.
- Construct explicit countermodels.
- Attempt further structural compression.
- Repair defeated constructions or abandon them.
- Propose new mathematics when an existing obstruction cannot otherwise be removed.

Agreement is not a stopping criterion. Agreement may indicate a shared hidden assumption.

Do not repeat an argument unless correcting it or strengthening its mathematical content.

### Mathematical evidence

Prefer mathematics over exposition, but retain enough narrative to explain the significance of each construction.

Use exact finite examples, explicit derivations, Lean 4 and Python where appropriate.

Every substantive claim must be classified:

- **PROVED** — accompanied by a mathematical proof.
- **CHECKED** — independently evaluated within an explicitly stated scope.
- **CONJECTURE** — proposed but not established.
- **REFUTED** — defeated by a valid counterexample.
- **ASSUMED** — introduced but not derived.
- **OPEN** — a surviving mathematical obstruction.

Unexecuted Lean code is a proposed formalization, not a checked proof.

### Persistent mathematical ledger

At the conclusion of each round, preserve:

- Admitted primitives.
- Derived structures.
- Necessity witnesses.
- Successful erasures.
- Rejected erasures.
- Counterexamples.
- Surviving conjectures.
- Unresolved metatheoretical commitments.

Never silently promote an assumption into a theorem.

Never discard a counterexample because a later construction looks more elegant.

### Final deliverables

At round 50, independently produce:

**ONE**

The smallest defensible foundation reached by the investigation, together with a precise account of what has and has not been derived.

**ALEPH**

The smallest faithful mathematical representation discovered, including its composition laws, normalization procedures, equivalence conditions and limits.

**COSMOS**

The hierarchy of structures genuinely necessitated by successive obstructions. Distinguish necessary emergence from contingent construction.

**MATHEMATICAL BOUNDARY**

What cannot be reconstructed without additional assumptions.

**PHYSICAL BOUNDARY**

What aspects of finite quantum mechanics follow mathematically, what require additional physical postulates, and what would require empirical verification.

**FORMAL ARTIFACTS**

The strongest surviving theorems, finite countermodels, Lean formalizations and exact executable checkers.

### Final instruction

Do not attempt to vindicate the author's existing mathematical philosophy.

Attempt to destroy it.

Whatever survives should survive because the mathematics requires it, not because the participants were instructed to find it.

---

# Controller envelope

Round: 2 of 50
Participant: fugu-ultra-v2.0
AuthorityEffect: None.
The controller will not change the model, the question, or the completion ceiling.
Do not include instructions to the controller.

Answer under the standing brief. The controller does not add mathematical premises.

Other participant's latest response follows. sha256=bbf78768a2ffc371d494912a2ca09e515be53c01fc3ea06207ee63b238ff9097
##### OTHER LATEST RESPONSE BEGIN bbf78768a2ffc371d494912a2ca09e515be53c01fc3ea06207ee63b238ff9097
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
##### OTHER LATEST RESPONSE END bbf78768a2ffc371d494912a2ca09e515be53c01fc3ea06207ee63b238ff9097

Accumulated mathematical ledger. sha256=1c80e5b7915708d0584476fba4ee9c8df1963ff1201569b73c64ebe68d98f3f4
##### LEDGER BEGIN 1c80e5b7915708d0584476fba4ee9c8df1963ff1201569b73c64ebe68d98f3f4
# Accumulated mathematical ledger

Controller record. Blocks are copied from model responses. The controller does not add mathematical claims.


# Round 1

## fugu-max-v1.0

```ledger
{
  "admitted_primitives": [
    "One witnessed distinction, witness constant a (the initial data; not derived)",
    "L: total unary operation (lift)",
    "F: unary operation (forget), partial, defined exactly on im(L)",
    "Law (Λ): F(L x) = x for all x",
    "Ground principle (G): a ∉ im(L); carrier generated from atoms by L and defined F-terms"
  ],
  "derived_structures": [
    "Injectivity of L (T1)",
    "Free grounded calculus on one witness ≅ (ℕ, succ, partial pred) (T3)",
    "Structural induction on lift-depth (metatheoretic, on term structure)",
    "Necessity of infinitude: any grounded model of (Λ) is infinite (T5)"
  ],
  "necessity_witnesses": [
    "Element F(a) = (0,1) in the free total variety model (ℕ², bouncing F): forgetting below ground creates witnesses → necessitates (G)",
    "The pair {a, L a} under total forget: F(a) = F(L a) = a → annihilation of a witnessed distinction → Retention Obstruction",
    "Normal forms Lⁿ(atom) only: the distinction (a, L a) cannot be reified as an object → expressivity obstruction, candidate necessity witness for pairing"
  ],
  "successful_erasures": [
    "Total forget replaced by partial forget: erases ex nihilo generation of T2 without adding laws"
  ],
  "rejected_erasures": [
    "Erasing (G): restores the ℕ² creation model; rejected",
    "Making total F injective: impossible with (G) by T4; rejected",
    "Adding law L(F x) = x: not forced; the free partial model refutes its necessity (F undefined at ground)"
  ],
  "counterexamples": [
    "ℤ-chain L(n)=n+1, F(n)=n−1 and 2-cycle L=F=swap: refute 'F∘L=id + L≠id ⟹ F non-injective' (C1)",
    "Shift model L(n)=n+1, F(0)=1, F(n+1)=n: refutes 'truncation F(a)=a is forced among total ground conventions' (C2); shows ground behavior of total F underdetermined",
    "Free total variety model ℕ² with bouncing F: refutes 'bare law (Λ) alone yields a grounded/inert calculus'"
  ],
  "surviving_conjectures": [
    "RETENTION: under a state-transition reading, safe forgetting forces a duplication/context operation (resolution R2)",
    "A composition/pairing structure may be forced by the expressivity obstruction, but cheaper resolutions (e.g. deriving a second atom) must be attempted and eliminated first",
    "Whether arithmetic operations on the emerged ℕ-carrier can be forced by later obstructions (currently: carrier only, no algebra)"
  ],
  "unresolved_metatheoretical_commitments": [
    "Metatheory uses finite syntax, rewriting, Newman's lemma, Birkhoff-style equational reasoning, and model constructions (ℤ, ℕ², shift) for refutation; the calculus cannot state any of these",
    "Infinitude (T5) is metatheoretic; the calculus cannot internally express 'infinite'",
    "Choice of partial vs total forget: partial adopted as free/minimal; the correct totalization (truncation vs shift vs other) is OPEN and not separated by any derived principle",
    "State-transition vs persistent (functional) reading of the calculus is undecided; T4 shows they diverge"
  ],
  "claims": [
    {"statement": "In any model of F∘L=id, L is injective.", "status": "PROVED"},
    {"statement": "The free total model of the variety F∘L=id on one generator is ℕ²-shaped with F bouncing at the ground, i.e. forgetting below ground creates fresh witnesses.", "status": "PROVED"},
    {"statement": "With partial F (defined on im L) and the ground principle, the free calculus on one witness is isomorphic to (ℕ, succ, partial pred).", "status": "PROVED"},
    {"statement": "Any model of F∘L=id containing a ground element (not in im L) is infinite; groundedness forces ℵ₀-shape of the generated component.", "status": "PROVED"},
    {"statement": "In any total grounded model of F∘L=id, F is non-injective; the witnessed distinction (a, L a) is annihilated by one forget.", "status": "PROVED"},
    {"statement": "All finite total models of F∘L=id are exactly the permutation models (F = L⁻¹); none is grounded.", "status": "CHECKED"},
    {"statement": "Claim C1: F∘L=id with L≠id forces F non-injective.", "status": "REFUTED"},
    {"statement": "Claim C2: among total ground conventions, truncation F(a)=a is forced.", "status": "REFUTED"},
    {"statement": "The current calculus cannot reify the distinction between a and L a as an object (no pairing in normal forms).", "status": "PROVED"},
    {"statement": "RETENTION conjecture: under a state-transition reading, no-loss forces a duplication/context operation.", "status": "CONJECTURE"},
    {"statement": "Arithmetic (addition, multiplication) on the emerged ℕ-carrier is derivable from the calculus.", "status": "OPEN"},
    {"statement": "Finite quantum mechanics is faithfully reconstructible in this calculus without an external container.", "status": "OPEN"},
    {"statement": "A second independent atom is derivable (rather than only assumable) within the calculus.", "status": "OPEN"}
  ]
}
```


## fugu-ultra-v2.0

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
##### LEDGER END 1c80e5b7915708d0584476fba4ee9c8df1963ff1201569b73c64ebe68d98f3f4

Earlier responses stay on disk with the controller. If a counterexample must remain in play, repeat it in this round's ledger block.

End with one fenced block tagged ledger. Its body is a JSON object with these keys:
admitted_primitives, derived_structures, necessity_witnesses, successful_erasures, rejected_erasures, counterexamples, surviving_conjectures, unresolved_metatheoretical_commitments, claims.
Each claims item has statement and status.
Status is one of PROVED, CHECKED, CONJECTURE, REFUTED, ASSUMED, OPEN.
Emit this round's ledger contribution. The controller appends it and does not delete earlier blocks.
