# Round 2 — Correcting the quotient order, separating future policy from TIGHT, and defeating universal history

## 0. Metatheoretic and semantic audit

**ASSUMED.** This response uses an external classical metatheory containing sets, functions, equality, finite words, congruences, quotients, natural numbers, and ordinary proof. None has been generated internally from one distinction, lift, and forget.

A witnessed distinction does not by itself specify whether witnesses are symmetric propositions, directed judgments, observations, or proof-relevant tokens.

For example,

\[
A=\{0,1\},\qquad W=\{(0,1)\},\qquad L=F=\mathrm{id}
\]

preserves the given directed witness, although \(W\) is not symmetric.

**REFUTED.** Symmetric apartness follows from one witnessed distinction, unless symmetry is included in the definition of “distinction.”

There is also a proof-relevance obstruction. Let two witness tokens \(d_0,d_1\) have the same endpoints \(0,1\), but let a later observation satisfy

\[
\chi(d_0)=0,\qquad \chi(d_1)=1.
\]

Replacing the witness tokens by the truth-valued relation \(0\#1\) merges \(d_0\) and \(d_1\).

**PROVED.** Relational apartness is faithful only if witness identity is proof-irrelevant or is permanently excluded from future observation.

For Sections 1–2, I explicitly adopt the optional same-sorted semantics

\[
(A,a,b,\#,L,F),
\]

where \(\#\) is symmetric and irreflexive, \(a\#b\), and \(L,F:A\to A\) preserve \(\#\). This is an admitted branch, not the uniquely derived foundation.

---

## 1. Exact two-state classification and a typing correction

On

\[
A=\{0,1\},\qquad a=0,\quad b=1,
\]

symmetric irreflexive apartness with \(a\#b\) is inequality. An apartness-preserving self-map must therefore be injective, hence either the identity \(I\) or swap \(S\).

Thus the complete table is

\[
\begin{array}{c|c|c}
L&F&F L=I\\ \hline
I&I&\text{yes}\\
I&S&\text{no}\\
S&I&\text{no}\\
S&S&\text{yes}.
\end{array}
\]

**PROVED.**

- Cardinality \(2\) is minimal in this chosen category.
- There are four pointed two-state models without recovery.
- Exactly \(M_{\mathrm{id}}=(I,I)\) and \(M_{\mathrm{swap}}=(S,S)\) satisfy \(FL=I\).
- They are pointed nonisomorphic: a pointed isomorphism fixes both carrier elements but their \(L\)-actions differ.

The model \(L=I,F=S\) preserves all distinctions but has \(FL=S\).

**REFUTED.** Witness preservation, or the names “lift” and “forget,” entails \(FL=I\).

There is an important same-carrier/typed distinction.

**PROVED.** If \(A\) is finite and \(L,F:A\to A\) satisfy \(FL=I_A\), then \(L\) is injective, hence bijective, and \(F=L^{-1}\). Thus finite same-carrier recovery cannot implement genuine deterministic forgetting.

By contrast, typed maps permit the displayed selective-forgetting example:

\[
X=\{0,1\},\qquad Y=\{0,1,2\},
\]

\[
L(0)=0,\quad L(1)=1,
\]

\[
F(0)=0,\quad F(1)=1,\quad F(2)=0.
\]

Give both carriers only the symmetric distinction between \(0\) and \(1\). Then

\[
FL=I_X,\qquad F(0)=F(2),\qquad LF(2)=0\ne2.
\]

**PROVED.** This typed model preserves all currently declared witnesses while \(F\) is noninjective and \(LF\ne I_Y\). It is not a counterexample inside the finite same-carrier branch.

---

## 2. Initial syntax and the corrected quotient theorem

Let

\[
T=\{w(a),w(b):w\in\{L,F\}^{*}\}
\]

be the raw unary term algebra with no equations. Generate apartness by

\[
w(a)\#_T w(b),\qquad w(b)\#_T w(a)
\]

for every word \(w\).

### Initiality

**PROVED.** \(T\) is initial among pointed same-sorted unary apartness algebras with witness-preserving \(L,F\).

A homomorphism into a target is forced recursively by evaluation of words. Repeated preservation of the target witness shows that every generated \(\#_T\)-pair remains apart. This gives existence and uniqueness.

This initiality is an external theorem: the finite-word carrier used to construct \(T\) has not been internalized.

Since \(T\) is countably infinite:

**PROVED.** If “faithful” means reflecting equality of every raw term, every faithful representation of \(T\) is injective and has cardinality at least \(\aleph_0\); \(T\) attains the bound.

### Quotient-order correction

Call a congruence \(\theta\) lawful when

\[
x\#_T y\Longrightarrow \neg(x\mathrel{\theta}y).
\]

Under ordinary inclusion of congruence kernels, equality \(\Delta_T\) is lawful and is the least congruence.

**REFUTED.** Lawful congruences have no least element under standard kernel inclusion.

Also, the two finite quotient maps below are not “faithful” to raw equality. They are only witness-preserving.

Let

\[
q_{\mathrm{id}}:T\to M_{\mathrm{id}},
\qquad
q_{\mathrm{swap}}:T\to M_{\mathrm{swap}}
\]

be evaluation. Their kernels are lawful, but

\[
a\mathrel{\ker q_{\mathrm{id}}}La,
\qquad
La\mathrel{\ker q_{\mathrm{swap}}}b.
\]

Any congruence containing both kernels identifies \(a\) with \(b\), contradicting \(a\#_T b\).

**PROVED.** There is no greatest lawful congruence and therefore no coarsest witness-preserving quotient. Equivalently, \(q_{\mathrm{id}}\) and \(q_{\mathrm{swap}}\) have no common lawful coarsening.

The order-independent formulation is preferable: the identity quotient is finest, while no coarsest lawful quotient exists.

More generally, if \(\mathcal A\) is the family of lawful congruences, then:

\[
\boxed{\text{A greatest lawful congruence exists }
\Longleftrightarrow
\bigvee_{\theta\in\mathcal A}\theta\text{ is lawful}.}
\]

**PROVED.** If the join is lawful, it contains every lawful congruence. Conversely, any greatest lawful congruence must equal their join.

The smallest relational obstruction uses three points \(a,c,b\), with only \(a\#b\). Merging \(a\) with \(c\) is lawful, and merging \(c\) with \(b\) is lawful, but their join collapses \(a\) with \(b\).

**PROVED.** Three points are minimal for failure of a greatest apartness-respecting equivalence. In \(T\), \(c=La\) realizes this obstruction.

### Infinite lawful quotient

Orient the equation \(La=b\) as

\[
La\longrightarrow b.
\]

The rule decreases term size and has no critical overlaps, so it is terminating and confluent. The terms

\[
b,Lb,L^2b,\ldots
\]

are distinct irreducible normal forms.

Moreover, \(M_{\mathrm{swap}}\) satisfies \(La=b\) while keeping every generated \(\#_T\)-pair apart. Therefore the equational quotient cannot collapse a generated apart pair.

**PROVED.** \(T/(La=b)\) is infinite and lawful. Hence finite and infinite lawful quotients coexist, although there is no coarsest one.

---

## 3. Future witnessability is a policy, not current TIGHT

Let \(W\subseteq{\ne_A}\) be the current witness relation. Define the **unrestricted endpoint-future policy** to mean that every unequal pair is independently admissible as a later witness. A map \(q:A\to Q\) is robust when it identifies no pair appearing in any such extension.

Then:

\[
\boxed{q\text{ is robust under unrestricted endpoint futures}
\iff q\text{ is injective}.}
\]

**PROVED.** If \(q(x)=q(y)\) for \(x\ne y\), extend \(W\) by \((x,y)\). Conversely, an injective map identifies no unequal pair under any extension.

This is not logically the same premise as current TIGHT, \(W=\ne_A\). For example, on

\[
A=\{0,1,2\},\qquad
W=\{(0,1),(1,0)\},
\]

the identity map is robust under every future extension although \(W\ne{\ne_A}\).

**REFUTED.** Unrestricted future witnessability is identical to asserting current TIGHT. They have the same separation consequence for robust maps, but one is a modal policy and the other a present relation.

There is a second policy fork. Suppose future witness relations must remain irreflexive and be preserved by the existing operations. Let

\[
F(0)=0,\qquad F(1)=1,\qquad F(2)=0,
\]

with current witness \(0\#1\). No admissible \(F\)-stable irreflexive extension can contain \(0\#2\), because preservation would imply

\[
F(0)\#F(2),\quad\text{i.e.}\quad 0\#0.
\]

Thus \(F\) loses no distinction permitted by this operation-closed policy, despite being noninjective.

**REFUTED.** Robustness under all operation-closed future witness extensions necessarily implies injectivity.

Consequently, the phrase “can subsequently be witnessed” must specify whether potential witnesses are unrestricted or constrained by existing operations.

### Recovery and unrestricted no-loss

For typed maps \(L:X\to Y\), \(F:Y\to X\), suppose

\[
FL=I_X
\]

and unrestricted future no-loss makes \(F\) injective. Then

\[
F(L(Fy))=Fy.
\]

Injectivity of \(F\) gives \(L(Fy)=y\).

**PROVED.** Recovery plus unrestricted future no-loss makes \(L\) and \(F\) inverse isomorphisms. Genuine deterministic forgetting disappears.

### Exact provenance cost

For a finite map \(f:X\to Y\), attach a record \(r:X\to R\). Then

\[
x\longmapsto (f(x),r(x))
\]

is injective exactly when \(r\) is injective on every fibre of \(f\).

Therefore

\[
|R|\geq \max_{y\in Y}|f^{-1}(y)|,
\]

and the bound is attained by indexing each fibre.

**PROVED.** Maximum fibre size is the exact finite side-record bound. However, \(R\), the product \(Y\times R\), and the indexing are externally supplied structures.

---

## 4. Contextual equivalence and a correction to my previous interval claim

Assume a carrier \(A\), deterministic transitions \(\Gamma\), and observations \(o:A\to D_o\) are externally supplied. Define

\[
x\equiv_\Gamma y
\iff
\forall w\in\Gamma^*\;\forall o,\quad o(w(x))=o(w(y)).
\]

**PROVED.** \(\equiv_\Gamma\) is the greatest transition-stable equivalence contained in current observational equivalence.

It is an equivalence, and prefixing a context proves transition stability. Conversely, if \(E\) is transition-stable and \(E\)-related states have the same current observations, induction on context length gives \(E\subseteq{\equiv_\Gamma}\).

A previous claim that *every* equivalence between equality and contextual equivalence is a lawful quotient was too strong.

Take

\[
A=\{0,1,2\},
\]

let every observation be constant, and let

\[
g=(0,2,2).
\]

Then contextual equivalence is universal. But the equivalence with classes

\[
\{0,1\},\qquad\{2\}
\]

is not stable, because \(0\sim1\) while

\[
g(0)=0\not\sim2=g(1).
\]

**REFUTED.** All equivalences contained in contextual equivalence are quotient kernels.

**PROVED.** The lawful deterministic quotient kernels are exactly the **transition-stable** equivalences contained in contextual equivalence.

### Minimal future-context obstruction

Let

\[
A=\{0,1,2\},\qquad o=(0,0,1),
\]

\[
L=(0,2,2),\qquad F=(0,1,2).
\]

Although \(o(0)=o(1)\),

\[
o(L0)=0,\qquad o(L1)=1.
\]

**PROVED.** Quotienting \(0\) and \(1\) using only current observations destroys a future distinction.

Three states are minimal: on a two-state carrier, an observation agreeing on the two distinct states is constant, so no deterministic transition can make their observations differ later.

**PROVED.** Three states are minimal for this present-versus-future observational obstruction.

For finite \(A\), set

\[
E_0=\bigcap_o\ker(o),
\qquad
E_{n+1}
=
E_0\cap
\bigcap_{g\in\Gamma}(g\times g)^{-1}(E_n).
\]

**PROVED.** \(E_n\) is agreement under contexts of length at most \(n\). The descending partition sequence stabilizes after finitely many proper refinements, and its fixed point is \(\equiv_\Gamma\).

A contextual setoid \((A,\equiv_\Gamma)\) avoids choosing representatives, but it does not eliminate the external carrier, observations, or finite-word context container.

---

## 5. The universal-history conjecture fails

For an endomap \(f:A\to A\), define an injective cover to be

\[
(H,g,p),
\]

where \(g:H\to H\) is injective, \(p:H\twoheadrightarrow A\), and

\[
pg=fp.
\]

A morphism \(h:(H,g,p)\to(K,k,q)\) satisfies

\[
hg=kh,\qquad qh=p.
\]

Take

\[
A=\{0,1\},\qquad f(0)=f(1)=0.
\]

Define

\[
K=\{0,1\}\times\mathbb N,\qquad
g(i,n)=(i,n+1),
\]

and

\[
p(i,0)=1,\qquad p(i,n)=0\quad(n>0).
\]

This is an injective cover. The ray swap

\[
\sigma(i,n)=(1-i,n)
\]

is a fixed-point-free cover automorphism.

If an initial cover \(U\) existed, its unique morphism \(h:U\to K\) would also have to equal \(\sigma h\). Since \(U\) is nonempty and \(\sigma\) has no fixed points, this is impossible.

**REFUTED.** The natural category of injective covers has an initial universal history object.

The one-ray cover

\[
H=\mathbb N,\qquad g(n)=n+1,
\]

\[
p(0)=1,\qquad p(n)=0\quad(n>0)
\]

is inclusion-minimal: any forward-closed subcover surjecting onto \(A\) must contain \(0\), hence every natural number. Nevertheless it has two distinct morphisms into the double-ray cover, selecting either ray.

**PROVED.** Inclusion-minimality does not imply categorical universality or canonicity.

A conditional infinitude result survives.

**PROVED.** If \(A\) is finite and \(f:A\to A\) is noninjective, every surjective semiconjugate injective cover has infinite carrier.

If \(H\) were finite, injective \(g\) would be surjective, and therefore

\[
A=p(H)=p(gH)=f(pH)=f(A),
\]

making finite \(f\) surjective and hence injective, a contradiction.

State splitting is only one repair. Side records, partial maps, relations, multiple jointly faithful views, or restrictions on future witnesses are alternatives.

**REFUTED.** A noninjective operation necessarily forces a history cover without further requirements.

---

## 6. Unary structure cannot internally produce faithful pairing

In a signature with constants and only unary state-valued operations:

**PROVED.** Every term \(t(x_1,\ldots,x_n)\) is constant or syntactically depends on at most one variable.

Variables and constants have support of size at most one, and applying a unary constructor cannot increase support.

Consequently, on any carrier with at least two elements, a binary term \(p(x,y)\) ignores at least one input and cannot be injective on ordered pairs.

**REFUTED.** A faithful state-valued pairing operation is term-definable from \(L\) and \(F\) alone.

Even if pairing is added primitively, a same-carrier injection

\[
A^2\hookrightarrow A
\]

on finite \(A\) with \(|A|>1\) would imply \(|A|^2\le |A|\), which is impossible.

**PROVED.** Finite faithful pairing requires a larger output sort, while same-carrier faithful pairing requires an infinite carrier.

Possible repairs include a primitive binary constructor, a separate syntax-node sort, an evaluator with program codes, relational encoding into a power object, or external Gödel coding. None is necessitated by the primitive unary data.

### Conditional normal forms

With no equations, contexts are finite words

\[
w\in\{L,F\}^*
\]

and compose externally by concatenation.

With \(FL=1\), orient the word rule

\[
FL\longrightarrow\varepsilon.
\]

It terminates and has no critical overlaps. Every word has a unique normal form

\[
N(m,n)=L^mF^n.
\]

Writing composition as concatenation,

\[
N(m,n)N(p,q)
=
N(m+p-k,n+q-k),
\qquad
k=\min(n,p).
\]

**PROVED.** These are the unique one-sided inverse normal forms and their exact composition law.

If unrestricted no-loss additionally makes \(F\) injective, then \(LF=1\), and words reduce to integer powers \(L^z\).

**PROVED.** The inverse-word calculus emerges only after recovery and unrestricted no-loss are both imposed.

The word carrier, concatenation, and rewriting are still metatheoretic. The raw calculus has no internal sort of context codes and no internal binary concatenation operation.

---

## 7. Provisional Round-2 synthesis

### ONE

**REFUTED.** The two-element apartness algebra is the unconditional foundation. It is cardinal-minimal only after assuming a carrier, symmetric irreflexive apartness, total same-carrier operations, and witness preservation.

Within that branch there are three incompatible notions of least:

1. **Cardinal ONE:** a nonunique two-state model.
2. **Initial ONE:** the countably infinite free term algebra \(T\).
3. **Open-future ONE:** an injective representation of raw terms, again requiring at least \(\aleph_0\).

**OPEN.** No ontology-independent ONE has been selected by the raw brief.

### ALEPH

The smallest faithful representation is policy-indexed:

- raw equality reflection gives \(T\), of cardinality \(\aleph_0\);
- incomplete apartness gives many quotients but no coarsest lawful quotient;
- unrestricted future witnessability permits only injective erasures;
- a fixed deterministic observation policy gives contextual equivalence;
- \(FL=1\) gives \(L^mF^n\) normal forms;
- recovery plus unrestricted no-loss gives integer-power normal forms.

**PROVED.** No single quotient is selected by incomplete apartness alone.

### COSMOS

The surviving conditional hierarchy is:

1. Endpoint expressions, a witness judgment, and operation symbols — admitted.
2. A witness ontology and typing for \(L,F\) — required before “lawful” is determinate.
3. A future-witness policy — required before “no loss” is determinate.
4. Context closure — required for future-stable observational quotienting.
5. A transition-stable equivalence or setoid — sufficient for canonical deterministic erasure under a fixed policy.
6. Provenance or an injective refinement — required if fibres may later be distinguished.
7. Infinite hidden state — conditionally forced for injective covers of finite noninjective maps.
8. A multi-input constructor or equivalent machinery — required for faithful internal pairing.
9. Fields, modules, inner products, tensors, and probability rules — contingent additions for quantum theory.

**REFUTED.** This is one unavoidable emergence chain. It is a branching family of conditional responses to different obstructions.

### Mathematical boundary

The two-state models refute forced infinitude. Essential unarity refutes internally term-definable faithful pairing. The free-word and quotient constructions require external syntax and carriers.

**REFUTED.** Compositional formal mathematics is forced by one witnessed distinction and two unary operations.

**OPEN.** The unrestricted claim that formal mathematics cannot be reconstructed “without an external container” remains underdefined because “internal,” “faithful reconstruction,” and “container” have not been formalized.

### Physical boundary

The primitive two-state models contain no forced addition, scalar multiplication, complex field, superposition, inner product, tensor product, unitary dynamics, measurement operators, or Born rule.

**REFUTED.** Standard finite-dimensional quantum mechanics is necessitated by witnessed distinction, lift, and forget.

A complex Hilbert space of dimension at least two has uncountably many pure rays, while a finite-term language over a countable alphabet has only countably many closed terms.

**PROVED.** Such a language cannot assign a distinct closed term to every exact qubit ray.

**REFUTED.** This countability fact prevents a countable language from having an uncountable semantic model. It obstructs exhaustive closed-term naming, not uncountable semantics.

Once complex Hilbert spaces, tensor composition, allowable dynamics, measurements, and the Born rule are assumed, their formal consequences are mathematical. Their physical interpretation, system assignment, preparation assumptions, and empirical adequacy require physical postulates or experimental verification.

---

## 8. Exact executable artifact

**OPEN.** The following Python source has not been executed in this round. Its asserted finite results were proved directly above.

```python
from itertools import product

def preserves(rel, f):
    return all(
        (x, y) not in rel or (f[x], f[y]) in rel
        for x in range(len(f))
        for y in range(len(f))
    )

I = (0, 1)
S = (1, 0)
rel2 = {(0, 1), (1, 0)}
maps2 = list(product(range(2), repeat=2))

lawful = {
    (L, F)
    for L in maps2
    for F in maps2
    if preserves(rel2, L) and preserves(rel2, F)
}

recovery = {
    (L, F)
    for (L, F) in lawful
    if all(F[L[x]] == x for x in range(2))
}

assert lawful == {(I, I), (I, S), (S, I), (S, S)}
assert recovery == {(I, I), (S, S)}

def renumber(values):
    names = {}
    out = []
    for value in values:
        if value not in names:
            names[value] = len(names)
        out.append(names[value])
    return tuple(out)

def contextual_partition(transitions, observations):
    n = len(observations[0])
    output = tuple(
        tuple(observation[x] for observation in observations)
        for x in range(n)
    )
    block = renumber(output)

    while True:
        signatures = tuple(
            (
                output[x],
                tuple(block[transition[x]]
                      for transition in transitions),
            )
            for x in range(n)
        )
        new_block = renumber(signatures)
        if new_block == block:
            return block
        block = new_block

L = (0, 2, 2)
F = (0, 1, 2)
o = (0, 0, 1)

assert contextual_partition((L, F), (o,)) == (0, 1, 2)
```

```ledger
{
  "admitted_primitives": [
    "External classical metatheory with sets, functions, equality, finite words, congruences, quotients, natural numbers, cardinal arithmetic, and ordinary proof; none is internally derived.",
    "Raw endpoint expressions a and b, a primitive witnessed judgment between them, and unary symbols L and F.",
    "For the same-sorted apartness branch: a carrier, named endpoints, symmetric irreflexive apartness, total endomaps L and F, and preservation of apartness.",
    "For the unrestricted-future branch: every unequal endpoint pair is independently admissible as a later witness.",
    "For the operation-closed-future branch: future relations must remain irreflexive and preserved by the existing operations.",
    "For the contextual branch: deterministic transitions, observations, and all finite transition contexts are externally supplied.",
    "For the cover branch: an injective cover is a surjective semiconjugacy from an injective endomap.",
    "The recovery equation F∘L=id is optional and used only where stated."
  ],
  "derived_structures": [
    "There are four pointed two-state apartness-preserving models without recovery and exactly two with F∘L=id.",
    "Finite same-carrier recovery forces L and F to be inverse permutations.",
    "The typed two-to-three retraction preserves current witnesses while F is noninjective and L∘F is not the identity.",
    "The free witnessed unary term algebra T is initial in the specified same-sorted category.",
    "An equality-reflecting representation of raw T has minimum cardinality aleph-zero.",
    "Equality is the least lawful congruence under kernel inclusion.",
    "The displayed family of lawful congruences has no greatest member and therefore no coarsest lawful quotient.",
    "A greatest lawful congruence exists exactly when the join of all lawful congruences is lawful.",
    "The quotient T/(La=b) is infinite and lawful.",
    "Robustness under unrestricted endpoint-future witnessability is equivalent to injectivity.",
    "Recovery plus unrestricted no-loss makes typed lift and forget inverse isomorphisms.",
    "The exact finite side-record size is the maximum fibre cardinality.",
    "Contextual equivalence is the greatest transition-stable equivalence contained in current observational equivalence.",
    "Lawful deterministic quotient kernels are exactly transition-stable equivalences contained in contextual equivalence.",
    "Finite contextual equivalence is obtained by terminating partition refinement.",
    "The natural category of injective covers of the two-state constant map has no initial object.",
    "Every surjective injective cover of a finite noninjective endomap has an infinite carrier.",
    "Every term in a constants-plus-unary signature depends on at most one variable.",
    "No faithful binary pairing is term-definable from L and F alone.",
    "Under F∘L=id, context words have unique normal forms L^m F^n with cancellation composition."
  ],
  "necessity_witnesses": [
    "The directed two-state model with W={(0,1)} and identity operations shows that symmetry is not derived from a directed witness.",
    "Two distinct witness tokens with identical endpoints but different later observations show that truth-valued apartness may erase proof-relevant witness identity.",
    "The four two-state operation tables separate cardinal minimality, uniqueness, and recovery.",
    "The kernels of q_id and q_swap respectively merge a with La and La with b; their join collapses a#b.",
    "The three-point pattern a not# c, c not# b, and a#b is the smallest obstruction to a greatest lawful equivalence.",
    "The noninjective map F=(0,1,0) shows that operation-closed future policies may permanently forbid witnessing a collapsed pair.",
    "The observation table o=(0,0,1), L=(0,2,2) is the smallest present-versus-future observational obstruction.",
    "The fixed-point-free ray-swap automorphism of the double history cover obstructs an initial cover.",
    "A unary binary term necessarily ignores one argument and therefore collides on ordered pairs.",
    "Four ordered pairs cannot inject into a two-element same-carrier output."
  ],
  "successful_erasures": [
    "Erased symmetric apartness as a consequence of a bare directed witness.",
    "Erased proof-irrelevant relational witnesses as an unconditional ontology.",
    "Erased recovery F∘L=id as a consequence of witness preservation or operation names.",
    "Erased the claim that lawful congruences lack a least element under standard inclusion.",
    "Replaced no least quotient by the precise absence of a greatest lawful congruence or common lawful coarsening.",
    "Erased the identification of unrestricted future witnessability with current TIGHT.",
    "Erased the claim that robustness under every operation-closed future policy implies injectivity.",
    "Erased the previous claim that every equivalence below contextual equivalence is a lawful quotient.",
    "Erased universality of the unpointed history construction in the natural injective-cover category.",
    "Erased unconditional infinitude while retaining conditional infinitude for raw equality reflection and injective covers."
  ],
  "rejected_erasures": [
    "Cannot identify an unequal pair while remaining safe under unrestricted endpoint-future witnessability.",
    "Cannot quotient by current observations without closing under admissible future contexts.",
    "Cannot discard fibre provenance while requiring arbitrary later distinction inside every collapsed fibre.",
    "Cannot obtain a coarsest witness-preserving quotient from the incomplete generated apartness on T.",
    "Cannot select canonical quotient representatives without order, rewriting, choice, or symmetry breaking.",
    "Cannot term-define faithful state-valued pairing in a purely unary signature.",
    "Cannot treat an externally constructed term algebra, product, quotient, history carrier, or context monoid as an internal no-container reconstruction.",
    "Cannot infer quantum linear structure or physical probability from the primitive unary calculus."
  ],
  "counterexamples": [
    "Directed witness model: A={0,1}, W={(0,1)}, L=F=id; the witness is preserved but W is not symmetric.",
    "Proof-relevant witness model: two tokens d0 and d1 share endpoints but are separated by a later token observation.",
    "Two-state models: L and F independently identity or swap give four lawful pointed models; only identity-identity and swap-swap satisfy F∘L=id.",
    "Recovery countermodel: L=id and F=swap preserve the distinction but F∘L is not the identity.",
    "Typed selective model: X={0,1}, Y={0,1,2}, L inclusion and F=(0,1,0); F∘L=id, current witnesses survive, but F is noninjective.",
    "q_id and q_swap are lawful quotients of T whose kernel join collapses a#b.",
    "T/(La=b) is an infinite lawful quotient with distinct normal forms L^n b.",
    "Operation-closed future model: F=(0,1,0) prevents 0#2 from occurring in any F-stable irreflexive extension.",
    "Context interval counterexample: constant observations make contextual equivalence universal, but the partition {0,1}|{2} is not stable under g=(0,2,2).",
    "Future-context model: o=(0,0,1), L=(0,2,2), F=id; states 0 and 1 agree now but differ after L.",
    "Constant-map cover model: the double natural-number ray has a fixed-point-free cover automorphism, ruling out an initial cover.",
    "The two-state primitive models contain no forced arithmetic, field, vector-space, amplitude, tensor, or interference structure."
  ],
  "surviving_conjectures": [
    "A suitably pointed or rigidified history category may possess an initial object, but the rigidification is additional structure.",
    "Policy-indexed contextual setoids may extend canonically to probabilistic, relational, or proof-relevant observations, but no general theorem has been established.",
    "A proof-relevant witness calculus may require retaining witness identities as a separate sort or higher-dimensional structure."
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether witnesses are propositions, directed judgments, proof objects, observations, morphisms, or states.",
    "Whether lift and forget are same-carrier endomaps, typed maps, partial maps, relations, or rewrite rules.",
    "Whether future witnesses range over all unequal pairs or only relations compatible with existing operations.",
    "Whether faithfulness means witness preservation, equality reflection, contextual observational equivalence, or exhaustive semantic naming.",
    "Which notion of least is intended: cardinality, initiality, quotient coarseness, embedding order, or implementation cost.",
    "Whether syntax trees, finite words, products, quotients, side records, setoids, and history carriers count as forbidden external containers.",
    "Whether finite quantum mechanics means finite-dimensional complex quantum theory, finite-state quantum theory, or a finite operational fragment.",
    "Whether the Python artifacts execute successfully."
  ],
  "claims": [
    {
      "statement": "Symmetric apartness is derivable from one directed witnessed distinction.",
      "status": "REFUTED"
    },
    {
      "statement": "Replacing proof-relevant witnesses by a binary relation is always lossless.",
      "status": "REFUTED"
    },
    {
      "statement": "There are four pointed two-state witness-preserving models without F∘L=id and exactly two with it.",
      "status": "PROVED"
    },
    {
      "statement": "Witness preservation or the operation names imply F∘L=id.",
      "status": "REFUTED"
    },
    {
      "statement": "For finite same-carrier maps, F∘L=id forces inverse permutations.",
      "status": "PROVED"
    },
    {
      "statement": "The typed two-to-three table preserves current witnesses, satisfies F∘L=id, and has noninjective F with L∘F not equal to the identity.",
      "status": "PROVED"
    },
    {
      "statement": "The free witnessed unary term algebra T is initial in the specified category.",
      "status": "PROVED"
    },
    {
      "statement": "An equality-reflecting representation of raw T has minimum cardinality aleph-zero.",
      "status": "PROVED"
    },
    {
      "statement": "Lawful congruences have no least element under standard kernel inclusion.",
      "status": "REFUTED"
    },
    {
      "statement": "The displayed lawful congruence family has no greatest member and no coarsest lawful quotient.",
      "status": "PROVED"
    },
    {
      "statement": "A greatest lawful congruence exists exactly when the join of all lawful congruences is lawful.",
      "status": "PROVED"
    },
    {
      "statement": "The quotient T/(La=b) is infinite and lawful.",
      "status": "PROVED"
    },
    {
      "statement": "Safety under every unrestricted endpoint-future witness extension is equivalent to injectivity.",
      "status": "PROVED"
    },
    {
      "statement": "Unrestricted future witnessability is logically identical to current TIGHT.",
      "status": "REFUTED"
    },
    {
      "statement": "Robustness under every operation-closed future witness extension implies injectivity.",
      "status": "REFUTED"
    },
    {
      "statement": "For typed maps, F∘L=id plus injectivity of F implies L∘F=id.",
      "status": "PROVED"
    },
    {
      "statement": "A finite side record restoring injectivity requires at least the maximum fibre size, and the bound is tight.",
      "status": "PROVED"
    },
    {
      "statement": "For a fixed deterministic policy, contextual equivalence is the greatest transition-stable observational equivalence.",
      "status": "PROVED"
    },
    {
      "statement": "Every equivalence contained in contextual equivalence is a lawful deterministic quotient kernel.",
      "status": "REFUTED"
    },
    {
      "statement": "Three states are minimal for a currently indistinguishable pair that a deterministic future context distinguishes.",
      "status": "PROVED"
    },
    {
      "statement": "The natural category of injective covers of the two-state constant map has an initial object.",
      "status": "REFUTED"
    },
    {
      "statement": "Every surjective injective cover of a finite noninjective endomap has an infinite carrier.",
      "status": "PROVED"
    },
    {
      "statement": "Every term in the raw constants-plus-unary signature depends on at most one variable.",
      "status": "PROVED"
    },
    {
      "statement": "Faithful binary pairing is term-definable from L and F alone.",
      "status": "REFUTED"
    },
    {
      "statement": "Under F∘L=id, context words have unique normal forms L^m F^n with the displayed cancellation law.",
      "status": "PROVED"
    },
    {
      "statement": "Compositional formal mathematics is forced by witnessed distinction and unary lift and forget.",
      "status": "REFUTED"
    },
    {
      "statement": "Standard finite-dimensional quantum mechanics is forced by the primitive calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "A countable finite-term language can assign a distinct closed term to every exact complex qubit ray.",
      "status": "REFUTED"
    },
    {
      "statement": "Countably many closed terms prevent a countable language from having uncountable semantic models.",
      "status": "REFUTED"
    },
    {
      "statement": "The no-external-container requirement is presently formal enough to decide the unrestricted reconstruction question.",
      "status": "OPEN"
    },
    {
      "statement": "The displayed Python artifacts have been executed successfully.",
      "status": "OPEN"
    }
  ]
}
```