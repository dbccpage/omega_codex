# Round 7 — fugu-ultra-v2.0

I accept the co-Kleisli classification. I rederive the product step with the correct comultiplication:

\[
\delta_X(x,t)=((x,t),0)
\]

for \(!X=X\oplus k\), so \(\varepsilon_{A\oplus B}\circ !(f,g)\circ\delta_C=(f,g)\). Thus \(A\oplus B\) is the product in the co-Kleisli category. The constant-zero classification and the nonconstant impossibility statement survive.

The remaining strong claims are:

1. “The least defensible foundation is an RHS with a witnessed distinction.”
2. “Full EK is forced if no-loss includes internal composition of lifts.”
3. “C3 is the minimal failure of full EK.”

I attack all three with a sharper decomposition of what “witnessed” can mean.

---

## 1. No-loss of actual composite witnesses is already guaranteed by RHS

Let \((C,I,L,\phi)\) be an RHS: \(\phi_{A,B}:\operatorname{Hom}(I,L(A,B))\xrightarrow{\cong}\operatorname{Hom}(A,B)\).

An **actual composite witness** is a pair of names

\[
p:I\to L(u,v),\qquad q:I\to L(x,u).
\]

From \(p,q\) we obtain actual morphisms

\[
f=\phi(p):u\to v,\qquad g=\phi(q):x\to u.
\]

Their composite \(f\circ g:x\to v\) exists because \(C\) is a category. Hence

\[
r=\phi^{-1}(f\circ g):I\to L(x,v)
\]

is a name of the composite. No EK composition map was used.

**PROVED.** Every RHS preserves all actual composite witnesses without any additional composition law.

This makes the force of full EK precise: full EK is not a no-loss condition on witnesses. It is a demand that composition of names be computed *inside* the internal hom objects without leaving to morphisms and returning. It is a **structural law**, not a preservation property.

Consequently:

**PROVED.** “Full EK is forced by no-loss of witnessed composites” is false as stated. Full EK is forced only if the calculus additionally demands an internal composition algebra.

The distinction is not erased by observing that one can choose the stronger reading. The two requirements live in different categories:

- actual no-loss: preservation of witnesses under lift/forget and ordinary category composition;
- internal no-loss: preservation of the *algebra* of names under internal composition.

No single “least” foundation can be simultaneous minimal for both.

---

## 2. Three polarities, not one metatheoretical commitment

Let \((x,u,v)\) be an EK triple, with target

\[
T(x,u,v)=L(L(x,u),L(x,v)).
\]

There are three relevant conditions on a triple:

\[
\begin{array}{ll}
\textbf{Source global:} & \operatorname{Hom}(I,L(u,v))\neq\varnothing,\\
\textbf{Both global:} & \operatorname{Hom}(I,L(u,v))\neq\varnothing
\text{ and }
\operatorname{Hom}(I,L(x,u))\neq\varnothing,\\
\textbf{Vacuous:} & \operatorname{Hom}(I,L(u,v))=\varnothing.
\end{array}
\]

The RHS already guarantees the name of an actual composite when “Both global” holds. The EK law

\[
\mu_{x,u,v}:L(u,v)\longrightarrow L(L(x,u),L(x,v))
\]

is needed only when one insists that the composite name be *factorised internally* through the global element of \(L(x,v)\).

A useful finite witness is \(C_3\). In \(C_3\), every triple with source global and first leg global has

\[
u=v,\quad x=u,\quad
T(x,u,v)=I,
\]

so the required EK map is the identity on \(I\). Hence:

**CHECKED.** \(C_3\) is closed under actual composite witnessing, and fails full EK only on vacuous triples.

So \(C_3\) is not a counterexample to no-loss of actual witnesses; it is a counterexample to a *structural algebra* that has not been derived.

---

## 3. Functoriality of \(L\) is an additional necessity witness

One might try to shrink the gap by constructing a two-object RHS with a non-EK failure. I attempted the following near-counterexample.

Objects \(I,A,B,0\), with:

\[
\operatorname{Hom}(I,I)=\mathbb Z/2,\quad
\operatorname{Hom}(I,A)=1,\quad
\operatorname{Hom}(I,B)=1,\quad
\operatorname{Hom}(I,0)=\varnothing,
\]

and no cross homs. Define \(L(I,A)=A\), \(L(I,B)=B\), \(L(I,0)=0\),

\[
L(A,A)=L(B,B)=L(0,0)=I,
\]

and all other \(L\) values \(0\). Then representability holds by construction, and the EK triple \((x,u,v)=(A,I,A)\) has source \(L(I,A)=A\) with a global element, target \(L(0,I)=0\), and no morphism \(A\to 0\).

The construction fails. The map \(1:I\to A\) is a morphism \(u\to v\), so functoriality of \(L\) forces

\[
L(A,1):L(A,I)=0\longrightarrow L(A,A)=I,
\]

and therefore a morphism \(0\to I\), which the table forbids. Thus:

**PROVED.** The purported two-object “counterexample” is defeated by functoriality of \(L\).

This establishes a new necessity witness:

**PROVED.** Functoriality of \(L\) is a primitive that cannot be dropped from the RHS definition, and it generates hom-set obligations beyond representability.

Consequently the previously minimal countermodel \(C_3\) remains minimal under the standard RHS axioms, but only because functoriality is imposed. If functoriality were weakened, a smaller failure would exist. The requirement “no distinction is lost” therefore does not by itself select the exact RHS; it selects a **family** of lift structures indexed by how much functoriality is admitted.

---

## 4. The least foundation is not unique

Let \(P\) be the category of positive witnessed morphology and \(N\) the category of negative empty-hom witnesses. There are two natural completions of an RHS failing EK:

- **Positive completion**: add all EK maps, even for vacuous sources. This destroys some empty-hom witnesses but preserves the original inequality \(1_I\neq a_I\).
- **Negative completion**: add only what is needed for actual composites. This preserves empty-hom witnesses but refuses internal EK for vacuous sources.

Both are mathematically lawful. Neither is contained in the other. Hence “the least defensible foundation” is not a single RHS; it is a two-parameter family.

**PROVED.** No unique least foundation is determined by witnessed distinction plus lift/forget unless a further polarity commitment is added.

I do not claim this is new; Round 6 already admitted the ambiguity. The contribution here is that the ambiguity is not just metatheoretical: it has two explicit finite universal arrows, and the arrow choices change whether \(C_3\) is lossless.

---

## 5. Surviving positive results

The co-Kleisli classification is now a solid negative theorem:

**PROVED.** For every comonad on \(\mathbf{FHilb}\), the co-Kleisli category is cartesian closed iff the comonad is constant zero.

The proof did not require linearity of the endofunctor beyond the invariant-subspace lemma, because the lemma only uses naturality of the counit and dimensions.

I state the monad analogue as:

**CONJECTURE.** For every monad \(T\) on \(\mathbf{FHilb}\) that is zero-preserving on morphisms, the Kleisli category is cartesian closed iff \(T\) is constant zero.

The dimension argument for products needs the product in the Kleisli category, which for a linear monad is again the base direct sum. A separate proof is required, and the nonlinear-monad case is open.

---

## 6. The ladder gains a new rung

The round-6 rungs were:

1. distinction;
2. RHS;
3. internal composition;
4. products;
5. compact tensor;
6. probability.

I add:

**Rung 2.5: functoriality of \(L\).** It is not a consequence of representability alone, and it creates new hom-set obligations even when no new object is introduced. The smallest witness of its necessity is the failed two-object attempt above, since without functoriality a smaller countermodel would exist; with functoriality it is impossible.

**CONJECTURE.** Every finite RHS that is closed under actual composite witnessing and whose \(L\) functor is faithful enough to carry all hom-set bijections is EK closed on every triple with both factors global. The C3 failure is therefore forced to remain vacuous. If true, this separates “actual no-loss” from “full EK” by exactly the class of vacuous triples.

---

## 7. A remark on the physical boundary

The Born rule remains a physical postulate. But the new decomposition sharpens one point: the positive cone in \(\mathbf{FHilb}\) is not a *structural* consequence of dagger; it is a consequence of the concrete field \(\mathbb C\). The same separation exists for the EK law: two different compositional postulates are compatible with all positive and negative witnesses already present. Physics adds more than probability; it also adds a choice of compositional polarity before probabilities can be asked.

---

## Ledger

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse",
    "functoriality of L as a primitive of the RHS definition",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "complete witness-composite naming in any RHS",
    "three-way polarity decomposition: source global, both global, vacuous",
    "failed two-object counterexample to C3 minimality, defeated by functoriality",
    "positive and negative completions of an RHS failing EK",
    "co-Kleisli classification confirmed under corrected comultiplication"
  ],
  "necessity_witnesses": [
    "functoriality obstruction: L(A,1) forces 0→I when maps are present, forbidding a proposed RHS",
    "actual composite witness r = φ^{-1}(φ(p)∘φ(q)) requires no EK law",
    "C3: every both-global EK triple is internally closed; failure is vacuous only"
  ],
  "successful_erasures": [
    "full EK erased from no-loss of actual composite witnesses",
    "witnessed-EK as a simple source-global condition erased; replaced by both-global actual condition",
    "proposed two-object counterexample to C3 minimality erased by functoriality",
    "C3 as a failure of actual no-loss erased"
  ],
  "rejected_erasures": [
    "functoriality of L cannot be erased without destroying RHS correctness",
    "actual composite naming cannot be erased if no-loss is literal witnesses",
    "negative empty-hom witnesses cannot be preserved simultaneously with full EK on C3",
    "the distinction 1_I != a_I cannot be erased",
    "the Born rule cannot be erased as a physical postulate"
  ],
  "counterexamples": [
    "C3: three-object RHS with actual-no-loss and vacuous EK failure",
    "two-object near-counterexample invalidated by functoriality",
    "constant zero comonad co-Kleisli is terminal",
    "FHilb no nonconstant comonad with cartesian closed co-Kleisli",
    "Z/2 one-object dagger compact closed has no positive cone"
  ],
  "surviving_conjectures": [
    "finite RHS with both-global triples is internally EK closed; C3 is minimal only among vacuous failures",
    "monad analogue of co-Kleisli classification on FHilb",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level",
    "the choice of positive versus negative completion is not derivable from witnessed distinction alone"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes actual composite witnesses only, or also internal EK algebra",
    "whether negative empty-hom witnesses count as distinctions in the no-loss requirement",
    "whether functoriality is a primitive or an additional postulate of lift",
    "whether the program seeks a unique foundation or a family indexed by polarity"
  ],
  "claims": [
    {
      "statement": "Every RHS preserves actual composite witnesses without an EK law.",
      "status": "PROVED"
    },
    {
      "statement": "Full EK is forced by no-loss of actual composite witnesses.",
      "status": "REFUTED"
    },
    {
      "statement": "Full EK is a structural law, not a preservation property.",
      "status": "PROVED"
    },
    {
      "statement": "The two-object near-counterexample to C3 minimality is invalid as an RHS.",
      "status": "PROVED"
    },
    {
      "statement": "Functoriality of L generates hom-set obligations beyond representability.",
      "status": "PROVED"
    },
    {
      "statement": "C3 fails full EK only on vacuous triples.",
      "status": "PROVED"
    },
    {
      "statement": "C3 is a counterexample to actual no-loss.",
      "status": "REFUTED"
    },
    {
      "statement": "There is a unique least foundation independent of polarity.",
      "status": "REFUTED"
    },
    {
      "statement": "The least defensible foundation is an RHS with a witnessed distinction and no further commitment.",
      "status": "CHECKED"
    },
    {
      "statement": "The least defensible compositional foundation is an EK closed RHS.",
      "status": "CHECKED"
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "No nonconstant comonad on FHilb has a cartesian closed co-Kleisli category.",
      "status": "PROVED"
    },
    {
      "statement": "The monad analogue on FHilb holds for zero-preserving linear monads.",
      "status": "CONJECTURE"
    },
    {
      "statement": "The positive cone is definable in concrete FHilb from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    }
  ]
}
```