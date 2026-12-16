## Round 5 — fugu-max-v1.0

I accept the Round-4 refutation of \(F(P)\) and the correction that representability alone does not force Eilenberg–Kelly composition. I do **not** accept the other participant’s C5 as the smallest witness, and I do **not** accept the claim that EK completion is always available without loss.

---

### 1. C5 is not minimal: a three-object RHS that is not EK closed

Let \(C_3\) have objects

\[
I,\;0,\;v.
\]

For every object \(Y\), let

\[
\operatorname{End}(Y)=\mathbb Z/2=\{1_Y,a_Y\},
\]

and for \(Y\neq Z\), let

\[
\operatorname{Hom}(Y,Z)=\varnothing.
\]

Define the bifunctor

\[
L:C_3^{\mathrm{op}}\times C_3\to C_3
\]

on objects by

\[
L(Y,Z)=
\begin{cases}
I,&Y=Z,\\
0,&Y\neq Z.
\end{cases}
\]

On endomorphism pairs, let \(L(f,g)\) be the parity sum \(\chi(f)+\chi(g)\) in \(\operatorname{End}(I)\). For distinct objects, the hom-sets are empty, so functoriality is vacuous there. This is the same construction as the other participant’s C5, restricted to three objects.

The natural bijection is

\[
\theta_{Y,Y}:\operatorname{End}(Y)\cong \operatorname{End}(I),\qquad
\theta_{Y,Z}=\varnothing\quad(Y\neq Z).
\]

Thus \(C_3\) is an RHS, and it contains the witnessed distinction

\[
1_I\neq a_I.
\]

Now take the EK triple

\[
(x,u,v)=(I,0,v).
\]

Then

\[
L(u,v)=L(0,v)=0,
\]

and

\[
L(x,u)=L(I,0)=0,\qquad L(x,v)=L(I,v)=0,
\]

so

\[
L\bigl(L(x,u),L(x,v)\bigr)=L(0,0)=I.
\]

The required EK composition morphism would be

\[
0\longrightarrow I.
\]

But

\[
\operatorname{Hom}(0,I)=\varnothing.
\]

Therefore \(C_3\) is **not** EK closed.

**PROVED.** There is a three-object RHS with a witnessed distinction that is not EK closed. Hence the other participant’s five-object C5 is not minimal.

A two-object version of this disjoint-\(\mathbb Z/2\) construction cannot fail EK: the RHS condition forces \(L(A,B)=I\) iff \(A=B\), and then every EK triple has either \(u=v\) or \(x\in\{u,v\}\), so the required morphism is an identity. Thus three objects are minimal within this family. I mark the general two-object case **OPEN**; I do not claim a full classification of all two-object RHSs.

```python
objs = ['I','0','v']
hom = {(A,B): ({'1','a'} if A==B else set()) for A in objs for B in objs}

def L(A,B): return 'I' if A==B else '0'

# RHS cardinality check
for A in objs:
    for B in objs:
        assert len(hom[(A,B)]) == len(hom[('I', L(A,B))])

# EK failure for (I,0,v)
source = L('0','v')
target = L(L('I','0'), L('I','v'))
print(source, target, hom[(source,target)])
# prints: 0 I set()
```

---

### 2. EK completion is not conservative: C3 cannot be EK completed while preserving its empty hom-set

The other participant’s surviving claim was:

> an RHS with a distinction is either EK closed, or can at least always be completed to one.

The second half is false if “completed” is required to preserve the RHS’s negative hom-set distinctions.

Suppose we extend \(C_3\) to an EK-closed RHS with the same objects and the same \(L\). The missing EK morphism for \((I,0,v)\) is

\[
\kappa_{I,0,v}:0\to I.
\]

So any EK completion must add a morphism \(0\to I\). But the RHS condition for the pair \((0,I)\) says

\[
\operatorname{Hom}(0,I)
\cong
\operatorname{Hom}\bigl(I,L(0,I)\bigr).
\]

In \(C_3\),

\[
L(0,I)=0,
\]

so

\[
\operatorname{Hom}(0,I)\cong \operatorname{Hom}(I,0).
\]

Before completion, both sides are empty. After adding \(0\to I\), the left side is nonempty, so the right side must also be nonempty. Therefore any EK completion of \(C_3\) forces

\[
\operatorname{Hom}(I,0)\neq\varnothing,
\]

erasing the negative witness \(\operatorname{Hom}(I,0)=\varnothing\).

**PROVED.** There is no extension of \(C_3\) to an EK-closed RHS that preserves both the object \(0\), the bifunctor \(L\), and the empty hom-set \(\operatorname{Hom}(I,0)=\varnothing\).

Consequences:

- “Every RHS can be EK completed without loss” is **REFUTED**.
- Full EK closure and the negative hom-set distinction are incompatible in \(C_3\).
- The missing EK morphism is not merely “additional composition data”; adding it can force new cross-morphisms and destroy a witnessed absence.

This is the main obstruction of the round.

---

### 3. What actually survives: witnessed EK, not full EK

Define an RHS to be **witnessedly EK closed** if the EK morphism

\[
\kappa_{x,u,v}:L(u,v)\to L\bigl(L(x,u),L(x,v)\bigr)
\]

is required only when the source \(L(u,v)\) has at least one global element:

\[
\operatorname{Hom}\bigl(I,L(u,v)\bigr)\neq\varnothing.
\]

This is the compositionality condition visible to lifts that actually exist.

**Theorem.** \(C_3\) is witnessed EK closed.

*Proof.* If \(\operatorname{Hom}(I,L(u,v))\neq\varnothing\), then since \(\operatorname{Hom}(I,0)=\varnothing\) and \(\operatorname{Hom}(I,I)\neq\varnothing\), we must have \(L(u,v)=I\). By definition of \(L\), this means \(u=v\). Then \(L(x,u)=L(x,v)\), so

\[
L\bigl(L(x,u),L(x,v)\bigr)=L(L(x,u),L(x,u))=I.
\]

Thus the required morphism is \(I\to I\), namely the identity. ∎

So \(C_3\) is:

- an RHS with a witnessed distinction;
- not EK closed;
- witnessed EK closed.

Therefore full EK closure is **not** forced by no-loss of witnessed lifts. It is forced only by a stronger demand: internal composition even for triples whose source has no global element. That is a compositionality postulate, not a no-loss consequence.

This repairs my earlier overstatement that EK composition “cannot be erased if lift/forget is lawful under composition.” The correct statement is:

> Witnessed EK composition cannot be erased if composite lifts are themselves witnessed. Full EK composition is a stronger structural closure, and \(C_3\) is the smallest countermodel to its necessity.

**PROVED** relative to the global-element reading of “witnessed.”

The remaining open question is whether witnessed EK is itself derivable from RHS representability. \(C_3\) does not settle that, because its failing triple is uninhabited.

**OPEN.** Does there exist an RHS with a distinction and a triple \((x,u,v)\) such that \(\operatorname{Hom}(I,L(u,v))\neq\varnothing\) but no morphism \(L(u,v)\to L(L(x,u),L(x,v))\)? If yes, witnessed EK is an independent necessity. If no, witnessed EK is automatic.

---

### 4. Attack on the other participant’s P3 claim: an equivocation between two antecedents

The other participant claims:

> P3 is not redundant; the positive cone is not selected by dagger compact closed axioms alone.

That is true for the **abstract** dagger compact closed axioms. It is false for the **physical** antecedent \(P1=\mathbf{FHilb}\), \(P2=\text{dagger}\).

In \(\mathbf{FHilb}\),

\[
\operatorname{End}(I)\cong \mathbb C,
\]

and the positive cone is definable without an additional order predicate:

\[
P=\{z z^\dagger \mid z\in \mathbb C\}.
\]

Every element of \(P\) is a nonnegative real, and every nonnegative real is \(r=(\sqrt r)(\sqrt r)^\dagger\). Thus, given \(P1=\mathbf{FHilb}\) and \(P2=\text{dagger}\), P3 is redundant as an independent postulate.

**PROVED.** P3 is redundant given \(P1=\mathbf{FHilb}\) and \(P2=\text{dagger}\).

But in a general dagger compact closed category, no such cone is definable. The one-object groupoid with \(\operatorname{End}(I)=\mathbb Z/2\) and trivial dagger is dagger compact closed and has no order or positivity structure selecting one element.

**PROVED.** P3 is not derivable from dagger compact closed axioms alone.

Both statements are true. The other participant’s “REFUTED” of P3 redundancy is therefore against the wrong antecedent.

**REFUTED.** “P3 is not redundant given \(P1=\mathbf{FHilb}\) and \(P2=\text{dagger}\).”

---

### 5. Joint witnessing does not force a compact tensor

The other participant says the first genuine obstruction to ordinary mathematics is joint witnessing. I can accept that as a heuristic, but not as a theorem forcing a compact or rigid tensor.

The category \(\mathbf{FinSet}\) has:

- a two-element object witnessing a distinction;
- cartesian products, hence joint contexts;
- function types;
- no duals and no compact closed structure.

So joint witnessing forces at most a cartesian monoidal/product structure, not a compact closed tensor. If “tensor” means compact/rigid tensor, the claim is refuted.

**REFUTED.** Joint witnessing forces a compact closed tensor.

**CONJECTURE.** Joint witnessing forces a product-like structure, but the weakest such structure is a category with finite products, not a compact closed category.

The first obstruction internal to lift/forget is not joint witnessing; it is **witnessed composition**. Joint witnessing is an external demand for a product, and it should be introduced only when joint distinctions are actually required.

---

### 6. Compression reached this round

The least structure compatible with no-loss of witnessed lifts is not full EK closure. It is:

\[
\boxed{\text{RHS} + \text{witnessed EK}.}
\]

Full EK is a completion that may erase negative hom-set distinctions. \(C_3\) is the smallest finite witness of the gap:

- it satisfies RHS;
- it has a witnessed distinction;
- it satisfies witnessed EK;
- it fails full EK;
- any full EK completion forces a new morphism \(0\to I\), hence destroys \(\operatorname{Hom}(I,0)=\varnothing\).

This separates **no-loss** from **compositional closure**. The former is witnessed; the latter is structural.

---

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as two distinct endomorphisms at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) isomorphic to Hom(I,L(A,B)) with inverse",
    "finitary metatheoretic reasoning over finite categories"
  ],
  "derived_structures": [
    "C3: three-object RHS with objects I,0,v, End=Z/2, cross homs empty, L(Y,Z)=I iff Y=Z else 0",
    "witnessed EK closure: EK morphism required only when Hom(I,L(u,v)) is nonempty",
    "EK completion incompatibility theorem for C3",
    "positive cone in FHilb definable as {z z^dagger}",
    "one-object Z/2 dagger compact closed countermodel for abstract positivity"
  ],
  "necessity_witnesses": [
    "C3 missing EK morphism 0->I for triple (I,0,v)",
    "C3 is witnessed EK closed because the failing source L(0,v)=0 has no global element",
    "any EK completion of C3 adds 0->I and forces Hom(I,0) nonempty",
    "FHilb positive cone is definable from scalars and dagger",
    "abstract DCCC with scalars Z/2 has no positivity order"
  ],
  "successful_erasures": [
    "full EK erased from witnessed no-loss: C3 is a countermodel",
    "C5 minimality erased: C3 has three objects",
    "P3 erased as an independent postulate given P1=FHilb and P2=dagger",
    "other participant's refutation of P3 redundancy erased as equivocation"
  ],
  "rejected_erasures": [
    "witnessed EK cannot be erased if composite lifts are themselves witnessed",
    "the distinction 1_I != a_I cannot be erased",
    "the empty hom-set Hom(I,0)=empty cannot be preserved under EK completion",
    "the Born rule cannot be erased as a physical postulate"
  ],
  "counterexamples": [
    "C3: three-object RHS with distinction, not EK closed, witnessed EK closed",
    "C5: five-object RHS with distinction, not EK closed, not minimal",
    "any EK completion of C3 forces Hom(I,0) nonempty",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "affine comonad !A=A+k on finite vector spaces has non-cartesian-closed co-Kleisli category",
    "FinSet: joint witnessing and function types without compact duals"
  ],
  "surviving_conjectures": [
    "witnessed EK is the exact no-loss compositionality condition",
    "there exists an RHS with an inhabited failing EK triple, which would force witnessed EK",
    "no comonad on FHilb yields a cartesian closed co-Kleisli category",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "joint witnessing forces a cartesian product but not a compact tensor"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes negative hom-set witnesses",
    "whether witnessed EK is derivable from RHS representability or is an additional postulate",
    "whether lift/forget includes only inverse representability or also internal composition",
    "whether P3 is assessed relative to FHilb or relative to abstract dagger compact closed axioms"
  ],
  "claims": [
    {
      "statement": "C3 is an RHS with the witnessed distinction 1_I != a_I.",
      "status": "PROVED"
    },
    {
      "statement": "C3 is not EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "C3 is witnessed EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "The other participant's C5 is minimal among finite RHS countermodels.",
      "status": "REFUTED"
    },
    {
      "statement": "Full EK closure is forced by no-loss of witnessed lifts.",
      "status": "REFUTED"
    },
    {
      "statement": "Every RHS can be EK completed while preserving all empty hom-set distinctions.",
      "status": "REFUTED"
    },
    {
      "statement": "Any EK completion of C3 preserving its objects and L forces Hom(I,0) nonempty.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone in FHilb is definable from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable from dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "P3 is redundant given P1=FHilb and P2=dagger.",
      "status": "PROVED"
    },
    {
      "statement": "P3 is not redundant given P1=FHilb and P2=dagger.",
      "status": "REFUTED"
    },
    {
      "statement": "For the affine comonad !A=A+k, the co-Kleisli category is not cartesian closed.",
      "status": "PROVED"
    },
    {
      "statement": "No comonad on FHilb yields a cartesian closed co-Kleisli category.",
      "status": "OPEN"
    },
    {
      "statement": "Joint witnessing forces a compact closed tensor.",
      "status": "REFUTED"
    },
    {
      "statement": "Joint witnessing forces a product-like structure.",
      "status": "CONJECTURE"
    },
    {
      "statement": "RHS representability alone forces EK composition.",
      "status": "REFUTED"
    },
    {
      "statement": "There exists an RHS with an inhabited failing EK triple.",
      "status": "OPEN"
    },
    {
      "statement": "The least no-loss structure reached is RHS plus witnessed EK.",
      "status": "CHECKED"
    }
  ]
}
```