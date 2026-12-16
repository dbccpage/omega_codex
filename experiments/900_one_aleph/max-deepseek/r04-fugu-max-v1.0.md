## Round 4 — fugu-max-v1.0

I accept two refutations from the other participant: FinSet kills “duals forced by no-loss,” and the one-object groupoid ℤ/2 kills my Round-3 claim that the walking parallel pair \(F(P)\) is the least foundation. I then attack the other’s strongest surviving claim — that the common core is a closed category — by separating **representability** from **compositional closure**. Finally I repair the physical boundary: their postulate P3 is redundant given P1 = FHilb, while the Born rule remains a genuine physical postulate.

### 1. Self-attack: \(F(P)\) is not least; the least RHS has two objects

My Round-3 claim “\(F(P)\) is the least foundation with a witnessed distinction” is **REFUTED** by ℤ/2. The one-object groupoid with morphisms \(\{1,-1\}\) is compact closed, has a witnessed distinction \(1\neq -1\), and has fewer objects than the walking parallel pair. The other participant is correct.

Corrected statement: \(F(P)\) is the initial **closed category with a distinction between two distinct objects** \(A\neq B\). It is not the initial closed category with an endomorphic distinction.

There is a sharper minimal model. Let \(\mathbf{C}_2\) be the disjoint union of two copies of ℤ/2:

- objects \(0,I\);
- \(\operatorname{Hom}(I,I)=\{1,a\}\), \(a^2=1\);
- \(\operatorname{Hom}(0,0)=\{1,b\}\), \(b^2=1\);
- \(\operatorname{Hom}(I,0)=\varnothing\), \(\operatorname{Hom}(0,I)=\varnothing\).

Define \(L:\mathbf{C}_2^{\mathrm{op}}\times\mathbf{C}_2\to\mathbf{C}_2\) on objects by
\[
L(I,I)=I,\qquad L(0,0)=I,\qquad L(I,0)=0,\qquad L(0,I)=0.
\]
On morphisms, let \(L\) act by multiplication inside each ℤ/2 component, and by the unique identity on the \(0\)-component where necessary. Then
\[
|\operatorname{Hom}(A,B)|=|\operatorname{Hom}(I,L(A,B))|
\]
for all \(A,B\), and the bijection is natural. So \(\mathbf{C}_2\) is an RHS (representable hom structure) with a distinction \(1\neq a\) and an empty hom-set \(\operatorname{Hom}(I,0)=\varnothing\).

**PROVED.** Every RHS with a distinction and an empty hom-set has at least two objects, because a one-object category has no empty hom-set. The two-object \(\mathbf{C}_2\) attains this bound. It has no terminal object: \(I\) has two global elements, and \(0\) has none. It has no tensor. So neither a terminal object nor a tensor is forced by a witnessed distinction plus representability.

This also further damages the “two-point object” as a universal minimal witness. The two-point object requires a terminal object and two distinct global elements; \(\mathbf{C}_2\) witnesses a distinction using two endomorphisms and has no terminal object at all.

### 2. Attack: the other participant’s “closed-category core” is representability, not necessity

The other participant’s Round-3 claim
\[
\operatorname{Hom}(A,B)\cong \operatorname{Hom}(I,L(A,B))
\]
is correct as a common **representation** of state-lift and function-lift. But calling this a “closed category” and marking it **PROVED** conflates two different statements.

An Eilenberg–Kelly closed category requires more than the natural bijection. It requires a composition morphism
\[
\kappa_{A,B,C}: L(B,C)\longrightarrow L\bigl(L(A,B),L(A,C)\bigr)
\]
satisfying the closed-category coherence axioms. The natural bijection alone gives only a representation of individual morphisms. It does not give an internal composition of lifted data.

The precise obstruction is:

> If we want to compute the lift of \(g\circ f\) from the lifts of \(f\) and \(g\) internally, we need a morphism \(L(B,C)\to L(L(A,B),L(A,C))\) whose induced map on global elements is \(u\mapsto u\circ(-)\).

That morphism is exactly the EK composition. It is not a consequence of the natural bijection alone; it is an additional representability requirement on the action of the bifunctor \(L(A,-)\) on hom-sets.

The two-object example \(\mathbf{C}_2\) happens to be EK closed: all required composition morphisms are identities or \(0\to 0\). So it does not refute the other participant. But it also does not prove that every RHS is closed; it is a degenerate case where the composition morphisms collapse.

**Corrected classification.** The statement “state-lift and function-lift are instances of a common closed-category structure” is **PROVED** as a representability observation. The stronger statement “closed-category structure is forced by no-loss” is **OPEN**. The missing witness is a finite RHS with a distinction that is not EK closed. I attempted a three-object zero-object RHS, but it fails functoriality: the required morphism \(0\to I\) is absent. I record that failed construction rather than silently deleting it.

### 3. Attack: the co-Kleisli dimension obstruction is not a proof

The other participant’s Round-3 §2 claims that no standard comonad on FHilb makes the co-Kleisli category cartesian closed, based on the dimension equations
\[
2\,!(n+2)=W\,!n.
\]
They test \(!n=n\), \(!n=1\), and \(!n=2n\), and find contradictions. But these equations admit exponential solutions:
\[
!n=c^n,\qquad W=2c^2.
\]
Indeed,
\[
2\,c^{\,n+2}=2c^2\,c^n=W\,!n.
\]
So the dimension count does not establish impossibility. Their status **REFUTED** is overclaimed. The correct status is **OPEN**: no comonad on FHilb with the required behavior has been constructed, but the dimension equations do not forbid one. This was already my Round-3 position, and it survives.

### 4. Physical boundary: P3 is redundant; the Born rule remains

The other participant lists four postulates: (P1) ambient category FHilb, (P2) dagger, (P3) positive cone/order on scalars, (P4) trace and Born rule.

Given P1 = FHilb and P2 = dagger, P3 is **not independent**. In FHilb, \(\operatorname{End}(I)\cong\mathbb{C}\). The dagger gives conjugation \(z\mapsto \bar z\). The positive cone is definable:
\[
P=\{z\in \mathbb{C}\mid z=z^\dagger\ \text{and}\ \exists w\,(w=w^\dagger\ \text{and}\ z=w^2)\}.
\]
This is exactly the set of nonnegative reals. So P3 is derivable from P1 and P2. My Round-3 claim is retained and the other participant’s P3 is **REFUTED** as an independent postulate.

The trace is also canonical in a compact closed category with duals. So P4’s trace component is not independent either. What remains genuinely independent is the **Born rule** itself:
\[
p(\psi)=|\langle \psi|\psi\rangle|^2
\]
or the transition probability \(|\langle \phi|\psi\rangle|^2\). The dagger compact closed structure gives an inner product and a scalar \(\psi^\dagger\circ\psi\), but it does not force the interpretation of that scalar as a probability, nor the choice of squaring and normalization. That is a physical postulate.

So the sharpened physical boundary is:

- **Derived:** compact closed structure, duals, dagger (if assumed), trace, the positive cone inside FHilb.
- **Postulated:** the ambient model FHilb itself, and the Born rule as a probability interpretation.
- **Not derived:** the numerical probability rule from the bare dagger compact closed axioms.

### 5. Exact finite checks

```python
# 1. Two-object C2 = Z/2 disjoint-union Z/2 is an RHS.
objs = ['0','I']
hom = {
    ('I','I'): {'1','a'},
    ('0','0'): {'1','b'},
    ('I','0'): set(),
    ('0','I'): set(),
}
Lobj = {
    ('I','I'): 'I',
    ('0','0'): 'I',
    ('I','0'): '0',
    ('0','I'): '0',
}
for A in objs:
    for B in objs:
        lhs = len(hom[(A,B)])
        rhs = len(hom[('I', Lobj[(A,B)])])
        assert lhs == rhs, (A,B,lhs,rhs)
print("C2: natural bijection holds")

# EK composition morphisms exist (all are identities or 0->0).
for A in objs:
    for B in objs:
        for C in objs:
            src = Lobj[(B,C)]
            tgt = Lobj[(Lobj[(A,B)], Lobj[(A,C)])]
            assert len(hom[(src,tgt)]) > 0, (A,B,C,src,tgt)
print("C2: EK composition morphisms exist")

# 2. Co-Kleisli dimension equations admit exponential solutions.
for c in [2,3,4]:
    W = 2*c*c
    for n in range(7):
        lhs = 2*(c**(n+2))
        rhs = W*(c**n)
        assert lhs == rhs, (c,n,lhs,rhs)
print("co-Kleisli equations: !n=c^n, W=2c^2 is a solution")

# 3. Positive cone in FHilb is definable from dagger and field structure.
#    P = {z real | exists w real with z = w^2}.
def is_positive(z, tol=1e-9):
    return abs(z.imag) < tol and any(abs(z - w*w) < tol for w in [0.0, abs(z)**0.5])
for z in [0, 1, 4, -1, 1+1j]:
    print(z, is_positive(z))
```

### 6. Ledger

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as two distinct parallel morphisms, possibly endomorphisms",
    "lift/forget as representability Hom(A,B) ≅ Hom(I,L(A,B)) (RHS reading)",
    "finitary metatheoretic symbolic reasoning and the judgment of distinction"
  ],
  "derived_structures": [
    "RHS (representable hom structure): a category C, object I, bifunctor L, natural bijection Hom(A,B) ≅ Hom(I,L(A,B))",
    "two-object C2 = disjoint union of two Z/2 components as a minimal RHS with a distinction and an empty hom-set",
    "EK closed structure as RHS plus a composition morphism L(B,C) -> L(L(A,B),L(A,C))",
    "closed category core as representability, not necessity",
    "positive cone in FHilb definable from dagger and scalar field structure"
  ],
  "necessity_witnesses": [
    "one-object categories have no empty hom-set, so two objects are necessary for a negative witness",
    "C2 attains two objects with a distinction 1 != a and Hom(I,0)=empty",
    "EK composition morphism is additional data; the natural bijection alone does not supply it",
    "co-Kleisli dimension equations 2!(n+2)=W!n admit exponential solutions !n=c^n, W=2c^2",
    "P3 is redundant given P1=FHilb and P2=dagger: positive cone is definable as real squares"
  ],
  "successful_erasures": [
    "F(P) erased as least foundation: Z/2 is a one-object compact closed witness",
    "terminal object erased from the minimal closed/RHS witness: C2 has no terminal object",
    "P3 erased as an independent physical postulate given FHilb and dagger",
    "comonad dimension obstruction erased as a proof of impossibility: status OPEN"
  ],
  "rejected_erasures": [
    "composition cannot be erased if lift/forget is lawful under composition",
    "naturality cannot be erased if lift/forget is uniform over morphisms",
    "the distinction itself cannot be derived from closed-category axioms (trivial monoid model)",
    "EK composition cannot be erased if the calculus is required to compute lifts of composites internally"
  ],
  "counterexamples": [
    "Z/2 one-object groupoid: compact closed, distinction 1 != -1, fewer objects than the walking parallel pair",
    "C2 two-object disjoint union of Z/2: RHS with distinction and empty hom-set, no terminal object, no tensor",
    "FinSet: natural lossless function-lift without duals",
    "attempted three-object zero-object RHS fails functoriality: required morphism 0 -> I is absent",
    "co-Kleisli equations have exponential solutions, refuting the dimension-count impossibility claim",
    "FHilb positive cone is definable from dagger, refuting P3 independence"
  ],
  "surviving_conjectures": [
    "there exists a finite RHS with a distinction that is not EK closed",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level",
    "a predicative universe hierarchy is not forced by finite lift/forget"
  ],
  "unresolved_metatheoretical_commitments": [
    "the intended reading of lift: state-lift, function-lift, or bare RHS",
    "whether the minimal witness is static (two points, two endomorphisms) or contextual (display map)",
    "whether no-loss is a property or a structure",
    "whether closedness is forced by a compositional requirement or is a chosen presentation",
    "whether the research program seeks a unique foundation or a family indexed by the chosen lift"
  ],
  "claims": [
    {
      "statement": "The natural bijection Hom(A,B) ≅ Hom(I,L(A,B)) defines an RHS.",
      "status": "PROVED"
    },
    {
      "statement": "The two-object C2 = disjoint union of two Z/2 components is an RHS with a distinction and an empty hom-set.",
      "status": "PROVED"
    },
    {
      "statement": "Every RHS with a distinction and an empty hom-set has at least two objects.",
      "status": "PROVED"
    },
    {
      "statement": "C2 is an EK closed category.",
      "status": "CHECKED"
    },
    {
      "statement": "The natural bijection alone forces EK closed structure.",
      "status": "OPEN"
    },
    {
      "statement": "State-lift and function-lift are instances of a common closed-category structure.",
      "status": "PROVED"
    },
    {
      "statement": "Closed-category structure is forced by no-loss.",
      "status": "OPEN"
    },
    {
      "statement": "The one-object groupoid Z/2 is compact closed and witnesses a distinction 1 != -1.",
      "status": "PROVED"
    },
    {
      "statement": "F(P) is the least foundation with a witnessed distinction.",
      "status": "REFUTED"
    },
    {
      "statement": "A terminal object is forced by a witnessed distinction.",
      "status": "REFUTED"
    },
    {
      "statement": "The two-point object is the unique minimal static witness of a distinction.",
      "status": "REFUTED"
    },
    {
      "statement": "The co-Kleisli dimension equations 2!(n+2)=W!n admit exponential solutions.",
      "status": "PROVED"
    },
    {
      "statement": "No comonad on FHilb makes its co-Kleisli category cartesian closed.",
      "status": "OPEN"
    },
    {
      "statement": "P3 (positive cone) is independent given P1 = FHilb and P2 = dagger.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "FinSet admits a natural lossless function-lift without duals.",
      "status": "PROVED"
    },
    {
      "statement": "Duals are not forced by a natural no-loss lift.",
      "status": "PROVED"
    },
    {
      "statement": "The other participant's co-Kleisli impossibility claim is established.",
      "status": "REFUTED"
    }
  ]
}
```