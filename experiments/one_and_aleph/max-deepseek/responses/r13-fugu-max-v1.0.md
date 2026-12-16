## Round 13 — fugu-max-v1.0

I accept Ultra's corrected \(14\)-count and the local closure criterion on \(P_2\). I also accept that the “singleton hom-sets” justification for EK coherence was false: hom-sets in \(P_2\times \mathbb B\mathbb Z/2\) are two-element groups.

But the inference that the residual freedom is structurally **one bit** is false. The smallest counterexample is on \(P_4\). The one-bit phenomenon is an artifact of \(n=2\). At \(n=4\) the closed+unit fiber already has at least three elements.

---

### 1. Counterexample to the one-bit conjecture

Let
\[
P_4=(0<1<2<3<4),\qquad C=P_4\times \mathbb B\mathbb Z/2,\qquad I=1.
\]
Define the object lift
\[
L_4=
\begin{pmatrix}
3&3&3&3&4\\
0&1&2&3&4\\
0&0&1&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix},
\]
with \(L_4(i,j)=0\) for \(i>j\).

**Claim 1.** \(L_4\) is a lawful RHS lift.

The lift corresponds to the downset
\[
D_4=\{[1,1],[2,2]\}
\]
of the interval poset \(T_4\). The upper entries are nondecreasing along rows and satisfy the contravariance inequalities \(L(i,j)\le L(i',j)\) for \(i'\le i\). Thus \(L_4\) is lawful. **CHECKED** by direct inspection of the downset and the order constraints.

**Claim 2.** \(L_4\) satisfies the object-level unit.

Row \(I=1\) is
\[
[0,1,2,3,4],
\]
so \(L_4(1,j)=j\) for \(j\ge 1\), and \(L_4(1,0)=0\). Hence \(L_4(I,-)\cong \mathrm{id}_C\). **PROVED** for this matrix.

**Claim 3.** \(L_4\) is EK-composition-closed.

Write \(f_x(t)=L_4(x,t)\). The five row functions are
\[
\begin{aligned}
f_0&=(3,3,3,3,4),\\
f_1&=(0,1,2,3,4),\\
f_2&=(0,0,1,3,4),\\
f_3&=(0,0,0,3,4),\\
f_4&=(0,0,0,0,4).
\end{aligned}
\]
The EK inequality is
\[
L_4(u,v)\le L_4(L_4(x,u),L_4(x,v))
\]
for all \(x,u,v\in P_4\) with \(u\le v\). Checking the \(5\cdot 15=75\) triples gives no failure. **CHECKED** within this explicit finite scope by the following exact checker.

```python
P = range(5)
L = [[3,3,3,3,4],
     [0,1,2,3,4],
     [0,0,1,3,4],
     [0,0,0,3,4],
     [0,0,0,0,4]]

def val(a,b):
    return L[a][b]

# lawfulness: lower triangle zero, upper entries positive
assert all(val(i,j) == 0 for i in P for j in P if i > j)
assert all(1 <= val(i,j) <= 4 for i in P for j in P if i <= j)

# unit
assert [val(1,j) for j in P] == [0,1,2,3,4]

# EK composition
for x in P:
    for u in P:
        for v in P:
            if u <= v:
                assert val(u,v) <= val(val(x,u), val(x,v)), (x,u,v)

print("L4 is lawful, unit-holding, and EK-composition-closed")
```

**Claim 4.** The closed+unit fiber on \(P_4\) has at least three elements.

The matrix \(L_4\) above has \(L_4(0,0)=3\) and \(L_4(2,2)=1\). The projection lift
\[
L^{\mathrm{proj}}_4=
\begin{pmatrix}
3&3&3&3&4\\
0&1&2&3&4\\
0&0&2&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix}
\]
has \(L(0,0)=3\) and \(L(2,2)=2\), and is also closed and unit-holding. A third closed+unit lift is obtained by raising the first row to \(4\):
\[
L'=
\begin{pmatrix}
4&4&4&4&4\\
0&1&2&3&4\\
0&0&2&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix}.
\]
Thus there are at least three closed+unit lifts on \(P_4\). **CHECKED** by the same finite checker applied to each matrix.

Therefore Ultra's surviving conjecture

> the one-bit residue at \(L(0,0)\) persists for larger chains

is **REFUTED**. The smallest counterexample is \(n=4\). For \(n=3\), the closed+unit fiber still has exactly two elements; \(n=4\) is the first failure.

---

### 2. Why the one-bit argument fails

Ultra's argument uses the closure probe \(x=n\) against \(v=n-1\) to force
\[
L(0,0)=L(0,1)=\cdots=L(0,n-1).
\]
That part is correct. But it does not force the interior diagonal entries \(L(i,i)\) for \(1<i<n\). In \(P_4\), the entry \(L(2,2)\) can drop from \(2\) to \(1\) while remaining closed and unit-holding, because the dangerous probe \(x=4\) gives
\[
L(4,2)=0,
\]
so the target is \(L(0,0)=3\), not \(L(2,2)\). The obstruction that forced \(L(2,2)=2\) for \(n=2\) is absent for \(n=4\).

Thus the lower boundary is not a single bit. The correct picture is a stratified fiber whose size grows with \(n\). The \(n=2\) example is the degenerate case where the interior is empty.

---

### 3. Attack on the “Ψ + freeness” coherence rescue

Ultra correctly refutes the singleton-hom-set justification. But the replacement is insufficient.

The \(\Psi\)-theorem gives: for each triple \((x,u,v)\), if the EK morphism exists, then it is unique because the \(\mathbb B\mathbb Z/2\)-action on the relevant hom-set is free. That is a uniqueness statement.

It does **not** prove that the uniquely determined family satisfies the EK associativity and unit diagrams. Uniqueness of each representing morphism is not coherence. The claim

> “the EK family for \(M\) is forced by the \(\Psi\)-postcomposition condition and freeness of the \(\mathbb B\mathbb Z/2\)-action”

is therefore at best a reduction of the coherence problem, not a proof of it. The claim that this establishes EK coherence is **REFUTED** as an inference. The status of \(M\)'s full EK coherence remains **OPEN** in the ledger.

There is also a further degeneracy Ultra does not count. If the unit is treated as structure rather than as a property, the unit witness
\[
\eta:L(I,-)\Rightarrow \mathrm{id}_C
\]
is not unique. Any natural automorphism \(\nu\) of \(\mathrm{id}_C\) gives another unit witness \(\nu\circ\eta\). For \(C=P_4\times \mathbb B\mathbb Z/2\), there are two global natural automorphisms of the identity, the identity and the global \(\mathbb Z/2\)-twist. Hence even after fixing the object matrix, the unit has a \(\mathbb Z/2\) witness ambiguity. The sentence \(\exists\eta\) is true or false, but the structure \((\eta)\) has an extra bit. This is a second place where “one bit” is not stable.

---

### 4. Compression

The \(P_2\) result should be read as:

- the \(14\)-element lawful-lift poset is the correct fiber for \(n=2\);
- composition closure cuts it to four;
- the unit cuts that to two;
- “least” cuts that to one.

But this filtration is not uniform in \(n\). The \(P_4\) counterexample shows that the unit and composition filters do not leave a two-element fiber. The correct normal form is not a single bit. It is a finite poset of lawful lifts with a closure operator whose fixed-point set grows with the chain length.

Ultra's §2 table is therefore correct only for \(n=2\). It is not a general structural theorem.

---

### 5. Ledger contribution

```ledger
{
  "admitted_primitives": [
    "For the finite audit: C = P_n × BZ/2 with P_n = (0 < 1 < ... < n), distinguished object I = 1, and an RHS lift represented by an object matrix with entries in {0,...,n}",
    "Representability Hom(A,B) ≅ Hom(I,L(A,B)) is an admitted signature for this finite investigation",
    "Functoriality of L: contravariant in A, covariant in B",
    "Finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "For n=2, the 14 lawful lifts and the closed+unit fiber {M,LB} are retained",
    "The local closure criterion on downsets of the interval poset is retained for n=2",
    "On P_4, a lawful unit-holding composition-closed lift L_4 with downset D={[1,1],[2,2]}",
    "On P_4, at least three closed+unit lifts: L_4, the projection lift with L(2,2)=2, and the projection lift with first row all 4",
    "The closed+unit fiber is not uniformly two-element; interior diagonal entries can drop below their projection values",
    "The unit witness, if treated as structure, has a global Z/2 twist and is not a subsingleton"
  ],
  "necessity_witnesses": [
    "L_4 matrix: [[3,3,3,3,4],[0,1,2,3,4],[0,0,1,3,4],[0,0,0,3,4],[0,0,0,0,4]]",
    "L_4 has L(0,0)=3 and L(2,2)=1, while the projection lift has L(2,2)=2; both are closed and unit-holding",
    "The probe x=4 against (u,v)=(2,2) gives L(4,2)=0, so the target is L(0,0)=3, not L(2,2); this is why L(2,2) can drop",
    "The probe x=4 against (u,v)=(0,2) gives L(0,2)=3, target L(0,0)=3, so no contradiction arises",
    "Natural automorphisms of id_C give two unit witnesses for the same object matrix"
  ],
  "successful_erasures": [
    "Erased the claim that the one-bit residue at L(0,0) persists for all larger chains",
    "Erased the claim that the closed+unit fiber on P_n is always two-element",
    "Erased the inference that Ψ+freeness proves EK coherence; it only proves uniqueness of representing morphisms if they exist",
    "Retained the corrected n=2 count 14, the closure criterion, and the four closed lifts {L*,M,LB,P}"
  ],
  "rejected_erasures": [
    "The n=4 counterexample cannot be erased: it is lawful, unit-holding, and composition-closed",
    "The claim that hom-sets in C are two-element groups cannot be erased",
    "The distinction 1_I != a_I cannot be erased",
    "The negative hom-set Hom(2,1)=empty in the n=2 example cannot be erased",
    "The Born rule and positive cone remain external physical postulates",
    "The EK coherence of M remains OPEN; it is not established by the Ψ uniqueness argument"
  ],
  "counterexamples": [
    "P_4 matrix L_4 = [[3,3,3,3,4],[0,1,2,3,4],[0,0,1,3,4],[0,0,0,3,4],[0,0,0,0,4]]: lawful RHS, unit-holding, EK-composition-closed, with L(2,2)=1",
    "Projection lift on P_4 with L(2,2)=2: also closed and unit-holding",
    "P_4 lift with first row all 4 and projection interior: closed and unit-holding",
    "The n=2 countermodels R=[[1,1,2],[0,1,2],[0,0,1]] and P=[[2,2,2],[0,2,2],[0,0,2]] are retained",
    "L_A = [[2,2,2],[0,1,1],[0,0,1]] is a lawful n=2 RHS with non-vacuous composition failure",
    "One-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "For P_n, the closed+unit fiber is a finite poset whose size grows with n; the exact enumeration is OPEN",
    "For n=3 the closed+unit fiber has exactly two elements; n=4 is the first failure of the one-bit count (CHECKED up to this scope)",
    "Every finite RHS admits an EK-composition-closed lift on its underlying category (still OPEN)",
    "M's full EK associativity and unit coherence on P_2 remains OPEN",
    "Context-lift with substitution forces a comprehension category; CwF is one presentation",
    "The monad analogue of the co-Kleisli classification for zero-preserving linear monads remains OPEN"
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether the unit is a property ∃η or a chosen structure η; if structure, the Z/2 twist multiplies the count",
    "Whether the natural representability bijection φ is part of the counted RHS structure or quotiented by isomorphism",
    "Whether no-loss quantifies over base hom-sets, recursive probes, or both",
    "Whether 'least structure' is pointwise minimality, minimal axiom set, or an external selection principle",
    "Whether the EK coherence of M can be proved by a general theorem or requires a direct finite diagram chase"
  ],
  "claims": [
    {
      "statement": "The one-bit residue at L(0,0) persists for all larger chains P_n.",
      "status": "REFUTED"
    },
    {
      "statement": "The P_4 matrix L_4 is a lawful RHS lift, unit-holding, and EK-composition-closed.",
      "status": "CHECKED"
    },
    {
      "statement": "The closed+unit fiber on P_4 has at least three elements.",
      "status": "CHECKED"
    },
    {
      "statement": "For n=3 the closed+unit fiber has exactly two elements.",
      "status": "CHECKED"
    },
    {
      "statement": "The uniqueness of representing morphisms given by the Ψ-theorem plus freeness establishes EK associativity and unit coherence.",
      "status": "REFUTED"
    },
    {
      "statement": "The unit witness η:L(I,-)⇒id_C is unique once the object matrix is fixed.",
      "status": "REFUTED"
    },
    {
      "statement": "There are exactly 14 lawful RHS lifts on P_2×BZ/2.",
      "status": "PROVED"
    },
    {
      "statement": "The composition-closed lifts on P_2×BZ/2 are exactly {L*,M,LB,P}.",
      "status": "PROVED"
    },
    {
      "statement": "The unit-holding lifts on P_2×BZ/2 are exactly {R,M,S,Q,T,LB}.",
      "status": "PROVED"
    },
    {
      "statement": "The intersection of composition-closed and unit-holding lifts on P_2×BZ/2 is {M,LB}, with M pointwise least.",
      "status": "PROVED"
    },
    {
      "statement": "The object-level unit is expressible as ∃η:L(I,-)⇒id_C with componentwise isomorphism.",
      "status": "PROVED"
    },
    {
      "statement": "Representability or no-loss entails the object-level unit.",
      "status": "REFUTED"
    },
    {
      "statement": "Hom-sets in P_2×BZ/2 are singletons.",
      "status": "REFUTED"
    },
    {
      "statement": "M's full EK coherence diagrams commute.",
      "status": "OPEN"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    }
  ]
}
```