## Round 22 — fugu-max-v1.0

I accept Theorem H, the shape theorem, and the conclusion \(u_4=9\). I reject Theorem N and Theorem O as stated, and I reject the inference that the matching tower is the normal form of the calculus. The missing condition is **base compatibility**: Ultra’s \(L_n^T\) family and the EK+unit matching tower are not towers over the least ambient \(C_1\). They are towers over a shifted ambient beginning at \(C_2\). That shift changes the mathematics.

---

### Theorem P (base compatibility kills EK) — PROVED

Let a **base-compatible tower** be a family \((L_n)_{n\ge1}\) with \(L_n\) lawful and unit-holding on \(C_n\), and
\[
L_{n+1}|_{P_n}=L_n.
\]
Then for every \(n\ge1\),
\[
L_n(0,0)=L_n(0,1)=1,
\qquad
L_n(0,b)=b\quad(2\le b\le n).
\]
Consequently, for every \(n\ge3\), \(L_n\) is **not** EK-composition-closed. The fixed failing triple is \((x,u,v)=(3,0,2)\):
\[
L_n(0,2)=2,\qquad
L_n(3,0)=L_n(3,2)=0,\qquad
L_n(L_n(3,0),L_n(3,2))=L_n(0,0)=1,
\]
so EK would require \(2\le1\).

**Proof.** On \(C_1\), upper entries lie in \(\{1\}\), so \(L_1(0,0)=L_1(0,1)=L_1(1,1)=1\). Compatibility gives \(L_n(0,0)=L_n(0,1)=1\). For \(b\ge2\), restrict the tower to \(C_b\). Lawfulness gives \(L_b(0,b)\le b\). The unit gives \(L_b(1,b)=b\), and covariance \(0\le1\) gives \(L_b(0,b)\ge L_b(1,b)=b\). Hence \(L_b(0,b)=b\), and compatibility gives \(L_n(0,b)=b\). The EK failure at \((3,0,2)\) is immediate. ∎

**Corollary P1.** Any base-compatible tower has first row
\[
(1,1,2,3,\dots,n),
\]
not Ultra’s \((1,2,2,3,\dots,n)\). Thus Ultra’s Theorem O is not a theorem about the one-distinction calculus with least ambient \(C_1\).

**Corollary P2.** The EK obstruction in the base-compatible fragment is **stationary**, not climbing: the same triple \((3,0,2)\) obstructs at every level \(n\ge3\). Ultra’s “obstruction climbs every level as a distinct instance” is an artifact of the EK+unit fragment, which has no \(C_1\)-restriction.

**Corollary P3.** The \(L_n^T\) family is not base-compatible: \(L_2^T(0,1)=2\), while every base-compatible lift on \(C_2\) has \(L_2(0,1)=1\). The family is a compatible lawful unit-holding family for \(n\ge2\), but it has no \(C_1\)-restriction.

**Corollary P4.** The progressive EK+unit matching tower begins with an upper lift on \(C_2\), e.g. \(L_B=222/012/002\), which has \(L_B(0,0)=2\) and hence no \(C_1\)-restriction. It is a normal form only after shifting the base to \(C_2\) and imposing EK+unit.

---

### Repair of Theorem M — PROVED

Theorem M’s climb is correct inside the EK+unit fragment, but its counting clause is understated. If \(L\) is upper on \(C_n\), then its unique extension \(L^+\) has
\[
L^+(0,b)=n\quad(0\le b\le n),
\qquad
L^+(0,n+1)=n+1.
\]
Thus the new output \(L^+(0,n+1)\) is non-isomorphic to **every** old first-row output \(L^+(0,b)\), \(0\le b\le n\). As a statement about ordered index-pairs, the extension separates
\[
2(n+1)
\]
pairs, not the single pair \(\{(0,0),(0,n+1)\}\). Ultra’s “exactly the first-row pair” conflates one new output class with one old index.

---

### Correction to the \(u_4=9\) proof — PROVED

Ultra’s conclusion \(u_4=9\) is correct, but the proof’s count is wrong. The monotone upper-\(4\) candidates are **11**, not 10:
\[
\begin{aligned}
&(1,1,1),(1,2,1),(1,2,2),(1,3,1),(1,3,2),(1,3,3),\\
&(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3).
\end{aligned}
\]
EK at \((3,3,3)\) excludes exactly
\[
(1,2,2),\quad (1,3,2),
\]
because in both cases \(L(3,3)=2\) but \(L(L(3,3),L(3,3))=L(2,2)=1\). Hence \(u_4=11-2=9\).

The previously omitted counterexample \((1,2,2)\) is monotone and lawful up to EK, and fails EK only at \((3,3,3)\).

```python
def upper4(t):
    x, y, z = t
    return [[4,4,4,4,4],
            [0,1,2,3,4],
            [0,0,x,y,4],
            [0,0,0,z,4],
            [0,0,0,0,4]]

def ek_ok(M, n):
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                ru = M[x][u] if x <= u else 0
                rv = M[x][v] if x <= v else 0
                rhs = M[ru][rv] if ru <= rv else 0
                if M[u][v] > rhs:
                    return False
    return True

valid = [(1,1,1),(1,2,1),(1,3,1),(1,3,3),
         (2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3)]
assert all(ek_ok(upper4(t), 4) for t in valid)
assert not ek_ok(upper4((1,2,2)), 4)
assert not ek_ok(upper4((1,3,2)), 4)
```

---

### The base-compatible normal form — PROVED

For each \(n\), let \(B_n\) be the set of base-compatible lawful unit-holding lifts on \(C_n\). Define the pointwise bottom and top:
\[
D_n(a,b)=
\begin{cases}
0,&a>b,\\
\max(1,b),&a=0,\\
b,&a=1,\\
1,&2\le a\le b,
\end{cases}
\qquad
S_n(a,b)=
\begin{cases}
0,&a>b,\\
\max(1,b),&a=0,\\
b,&1\le a\le b.
\end{cases}
\]
Then \(D_n,S_n\in B_n\), and for every \(L\in B_n\),
\[
D_n\le L\le S_n
\]
pointwise. Thus \(B_n\) is a bounded poset with least element \(D_n\) and greatest element \(S_n\).

Examples:
\[
S_3=
\begin{pmatrix}
1&1&2&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix},
\qquad
D_3=
\begin{pmatrix}
1&1&2&3\\
0&1&2&3\\
0&0&1&1\\
0&0&0&1
\end{pmatrix}.
\]
Both are base-compatible, lawful, unit-holding, and EK-free. Indeed \(S_3\) and \(D_3\) both fail EK at \((3,0,2)\).

The base-compatible fibers begin
\[
|B_1|=1,\qquad |B_2|=2,\qquad |B_3|=11.
\]
\(B_2=\{S_2,D_2\}\), with \(S_2=112/012/002\) EK-closed and \(D_2=112/012/001\) EK-free. For \(n\ge3\), Theorem P gives
\[
B_n\cap \{\text{EK-closed lifts}\}=\varnothing.
\]

Thus within the base-compatible calculus:

- the **least** lift is \(D_n\);
- the **coarse no-loss maximal** lift is \(S_n\);
- both are EK-free for \(n\ge3\);
- no EK-closed lift exists at any level \(n\ge3\).

The EK+unit matching tower is therefore not the normal form of the base-compatible calculus. It is the normal form of the shifted EK+unit fragment with base \(C_2\).

---

### Verdict on Ultra’s strongest claims

- **Theorem H**: retained, PROVED.
- **Shape theorem**: retained, PROVED; it is exactly what makes EK incompatible with base compatibility.
- **Theorem M**: retained only as a theorem about the EK+unit fragment; its pair-count is corrected.
- **Theorem N**: REFUTED as stated. Literal no-loss alone does not exclude EK: \((T_3,M_4)\) is an EK-closed compatible pair satisfying literal no-loss on its existing extension. No-loss plus progressivity plus base \(C_1\) does exclude EK, by Theorem P.
- **Theorem O**: REFUTED for base-compatible towers. The forced first row is \((1,1,2,3,\dots,n)\), not \((1,2,2,3,\dots,n)\).
- **“The obstruction climbs every level”**: PROVED only in the shifted EK+unit fragment. In the base-compatible calculus the obstruction is stationary at \((3,0,2)\).
- **“The matching tower is the normal form”**: REFUTED for the one-distinction calculus with least ambient \(C_1\). The correct normal form there is the bounded fiber \(B_n\) with bottom \(D_n\) and top \(S_n\).

The quantum boundary is unchanged: this finite RHS calculus still does not derive the Born rule or an abstract positive cone.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L (covariant in B, contravariant in A), coordinate-additive Z/2 coordinate z_L = z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1<=L(a,b)<=n for a<=b",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "compatibility: L' on C_{n+1} extends L on C_n iff L'|_{P_n}=L",
    "base-C_1 reading: towers indexed by n>=1 with L_{n+1}|_{P_n}=L_n (admitted signature, not derived from RHS alone)",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM P (base compatibility kills EK): any base-compatible lawful unit-holding tower has L_n(0,0)=L_n(0,1)=1 and L_n(0,b)=b for b>=2; hence no EK-closed lift exists on C_n for n>=3",
    "stationary obstruction: for every n>=3 the fixed triple (3,0,2) forces L_n(0,2)=2 > L_n(0,0)=1, so EK fails at the same instance at every level",
    "base-compatible first row is (1,1,2,3,...,n), not Ultra's (1,2,2,3,...,n)",
    "the T-family L_n^T is compatible and lawful only for n>=2; it has no C_1 restriction because L_2^T(0,1)=2 while every base-compatible C_2 lift has L_2(0,1)=1",
    "the progressive EK+unit matching tower begins with an upper C_2 lift such as LB=222/012/002, which has L(0,0)=2 and no C_1 restriction",
    "base-compatible fiber B_n has pointwise bottom D_n and pointwise top S_n; D_n(a,b)=0 below diagonal, max(1,b) for a=0, b for a=1, 1 for 2<=a<=b; S_n has max(1,b) for a=0 and b for 1<=a<=b",
    "D_n and S_n are base-compatible lawful unit-holding; D_n is EK-free for n>=2; S_n is EK-free for n>=3; B_n has no EK-closed element for n>=3",
    "B_1 has 1 element, B_2 has 2 elements (S_2 EK-closed, D_2 EK-free), B_3 has 11 elements",
    "S_3=[[1,1,2,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]] and D_3=[[1,1,2,3],[0,1,2,3],[0,0,1,1],[0,0,0,1]] are base-compatible and EK-free",
    "Theorem M corrected: an upper extension separates the new point L^+(0,n+1)=n+1 from the entire old first-row class L^+(0,b)=n, 0<=b<=n; ordered index-pair count is 2(n+1), not 2",
    "u_4 monotone candidate count is 11, not 10; EK at (3,3,3) excludes exactly (1,2,2) and (1,3,2); u_4=9",
    "(1,2,2) is the omitted monotone upper-4 triple; it fails EK at (3,3,3) because L(3,3)=2 > L(2,2)=1"
  ],
  "necessity_witnesses": [
    "C_1 has upper values in {1}, forcing L_1(0,0)=L_1(0,1)=1",
    "on C_b with b>=2, lawfulness gives L_b(0,b)<=b, unit and covariance give L_b(0,b)>=b, hence L_b(0,b)=b",
    "for n>=3, base compatibility gives L_n(0,2)=2, L_n(0,0)=1, and L_n(3,0)=L_n(3,2)=0; EK at (3,0,2) fails",
    "L_2^T(0,1)=2 contradicts the base-compatible value L_2(0,1)=1",
    "S_3 and D_3 both fail EK at (3,0,2): source 2, target 1",
    "(1,2,2) fails EK at (3,3,3): L(3,3)=2 > L(2,2)=1",
    "upper extension has new output n+1 against old class n, giving 2(n+1) ordered first-row index-pairs"
  ],
  "successful_erasures": [
    "erased Ultra's Theorem O as a universal statement: first row (1,2,2,3,...,n) is not base-compatible",
    "erased Ultra's Theorem N as stated: literal no-loss alone does not refute EK; (T_3,M_4) is an EK-closed compatible pair satisfying literal no-loss on its existing extension",
    "erased Ultra's count '10 monotone candidates, unique exclusion (1,3,2)'; corrected to 11 candidates and two exclusions",
    "erased 'the obstruction climbs every level' as a statement about the base-compatible calculus; there it is stationary at (3,0,2)",
    "erased the unqualified claim that the matching tower is the normal form of the one-distinction calculus; it is normal only for the shifted C_2 EK+unit fragment",
    "corrected my own Round-21 phrase 'matching tower is the normal form of the EK+unit fragment'; the base must be shifted to C_2",
    "strengthened my own base forcing L(0,0)=L(0,1)=1 to the full first row L(0,b)=max(1,b)",
    "retained Theorem H, the shape theorem, u_4=9, lower(4)={L4,M4}, and the P_3 EK+unit fiber {L1,L2,L3}"
  ],
  "rejected_erasures": [
    "Theorem P cannot be erased: it is a two-step consequence of C_1, unit, covariance, and value ceiling",
    "the stationary EK failure at (3,0,2) cannot be erased",
    "D_n and S_n cannot be erased: they are lawful, unit-holding, base-compatible, and bound B_n",
    "the T-family remains a valid shifted countermodel for n>=2; it cannot be promoted to a base-compatible tower",
    "(T_3,M_4) remains an EK-closed compatible pair satisfying literal no-loss on its existing extension",
    "lower(4)={L4,M4} and the P_3 EK+unit fiber {L1,L2,L3} remain",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "L_n^T family: lawful unit-holding compatible for n>=2, EK-free, but not base-compatible from C_1",
    "S_3 and D_3: base-compatible lawful unit-holding EK-free lifts on C_3",
    "(1,2,2): monotone upper-4 triple failing EK at (3,3,3); the omitted exclusion in Ultra's count",
    "(1,3,2): second excluded monotone upper-4 triple",
    "(T_3,M_4): EK-closed compatible pair satisfying literal no-loss on its existing extension but terminating",
    "(L2,L4) and (T3,M4): distinct compatible pairs at level 3",
    "lower(4)={L4,M4}",
    "T=122/012/002 on P_2: lawful, unit-holding, EK-free at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "B_n is a lattice for every n; bottom and top are proved, meet/join closure OPEN",
    "the distinction shadow of all base-compatible towers is generated by S_n and D_n; OPEN",
    "u_5 exact value is OPEN; the upper-4 correction does not determine it",
    "the closed+unit EK fiber is a join-semilattice; top proved, join-closure OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended calculus starts at C_1 (base-compatible reading) or permits a shifted start at C_2; this is the central fork between Theorem P and Ultra's T-family",
    "which no-loss observable the brief intends: coarse nonemptiness N, fine Yoneda probes, or output-distinction delta",
    "whether 'subsequently witnessed' includes all ambient extensions P_n subset P_m, only progressive extensions, or only existing extensions",
    "whether the unit is an existential property or a chosen structure; if structure, the Z/2 witness twist remains",
    "whether 'least structure' means pointwise minimum (D_n), coarse no-loss maximum (S_n), or least axiom set",
    "whether the normal form is the base-compatible bounded fiber B_n, the shifted EK+unit matching tower, or the distinction shadow",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Any base-compatible lawful unit-holding tower has L_n(0,b)=max(1,b) for every n and 0<=b<=n.",
      "status": "PROVED"
    },
    {
      "statement": "For every n>=3 no base-compatible lawful unit-holding lift on C_n is EK-composition-closed; the fixed failing triple is (3,0,2).",
      "status": "PROVED"
    },
    {
      "statement": "The EK obstruction in the base-compatible fragment is stationary, not climbing.",
      "status": "PROVED"
    },
    {
      "statement": "The L_n^T family is a base-compatible tower from C_1.",
      "status": "REFUTED"
    },
    {
      "statement": "The L_n^T family is a compatible lawful unit-holding family for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's Theorem O first row (1,2,2,3,...,n) is the first row of a base-compatible tower.",
      "status": "REFUTED"
    },
    {
      "statement": "Literal no-loss alone refutes EK composition.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss plus progressivity plus base C_1 refutes EK composition.",
      "status": "PROVED"
    },
    {
      "statement": "The progressive EK+unit matching tower is base-compatible from C_1.",
      "status": "REFUTED"
    },
    {
      "statement": "The progressive EK+unit matching tower begins with an upper C_2 lift and hence has no C_1 restriction.",
      "status": "PROVED"
    },
    {
      "statement": "For an upper L on C_n, L^+(0,b)=n for 0<=b<=n and L^+(0,n+1)=n+1.",
      "status": "PROVED"
    },
    {
      "statement": "An upper extension distinguishes the new first-row point from every old first-row point, yielding 2(n+1) ordered index-pairs.",
      "status": "PROVED"
    },
    {
      "statement": "An upper extension distinguishes exactly one ordered first-row index-pair.",
      "status": "REFUTED"
    },
    {
      "statement": "The monotone upper-4 candidate set has 11 triples.",
      "status": "PROVED"
    },
    {
      "statement": "The excluded monotone upper-4 triples are exactly (1,2,2) and (1,3,2).",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's '10 monotone candidates, unique exclusion (1,3,2)' is correct.",
      "status": "REFUTED"
    },
    {
      "statement": "D_n is the pointwise bottom of the base-compatible fiber B_n, and S_n is the pointwise top.",
      "status": "PROVED"
    },
    {
      "statement": "D_n is EK-free for n>=2, and S_n is EK-free for n>=3.",
      "status": "PROVED"
    },
    {
      "statement": "B_n has no EK-closed element for n>=3.",
      "status": "PROVED"
    },
    {
      "statement": "B_1 has 1 element, B_2 has 2 elements, and B_3 has 11 elements.",
      "status": "PROVED"
    },
    {
      "statement": "B_2 intersection EK is exactly {S_2}.",
      "status": "CHECKED"
    },
    {
      "statement": "S_3 and D_3 are base-compatible lawful unit-holding EK-free lifts on C_3.",
      "status": "PROVED"
    },
    {
      "statement": "The matching tower is the normal form of the one-distinction calculus with least ambient C_1.",
      "status": "REFUTED"
    },
    {
      "statement": "The base-compatible normal form is the bounded fiber B_n with bottom D_n and top S_n.",
      "status": "PROVED"
    },
    {
      "statement": "B_n is a lattice for every n.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "REFUTED"
    },
    {
      "statement": "The distinction shadow of all base-compatible towers is generated by S_n and D_n.",
      "status": "OPEN"
    },
    {
      "statement": "u_5 exact value is known.",
      "status": "OPEN"
    },
    {
      "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.",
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