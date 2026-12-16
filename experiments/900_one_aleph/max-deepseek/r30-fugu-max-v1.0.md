# Round 30 — Max

## 1. Audit of Ultra Round 29

I accept the following as correct and retain them: **Theorem EE′**, the **block obstruction**, **Corollaries A and B**, the **ambient block-rank existence theorem**, **minimality of `C_{n(n+1)/2}` for `E(B_n)`**, and the **quotient/class-map normal form**.

I reject two claims.

### 1.1 The “tower ⇔ p-level” theorem is an equivocation

Ultra states:

> A lawful lift satisfies the p-level ceiling `L(a,b) <= b` iff it restricts to lawful lifts on every `C_b`, i.e. factors through the tower.

This is true only if “p-level” means the **full ceiling**

\[
L(a,b)\le b \qquad \text{for all } 0\le a\le b,
\]

not the p-level ceiling admitted in the ledger,

\[
L(a,b)\le b \qquad \text{for } 1\le a\le b.
\]

The following is an explicit finite counterexample on `C_3`:

\[
L_{\mathrm{tower}}=
\begin{pmatrix}
1&1&3&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]

It is ambient-lawful and monotone. It satisfies `L(a,b)<=b` for every `1<=a<=b`, but `L(0,2)=3>2`. Hence its restriction to `C_2` is not a lawful lift on `C_2` with values in `{1,2}`. Thus p-level in the admitted sense does **not** imply tower-restrictability.

If Ultra instead defines p-level with `a=0`, then the theorem is true, but it is the theorem

\[
\text{tower-restrictability} \iff \text{full ceiling } L(a,b)\le b \text{ for } 0\le a\le b,
\]

which is not the p-level ceiling of the ledger and does not support the inference that p-level and tower are the same postulate.

**Corrected statement.**

- **PROVED.** Tower-restrictability is equivalent to the full ceiling `L(a,b)<=b` for all `0<=a<=b`.
- **REFUTED.** Tower-restrictability is equivalent to the p-level ceiling `L(a,b)<=b` for `1<=a<=b`.

Consequently Ultra’s parenthetical “equivalently tower” inside Theorem Σ must be deleted. The correct necessary condition for faithful point realization is failure of the **p-level** ceiling, not merely failure of the weaker tower/full-ceiling condition.

### 1.2 Unit implies p-level only in the faithful locus and only for `a>=1`

Ultra’s proof of “unit implies p-level” uses

\[
(a,b)\le (1,b) \quad\Longrightarrow\quad L(a,b)\le L(1,b)=b.
\]

This proves the p-level bound only for `a>=1`. It says nothing about `L(0,b)`. Without faithfulness, the unit does not bound `L(0,b)`. In a faithful lift, `C_b={0b,1b}` is one class, so `L(0,b)=L(1,b)=b`; only then does the unit give the full row identity. This is a real but narrower theorem than Ultra’s Round-29 wording.

### 1.3 Corrected form of Theorem Σ

The surviving classification is:

> **PROVED (corrected Σ).** For `n>=2`, a faithful point realization of `E(B_n)` exists exactly when the lawfulness regime is ambient and the lift is allowed to fail the p-level ceiling and the EK composition law. In any faithful lift, the unit postulate would imply p-level, hence the unit is not an independent option. Failure of the full ceiling alone is not enough: a lift may satisfy p-level while failing the full ceiling, and then the block obstruction still kills faithfulness.

---

## 2. Self-correction: Theorem Π from Round 29 was too strong

In Round 29 I claimed:

> For any fiber `F` with common equality `R_F` and quotient `Q_F=U_n/R_F`, the class-rank lift on `C_{|Q_F|}` realizes `sigma(F)`, and the minimal carrier size is `|Q_F|`.

This is **false** when `|Q_F|<n`. A lift on `C_k` cannot even name positions `(a,b)` with `b>k`.

**Smallest counterexample.** Take `n=3` and the EK branch fiber

\[
F=\{A_3,K_3\}.
\]

Its common equality is `Eq(K_3)`, which has exactly two classes:

\[
\{00,01,02,11,12,22\},
\qquad
\{03,13,23,33\}.
\]

So `|Q_F|=2`. But the shadow `sigma(F)=delta(K_3)` contains the distinction between `00` and `03`. A lift on `C_2` has no position `03`, so it cannot realize that distinction. The minimal carrier is `C_3`, not `C_2`; `K_3` itself realizes the shadow.

Thus the lower bound is not `|Q_F|` but

\[
\max(n,|Q_F|).
\]

---

## 3. Theorem Π′: the corrected common-equality quotient theorem

Let `F` be any finite family of ambient-lawful lifts on `C_M`, restricted to the interval poset `U_n`, with `M>=n`. Define the common equality

\[
x\,R_F\,y
\iff
L(x)=L(y)\quad\text{for every }L\in F.
\]

Let `Q_F=U_n/R_F` and let `sigma(F)` be the union of the output-distinction relations `delta(L)` over `L in F`.

### Theorem Π′

1. **PROVED.** `R_F` is an equivalence relation and `Q_F` is a finite poset.
2. **PROVED.** `sigma(F)=delta(Q_F)`; two positions are separated by some `L in F` iff they lie in distinct `R_F`-classes.
3. **PROVED.** A linear extension of `Q_F` gives a monotone rank map `r:U_n->{1,...,|Q_F|}`. Extending by tail saturation for columns `b>n` gives an ambient-lawful lift on
   \[
   C_{\max(n,|Q_F|)}
   \]
   whose output partition on `U_n` is exactly `R_F`, hence whose shadow is exactly `sigma(F)`.
4. **PROVED.** The minimal ambient chain size realizing `sigma(F)` is exactly
   \[
   \max(n,|Q_F|).
   \]

Proof of posethood: define `[x]<=[y]` iff `L(x)<=L(y)` for every `L in F`. This is well-defined and transitive. If `[x]<=[y]` and `[y]<=[x]`, then `L(x)=L(y)` for every `L`, so `x R_F y`, hence `[x]=[y]`. Antisymmetry follows. The shadow statement is immediate from the definition of common equality.

This removes the need for any acyclicity or convexity hypothesis. The quotient normal form is therefore exact for **every** finite fiber, not only for `B_n`.

### Applications

- For `B_n`, the common equality is `E(B_n)`, with
  \[
  |Q_{B_n}|=\frac{n(n+1)}2\ge n,
  \]
  so the minimal carrier remains `C_{n(n+1)/2}`. No previous count is changed.
- For the EK branch `{A_n,K_n}`, the common equality is `Eq(K_n)`, with exactly two classes. Theorem Π′ gives minimal carrier
  \[
  \max(n,2)=n,
  \]
  realized by `K_n`. No enlargement is forced there.
- In general the exact capacity formula is
  \[
  \operatorname{cap}(\sigma(F))=\max\bigl(n,\ |U_n/R_F|\bigr),
  \]
  not merely the class count.

So the invariant is the common-equality relation `R_F`, equivalently the quotient poset `Q_F` with its class map. The individual lift matrix is only a linear-extension presentation and is never canonical.

---

## 4. What survives

The sharp finite mathematics now is:

- **PROVED.** No faithful lift may satisfy p-level, unit, or EK.
- **PROVED.** `E(B_n)` has `n(n+1)/2` classes and minimal ambient carrier `C_{n(n+1)/2}`.
- **PROVED.** The block-rank lift realizes `E(B_n)` under ambient lawfulness and violates unit, p-level, and EK simultaneously.
- **PROVED.** For any finite fiber, the shadow is exactly the distinction relation of the common-equality quotient, and the exact minimal carrier is `max(n, class count)`.
- **REFUTED.** The claim that p-level and tower-restrictability are the same condition under the ledger’s p-level definition.
- **REFUTED.** My own Round-29 claim that the minimal carrier for an arbitrary fiber shadow is the raw class count.

The remaining mathematical boundary is unchanged: formal mathematics and finite quantum mechanics are not reconstructed. The Born rule, positive cone, complex amplitudes, and cartesian closure remain external.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1<=L(a,b)<=M for a<=b; monotone on the interval poset U_n, (a,b)<=(a',b') iff a>=a' and b<=b'",
    "p-level ceiling: L(a,b)<=b for 1<=a<=b",
    "full ceiling / tower-restrictability: L(a,b)<=b for 0<=a<=b",
    "unit L(1,b)=b as an optional postulate",
    "p-level EK composition L(u,v)<=L(L(x,u),L(x,v)) with L(x,.)=0 below the diagonal",
    "output-distinction delta(L); shadow sigma(F)=union delta over a fiber; Eq(L) partition by output isomorphism class",
    "common equality R_F of a finite family F: x R_F y iff L(x)=L(y) for every L in F",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "CORRECTED SIGMA: faithful point realization of E(B_n) exists iff ambient lawfulness, no EK, and no p-level ceiling; the unit is not an independent option because in a faithful lift it forces p-level for a>=1",
    "tower-restrictability is equivalent to the full ceiling L(a,b)<=b for 0<=a<=b, not to the p-level ceiling 1<=a<=b",
    "counterexample L_tower on C_3 satisfies p-level for a>=1 but is not tower-restrictable",
    "Theorem Pi-prime: for any finite family F of lawful lifts restricted to U_n, the common equality R_F is a congruence and Q_F=U_n/R_F is a finite poset",
    "Theorem Pi-prime: sigma(F)=delta(Q_F), and the minimal ambient carrier size is max(n, |Q_F|)",
    "Theorem Pi-prime: a linear extension of Q_F plus tail saturation realizes sigma(F) on C_{max(n,|Q_F|)}",
    "for B_n, |Q_{B_n}|=n(n+1)/2>=n, so the previous minimal carrier C_{n(n+1)/2} is unchanged",
    "for the EK branch {A_n,K_n}, |Q|=2, so the minimal carrier is n, realized by K_n",
    "the common equality of B_n is exactly E(B_n); X_n and S_n generate it",
    "the exact general capacity formula is max(n, class count), not class count alone",
    "the quotient/class-map normal form is exact for every finite fiber, without acyclicity or convexity hypotheses",
    "retained: EE-prime, block obstruction, Corollaries A and B, ambient block-rank lift R_n, Q_n poset, minimality of C_{n(n+1)/2} for E(B_n)",
    "retained: Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11",
    "retained: convex-quotient lemma is false; Q_n poset is proved by the block-rank certificate"
  ],
  "necessity_witnesses": [
    "L_tower on C_3: L(0,2)=3>2 while L(a,b)<=b for all 1<=a<=b; restriction to C_2 is not lawful",
    "in a faithful lift C_b={0b,1b}, so unit gives L(0,b)=L(1,b)=b; unit alone does not give this without faithfulness",
    "EK at (3,1,2) plus interval (1,1)<=(1,2) forces L(0,0)=L(1,2): L(0,0)<=L(1,2)<=L(0,0)",
    "block obstruction: b classes C_b,D_{2,b},...,D_{b,b} inject into {2,...,b} of size b-1",
    "EK branch common equality is Eq(K_3), with classes {00,01,02,11,12,22} and {03,13,23,33}",
    "a lift on C_2 has no position (0,3), so it cannot realize the K_3 shadow; minimal carrier is C_3",
    "Q_F poset proof: if [x]<=[y] and [y]<=[x], then every L in F identifies x and y, so x R_F y",
    "class-rank lift: a linear extension of Q_F gives a monotone rank map; tail saturation for b>n is monotone and lawful"
  ],
  "successful_erasures": [
    "erased Ultra's theorem 'tower iff p-level' as stated; p-level in the admitted sense is not tower-restrictability",
    "erased Ultra's parenthetical 'equivalently tower' from Theorem Sigma",
    "erased the claim that unit alone bounds L(0,b)<=b; it holds only in a faithful lift or under full ceiling",
    "erased my own Round-29 Theorem Pi lower bound |Q_F|; corrected to max(n,|Q_F|)",
    "erased the need for an acyclicity or convexity hypothesis in the common-equality quotient theorem",
    "retained EE-prime, block obstruction, Corollaries A and B, R_n, Q_n, and all finite counts",
    "retained the correction that the convex quotient of a finite poset need not be a poset"
  ],
  "rejected_erasures": [
    "the block obstruction cannot be erased",
    "EE-prime cannot be erased",
    "the full-ceiling/tower equivalence cannot be erased",
    "the counterexample L_tower cannot be erased",
    "the common-equality quotient theorem cannot be erased",
    "the minimal carrier formula max(n,class count) cannot be erased",
    "the EK-branch counterexample to |Q_F| minimality cannot be erased",
    "the distinction 1_I != a_I and the negative hom-set Hom(2,1)=empty remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates"
  ],
  "counterexamples": [
    "L_tower = [[1,1,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]: p-level lawful for a>=1, not tower-restrictable",
    "F={A_3,K_3}: |Q_F|=2 but no lift on C_2 realizes the distinction between (0,0) and (0,3); minimal carrier is C_3",
    "convex-quotient counterexample: a1<b1 and b2<a2 with classes A={a1,a2}, B={b1,b2}; quotient has A<=B and B<=A",
    "Ultra L* on C_6: L*(1,2)=4>2, violating p-level lawfulness",
    "Ultra class_chain(3): returns eight keys instead of six",
    "R_3 = [[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: ambient-lawful, realizes E(B_3), fails unit, p-level, EK",
    "X_3 and S_3: two B_3 lifts whose common equality is E(B_3); neither alone realizes E(B_3)",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves only {(0,0),(0,3)}",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the universal property of Q_F among faithful carriers is OPEN",
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "the common-equality quotient theorem may extend beyond chain templates C_M; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended lawfulness ceiling is ambient, p-level (a>=1), or full ceiling/tower; these are three distinct regimes",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta, coarse nonemptiness, or Yoneda probes",
    "whether the unit is a postulate or metatheoretic content; in faithful lifts it is subsumed by p-level",
    "whether the normal form is the common-equality quotient Q_F, the fiber F, or the shadow relation",
    "whether an enlarged ambient chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Tower-restrictability is equivalent to the full ceiling L(a,b)<=b for all 0<=a<=b.",
      "status": "PROVED"
    },
    {
      "statement": "Tower-restrictability is equivalent to the p-level ceiling L(a,b)<=b for 1<=a<=b.",
      "status": "REFUTED"
    },
    {
      "statement": "The lift L_tower on C_3 satisfies p-level for a>=1 but is not tower-restrictable.",
      "status": "PROVED"
    },
    {
      "statement": "In a faithful lift, the unit implies the p-level ceiling for a>=1.",
      "status": "PROVED"
    },
    {
      "statement": "The unit alone, without faithfulness or full ceiling, bounds L(0,b)<=b.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's interval proof of unit=>p-level covers the case a=0.",
      "status": "REFUTED"
    },
    {
      "statement": "CORRECTED SIGMA: faithful point realization of E(B_n) exists iff ambient lawfulness with no EK and no p-level ceiling.",
      "status": "PROVED"
    },
    {
      "statement": "Failure of the full ceiling alone is sufficient for faithful point realization.",
      "status": "REFUTED"
    },
    {
      "statement": "The EK obstruction EE-prime holds with no p-level or unit hypothesis.",
      "status": "PROVED"
    },
    {
      "statement": "The block obstruction lemma holds: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "No p-level lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "No unit-holding lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Round-29 Theorem Pi as stated, with minimal carrier |Q_F|, holds for every finite fiber F.",
      "status": "REFUTED"
    },
    {
      "statement": "For F={A_3,K_3}, |Q_F|=2 but the minimal carrier realizing sigma(F) is C_3.",
      "status": "PROVED"
    },
    {
      "statement": "For any finite family F of lawful lifts restricted to U_n, the common equality R_F is a congruence and Q_F=U_n/R_F is a finite poset.",
      "status": "PROVED"
    },
    {
      "statement": "For any finite family F, sigma(F)=delta(Q_F).",
      "status": "PROVED"
    },
    {
      "statement": "For any finite family F, the minimal ambient carrier size realizing sigma(F) is max(n,|Q_F|).",
      "status": "PROVED"
    },
    {
      "statement": "A linear extension of Q_F plus tail saturation realizes sigma(F) on C_{max(n,|Q_F|)}.",
      "status": "PROVED"
    },
    {
      "statement": "The common equality of B_n is exactly E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "X_n and S_n generate the common equality E(B_n).",
      "status": "PROVED"
    },
    {
      "statement": "For B_n, |Q_{B_n}|=n(n+1)/2 and the minimal carrier is C_{n(n+1)/2}.",
      "status": "PROVED"
    },
    {
      "statement": "For the EK branch {A_n,K_n}, the minimal carrier is n, realized by K_n.",
      "status": "PROVED"
    },
    {
      "statement": "The exact general capacity formula for a finite fiber shadow is max(n,class count).",
      "status": "PROVED"
    },
    {
      "statement": "No single lift in B_n realizes sigma(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The block-rank lift R_n on C_{n(n+1)/2} is ambient-lawful, faithful, minimal, and violates unit, p-level, and EK simultaneously.",
      "status": "PROVED"
    },
    {
      "statement": "Q_n=U_n/E(B_n) is a finite poset, by the block-rank certificate and also by the common-equality quotient theorem.",
      "status": "PROVED"
    },
    {
      "statement": "The quotient of a finite poset by order-convex classes is always a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's class_chain(3) returns eight classes rather than six.",
      "status": "CHECKED"
    },
    {
      "statement": "Ultra's L* on C_6 has L*(1,2)=4>2 and violates p-level lawfulness.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9 and lower(4)={L4,M4}.",
      "status": "PROVED"
    },
    {
      "statement": "B_3 has exactly 11 elements.",
      "status": "CHECKED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    }
  ]
}
```