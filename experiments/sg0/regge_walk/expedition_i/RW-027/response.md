## RW-027 — Extension orbits, p=2 characteristic degeneracies, and residue-data insufficiency

### 1. Shared-prime extension classification

Let
\[
G=\mathbb Z^r\oplus T,\qquad |T|<\infty,
\]
and let columns \((v_j,t_j)\in \mathbb Z^r\oplus T\) generate \(H\). Put
\[
M=\langle v_j\rangle_{\mathbb Z}\subseteq\mathbb Z^r,\qquad
R=\ker\!\left(\mathbb Z^k\to M,\ \alpha\mapsto\sum_j\alpha_jv_j\right),
\]
and
\[
F=\left\langle\sum_j\alpha_jt_j:\alpha\in R\right\rangle\subseteq T.
\]
Then
\[
H\cap T=F.
\]
Indeed, \((0,t)=\sum_j\beta_j(v_j,t_j)\) forces \(\beta\in R\), hence \(t\in F\), and the converse is immediate. Therefore
\[
0\longrightarrow T/F\longrightarrow Q:=G/H\longrightarrow \mathbb Z^r/M\longrightarrow0
\tag{1}
\]
is exact.

Choose a Smith basis of \(M\), so that \(M=\langle n_1e_1,\dots,n_re_r\rangle\) and
\[
B:=\mathbb Z^r/M\cong\bigoplus_{i=1}^r\mathbb Z/n_i\mathbb Z .
\]
Let \(t_i\in T':=T/F\) be the torsion parts of the corresponding lifted columns. Then
\[
Q\cong
\left(\mathbb Z^r\oplus T'\right)\Big/
\left\langle n_ie_i+t_i\ (1\le i\le r)\right\rangle .
\tag{2}
\]
The extension class is
\[
[\tau]\in\operatorname{Ext}^1(B,T')
 \cong\bigoplus_{i=1}^r T'/n_iT',
 \qquad \tau_i=t_i\bmod n_iT'.
\tag{3}
\]
Changing the lift of \(e_i\) changes \(t_i\) by \(n_iT'\), so (3) is well-defined. Compatible Smith-basis changes of the free part act through \(\operatorname{Aut}(B)\), while changes of torsion coordinates act through \(\operatorname{Aut}(T')\). Thus extension equivalence with fixed kernel and quotient is precisely the orbit under
\[
\operatorname{Aut}(T')\times\operatorname{Aut}(B).
\tag{4}
\]

For a prime \(p\), write
\[
T'_p\cong\bigoplus_{j=1}^s\mathbb Z/p^{\lambda_j}\mathbb Z,
\qquad \lambda_1\ge\cdots\ge\lambda_s\ge1,
\]
and \(a_i=v_p(n_i)\). Only indices with \(a_i>0\) interact with \(T'_p\); indices with \(a_i=0\) are eliminated by a unit relation. The shared-prime case is \(s>0\) and at least one \(a_i>0\).

An endomorphism \(A=(A_{ji})\) of \(T'_p\), defined by
\[
A(f_i)=\sum_j A_{ji}f_j,
\]
is an automorphism exactly when
\[
v_p(A_{ji})\ge\max(0,\lambda_j-\lambda_i)
\tag{5}
\]
and, for every equal-exponent block \(\lambda_j=\lambda_i\), the corresponding diagonal block is invertible modulo \(p\). The same criterion applies to \(\operatorname{Aut}(B)\) with exponents \(a_i\). This is valid for \(p=2,3\) and all \(s\); no characteristic-subgroup exception enters here.

If \(m\) is the number of active indices, the \(p\)-primary quotient has the square presentation matrix
\[
M_p(\tau)=
\begin{pmatrix}
\operatorname{diag}(p^{\lambda_1},\dots,p^{\lambda_s}) & T_\tau\\
0 & \operatorname{diag}(p^{a_1},\dots,p^{a_m})
\end{pmatrix},
\tag{6}
\]
where the \(i\)-th column of \(T_\tau\) contains the coordinates of \(t_i\). Let \(\Delta_k\) be the \(k\)-th determinantal divisor of (6), and let
\[
\delta_k=v_p(\Delta_k)\quad(\delta_0=0),\qquad
e_k=\delta_k-\delta_{k-1}.
\tag{7}
\]
Then
\[
Q_p\cong\bigoplus_{k=1}^{s+m}\mathbb Z/p^{e_k}\mathbb Z,
\tag{8}
\]
after omitting zero exponents. Consequently:

**Exact quotient-isomorphism criterion.** Two lift tuples give isomorphic middle groups if and only if their sequences \((\delta_0,\dots,\delta_{s+m})\) agree, equivalently if and only if
\[
\#\{k:e_k\ge h\}
\]
agrees for every \(h\ge1\). This applies in particular to \(p=2,3\) and \(s\le3\). For \(s,m\le3\), all determinantal divisors are obtained from minors of a matrix of size at most \(6\times6\).

For \(m=1\), the criterion can be written explicitly. Set \(a=a_1\), \(t=(t_1,\dots,t_s)\), and let \(v_j=v_p(t_j)\), with \(v_j=\lambda_j\) when \(t_j=0\) in \(\mathbb Z/p^{\lambda_j}\). Then
\[
\delta_{s+1}=\sum_{j=1}^s\lambda_j+a,
\tag{9}
\]
and for \(1\le k\le s\),
\[
\delta_k=
\min\!\left\{
\begin{array}{l}
\text{sum of the \(k\) smallest }\lambda_j,\\[2mm]
\displaystyle\min_{j_0}\left(v_{j_0}+
   \text{sum of the \(k-1\) smallest }\lambda_j\ (j\ne j_0)\right),\\[2mm]
\displaystyle a+\text{sum of the \(k-1\) smallest }\lambda_j
\end{array}
\right\},
\tag{10}
\]
with terms omitted when the required number of indices is unavailable. Formula (10) is exact for \(p=2\) and \(p=3\), and for every \(s\le3\).

For \(s=1\), \(T'=\mathbb Z/p^\lambda\), \(t=p^c u f\) with \(u\) a unit and \(0\le c\le\lambda\), and (10) reduces to
\[
(\delta_0,\delta_1,\delta_2)
=(0,\min(\lambda,c,a),\lambda+a).
\tag{11}
\]
Thus the middle-group type depends only on \(\min(c,a)\) and \(\lambda+a\). For \(p=2\), the units are all odd and still act transitively on elements of fixed valuation in a cyclic summand; the special \(p=2\) phenomenon appears in characteristic-subgroup invariance, not in this one-summand SNF formula.

The orbit under (4) is finer than middle-group isomorphism. To test it exactly, one checks whether there exist \(A\in\operatorname{Aut}(T')\) satisfying (5) and \(C\in\operatorname{Aut}(B)\) satisfying the analogous divisibility conditions such that the two extension classes in \(\operatorname{Ext}^1(B,T')\) are carried into one another. Equivalently, one tests isomorphism of the two presentations while preserving the embedded kernel \(T'\) and quotient \(B\). For \(s\le3\), this is a finite congruence problem modulo the largest \(p^{\lambda_j}\). The determinantal-divisor test (7)–(10) decides middle-group isomorphism; it must not be confused with the orbit test (4).

---

### 2. The \(p=2\) characteristic-subgroup exceptions beyond order \(2^6\)

Let
\[
G_{a,b}=\mathbb Z/2^a\mathbb Z\oplus\mathbb Z/2^b\mathbb Z,
\qquad a\ge b\ge1.
\]
For \(b\le c\le a-2\), define
\[
H_c=\left\langle 2^c e_1+2^{b-1}e_2\right\rangle.
\tag{12}
\]
Every automorphism of \(G_{a,b}\) has the form
\[
e_1\mapsto A e_1+C e_2,\qquad
e_2\mapsto 2^{a-b}K e_1+D e_2,
\]
with \(A,D\) odd. Applying it to the generator of \(H_c\) gives
\[
2^c e_1+2^{b-1}e_2
\longmapsto
2^c\!\left(A+2^{a-c-1}K\right)e_1
+2^{b-1}e_2.
\tag{13}
\]
Because \(c\ge b\), the term \(2^cC\,e_2\) vanishes, and because \(c\le a-2\), the exponent \(a-c-1\) is at least \(1\). The coefficient \(A+2^{a-c-1}K\) is odd. Multiplying the original generator by an appropriate odd integer modulo \(2^{a-c}\) shows that the image generates the same subgroup. Hence \(H_c\) is characteristic.

It is distinct from
\[
2^cG_{a,b}=\langle 2^c e_1\rangle,
\]
yet both are cyclic of order \(2^{a-c}\). Thus they have the same order and the same abstract type.

Applying this symbolic criterion gives:

- \((6,1)\): \(1\le c\le4\); the degeneracy persists.
- \((5,2)\): \(2\le c\le3\); the degeneracy persists.
- \((4,3)\): the interval \(3\le c\le2\) is empty; no such pair.
- \((5,1,1)\): write \(G=\mathbb Z/32\oplus(\mathbb Z/2)^2\). Any mixed cyclic subgroup of order at least \(4\) has a uniquely recoverable nonzero vector in the final \((\mathbb Z/2)^2\), while the automorphism group contains \(\mathrm{GL}_2(2)\), which moves every nonzero vector. Hence no mixed cyclic characteristic subgroup of this form exists; the obvious characteristic layers have distinct types, so no same-type pair occurs.
- \((4,2,1)\): put \(G=\mathbb Z/16\,e_1\oplus\mathbb Z/4\,e_2\oplus\mathbb Z/2\,e_3\). The subgroup
  \[
  H=\langle 4e_1+2e_2\rangle
  \]
  is characteristic. Indeed, every automorphism has
  \[
  e_1\mapsto Ae_1+Ce_2+Ge_3,\qquad
  e_2\mapsto4Ke_1+De_2+Fe_3,\qquad
  e_3\mapsto8Le_1+2Me_2+Ne_3,
  \]
  with \(A,D,N\) odd. Then
  \[
  4e_1+2e_2\longmapsto
  4(A+2K)e_1+2e_2,
  \]
  since \(4Ce_2=0\), \(4Ge_3=0\), \(2Fe_3=0\). The coefficient \(A+2K\) is odd, so the same subgroup results. It is distinct from \(4G=\langle4e_1\rangle\), and both are cyclic of order \(4\). Thus the degeneracy persists here as well.

Therefore, among the five requested types, the \(p=2\) degeneracy persists for
\[
(6,1),\quad(5,2),\quad(4,2,1),
\]
and does not occur for
\[
(4,3),\quad(5,1,1).
\tag{14}
\]
This does not assert a classification of all characteristic subgroups of all groups of order \(2^7\); it is a symbolic determination for the five requested types and the families displayed above.

---

### 3. Equal residue-order data do not determine quotient type

Take
\[
D=\operatorname{diag}(4,2),
\qquad A=\mathbb Z^2/D\mathbb Z^2\cong\mathbb Z/4\oplus\mathbb Z/2.
\]
Consider two two-column matrices.

First,
\[
[D\mid C_A]=
\begin{pmatrix}
4&0&0&0\\
0&2&1&1
\end{pmatrix},
\qquad C_A=\big((0,1),(0,1)\big).
\]
Both columns have residue order \(2\) in \(A\), and they generate a subgroup of order \(2\). The determinantal divisors are
\[
\Delta_0=1,\qquad
\Delta_1=\gcd(4,2,1)=1,\qquad
\Delta_2=\gcd(8,4,4,0,0,0)=4,
\]
so the SNF stages are
\[
d_1=\Delta_1/\Delta_0=1,\qquad
d_2=\Delta_2/\Delta_1=4,
\]
and the quotient is
\[
\mathbb Z/1\oplus\mathbb Z/4\cong\mathbb Z/4.
\]

Second,
\[
[D\mid C_B]=
\begin{pmatrix}
4&0&2&2\\
0&2&0&0
\end{pmatrix},
\qquad C_B=\big((2,0),(2,0)\big).
\]
Again both columns have residue order \(2\), and they generate a subgroup of order \(2\). Now
\[
\Delta_0=1,\qquad
\Delta_1=\gcd(4,2,2,2)=2,
\]
and the \(2\times2\) minors are \(8,0,0,-4,-4,0\), so
\[
\Delta_2=4.
\]
The SNF stages are
\[
d_1=2,\qquad d_2=4/2=2,
\]
and the quotient is
\[
\mathbb Z/2\oplus\mathbb Z/2.
\]

Thus the two cases have:

- equal column counts \(2\);
- identical column residue-order multiset \(\{2,2\}\);
- equal gcd of residue orders, \(2\);
- equal order of the generated residue subgroup, \(2\);

but their quotient types are respectively
\[
\mathbb Z/4\qquad\text{and}\qquad\mathbb Z/2\oplus\mathbb Z/2.
\tag{15}
\]
The full determinantal-divisor sequences are \((1,1,4)\) and \((1,2,4)\), respectively.

An unequal-column-count variant is obtained by taking only one column \((0,1)\):
\[
\begin{pmatrix}
4&0&0\\
0&2&1
\end{pmatrix}.
\]
Here \(\Delta_0=1,\Delta_1=1,\Delta_2=4\), so the quotient is \(\mathbb Z/4\). Its single column has residue order \(2\), whose gcd is again \(2\), while \(C_B\) has two columns and quotient \(\mathbb Z/2\oplus\mathbb Z/2\). Hence neither equal column count nor equal residue-order gcd supplies the missing subgroup embedding data.

---

### 4. R1/R2 and certification/refutation

Certification/refutation is a meta-check, not a third construction rule. Operationally:

1. **Certification of an already recorded statement:** no new object and no obstruction is removed; classify as neither.
2. **Refutation whose witness lies in the declared vocabulary and admits a repair using already available operations:** the witness is an obstruction, and the subsequent repair is R1.
3. **Refutation that the current vocabulary can even express, compare, or decide the disputed object, or a required certification whose only available proof needs a new invariant/object:** the obstruction cannot be removed internally, so the next legitimate step is R2, with the new assumption recorded.
4. **Refutation with no admissible repair and no justified lift:** unresolved; not a move.

This criterion does not make every progress operation R1 or R2 by definition: pure certification (case 1) is neither, and an unresolved refutation is neither. Conversely, R1 and R2 can overlap in practice when removing an obstruction requires first naming a repair object; such cases are classified as ambiguous rather than forcing a collapse. No genuine third-rule counterexample was found in this round.

---

### Scope, reusable patterns, and unresolved obligations

The extension presentation (1)–(8) is reusable for every finite abelian quotient of a finitely generated abelian group by finitely many columns. It does not extend automatically to nonabelian groups or to non-split nonabelian extensions. The \(p=2\) characteristic-subgroup family (12) is proved only under the stated two-summand and specified three-summand hypotheses. The residue-order counterexample refutes sufficiency of column-order data, not the sufficiency of the full subgroup embedding together with \(D\).

The historical missing objects \(M,c_1,\dots,c_8\), the seven-break \(E\), and the parity of the \(h=2\) case remain untouched and unresolved. RW-021 S1/S2 remains conditional. No 3-cell was introduced.

```json
{
  "round": "RW-027",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "relation-generated torsion subgroup F",
    "shared-prime extension class",
    "determinantal-divisor sequence delta_k",
    "truncated Aut(T)-orbit test",
    "characteristic diagonal H_c",
    "residue-order gcd insufficiency"
  ],
  "claims": [
    {
      "id": "RW027-C1",
      "status": "PROVED",
      "text": "For G=Z^r plus finite T and columns (v_j,t_j), H intersect T equals F generated by torsion sums over relations among the v_j, giving the exact sequence 0 -> T/F -> G/H -> Z^r/M -> 0."
    },
    {
      "id": "RW027-C2",
      "status": "PROVED",
      "text": "After Smith reduction of M to diag(n_i), the quotient has presentation by n_i e_i + t_i; its extension class lies in direct sum T'/n_i T' and transforms under Aut(T') and compatible Aut(B)."
    },
    {
      "id": "RW027-C3",
      "status": "PROVED",
      "text": "For each prime p, the p-primary quotient is the cokernel of the block matrix with diag(p^lambda), torsion columns, and diag(p^a); equality of all determinantal divisors is necessary and sufficient for middle-group isomorphism for p=2,3 and all s, in particular s<=3."
    },
    {
      "id": "RW027-C4",
      "status": "PROVED",
      "text": "For one extension column, formula (10) gives all determinantal divisors in terms of the lambda_j, a, and p-adic valuations of t_j; for s=1 the type depends only on min(c,a) and lambda+a."
    },
    {
      "id": "RW027-C5",
      "status": "PROVED",
      "text": "Aut(T_p) consists of matrices with v_p(A_ji)>=max(0,lambda_j-lambda_i) and invertible mod-p diagonal blocks for equal exponents; the same criterion applies to Aut(B)."
    },
    {
      "id": "RW027-C6",
      "status": "PROVED",
      "text": "For p=2, a>=b>=1 and b<=c<=a-2, the subgroup generated by 2^c e_1 + 2^{b-1}e_2 is characteristic and has the same cyclic type as 2^c G but is distinct from it."
    },
    {
      "id": "RW027-C7",
      "status": "CHECKED",
      "text": "Among the requested order-2^7 types, the same-type characteristic-subgroup degeneracy persists for (6,1),(5,2),(4,2,1) and does not occur for (4,3),(5,1,1)."
    },
    {
      "id": "RW027-C8",
      "status": "PROVED",
      "text": "With D=diag(4,2), two-column sets ((0,1),(0,1)) and ((2,0),(2,0)) have identical column residue orders {2,2}, equal gcd 2, and equal generated subgroup order 2, but quotients Z/4 and Z/2+Z/2 respectively."
    },
    {
      "id": "RW027-C9",
      "status": "PROVED",
      "text": "The unequal-column-count comparison with one column (0,1) versus two columns ((2,0),(2,0)) also has residue-order gcd 2 but yields Z/4 versus Z/2+Z/2."
    },
    {
      "id": "RW027-C10",
      "status": "CHECKED",
      "text": "Certification/refutation is a meta-check: certification without change is neither; a repairable refutation triggers R1; an expressibility or vocabulary failure triggers R2; an unrepairable refutation remains unresolved."
    },
    {
      "id": "RW027-C11",
      "status": "UNRESOLVED",
      "text": "A complete classification of characteristic subgroups for all finite abelian 2-groups beyond the inspected types, and of simultaneous Aut(T)-orbits of tuples for arbitrary m, remains open."
    }
  ],
  "countermodels": [
    "D=diag(4,2): C=((0,1),(0,1)) gives Z/4 while C'=((2,0),(2,0)) gives Z/2+Z/2 despite equal column residue orders, equal gcd 2, and equal generated subgroup order 2.",
    "D=diag(4,2): one column (0,1) versus two columns ((2,0),(2,0)) has unequal column counts and equal residue-order gcd 2 but different quotient types.",
    "G=Z/2^6+Z/2 and G=Z/2^5+Z/2^2 contain distinct characteristic cyclic subgroups of equal type via H_c and 2^c G.",
    "G=Z/16+Z/4+Z/2 contains distinct characteristic cyclic order-4 subgroups <4e1> and <4e1+2e2>."
  ],
  "operads": [
    {
      "name": "SharedPrimeExtensionPresentation",
      "scope": "Finitely generated abelian G=Z^r plus finite T quotiented by finitely many columns, with Smith-reduced free projection and prime-by-prime torsion extension classes.",
      "evidence": "RW-027 exact sequence, block presentation, determinantal-divisor criterion, and one-column formula.",
      "open_obligations": "Extend orbit classification beyond small s<=3 and arbitrary m; separate extension-orbit equivalence from middle-group isomorphism in larger cases; test nonabelian extensions only if later introduced."
    }
  ],
  "antibodies": [
    {
      "name": "ResidueOrder-GCD-Not-Quotient-Type",
      "scope": "Diagonal D and column residues in Z^s/D where column counts, individual residue orders, gcd, or generated subgroup order agree.",
      "evidence": "RW-027 D=diag(4,2) examples with quotients Z/4 and Z/2+Z/2.",
      "open_obligations": "Determine minimal complete residue-subgroup data; extend to rank-deficient D and mixed-prime saturation."
    },
    {
      "name": "Characteristic-Type-Not-Unique-p2",
      "scope": "Finite abelian 2-groups containing the proved diagonal family H_c=<2^c e1+2^{b-1}e2> with b<=c<=a-2, and the verified (4,2,1) family.",
      "evidence": "RW-027 symbolic automorphism calculation and checks for (6,1),(5,2),(4,3),(5,1,1),(4,2,1).",
      "open_obligations": "Complete classification beyond the inspected types; determine whether noncyclic same-type characteristic pairs occur."
    },
    {
      "name": "Certification-Is-Meta-Check",
      "scope": "Audits of already declared claims and finite symbolic records.",
      "evidence": "RW-027 operational trigger criterion; no genuine third-rule counterexample found.",
      "open_obligations": "Test whether any future certification operation requires an object not expressible by R1/R2; keep unresolved refutations separate from moves."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round derives extension criteria and constructs counterexamples (obstruction exposure/repair) while also performing a no-change certification meta-check; no genuine third rule appears, so the mixed operation is ambiguous rather than a new rule.",
  "ledger_line": "RW-027 [ambiguous] lift=None: shared-prime extension SNF/orbit criteria; p2 degeneracy persists (6,1),(5,2),(4,2,1), absent (4,3),(5,1,1); equal residue orders/gcd give Z4 vs Z2^2; certification meta-check triggers R1/R2 or neither.",
  "open_obligations": [
    "Classify simultaneous Aut(T)-orbits of tuples for s<=3 with arbitrary m and distinguish them from middle-group isomorphism.",
    "Extend the p=2 same-type characteristic-subgroup classification beyond the inspected types and arbitrary order.",
    "Determine whether noncyclic characteristic subgroups produce additional same-type pairs in 2-groups.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Test the certification meta-check against future cases to determine whether a genuine third rule ever appears."
  ],
  "next_prompt": "RW-028: COMPLETE SMALL-RANK ORBIT AND CHARACTERISTIC TESTS. (1) For T_p of rank s<=3 and p=2,3, give an explicit finite classification of simultaneous Aut(T_p)-orbits of tuples (t_1,...,t_m) in direct sum T_p/p^{a_i}T_p for m<=3, including compatible Aut(B) mixing; separate extension-orbit equivalence from middle-group isomorphism and give one example of each coincidence/separation if available. (2) Extend the p=2 same-type characteristic-subgroup test from RW-027 to all partitions of 7 and 8, symbolically or by exact finite enumeration; state which types admit distinct characteristic subgroups of equal order and type, and whether noncyclic pairs occur. (3) For the RW-027 D=diag(4,2) examples, determine the minimal residue-subgroup data (embedding, filtration, or quotient data) that decides the quotient type; test rank-deficient D and a mixed-prime example. (4) Continue R1/R2: apply the operational certification trigger to one positive certification, one repairable refutation, and one vocabulary failure; report whether any case is neither R1 nor R2 beyond pure audit. Restrictions: do not invent M or c1..c8 or seven-break E; keep RW-021 S1/S2 conditional; keep h=2 separate from parity; do not introduce a 3-cell absent witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```