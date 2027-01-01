## 1. Aut(G)-invariant subgroups in the finite ranges

Write a finite abelian \(p\)-group as
\[
G=\bigoplus_{i=1}^k \mathbb Z/p^{\lambda_i},\qquad
\lambda_1\ge \lambda_2\ge\cdots\ge \lambda_k\ge1,
\]
and write \(\lambda=(\lambda_1,\ldots,\lambda_k)\). The empty partition denotes the trivial group.

For a tuple \(m=(m_1,\ldots,m_k)\) with \(0\le m_i\le\lambda_i\), put
\[
H_m=\sum_{i=1}^k p^{m_i}\,\mathbb Z/p^{\lambda_i}.
\]
The quotient is then
\[
G/H_m\cong \bigoplus_{i=1}^k \mathbb Z/p^{m_i}.
\]
Such an \(H_m\) is fully invariant, hence Aut(G)-invariant, exactly when
\[
m_1\ge m_2\ge\cdots\ge m_k,\qquad
\lambda_1-m_1\ge\lambda_2-m_2\ge\cdots\ge\lambda_k-m_k.
\tag{1}
\]
Equivalently, for \(i<j\),
\[
m_j\le m_i\le m_j+\lambda_i-\lambda_j.
\]
Condition (1) is the symbolic enumeration of the fully invariant subgroups. In particular, equal \(\lambda_i\)'s have equal \(m_i\)'s.

For \(p\) odd in the stated range, and for \(p=2\) except for the exceptions listed below, every characteristic subgroup is one of the \(H_m\). This gives the following exact counts in the requested ranges.

### \(p=3\), \(G\) of order at most \(3^4=81\)

The counts are
\[
\begin{array}{c|c}
\lambda & \#\text{ characteristic subgroups}\\ \hline
(4)&5\\
(3,1)&6\\
(2,2)&3\\
(2,1,1)&4\\
(1,1,1,1)&2\\
(3)&4\\
(2,1)&4\\
(1,1,1)&2\\
(2)&3\\
(1,1)&2\\
(1)&2.
\end{array}
\]
The tuple formula (1) lists every subgroup; no additional exceptional subgroup occurs.

### \(p=2\), \(G\) of order at most \(2^6=64\)

The fully invariant counts are
\[
\begin{array}{c|c|c}
n&\lambda&\#\text{ fully invariant}\\ \hline
1&(1)&2\\
2&(2)&3\\
 &(1,1)&2\\
3&(3)&4\\
 &(2,1)&4\\
 &(1,1,1)&2\\
4&(4)&5\\
 &(3,1)&6\\
 &(2,2)&3\\
 &(2,1,1)&4\\
 &(1,1,1,1)&2\\
5&(5)&6\\
 &(4,1)&10\\
 &(3,2)&6\\
 &(3,1,1)&6\\
 &(2,2,1)&4\\
 &(2,1,1,1)&4\\
 &(1^5)&2\\
6&(6)&7\\
 &(5,1)&10\\
 &(4,2)&9\\
 &(4,1,1)&8\\
 &(3,3)&4\\
 &(3,2,1)&8\\
 &(3,1,1,1)&6\\
 &(2,2,2)&3\\
 &(2,2,1,1)&4\\
 &(2,1^4)&4\\
 &(1^6)&2.
\end{array}
\]

In addition, the following characteristic subgroups are not fully invariant. In the canonical coordinates \(e_1,\ldots,e_k\),
\[
\begin{aligned}
&\lambda=(3,1),\quad \langle 2e_1+e_2\rangle;\\
&\lambda=(4,1),\quad \langle 2e_1+e_2\rangle,\ 
                    \langle 4e_1+e_2\rangle;\\
&\lambda=(5,1),\quad \langle 2e_1+e_2\rangle,\ 
                    \langle 4e_1+e_2\rangle,\ 
                    \langle 8e_1+e_2\rangle;\\
&\lambda=(4,2),\quad \langle 4e_1+2e_2\rangle.
\end{aligned}
\tag{2}
\]
For \(\lambda=(a,1)\) the list is \(\langle 2^r e_1+e_2\rangle\), \(1\le r\le a-2\). All other indices in the range have no exceptions. Each extra subgroup is cyclic and distinct from the fully invariant subgroups. For example, in \(\mathbb Z/8\oplus\mathbb Z/2\),
\[
\langle 2e_1+e_2\rangle
\]
is preserved by every automorphism: writing
\[
e_1\mapsto u e_1+v e_2,\qquad e_2\mapsto 4t e_1+e_2
\]
with \(u\) odd, one obtains
\[
2e_1+e_2\longmapsto (2u+4t)e_1+e_2,
\]
and \(2u+4t\in\{2,6\}\pmod 8\), so the image is an odd multiple of \(2e_1+e_2\). The same check gives the other cases in (2), and the height filtration shows that no other partial subgroups occur in this range.

## 2. What determines the quotient \(G/H\)?

For a fixed \(G\), compare pairs of characteristic subgroups \(H,H'\). Let the data be:
- \(O(G)\): \(|H|\);
- \(E(G)\): \(\operatorname{exponent}(H)\) alone;
- \(T(G)\): the abstract isomorphism type of \(H\).

Because \(H\) is inside a fixed \(G\), the quotient order is always \( |G|/|H|\). The exact finite audit gives:

- **Order \(|H|\) determines the quotient type** except for
  \[
  \begin{array}{c|c}
  p=3 &: (3,1),\\
  p=2 &: (3,1),(4,1),(5,1),(4,2),(4,1,1),(3,2,1).
  \end{array}
  \tag{3}
  \]
  For example, in \(\lambda=(3,1)\), \(\mathbb Z/p^8\) is replaced by the correct notation: in
  \(\mathbb Z/p^3\oplus\mathbb Z/p\),
  \[
  H=\langle p^2e_1\rangle\oplus\langle e_2\rangle
  \quad\text{and}\quad
  H'=\langle p e_1\rangle
  \]
  both have order \(p^2\), but their quotients are respectively
  \(\mathbb Z/p^2\) and \(\mathbb Z/p\oplus\mathbb Z/p\).

- **Exponent alone determines the quotient** only when the exponent partition is homogeneous:
  \[
  \lambda=(a^k)\qquad\text{for some }a\ge1,\ k\ge1
  \tag{4}
  \]
  in the stated ranges. Indeed, in every non-homogeneous partition in the range there are two characteristic subgroups of exponent \(p\) but of different order, hence with nonisomorphic quotients. In homogeneous groups, the characteristic subgroups are only \(p^tG\), \(0\le t\le a\), and their exponents are distinct.

- **Abstract type \(H\) determines the quotient** except for the four \(2\)-groups
  \[
  \lambda=(3,1),(4,1),(5,1),(4,2).
  \tag{5}
  \]
  Because type already includes order and exponent, this is the strongest of the three. The minimal failure is
  \[
  G=\mathbb Z/8\oplus\mathbb Z/2,\qquad
  H_1=\langle 2e_1\rangle,\qquad
  H_2=\langle 2e_1+e_2\rangle.
  \]
  Both characteristic subgroups are abstractly \(C_4\), but
  \[
  G/H_1\cong C_2\times C_2,\qquad
  G/H_2\cong C_4.
  \tag{6}
  \]
  Thus no amount of ordinary intrinsic data of the subgroup alone—order, exponent, or abstract isomorphism type—will repair the inference in this case.

Same-order characteristic subgroups with nonisomorphic quotients do exist. In addition to (6), the group
\[
G=\mathbb Z/2^3\oplus\mathbb Z/2^2\oplus\mathbb Z/2
\]
has
\[
H_1=2G\quad\text{and}\quad H_2=G[2],
\]
both of order \(2^3\), with
\[
G/H_1\cong C_2^3,\qquad
G/H_2\cong C_2\oplus C_4.
\]
Thus the absence of a counterexample is not the case here.

## 3. Free part plus finite torsion

Let
\[
G=\mathbb Z^r\oplus T,\qquad T\ \text{finite},
\]
and let \(H\le G\). Put
\[
\pi:G\to\mathbb Z^r,\qquad K=\pi(H),\qquad F=H\cap T,
\]
and \(s=\operatorname{rank}K\). Since \(H/F\cong K\), choose a basis \(f_1,\ldots,f_r\) of \(\mathbb Z^r\) compatible with the saturation \(K_{\mathrm{sat}}\) and choose \(1\le d_1\le\cdots\le d_s\) such that
\[
K=\bigoplus_{i=1}^s d_i\mathbb Z f_i.
\]
Choose lifts
\[
h_i=d_i f_i+t_i\in H,\qquad t_i\in T.
\]
Then \(T_F:=T/F\), and
\[
G/H\cong
\mathbb Z^{r-s}
\oplus
\frac{T_F\oplus\mathbb Z^s}
 {\big\langle d_1e_1+\bar t_1,\ldots,d_s e_s+\bar t_s\big\rangle},
\tag{7}
\]
where \(e_i\) are the free generators of the displayed \(\mathbb Z^s\). This is the exact formula. It follows that
\[
\operatorname{rank}(G/H)=r-s,
\tag{8}
\]
and
\[
\bigl|\operatorname{tors}(G/H)\bigr|
 =|T|/|F|\cdot\prod_{i=1}^s d_i,
\tag{9}
\]
where \(\prod d_i=[K_{\mathrm{sat}}:K]\) is the saturation index. Thus free rank and total torsion order are determined by \((r,s,F)\) and the product of the saturation factors; the torsion **type** is not.

The coarser data \((r,s,F,K_{\mathrm{sat}}/K)\) determine the quotient type independent of the lifts when either
\[
T_F=0,\qquad s=0,\qquad \text{or}\qquad
\gcd\!\left(\prod_{i=1}^s d_i,\ |T_F|\right)=1.
\tag{10}
\]
In particular, if \(K\) is saturated (\(d_i=1\)), then
\[
G/H\cong\mathbb Z^{r-s}\oplus T/F.
\tag{11}
\]
If \(F=T\), then
\[
G/H\cong \mathbb Z^{r-s}\oplus
\bigoplus_{i=1}^s\mathbb Z/d_i.
\tag{12}
\]
When \(\gcd(\prod d_i,|T_F|)>1\), lift data matter. For example, with
\[
G=\mathbb Z^2\oplus\mathbb Z/2,\quad
K=\mathbb Z(2e_1),\quad F=0,
\]
both
\[
H_1=\langle (2e_1,0)\rangle,\qquad
H_2=\langle (2e_1,1)\rangle
\]
have the same rank, image \(K\), intersection \(0\), and saturation index \(2\). Nevertheless,
\[
G/H_1\cong\mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/2,\qquad
G/H_2\cong\mathbb Z\oplus\mathbb Z/4.
\tag{13}
\]
Here the free ranks agree and the torsion orders agree, but the torsion types do not.

## 4. Non-diagonal \(4\times4\) rank-three \(D\) with equal residue-order gcd

Take
\[
D=
\begin{pmatrix}
1&0&0&-1\\
0&2&0&0\\
0&0&4&0\\
1&0&0&-1
\end{pmatrix}.
\]
The first and fourth columns are negatives, and \(D\) has rank \(3\). Its Smith normal form is
\[
\operatorname{diag}(1,2,4,0),
\]
so
\[
\operatorname{coker}(D)\cong \mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/4.
\]
Take one-column sets
\[
c=\begin{pmatrix}0\\0\\2\\0\end{pmatrix},
\qquad
c'=\begin{pmatrix}0\\1\\0\\0\end{pmatrix}.
\]
Both have one column, and their residues in \(\operatorname{coker}(D)\) both have order \(2\), so
\[
\gcd\bigl(\operatorname{ord}(c),\operatorname{ord}(c')\bigr)=2.
\]
Yet \(c\) kills the order-\(2\) element inside the \(\mathbb Z/4\)-summand, whereas \(c'\) kills the direct \(\mathbb Z/2\)-summand; hence the quotients differ.

Put \(A=[D\mid c]\) and \(A'=[D\mid c']\). The determinantal divisors are:

\[
\begin{array}{c|ccccc}
 &\Delta_0&\Delta_1&\Delta_2&\Delta_3&\Delta_4\\ \hline
A&1&1&2&4&0\\
A'&1&1&1&4&0
\end{array}
\]
and therefore the SNF stages \(d_k=\Delta_k/\Delta_{k-1}\) are
\[
\begin{array}{c|ccccc}
 &d_1&d_2&d_3&d_4&\text{SNF}\\ \hline
A&1&2&2&0&\operatorname{diag}(1,2,2,0)\\
A'&1&1&4&0&\operatorname{diag}(1,1,4,0).
\end{array}
\]
Thus
\[
\operatorname{coker}(A)\cong \mathbb Z\oplus C_2^2,
\qquad
\operatorname{coker}(A')\cong \mathbb Z\oplus C_4.
\tag{14}
\]
Equal column count and equal residue-order gcd therefore do not determine the quotient type.

## 5. R1/R2 classification

The classification and the explicit \(C,C'\) construction in this round are genuine structure construction: an exact symbolic catalogue, a quotient formula and a separating finite witness. The failures of “order determines quotient,” “exponent determines quotient,” and “type determines quotient” are refutations of overstrong inferences; they do not create a new structural operation. In each case the certification/refutation is a meta-check that either triggers an obstruction removal (drop an invalid inference) or a structure construction (add a separating counterexample or the exact formula). No third generative rule has been witnessed in this round. The universal statement that all future certification/refutation remains a meta-check is not proved and remains unresolved.

```json
{
  "round": "RW-026",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "fully invariant subgroup tuple m",
    "Aut-invariant subgroup",
    "characteristic quotient-data test",
    "saturation index",
    "determinantal divisor",
    "residue-order gcd"
  ],
  "claims": [
    {
      "id": "RW-026-C1",
      "status": "CHECKED",
      "text": "For finite abelian p-groups of order 2^6 or less and 3^4 or less, the fully invariant subgroups are exactly H_m with m and lambda-m both nonincreasing."
    },
    {
      "id": "RW-026-C2",
      "status": "CHECKED",
      "text": "The p=2 characteristic exceptions in the stated range are exactly the cyclic subgroups <2^r e1+e2> in (a,1), 3<=a<=5, 1<=r<=a-2, and <4e1+2e2> in (4,2)."
    },
    {
      "id": "RW-026-C3",
      "status": "CHECKED",
      "text": "Order |H| determines the quotient type in the stated ranges except for the listed partitions in (3), and exponent alone determines it exactly on homogeneous partitions in the stated ranges."
    },
    {
      "id": "RW-026-C4",
      "status": "CHECKED",
      "text": "Abstract type(H) determines G/H except for the p=2 partitions (3,1),(4,1),(5,1),(4,2)."
    },
    {
      "id": "RW-026-C5",
      "status": "PROVED",
      "text": "For G=Z^r plus finite T, the quotient G/H has rank r-s and torsion order (|T|/|F|)*[K_sat:K], and is given by the exact finite cokernel in (7)."
    },
    {
      "id": "RW-026-C6",
      "status": "PROVED",
      "text": "The coarser data (r,s,F,K_sat/K) determine the torsion type independent of lift when T_F=0, s=0, or gcd(product d_i,|T_F|)=1; otherwise the lifts can change the type."
    },
    {
      "id": "RW-026-C7",
      "status": "CHECKED",
      "text": "The non-diagonal rank-three D and columns c,c' give equal column count and equal residue-order gcd 2 but quotient types Z+C2^2 and Z+C4."
    },
    {
      "id": "RW-026-C8",
      "status": "CONJECTURE",
      "text": "Certification/refutation is a meta-check that only triggers R1 or R2 rather than a third generative rule."
    },
    {
      "id": "RW-026-C9",
      "status": "UNRESOLVED",
      "text": "Whether the meta-check conclusion is universal beyond finite symbolic audits remains open."
    }
  ],
  "countermodels": [
    "G=Z/8+Z/2: H1=<2e1> and H2=<2e1+e2> are both characteristic of type C4, but quotients are C2^2 and C4.",
    "G=Z^2+Z/2: H1=<2e1> and H2=<2e1+1> have identical rank/image/intersection/saturation index and equal torsion order, but quotients are Z+C2^2 and Z+C4.",
    "The 4x4 rank-three D with appended c=(0,0,2,0) and c'=(0,1,0,0) has equal residue-order gcd 2 but SNF cokernels Z+C2^2 and Z+C4."
  ],
  "operads": [
    {
      "name": "CharacteristicQuotientFiber",
      "scope": "Finite abelian 2- and 3-primary groups in the audited orders, with Aut-invariant subgroups and quotient comparison.",
      "evidence": "Exact partition enumeration, exceptional p=2 subgroups, and quotient separation in RW-026.",
      "open_obligations": "Extend beyond orders 64 and 81, classify p=2 exceptions in all ranks, and prove or refute the universal characteristic-subgroup theorem."
    },
    {
      "name": "TorsionFreeLiftFiber",
      "scope": "Groups of form Z^r plus finite torsion, arbitrary subgroups H, with image K and intersection F=H cap T.",
      "evidence": "Exact quotient formula (7) and the rank/torsion-order distinction in RW-026.",
      "open_obligations": "Classify lift orbits modulo Aut(T_F) in the shared-prime case and extend to non-abelian or non-finitely generated records only if later demanded."
    }
  ],
  "antibodies": [
    {
      "name": "Order-Exponent-Type-Can-Fail-To-Determine-Quotient",
      "scope": "Fixed finite abelian group G and Aut-invariant subgroups H, even when H has the same abstract type.",
      "evidence": "Z/8+Z/2 with C4 characteristic subgroups having quotients C2^2 and C4.",
      "open_obligations": "Determine the minimal general obstruction for all finite abelian groups and for p odd."
    },
    {
      "name": "ResidueOrderGcd-Not-Quotient-Data",
      "scope": "Appended column sets C in a finite presentation [D|C], with residue orders in coker(D).",
      "evidence": "The 4x4 rank-three D example with equal one-column residue order 2 but different SNF cokernels.",
      "open_obligations": "Test whether equal column-count and residue-order moments of higher order can still separate quotient types."
    },
    {
      "name": "SaturationIndex-Not-Torsion-Type",
      "scope": "G=Z^r plus finite torsion; H with image K and finite intersection F.",
      "evidence": "Z^2+Z/2 example with equal saturation index and torsion order but different torsion types.",
      "open_obligations": "Find intrinsic conditions on the lift classes beyond prime-coprimality."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The exact catalogue and separating witnesses are R2 structure constructions, while refutation of order/type inference removes invalid assumptions and is R1-like; certification/refutation itself appeared only as a meta-check. Thus the round mixes R1 and R2 and no new third rule is evidenced.",
  "ledger_line": "RW-026 [ambiguous]: enumerated characteristic subgroups p2<=64,p3<=81; p2 exceptions; type fails only (3,1),(4,1),(5,1),(4,2); exact free/torsion formula; D|C SNF vs D|C' separates equal gcd; certification meta-check.",
  "open_obligations": [
    "Extend the characteristic-subgroup classification beyond 2-groups of order 64 and 3-groups of order 81.",
    "Classify lift classes in the free-part torsion quotient when the saturation index and torsion share a prime.",
    "Determine whether the certification/refutation meta-check statement is universal or only a scope-limited finite-audit observation.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Keep the h=2 strict failure separate from unresolved occurrence parity.",
    "Keep historical c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence or sign table.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-027: EXTEND THE OBSTRUCTION AND TEST LIFT ORBITS. Start from the RW-026 exact finite cokernel formula. (1) For the shared-prime case G=Z^r plus finite T, classify the orbit of the lift classes (t_i in T/F) under Aut(T/F) and compatible basis changes of K; give exact criteria for quotient isomorphism for p=2,3 and small s<=3. (2) Test whether the RW-026 p=2 exceptions persist beyond 2^6: inspect (6,1),(5,2),(4,3),(5,1,1),(4,2,1) symbolically without inventing tables. (3) Construct or refute a two-column example for unequal column counts or residue-order subgroup data where total residue order gcd agrees but quotient type differs; tabulate all determinantal divisors and SNF stages. (4) Continue R1/R2: if certification/refutation is a meta-check, state an operational trigger criterion for when it invokes R1 versus R2; otherwise exhibit a genuine third-rule counterexample. Restrictions: do not invent M or c1..c8 or the seven-break E; keep RW-021 S1/S2 conditional; keep h=2 separate from occurrence parity; do not introduce a 3-cell absent witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```