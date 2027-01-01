## RW-007 — Exact three-cycle lattice and reversal probe

### 1. Graph, cochain, and primitive normalization

Use the connected directed graph with vertices \(v_0,v_1,v_2,v_3\), directed edges
\[
e_i:v_0\to v_i,\qquad f_i:v_i\to v_0,\qquad i=1,2,3.
\]
Define the cycle basis
\[
\gamma_i=e_i+f_i,\qquad
\partial_1\gamma_i=0.
\]
Thus \(\ker\partial_1\cong \mathbb Z\gamma_1\oplus\mathbb Z\gamma_2\oplus\mathbb Z\gamma_3\). The incidence matrix \(\partial_1\) has rank \(3\) and nonzero Smith factors \((1,1,1)\); all higher determinantal divisors vanish.

Assign the integer cochain
\[
\varphi(e_i)=0,\qquad
(\varphi(f_1),\varphi(f_2),\varphi(f_3))=(12,18,30).
\]
Consequently
\[
c=(\varphi(\gamma_1),\varphi(\gamma_2),\varphi(\gamma_3))=(12,18,30).
\]
The primitive normalization is obtained by dividing the cycle character by
\[
d=\gcd(12,18,30)=6,\qquad p=(2,3,5).
\]
For a face with boundary \(\sum_i a_i\gamma_i\), define
\[
\operatorname{def}_{\rm raw}(a)=a\cdot c,\qquad
\operatorname{def}_{\rm prim}(a)=a\cdot p.
\]
Thus \(\operatorname{def}_{\rm raw}=6\,\operatorname{def}_{\rm prim}\).

All faces below are formal two-cells whose boundaries are integral combinations of closed \(\gamma_i\), so
\[
\partial_1\partial_2=0
\]
exactly, before any reversal probe.

---

### 2. The four face lattices

I use column vectors for face boundaries.

\[
\begin{aligned}
D_1&:\quad (2,0,0),\ (0,3,0),\ (0,0,5),\\
D_2&:\quad (2,0,0),\ (1,2,0),\ (0,2,3),\\
D_3&:\quad D_2\ \cup\ \{(6,6,15),\ (2,0,0)_{\rm dup}\},\\
D_4&:\quad (2,2,2),\ (4,2,2),\ (2,6,2),\ (2,2,6).
\end{aligned}
\]
For \(D_3\) I explicitly chose the duplicate of \((2,0,0)\); duplicating another column changes the kernel basis but not the rank or nonzero Smith factors. The four \(D_4\) relations are a stipulated test fixture, all distinct, composite, and involving all three cycle coordinates.

A useful check is
\[
(6,6,15)=4(2,0,0)-2(1,2,0)+5(0,2,3),
\]
so the extra \(D_3\) relation lies already in the integral image of \(D_2\).

---

### 3. Smith data, homology, saturation, and defects

Let \(M_D\) be the \(3\times |F|\) face matrix in the \(\gamma\)-basis.

| complex | nonzero Smith factors of \(\partial_2\) | determinantal divisors \(\Delta_1,\Delta_2,\Delta_3\) | \(H_1\) | \(H_2\) | saturation in \(\ker\partial_1\) | index in saturation |
|---|---|---|---|---|---|---|
| \(D_1\) | \((1,1,30)\) | \((1,1,30)\) | \(\mathbb Z_{30}\) | \(0\) | \(\mathbb Z^3\) | \(30\) |
| \(D_2\) | \((1,1,12)\) | \((1,1,12)\) | \(\mathbb Z_{12}\) | \(0\) | \(\mathbb Z^3\) | \(12\) |
| \(D_3\) | \((1,1,12)\) | \((1,1,12)\) | \(\mathbb Z_{12}\) | \(\mathbb Z^2\) | \(\mathbb Z^3\) | \(12\) |
| \(D_4\) | \((2,2,4)\) | \((2,4,16)\) | \(\mathbb Z_2\oplus\mathbb Z_2\oplus\mathbb Z_4\) | \(\mathbb Z\) | \(\mathbb Z^3\) | \(16\) |

All four images have rank \(3\), so their saturation in the saturated lattice \(\ker\partial_1\cong\mathbb Z^3\) is all of \(\ker\partial_1\). The quotient saturation/image is correspondingly the torsion group displayed as \(H_1\).

The kernel generators give explicit \(H_2\) certificates:
\[
D_3:\quad
(-4,2,-5,1,0),\quad (-1,0,0,0,1),
\]
in the order \(((2,0,0),(1,2,0),(0,2,3),(6,6,15),(2,0,0)_{\rm dup})\), and
\[
D_4:\quad (6,-2,-1,-1),
\]
which is primitive and satisfies \(6r_1-2r_2-r_3-r_4=0\). Since every integer kernel of a map between free abelian groups is free, these give \(H_2\cong\mathbb Z^2\) and \(\mathbb Z\), respectively.

Raw and primitive face defects are:

| complex | raw defects | primitive defects |
|---|---|---|
| \(D_1\) | \(24,54,150\) | \(4,9,25\) |
| \(D_2\) | \(24,48,126\) | \(4,8,21\) |
| \(D_3\) | \(24,48,126,630,24\) | \(4,8,21,105,4\) |
| \(D_4\) | \(120,144,192,240\) | \(20,24,32,40\) |

---

### 4. Exactness and cocycle status modulo \(m\)

For clarity:

- \(\varphi\) is **raw exact** mod \(m\) iff \(m\mid 12,18,30\), i.e. iff \(m\mid 6\).
- \(\varphi\) is **primitive exact** mod \(m\) iff \(m\mid 2,3,5\), which fails for every \(m>1\).
- \(\varphi\) is a **raw face cocycle** mod \(m\) iff every raw face defect is \(0\bmod m\).
- \(\varphi\) is a **primitive face cocycle** mod \(m\) iff every primitive face defect is \(0\bmod m\).

Here exactness and cocycle status are deliberately kept distinct.

| \(m\) | raw exact | primitive exact | raw cocycle \(D_1,D_2,D_3\) | raw cocycle \(D_4\) | primitive cocycle \(D_1,D_2,D_3\) | primitive cocycle \(D_4\) |
|---|---|---|---|---|---|---|
| \(4\) | no | no | no | yes | no | yes |
| \(6\) | yes | no | yes | yes | no | no |
| \(8\) | no | no | no | yes | no | no |
| \(9\) | no | no | no | no | no | no |
| \(12\) | no | no | no | yes | no | no |

In particular, \(D_4\) supplies a sharp separation: modulo \(8\), raw defects
\[
120,144,192,240
\]
all vanish, while primitive defects
\[
20,24,32,40
\]
do not because \(20\not\equiv0\pmod8\). Modulo \(4\), \(D_4\) is both raw and primitive cocyclic but is not exact. Modulo \(6\), raw exactness and raw cocyclicity coincide, while primitive status fails.

---

### 5. Reversal probes

#### 5.1 Single directed edge

Reverse one edge belonging to \(\gamma_i\). Then its incidence changes sign while the other edge of the two-edge cycle does not, so
\[
\partial_1'\!\gamma_i=\pm 2(v_i-v_0)\ne0.
\]
A face with coefficient \(a_i\) on \(\gamma_i\) then has boundary defect
\[
\pm 2a_i(v_i-v_0).
\]
Thus exact closure over \(\mathbb Z\) fails whenever such a face contains \(\gamma_i\); every one of \(D_1,\dots,D_4\) has such faces for every \(i\). The integral identity \(\partial_1'\partial_2'=0\) is broken.

Modular closure can survive. For example, every \(D_4\) face coefficient is even, so any single-edge reversal gives face-boundary coefficients divisible by \(4\); closure then holds modulo \(4\) while failing exactly. In \(D_1\), reversing an edge in \(\gamma_1\) produces coefficient \(4\) in the face \(2\gamma_1\), so closure holds modulo \(4\); reversing an edge in \(\gamma_3\) produces coefficient \(10\), which vanishes modulo none of \(4,6,8,9,12\). Cycle divisibility/exactness status changes at most by sign and hence is unchanged modulo the tested \(m\).

#### 5.2 Compensated two-edge reversal

In this graph the only two-edge compensation that restores exact closure across all faces is reversing both \(e_i\) and \(f_i\). Then
\[
\partial_1'\gamma_i=0,
\]
and as an oriented old chain the new cycle is \(-\gamma_i\). Exact closure is restored. If \(\varphi\) is held fixed, the cycle evaluation changes by \(c_i\mapsto -c_i\), so exactness modulo every \(m\) is unchanged.

Reversing edges from two distinct cycles creates boundary defects supported at distinct \(v_i,v_j\); they cannot cancel in this graph. No face-coefficient sign change can remove a nonzero \(v_i\)-coefficient unless the corresponding \(\gamma_i\)-terms are deleted or the other edge of the same cycle is also reversed.

#### 5.3 Constituent-cycle reversal

Flipping the whole constituent cycle \(\gamma_i\) changes every face term \(a_i\gamma_i\) to \(-a_i\gamma_i\). Closure is preserved. Exactness modulo \(m\) is unchanged because only signs of \(c_i\) change. Cocyclicity can in principle change when terms cancel differently; for the tested examples it does not change any of the displayed global cocycle sets. For \(D_4\), holding face coefficients fixed and flipping individual coordinates changes the primitive defect lists as follows:
\[
\begin{aligned}
\gamma_1\mapsto-\gamma_1 &: (20,24,32,40)\mapsto(12,8,24,32),\\
\gamma_2\mapsto-\gamma_2 &: (20,24,32,40)\mapsto(8,12,-4,28),\\
\gamma_3\mapsto-\gamma_3 &: (20,24,32,40)\mapsto(0,4,12,-20).
\end{aligned}
\]
The raw lists are their sixfold multiples.

#### 5.4 Whole-face reversal

Multiplying one face boundary by \(-1\) preserves closure exactly. It changes a defect \(d\) to \(-d\). Therefore it changes neither zero/nonzero exactness at any modulus nor the global cocycle status. As a column operation it also preserves the image subgroup, \(H_1\), and the nonzero Smith factors; it merely changes the corresponding domain basis and hence the kernel representation of \(H_2\).

#### 5.5 Reversal of one whole multiple-cycle term

In a composite face \(a_1\gamma_1+a_2\gamma_2+a_3\gamma_3\), reversing one entire term \(a_i\gamma_i\) preserves closure because \(\gamma_i\) itself is closed. Its defect changes by
\[
d\longmapsto d-2a_i\,c_i
\quad\text{(raw)},\qquad
d_{\rm prim}\longmapsto d_{\rm prim}-2a_i\,p_i
\quad\text{(primitive)}.
\]
This does not alter graph-level exactness, but it can change face-defect residues. For example, in the \(D_3\) face
\[
6\gamma_1+6\gamma_2+15\gamma_3
\]
the raw defect is \(630\). Reversing the last term changes it to
\[
630-2\cdot15\cdot30=-270,
\]
and the primitive defect changes from \(105\) to \(-45\). Modulo \(8\) the residue changes from \(6\) to \(2\). The face remains closed exactly.

---

### 6. Signed subdivisions

Use \(D_2\), where \(\gamma_1\) occurs in two distinct faces, \(2\gamma_1\) and \(\gamma_1+2\gamma_2\). Replace \(f_1:v_1\to v_0\) by
\[
v_1\xrightarrow{\,p\,}w\xrightarrow{\,q\,}v_0,
\]
so \(f_1=p+q\) as a one-chain. Use two sum-preserving signed splits:
\[
\begin{array}{c|cc}
 & \varphi(p)&\varphi(q)\\ \hline
S_A&5&7\\
S_B&-3&15
\end{array}
\]
Both satisfy \(\varphi(p)+\varphi(q)=12\). Hence every cycle evaluation remains
\[
(12,18,30),
\]
every face defect remains unchanged, and every exact/modular cocycle status in the preceding table is unchanged.

The subdivided connected graph has \(5\) vertices and \(7\) edges. The incidence matrix still has only Smith factors \(1\), now four of them. Because the embedded cycle lattice
\[
\gamma_1'=e_1+p+q,\quad \gamma_2,\quad \gamma_3
\]
is a primitive direct summand of the new edge lattice, the nonzero Smith factors of \(\partial_2\), the determinantal divisors, \(H_1\), \(H_2\), image saturation, and face defects are unchanged. Only presentations and intermediate data change.

To exhibit the intermediate potential, normalize \(u(v_0)=0\) and look for a mod-\(m\) potential satisfying \(\varphi(x)=u(\mathrm{head}(x))-u(\mathrm{tail}(x))\). Since \(\varphi(e_i)=0\), necessarily \(u(v_i)=0\bmod m\). Along \(p\), \(u(w)\equiv\varphi(p)\bmod m\); along \(q\), one also needs
\[
\varphi(q)\equiv u(v_0)-u(w)\equiv-\varphi(p)\pmod m,
\]
which is equivalent to \(12\equiv0\pmod m\). When this holds, the intermediate value depends on the split:
\[