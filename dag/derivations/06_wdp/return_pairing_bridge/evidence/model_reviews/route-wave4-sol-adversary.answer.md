## Proposal and scope

The brief does not specify the sector minima, admissible charge lattice, meaning of “anchor,” or matrix entries. I therefore propose the precise formulation below. The positive results are conditional on the stated domains; the countermodels show why those conditions cannot simply be omitted.

In particular, three different quotients must not be conflated:

1. the **linear active-sector quotient** of a diagonal quadratic form;
2. the quotient by choices of cyclic starting point in a four-return orbit;
3. the generally nonlinear equivalence relation “has the same squared-coordinate readout.”

## 1. Sector minima, diagonal capacity, and polarization

Let \(S\) be finite. Suppose sector \(i\) has a nonnegative cost \(f_i\), with attained minimum
\[
\kappa_i=\min f_i\ge 0.
\]
If sector configurations can be chosen independently, then
\[
C(q):=\min_{(x_i)}\sum_{i\in S}q_i^2f_i(x_i)
     =\sum_{i\in S}\kappa_iq_i^2,
\qquad q\in\mathbb Z^S.
\]
The lower bound is termwise; independently selecting each sector minimizer attains it.

Its polarization is
\[
B(q,r)=\frac{C(q+r)-C(q)-C(r)}2
      =\sum_i\kappa_iq_ir_i.
\]

### Falsification checks

**Separate attainment alone is insufficient.** Suppose there are only two joint configurations, with cost pairs
\[
(f_1,f_2)=(1,2)\quad\text{or}\quad(2,1).
\]
Each sector minimum is attained and equals \(1\), but
\[
\min(f_1+f_2)=3\ne2.
\]
Thus the sum-of-minima formula needs joint attainability—independence is one sufficient condition.

Also, the interpretation as a nonnegative capacity needs \(\kappa_i\ge0\). Integer-valued price-weighted circulations do not, by themselves, establish that sign condition.

### Matched products

For nonnegative costs on an unrestricted pair of sector configuration spaces,
\[
\min_{x,y}f_i(x)g_j(y)=\kappa_i\lambda_j.
\]
The same conclusion holds on a restricted matched product if a pair of minimizers is feasible there. That is the precise role of the brief’s “matched product realizes products of minima.”

For a **full Cartesian sector product**, the resulting forms satisfy
\[
B_{\otimes}(q\otimes u,r\otimes v)
   =B_\kappa(q,r)B_\lambda(u,v),
\]
and consequently
\[
C_{\otimes}(q\otimes u)=C_\kappa(q)C_\lambda(u).
\]

This global factorization need not hold for a mere list of matched pairs. For example, with two sectors, all coefficients \(1\), and only diagonal matches, the all-ones input has product capacity \(2\), whereas the product of the two individual capacities is \(2\cdot2=4\). Local products of minima do not imply a Cartesian tensor-product identity.

## 2. Exactly what the active-sector quotient says

Define
\[
S_+=\{i:\kappa_i>0\},\qquad
K=\{q:q_i=0\text{ for }i\in S_+\}.
\]
Nonnegativity gives
\[
K=\{q:C(q)=0\}
 =\{q:B(q,r)=0\text{ for every }r\}.
\]
Hence
\[
\mathbb Z^S/K\cong\mathbb Z^{S_+}.
\]
Both \(C\) and \(B\) descend, and the descended quadratic form is positive definite. Polarization commutes with this descent because the polarization identity does.

This is a quotient by the **radical**, not by equal capacity. The smallest counterexample to the latter interpretation has one active sector:
\[
C(1)=C(-1),\qquad 1-(-1)\notin K.
\]

There is also a lattice qualification. If the realizable price-weighted circulations form only a subgroup \(L\subseteq\mathbb Z^S\), the correct statement is
\[
L/(L\cap K)\cong \operatorname{pr}_{S_+}(L),
\]
not necessarily all of \(\mathbb Z^{S_+}\). A single sector whose admissible charges are \(2\mathbb Z\) already demonstrates this distinction.

For matched-product coefficients \(\kappa_i\lambda_j\), the active matched pairs are exactly those with both coefficients positive.

## 3. Four-return coordinates and corresponding polarizations

For a return tuple \(r=(a,b,c,d)\), define
\[
D(r)=(a-c,b-d),\qquad
z(r)=(a-c)+i(b-d).
\]
With the cyclic-shift convention
\[
R(a,b,c,d)=(d,a,b,c),
\]
we obtain
\[
D(Rr)=(-(b-d),a-c),\qquad z(Rr)=iz(r).
\]
The opposite convention gives the opposite quarter-turn; the substantive statement is unchanged.

The kernel is
\[
\ker D=\{(u,v,u,v):u,v\in\mathbb Z\}.
\]
Thus removing one common additive offset does **not** exhaust the kernel.

Every Gaussian integer \(x+iy\) has a nonnegative integer lift:
\[
(a,b,c,d)=(L+x,L+y,L,L)
\]
for sufficiently large integer \(L\). This establishes algebraic realizability by nonnegative tuples, but not realizability under additional dynamical restrictions absent from the brief.

For vectors \(z=x+iy\) and \(w=u+iv\), define
\[
E(z)=C(x)+C(y)=\sum_i\kappa_i|z_i|^2
\]
and
\[
H(z,w)=\sum_i\kappa_i z_i\overline{w_i}.
\]
Then
\[
\Re H(z,w)=B(x,u)+B(y,v),
\]
\[
\Im H(z,w)=B(y,u)-B(x,v).
\]
This gives the precise correspondence between the real polarization on two copies of the charge space and its Hermitian version.

**Important distinction:** if one instead defines a charge by \(q_i=|z_i|^2\), then
\[
C(q)=\sum_i\kappa_i|z_i|^4.
\]
That is quartic in the odd coordinates, not the quadratic form \(E\). Its polarization cannot be identified with \(H\).

## 4. Common anchors: what is invariant, and what fails

There are two plausible meanings of “anchor.”

### Additive anchors

Adding the same number to all four returns leaves \(D\) unchanged. Indeed, the larger family
\[
(a,b,c,d)\mapsto(a+s,b+t,c+s,d+t)
\]
does so.

Consequently, choosing a separate additive common offset in each sector is still harmless. A blanket claim that “independent anchors break invariance” would be false under this interpretation.

### Cyclic starting-point anchors

Changing a sector’s starting point multiplies its odd coordinate by a power of \(i\). A common change across all sectors sends
\[
z\mapsto i^kz.
\]
For every complex-linear update \(A\),
\[
A(i^kz)=i^kAz,
\qquad |A(i^kz)|^2=|Az|^2
\]
coordinatewise. Thus common cyclic-anchor invariance survives arbitrary complex-linear sector mixing.

Independent cyclic anchors need not survive mixing. The smallest mixed example has two inputs and one output:
\[
A=\begin{pmatrix}1&1\end{pmatrix}.
\]
The inputs
\[
z=(1,1),\qquad z'=(1,i)
\]
differ only by a quarter-turn in the second sector and have identical squared-coordinate readout \((1,1)\), but
\[
|Az|^2=4,\qquad |Az'|^2=2.
\]

This counterexample concerns **readout after mixing**. It does not show that independent sector rotations destroy the diagonal form \(E\): they preserve it. They also preserve \(H(z,w)\) when the same sectorwise rotations are applied to both arguments.

## 5. Exact row-sparse descent criterion

Let \(A\in\mathbb Q(i)^{T\times S}\), and define
\[
\pi(z)=(|z_j|^2)_{j\in S}.
\]
Initially take \(z\in\mathbb Z[i]^S\), allowing the updated coordinates to lie in \(\mathbb Q(i)^T\).

### Theorem

There exists a function \(F\) satisfying
\[
\pi(Az)=F(\pi(z))
\quad\text{for every }z\in\mathbb Z[i]^S
\]
**if and only if each row of \(A\) has at most one nonzero entry.**

The same criterion holds on the full Gaussian-rational or complex input space.

### Sufficiency

If row \(t\) has its sole nonzero entry in column \(j(t)\), then
\[
|(Az)_t|^2=|a_{t,j(t)}|^2\,|z_{j(t)}|^2.
\]
A zero row gives zero. These formulas construct \(F\).

### Necessity

Suppose one row contains nonzero coefficients \(a\) and \(b\) in distinct columns \(j,k\). Set
\[
c=a\overline b\ne0.
\]
Compare inputs supported on those columns. Their readouts agree under each of the following sign changes, while the output differences are
\[
|a+b|^2-|a-b|^2=4\Re c,
\]
\[
|a+ib|^2-|a-ib|^2=4\Im c.
\]
At least one difference is nonzero. Therefore no such \(F\) exists.

This also shows that independent quarter-turn invariance alone forces row sparsity for a linear update on the full input domain. It does **not** mean that equal magnitude and quarter-turn equivalence are the same relation: \(1+2i\) and \(2+i\), for example, have equal magnitude but are not unit multiples.

### Active input and output sectors

If only input sectors \(S_+\) and output sectors \(T_+\) are read, the exact criterion is:

- every observed output row is zero on unobserved input columns;
- on the observed input columns, every observed output row has at most one nonzero entry.

Rows belonging only to unobserved outputs are unrestricted.

The first condition is essential: an unobserved input cannot be allowed to change an observed output.

## 6. Constructive denominators and nonzero scaling

For any finite collection of Gaussian-rational matrices, write all real and imaginary parts as rational numbers and take
\[
D=\operatorname{lcm}\{\text{their positive denominators}\}.
\]
Then \(D\ge1\), and every cleared matrix has Gaussian-integer entries.

For the mixed row in the necessity proof, choose
\(\beta\in\{1,i\}\) giving a nonzero difference and use
\[
z^\pm=D(e_j\pm\beta e_k).
\]
Then:

- \(\pi(z^+)=\pi(z^-)\);
- both \(Az^\pm\) are Gaussian-integer vectors;
- the distinguishing output difference is \(D^2\) times the original nonzero difference.

Thus denominator clearing cannot erase the obstruction. More generally, nonzero common scaling preserves both equality of input readouts and inequality of output readouts, since squared magnitudes scale by a strictly positive factor.

A common nonnegative-return lift is also constructive: choose one integer \(L\) large enough for all real and imaginary coordinates of both witnesses and, if desired, their outputs, and use the lift from Section 3.

**Limitation:** clearing denominators does not prove that the original rational update preserves the whole Gaussian-integer lattice. For example, \(A=(1/2)\) sends \(1\) to \(1/2\). Scaling inputs supplies valid integral witnesses on a sublattice; scaling the update itself changes the update.

## 7. Exact controls and boundaries of the theorem

| Control | Exact conclusion |
|---|---|
| \(A=((1+i)/2)\) | Row-sparse. \(F(q)=q/2\). For \(z=2\): input readout \(4\), output readout \(2\). |
| \(A=(1,1)\) | Fails. Inputs \((1,1)\), \((1,i)\) have equal readout but output readouts \(4,2\). |
| \(A=(1/2,i/3)\) | Common denominator \(D=6\). Inputs \((6,6i)\), \((6,-6i)\) both read \((36,36)\), while outputs read \(1,25\). |
| Real-only inputs, \(A=(1,i)\) | Despite two nonzeros, \(|x+iy|^2=x^2+y^2\). Gaussian/complex input freedom is essential to the stated necessity proof. |
| Restricted inputs \(z=(t,t)\), \(A=(1,1)\) | Descent holds on this restricted domain: output readout is \(4|t|^2\). Full input freedom is essential. |

Finally, **coordinatewise readout is essential**. If only total output energy is observed, row sparsity is unnecessarily strong. For
\[
A=\begin{pmatrix}1&1\\1&-1\end{pmatrix},
\]
\[
\|Az\|^2=2\bigl(|z_1|^2+|z_2|^2\bigr).
\]
The general aggregate-energy condition is that \(A^*WA\) be diagonal, rather than that every row of \(A\) be sparse.

### Uncertainty

The proofs above are exact for the explicitly defined models. What remains uncertain is their intended application: the brief supplies no actual sector data or matrices and does not establish that all integer charges or Gaussian-integer odd coordinates are admissible. Those realizability constraints—and whether “anchor” means additive offset or cyclic starting point—must be fixed before claiming an unconditional result for the intended system.