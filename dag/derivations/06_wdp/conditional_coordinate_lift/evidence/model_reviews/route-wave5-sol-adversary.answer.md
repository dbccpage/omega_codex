## Proposal and scope

The brief supports a coordinate construction and a conditional composition rule. It does **not** specify a unique field, a rule converting repair costs into masses, or an evolution law. I will declare those choices where needed.

Throughout, “squared mass” means a sum of squares of real components. If a coordinate is written as \(z=x+iy\), its readout is
\[
|z|^2:=x^2+y^2=z\bar z,
\]
not \(z^2\).

# 1. General construction

Let \(F\) be an ordered field, and let
\[
m_1,\ldots,m_n\in F,\qquad m_i\ge 0,\qquad
S:=\sum_i m_i>0.
\]
Define
\[
p_i=\frac{m_i}{S}.
\]
Then \(p_i\ge0\) and \(\sum_i p_i=1\).

Suppose separately supplied data satisfy
\[
r_i\in F,\quad r_i^2=p_i,
\qquad
u_i,v_i\in F,\quad u_i^2+v_i^2=1.
\]
Set
\[
x_i=r_i u_i,\qquad y_i=r_i v_i.
\]
Directly,
\[
x_i^2+y_i^2=r_i^2(u_i^2+v_i^2)=p_i,
\qquad
\sum_i(x_i^2+y_i^2)=1.
\]

Thus the normalized masses are recovered exactly.

### What is actually required?

- For arbitrary nonnegative real masses, taking \(F=\mathbb R\) supplies the required roots.
- For a smaller field, only the roots actually used must be available; roots of every positive field element are unnecessary.
- Separate roots of \(m_i\) and \(S\) are unnecessary. Only the normalized quantities enter.
- Even roots of \(p_i\) are merely **sufficient** for two-component coordinates. The exact requirement is that each \(p_i\) be expressible as \(x_i^2+y_i^2\) in the declared field.
- No statistical or other independence between masses and phases is required. The displayed identity holds for every permitted choice of phases.
- Choosing every phase as \((1,0)\) removes any need for nontrivial phase data.

### Attempts to falsify the conclusion

The conclusion survives because it is an identity under the stated assumptions. Nearby stronger claims fail:

- **Literal complex squares:** with one mass \(p_1=1\) and phase \(i\), one gets \(z_1^2=-1\), although \(|z_1|^2=1\).
- **Zero total:** the one-entry list \((0)\) cannot be normalized.
- **Negative normalized masses:** \((-1,2)\) has total \(1\), but its first normalized entry cannot be a sum of squares in an ordered field.
- **Arbitrary fields:** positivity cannot simply be dropped. In arithmetic with \(1+1=0\), the nonzero vector \((1,1)\) has square sum \(0\).

# 2. Exact rational refinement

Suppose the normalized masses are rational. Write
\[
p_i=\frac{m_i}{N},
\qquad m_i\in\mathbb Z_{\ge0},
\qquad \sum_i m_i=N>0.
\]

For each outcome \(i\), introduce a disjoint block \(B_i\) containing exactly \(m_iN\) real coordinates. Give every coordinate the rational value \(1/N\). Then
\[
\sum_{j\in B_i}x_j^2
=m_iN\frac1{N^2}
=\frac{m_i}{N}=p_i.
\]
There are \(N^2\) coordinates altogether, so their total square sum is \(1\).

This proves a finite rational-coordinate construction with **block readout**. It does not prove that one rational coordinate, or one rational pair, suffices per outcome. The stated coordinate count is also not claimed minimal.

### Exact obstruction: one rational pair cannot have mass \(1/3\)

Suppose
\[
a^2+b^2=\frac13,\qquad a,b\in\mathbb Q.
\]
Choose integers \(A,B,C\), with \(C>0\) and no common divisor greater than \(1\), such that
\[
a=A/C,\qquad b=B/C.
\]
Then
\[
3(A^2+B^2)=C^2.
\]
Consequently \(3\mid C\). Substitution shows that \(3\mid A^2+B^2\). Since an integer square has remainder \(0\) or \(1\) on division by \(3\), both \(A\) and \(B\) must be divisible by \(3\). This contradicts the choice of \(A,B,C\).

The normalized list \((1/3,2/3)\) is therefore a smallest-outcome-count counterexample to universal rational-pair representation: one outcome alone always has normalized mass \(1\).

For this list, the prescribed refinement uses three entries \(1/3\) for the first outcome and six for the second.

**Boundary:** finite rational coordinates can produce only rational block masses. This construction cannot cover arbitrary irrational normalized masses.

# 3. Finite conjugate pairing and permutations

Write coordinates as \(z=x+iy\), with \(x,y\in F\), using ordinary pair addition and multiplication. Conjugation is
\[
\overline{x+iy}=x-iy.
\]
Because \(F\) is ordered, \(x^2+y^2>0\) for a nonzero pair; its inverse is
\[
z^{-1}=\frac{\bar z}{|z|^2}.
\]
Thus these pairs form a field, denoted \(K\).

## Conjugate pairing without an extra square root

Starting from amplitudes \(a_i\in K\) satisfying \(|a_i|^2=p_i\), put
\[
q=\frac{1+i}{2},\qquad |q|^2=\frac12,
\]
and define
\[
z_{i,+}=qa_i,\qquad
z_{i,-}=\overline{qa_i}.
\]
Then
\[
z_{i,-}=\overline{z_{i,+}},\qquad
|z_{i,+}|^2+|z_{i,-}|^2=p_i.
\]
The total square sum remains \(1\). This requires no additional \(\sqrt2\).

More generally, let \(J\) be a finite coordinate set with an involution \(\sigma\), so that \(\sigma(\sigma(j))=j\), and impose
\[
z_{\sigma(j)}=\bar z_j.
\]
Let the outcome label \(\ell:J\to\{1,\ldots,n\}\) satisfy
\[
\ell(\sigma(j))=\ell(j).
\]
Use the readouts
\[
Q(z)=\sum_{j\in J}|z_j|^2,\qquad
R_i(z)=\sum_{\ell(j)=i}|z_j|^2.
\]
For \(Q(z)=1\), the \(R_i\) are normalized masses.

## Permutation isometries

For any permutation \(\pi\) of \(J\), define
\[
(P_\pi z)_j=z_{\pi^{-1}(j)}.
\]
Reindexing the finite sum proves
\[
Q(P_\pi z)=Q(z).
\]

The different preservation claims must be separated:

- Every permutation preserves \(Q\).
- If \(\pi\sigma=\sigma\pi\), it also preserves conjugate pairing.
- If \(\ell(\pi(j))=\ell(j)\), it preserves every outcome readout.
- If \(\ell(\pi(j))=\tau(\ell(j))\) for an outcome permutation \(\tau\), it permutes the outcome masses accordingly.

These maps are linear over \(K\) on the full coordinate space. The conjugate-paired vectors themselves are generally closed only under scalars from \(F\), not all scalars from \(K\).

### Countertests

- **Norm preservation does not preserve fixed readouts.** Swapping coordinates of \((1,0)\) preserves its norm but exchanges its two one-coordinate readouts.
- **Norm preservation does not preserve conjugate pairing.** With pairs \((1,2)\), \((3,4)\), the vector \((i,-i,0,0)\) is paired. Swapping coordinates \(2\) and \(3\) breaks the pairing.
- **The paired set is not generally \(K\)-linear.** The pair \((1,1)\) is conjugate-paired; multiplying it by \(i\) gives \((i,i)\), which is not.

# 4. Weighted repair minima: the exact conditional composition

The brief does not define a repair cost or its conversion into mass. Here is the direct interpretation under which an exact statement follows.

For each outcome \(i\), component \(k\), and shared root \(r\), let:

- \(U_{ki}(r)\) be the permitted repairs;
- \(c_{ki}(r,u)\ge0\) be their costs;
- \(w_k\ge0\) be the weights, shared across outcomes.

Suppose the separate minima
\[
d_{ki}:=\min_{r,u\in U_{ki}(r)}c_{ki}(r,u)
\]
exist.

The combined mass is declared to be
\[
m_i:=
\min_{\substack{r\\u_k\in U_{ki}(r)}}
\sum_k w_kc_{ki}(r,u_k),
\]
where the repairs must be jointly feasible at the same root.

Assume, for each \(i\), that some jointly feasible tuple at one root attains every \(d_{ki}\) whose weight is positive. Then
\[
\boxed{m_i=\sum_k w_kd_{ki}.}
\]

**Proof.** Every feasible combined cost is at least \(\sum_k w_kd_{ki}\). The jointly attaining tuple achieves that lower bound.

For separately computed masses, this condition is needed outcome by outcome. If all masses must be realized together at one root, a common attaining root across all relevant \(k,i\) is the stronger premise required.

## Normalize only after combining

Put
\[
A_k=\sum_i d_{ki},\qquad
S=\sum_k w_kA_k>0.
\]
For \(A_k>0\), define
\[
p_i^{(k)}=\frac{d_{ki}}{A_k},
\qquad
\alpha_k=\frac{w_kA_k}{S}.
\]
Components with \(A_k=0\) contribute nothing. The exact composition is
\[
\boxed{
p_i=\frac{m_i}{S}
=\sum_{k:A_k>0}\alpha_kp_i^{(k)},
\qquad
\sum_k\alpha_k=1.
}
\]

Thus the normalized component weights are proportional to **weight times component total**, not merely to the declared weights.

If the weights depend on \(i\), the general expression instead retains them inside both sums:
\[
p_i=\frac{\sum_k w_{ki}d_{ki}}
{\sum_{j,k}w_{kj}d_{kj}}.
\]

## Coordinate composition

If \(|a_{ki}|^2=p_i^{(k)}\) and roots \(s_k^2=\alpha_k\) are available, retain distinct coordinates:
\[
b_{ki}=s_ka_{ki}.
\]
Read outcome \(i\) by summing over \(k\):
\[
\sum_k|b_{ki}|^2
=\sum_k\alpha_kp_i^{(k)}
=p_i.
\]

No phase independence is required: the coordinates remain distinct.

By contrast, merging them as
\[
a_i=\sum_k s_ka_{ki}
\]
introduces the additional terms
\[
2\sum_{k<l}s_ks_l
\operatorname{Re}(a_{ki}\overline{a_{li}}).
\]
Their cancellation requires an additional premise.

# 5. Exact tests against stronger repair claims

These are tests of the boundaries, not substitutes for the general proof.

1. **A shared root set is not joint attainment.**  
   Two roots and two components suffice:
   \[
   \begin{array}{c|cc}
   &a&b\\ \hline
   c_1&1&2\\
   c_2&2&1
   \end{array}
   \]
   With unit weights, the separate minima sum to \(2\), but the minimum combined cost is \(3\).

2. **Individual attainment at one root is not joint feasibility.**  
   At a single root, allow only repair tuples \((0,1)\) and \((1,0)\), with each component’s cost equal to its entry. Each separate minimum is \(0\), but the combined minimum is \(1\).

3. **Negative weights invalidate the lower-bound argument.**  
   One component with available costs \(0,1\) and weight \(-1\) gives
   \[
   \min(-c)=-1\ne -\min c=0.
   \]

4. **Normalizing the weights alone is wrong.**  
   Let \(d_1=(1,0)\), \(d_2=(0,2)\), with weights \(1,1\). The result is
   \[
   p=(1/3,2/3),
   \]
   not \((1/2,1/2)\).

5. **Adding amplitudes does not implement the block composition.**  
   With one outcome, two unit amplitudes, and weights \(\alpha_1=\alpha_2=1/2\), merged equal phases give squared mass \(2\); opposite phases give \(0\). Distinct-coordinate readout gives \(1\) in either case.

# 6. Phase and dynamics premises

The construction requires no dynamics at all. Permutations are one explicitly available class of norm-preserving maps; the masses do not select a particular permutation or time rule.

Phase invariance applies to the declared square-sum readout before arbitrary coordinate mixing. It is not invariance under every subsequent norm-preserving operation. For example,
\[
T(a,b)=\left(\frac{a+b}{\sqrt2},\frac{a-b}{\sqrt2}\right)
\]
preserves the total square sum, but sends
\[
(1/\sqrt2,1/\sqrt2)\mapsto(1,0),\qquad
(1/\sqrt2,-1/\sqrt2)\mapsto(0,1).
\]
The inputs have identical coordinate masses; the outputs do not.

**Remaining uncertainty:** “weighted repair minima” and “shared-root family” are not fully defined in the brief. The repair composition above is exact for the declared additive cost and joint-feasibility interpretation. An unspecified conversion from minima to masses, an extra coupling between repairs, or a proposed dynamics would require additional premises and cannot be inferred from the coordinate construction.