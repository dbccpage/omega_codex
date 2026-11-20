# Prequantization: the correct identity and the extra conclusions

This review covers the displayed formulas on [PDF pages 52–53](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=52), especially the proposed chain from uncertainty to noncommutation, absence of a product structure, and a nontrivial field. The fractions are important: the PDF prints \(F_\nabla=(i/\hbar)B\) and an uncertainty coefficient \(\hbar/2\). Those coefficients are not transcription-induced errors in the author's mathematics.

The prequantization identity can be retained. Its sign conventions, domain and subsequent physical interpretation need to be stated. The [formal source](../../../../lean4/GaugePrequantizationChecks.lean) checks an infinite-dimensional polynomial realization and a separate finite-dimensional state-quantifier witness. Its [receipt](prequantization_lean_receipt.json) records exactly what was checked.

## 1. Fix the conventions before judging the signs

Choose
\[
\iota_{X_f}\omega=df,\qquad
\{f,g\}=\omega(X_f,X_g),\qquad
F_\nabla(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}.
\]
Then \(X_fg=-\{f,g\}\) and \([X_f,X_g]=-X_{\{f,g\}}\). Let \(M_f\) denote multiplication by \(f\), and put
\[
Q_f=-i\hbar\nabla_{X_f}+M_f.
\]
On a common smooth domain, the Leibniz rule gives \([\nabla_X,M_f]=M_{Xf}\). Expanding the commutator, with \(b=\{f,g\}\), gives
\[
\begin{aligned}
[Q_f,Q_g]
&=-\hbar^2[\nabla_{X_f},\nabla_{X_g}]
  -i\hbar M_{X_fg-X_gf}\\
&=\hbar^2\nabla_{X_b}-\hbar^2M_{F_\nabla(X_f,X_g)}
  +2i\hbar M_b.
\end{aligned}
\]
Consequently,
\[
[Q_f,Q_g]-i\hbar Q_b
=-\hbar^2M_{F_\nabla(X_f,X_g)-(i/\hbar)b}.
\]
The author's positive-sign Dirac relation follows when \(F_\nabla=(i/\hbar)\omega\). Conversely, equality as differential operators for all observables and sections forces that curvature relation: Hamiltonian vectors span each tangent fibre, and sections can be chosen nonzero locally. This converse uses nonzero \(\hbar\), nondegeneracy and sufficient smooth test functions/sections. It is not an inference from a single state's expectation value.

The general smooth-manifold calculation in this section is written evidence. The Lean theorem below checks its polynomial realization; it does not formalize all of differential geometry.

## 2. A complete polynomial-domain check

Take \(\omega=dq\wedge dp\), so \(X_f=f_p\partial_q-f_q\partial_p\), and work on the trivial complex line bundle over \(\mathbb R^2\). For real \(c\) and nonzero real \(\hbar\), supply the Hermitian connection
\[
\nabla_q=\partial_q-\frac{ic}{\hbar}p,
\qquad \nabla_p=\partial_p,
\qquad F_\nabla=\frac{ic}{\hbar}\,dq\wedge dp.
\]
The polynomial differential operators are defined for every \(f,s\in\mathbb C[q,p]\):
\[
Q_f s=i\hbar\{f,s\}+(f-cp f_p)s.
\]
The check uses Mathlib's partial derivations on the full polynomial algebra, with no degree cutoff. It proves the Jacobi and Leibniz identities and, for every polynomial \(f,g,s\),
\[
[Q_f,Q_g]s=i\hbar Q_{\{f,g\}}s
  +i\hbar(1-c)\{f,g\}s.
\]
Thus, in this supplied connection family, the Dirac condition for all polynomial observables and sections holds exactly when \(c=1\). Necessity already follows from the canonical pair:
\[
[Q_q,Q_p]s=i\hbar(2-c)s.
\]
At \(c=0\), the flat connection gives twice the required coefficient in this particular prequantum prescription. At \(c=1\), the identity holds on the same topologically trivial line bundle. Nonzero connection curvature therefore cannot by itself prove nontrivial bundle topology.

The proof also verifies the connection-to-operator formula and the elementary coordinate polarization: for polynomials independent of \(p\),
\[
Q_qs=qs,\qquad Q_ps=-i\hbar\partial_qs,
\]
and both operators preserve that independence. This is an algebraic invariant domain. It is not a claim that these polynomials are square-integrable on \(\mathbb R^2\), or that an appropriate physical Hilbert completion and self-adjoint domains have been supplied.

As an independent primary teaching source, Felix Haas's [2008 geometric-quantization lecture, slide 11](https://www.matmor.unam.mx/~robert/sem/20080929_FHaas.pdf#page=45), also constructs the prequantum connection on a trivial line bundle over a cotangent domain and displays the coordinate operators. His symplectic and Hamiltonian signs differ together from those fixed above; the resulting coordinate operators agree. The lecture treats polarization separately. This reference supports the example and the distinction between prequantization and quantization, not the manuscript's broader inference to a unique physical bundle.

## 3. The uncertainty coefficient survives; strict positivity needs a state

For commuting vector fields \(X,Y\), the stated transport momenta satisfy
\[
[P_X,P_Y]=(-i\hbar)^2[\nabla_X,\nabla_Y]
=-i\hbar M_{B(X,Y)}.
\]
For positive \(\hbar\), suitable symmetric operators on a common domain and a normalized state for which the products and variances exist, Robertson's inequality therefore has the printed coefficient:
\[
\Delta_\psi P_X\,\Delta_\psi P_Y
\ge \frac{\hbar}{2}\left|\langle B(X,Y)\rangle_\psi\right|.
\]
The appended strict inequality does not follow from a nonzero commutator alone. The expectation is state-dependent. The measure and symmetry of the transport operators also matter: a bare derivative along an arbitrary vector field is not automatically symmetric after multiplication by \(-i\hbar\).

The exact checked witness is
\[
A=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
B=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
\psi=\begin{pmatrix}1\\0\end{pmatrix}.
\]
Both matrices are Hermitian, \(\psi\) is normalized, and \([A,B]\ne0\). Yet
\[
\langle[A,B]\rangle_\psi=0,\qquad
\operatorname{Var}_\psi(A)=0,\qquad
\operatorname{Var}_\psi(B)=1.
\]
This is a witness to the missing state condition. It is not a finite-dimensional representation of the canonical commutation relation, and it does not contradict Robertson's non-strict inequality.

The same distinction has a smooth transport realization. On the plane choose a smooth curvature coefficient \(b(q)\) supported in \(q>1\), nonzero somewhere, and a normalized smooth compactly supported state in \(|q|<1/2\). A primitive of \(b\) supplies a connection with \(F=(i/\hbar)b(q)\,dq\wedge dp\). The coordinate transport commutator is a nonzero operator globally. Nevertheless every curvature expectation in this fixed state vanishes, since curvature vanishes wherever the state is supported. This written example addresses the transport setting and shows why the quantifier over states must be stated. It has not been formalized in the new module.

## 4. Repair the chain instead of merging different conditions

There are at least three distinct global questions: whether a connection is flat, whether its holonomy is trivial, and whether the underlying bundle is topologically a product. They are not equivalent.

For example, on the symplectic cylinder \(S^1\times\mathbb R\), the trivial line bundle admits the flat connection \(d+ia\,d\theta\). For \(a\notin\mathbb Z\), transport around the circle has nontrivial phase \(e^{-2\pi ia}\), so there is no nonzero global parallel frame, despite the product bundle and zero curvature. Here \(d\theta\) is the global angular one-form. This is a written global-holonomy example, not a claim that a flat connection also satisfies the nonzero symplectic prequantization-curvature condition. The manuscript must specify whether its more general four-way chain is about arbitrary connections or only prequantum ones.

The repaired statement is conditional: choose the symplectic data, integral class where required, Hermitian line connection, sign conventions and operator domain; then prove the prequantization identity. For uncertainty, supply the state and the relevant nonzero expectation. For global parallel frames, control holonomy. For topology, prove the separate Chern-class statement under its compactness, boundary and dimensional hypotheses. None of those steps identifies Abelian curvature with mixed non-Abelian sector brackets or chooses the unique physical field bundle.
