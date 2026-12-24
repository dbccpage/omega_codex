# 1. Covariance matrices

This is the first paper of a series of three. Next is [Fock space and Gaussian states](02_fock_gaussian_states.md), then [Finite diagnostics](03_finite_diagnostics.md).

This series is a modified condensation of Erickson Tjoa’s FermionicLean lecture notes and of four diagnostic notes that sat beside them. The lecture notes are copyright 2026 Erickson Tjoa and are licensed under the Apache License, Version 2.0. The `LICENSE` and `NOTICE` in this directory travel with that portion of the text. Tjoa is not a coauthor of this condensation, and he did not approve the condensation. The notes’ proofs are not reproduced here. Part I, condensed in this paper, is a theory of real matrices. The states those matrices come from are the next paper.

The source sections for this paper are the notes on Majorana covariance matrices, contraction, periodic chains, and homogeneous chains in momentum space.

## Majorana covariance admissibility

Label \(n\) fermionic modes by coordinates \((x_1,\ldots,x_n,y_1,\ldots,y_n)\) on \(\mathbb{R}^{2n}\). The two coordinates of mode \(j\) are the two Majorana labels of that mode. They are not bosonic quadratures. For bosonic covariances the identity and the symplectic form exchange roles; that exchange is only a warning about notation.

A real \(2n\times 2n\) matrix \(\Gamma\) is an admissible covariance when it is antisymmetric and does not increase Euclidean length:

\[
\Gamma^T=-\Gamma, \qquad 1-\Gamma^T\Gamma\succeq 0.
\]

The second condition is ordinary positive semidefiniteness of a real symmetric matrix. It is equivalent to \(\lVert\Gamma v\rVert\le\lVert v\rVert\) for every real \(v\), and, for an antisymmetric \(\Gamma\), to the Hermitian condition \(1+i\Gamma\succeq 0\). The empty matrix, \(n=0\), is allowed and satisfies both conditions.

A covariance is pure when \(\Gamma^T=-\Gamma\) and \(\Gamma^2=-1\). A pure covariance is admissible, orthogonal, and an isometry: \(\Gamma^T\Gamma=1\) and \(\lVert\Gamma v\rVert=\lVert v\rVert\). Over \(\mathbb{C}\) it is diagonalizable with eigenvalues \(\pm i\), each of multiplicity \(n\). In the notes, \(\Gamma^2=-1\) is the matrix form of purity for a Gaussian state. The citation they record for that characterization is Bravyi, *Lagrangian representation for fermionic linear optics*, Quantum Information and Computation **5**, 216 (2005), arXiv:quant-ph/0404180, Section 2. The proof that a pure Gaussian state has this covariance, and the converse, is in the next paper.

The standard covariance

\[
\Omega_n=\begin{pmatrix}0&1_n\\-1_n&0\end{pmatrix}
\]

is pure. On Fock space, \(\Omega_n\) is the covariance of the fully occupied occupation state and \(-\Omega_n\) is the covariance of the vacuum. That identification is a state fact; this paper only needs \(\Omega_n\) as the model pure matrix.

## The operations that preserve it

Four operations build the chain covariances. Three of them are stated here. The fourth is contraction against a bond.

An orthogonal change of basis preserves both properties. If \(OO^T=1\), then \(O\Gamma O^T\) is admissible whenever \(\Gamma\) is, and pure whenever \(\Gamma\) is. This is the matrix shadow of a unitary that sends each Majorana operator to a real linear combination of Majorana operators. The implementing unitary, and the rule \(\Gamma(U\rho U^*)=O^T\Gamma(\rho)O\), are in the next paper.

Discarding modes preserves admissibility and need not preserve purity. Choose \(m\) distinct modes and keep both Majorana coordinates of each. The resulting \(2m\times 2m\) principal submatrix of an admissible \(\Gamma\) is admissible. The empty selection is included. Purity can fail: the reduced covariance of an entangled pure state need not be pure.

Independent preparation is the direct sum. Place \(\Gamma_1\) on the first block of modes and \(\Gamma_2\) on the second, with zero cross entries in the \((x,y)\) ordering of the composite system. The sum is admissible if and only if both summands are, and pure if and only if both are.

## Contraction against a bond

Contraction removes a set of labels after tying them to a pair covariance. Split the index set into retained labels \(R\) and eliminated labels \(E\), and write

\[
\Gamma=\begin{pmatrix}A&B\\C&D\end{pmatrix}
\]

with \(D\) the block on \(E\). Let \(\Gamma_p\) be a matrix on \(E\). When \(1-D\Gamma_p\) is invertible, the contraction is the Schur complement

\[
\Gamma\star\Gamma_p=A+B\,\Gamma_p\,(1-D\Gamma_p)^{-1}C,
\]

a matrix on \(R\). If one imposes the linear relation \(w=\Gamma_p v\) on the eliminated coordinates of \(\Gamma\), the retained output is \((\Gamma\star\Gamma_p)\) applied to the retained input.

Antisymmetry passes to the contraction when both inputs are antisymmetric. Admissibility passes when both inputs are admissible and the inverse exists: both maps are norm-nonincreasing, and the identity that matches input length to output length leaves the retained output no longer than the retained input. Admissibility does not imply invertibility. A pure block \(D\) contracted against \(\Gamma_p=-D\) gives \(1-D\Gamma_p=0\).

When the pair covariance is itself pure, invertibility of \(1-D\Gamma_p\) is invertibility of \(D+\Gamma_p\), and the formula becomes \(A+B(D+\Gamma_p)^{-1}B^T\).

The bond is the pure pair used on a chain. Let \(L\) and \(L'\) be two sets of modes matched by a bijection, ordered as \((x_L,x_{L'},y_L,y_{L'})\). The bond covariance is

\[
\beta=\begin{pmatrix}J&0\\0&-J\end{pmatrix},\qquad
J=\begin{pmatrix}0&1_L\\-1_L&0\end{pmatrix},
\]

so \(\beta_{x_a,x_{a'}}=+1\), \(\beta_{y_a,y_{a'}}=-1\), and every other entry is zero. Then \(\beta^T=-\beta\) and \(\beta^2=-1\), so the bond is pure. The sign is fixed by a teleportation identity: take two copies of \(\beta\), retain the outer pair of mode sets, and contract the middle pair against a third bond. The contraction is again \(\beta\), with the same sign and the same roles for \(x\) and \(y\). Reversing the orientation replaces \(\beta\) by \(-\beta\).

The notes treat this contraction as the covariance of the state obtained by projecting the eliminated modes onto the pair. They cite Bravyi, Section 4 of the 2005 paper above, and Kraus, Schuch, Verstraete, and Cirac, *Fermionic projected entangled pair states*, Physical Review A **81**, 052338 (2010), doi:10.1103/PhysRevA.81.052338, arXiv:0904.4667, Section II. The Fock-space proof of that identification is the next paper. This paper claims only the matrix theorem: admissible inputs and an invertible \(1-D\Gamma_p\) produce an admissible contraction.

## Periodic chains

A periodic chain is a ring of \(N\) sites, each with \(M\) left virtual modes \(A_i\), \(M\) right virtual modes \(B_i\), and \(P\) physical modes \(C_i\). The numbers \(N,M,P\) are arbitrary nonnegative integers. The sites are \(\mathbb{Z}/N\).

The on-site covariances \(\Gamma_i\) are matrices on the six blocks of labels of one site, or on fewer blocks when \(M\) or \(P\) vanishes. The input matrix stacks them site by site and reorders rows and columns so that the physical labels are retained and the virtual labels are grouped as the pairs \((A_i,B_{i-1})\) that the bonds join. The bond matrix \(\beta_N\) on those virtual labels is one copy of \(\beta\) on each pair, with \((\beta_N)_{x_{A_i},x_{B_{i-1}}}=1\) and \((\beta_N)_{y_{A_i},y_{B_{i-1}}}=-1\). When \(1-D\beta_N\) is invertible, \(D\) being the virtual block of the input, the covariance of the chain is the single contraction

\[
\Gamma_N(\Gamma_\bullet)=\Gamma_{\mathrm{in}}\star\beta_N.
\]

If every on-site covariance is admissible, the input is admissible, the bond is pure, and the chain covariance is admissible. For \(N=1\) the bond joins the right virtual modes of the single site to its left virtual modes.

One three-site example is computed in closed form in the notes and is not reprinted here. Take \(N=3\) and \(M=P=1\). The on-site seed is the direct sum of a bond on the virtual pair and \(-\Omega_1\) on the physical mode, rotated in one plane by the orthogonal entries \(3/5\) and \(4/5\). The rotated matrix is pure. The chain built from that matrix at every site is an explicit admissible covariance on the three physical modes. An exact rational check of that example lives in the claim ledger as a finite check of Tjoa’s script. It is not a new theorem of this condensation.

## Homogeneous chains in momentum space

When every site carries the same on-site covariance \(\Gamma\), the chain commutes with the shift of sites, provided \(1-D\beta_N\) is invertible. The discrete Fourier transform over the \(N\) sites then splits \(\Gamma_N\) into \(N\) blocks of size \(2P\times 2P\), one per momentum \(k\in\mathbb{Z}/N\).

The character is \(\chi_k(i)=e^{-2\pi i\,ki/N}\), with \(\omega_k=\chi_k(1)\). Twisting multiplies the right-virtual labels by \(\omega_k\) and leaves the other labels alone, which replaces the spatial shift of those modes by a phase. The momentum-space covariance \(\Sigma(k)\) is the contraction, now over \(\mathbb{C}\), of that twisted on-site matrix against the bond of a single site. The Fourier transform of \(\Gamma_N\) is diagonal, with diagonal block \(\Sigma(k)\), and the inverse transform rebuilds every entry of \(\Gamma_N\) as the average of \(\Sigma(k)\) against the characters. The determinant of \(1-D\beta_N\) is the product over \(k\) of the one-site determinants, so the chain inverse exists only when every momentum block’s inverse exists.

Antisymmetry of \(\Gamma\) passes to every \(\Sigma(k)\), in the form \(\Sigma(k)^*=-\Sigma(k)\). Admissibility passes as well: \(\lVert\Sigma(k)z\rVert\le\lVert z\rVert\) for every complex \(z\) of length \(2P\). The notes record the conjugation rule \(\Sigma(-k)=\overline{\Sigma(k)}\) when the one-site inverse exists. They make no claim about translation invariance in the singular case. The chain is shift-symmetric by construction; the Fourier proof used here assumes the inverse.

Nothing in this paper is a state, a Hamiltonian, a spectrum, or a device. The two matrix conditions are what a density operator imposes on its covariance. The next paper shows that every admissible matrix arises in that way, and then specializes the chain to Gaussian states, the Kitaev chain, and a cut rank bound.
