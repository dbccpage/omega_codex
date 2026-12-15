# 2. Fock space and Gaussian states

This is the second paper of a series of three. The previous paper is [Covariance matrices](01_covariance_matrices.md). The next is [Finite diagnostics](03_finite_diagnostics.md).

The series is a modified condensation of Erickson Tjoa’s FermionicLean lecture notes, Apache-2.0, copyright 2026 Erickson Tjoa. Tjoa is not a coauthor of this condensation, and he did not approve the condensation. The `LICENSE` and `NOTICE` beside the series apply to this text. Proofs are not reproduced. The matrix conditions used below are the previous paper.

The source sections are the notes on Fock space, examples, quadratic Hamiltonians, thermal states, Wick’s rule, the partial trace and the Gaussian fMPS, purity and the Kitaev ground state, and the entanglement rank of a cut.

## Majorana operators on Fock space and the CAR

Fock space \(\mathcal{F}_n\) is the Hilbert space with orthonormal basis \(\lvert s\rangle\), where \(s\in\{0,1\}^n\) is an occupation configuration. Its dimension is \(2^n\). On mode \(j\), write \(X_j\) and \(Z_j\) for the Pauli matrices in that factor, and write \(Z_{<j}\) for the Jordan–Wigner string \(Z_1\cdots Z_{j-1}\). The Majorana operators are

\[
c_{x_j}=Z_{<j}X_j, \qquad c_{y_j}=i\,Z_{<j}X_j Z_j.
\]

They are Hermitian. They satisfy the CAR, the canonical anticommutation relations

\[
c_\alpha c_\beta+c_\beta c_\alpha=2\delta_{\alpha\beta}\,1.
\]

The notes cite Bravyi and Kitaev, *Fermionic quantum computation*, Annals of Physics **298**, 210 (2002), doi:10.1006/aphy.2002.6254, arXiv:quant-ph/0003137, for this relation, together with Bravyi’s 2005 Lagrangian-representation paper. The annihilation operator of mode \(j\) is \(a_j=\tfrac12(c_{x_j}+i c_{y_j})\), and \(i\,c_{x_j}c_{y_j}=2a_j^*a_j-1\).

A density operator is a positive semidefinite operator of trace one. Its Majorana covariance is

\[
\Gamma(\rho)_{\alpha\beta}=\operatorname{Re}\Bigl(\frac{i}{2}\operatorname{Tr}\bigl(\rho[c_\alpha,c_\beta]\bigr)\Bigr).
\]

For a Hermitian \(\rho\) the matrix inside the real part is already real, \(\Gamma(\rho)\) is antisymmetric, and the diagonal vanishes. For \(\alpha\neq\beta\) the same entry is \(\operatorname{Re}(i\operatorname{Tr}(\rho\,c_\alpha c_\beta))\). Every density operator has an admissible covariance. The Hermitian form \(z^*(1+i\Gamma)z\) equals \(\operatorname{Tr}(\rho A^*A)\) for \(A=\sum_\alpha\overline{z_\alpha}\,c_\alpha\), which is nonnegative. The converse, that every admissible matrix is some state’s covariance, is the realization theorem below.

Occupation states \(\rho_s=\lvert s\rangle\langle s\rvert\) are product states with a definite occupation in each mode. Their covariance is block off-diagonal. With occupation signs \(\nu(s_j)=2s_j-1\), one has \(\Gamma(\rho_s)_{x_j y_j}=\nu(s_j)\) and \(\Gamma(\rho_s)_{y_j x_j}=-\nu(s_j)\), and every cross-mode entry vanishes. The vacuum, every mode empty, fixes the sign convention: \(\Gamma(\rho_{\mathrm{vac}})=-\Omega_n\). Equivalently, \(\Gamma_{x_j y_j}(\rho)=\operatorname{Tr}(\rho(2a_j^*a_j-1))\) is twice the occupation of mode \(j\), minus one. Every occupation covariance is pure.

The bond \(\beta\) of the previous paper is the covariance of a pure state of two modes, \((\lvert 00\rangle+i\lvert 11\rangle)/\sqrt{2}\). The phase \(i\) is what pairs \(x\) with \(x\) and \(y\) with \(y\). The real superposition \(\lvert 00\rangle+\lvert 11\rangle\) would instead correlate \(x\) of one mode with \(y\) of the other.

## Examples, hopping gates, and congruence

With no virtual modes, a chain is the direct sum of its on-site covariances. An occupation state is that chain: one \(2\times 2\) block \(\pm\Omega_1\) per mode, with the vacuum sign on every empty mode.

A hopping gate is a Gaussian unitary on two Majorana labels. If a unitary \(U\) implements a real orthogonal matrix \(O\), in the sense \(U c_j U^*=\sum_k O_{jk} c_k\), the covariance transforms by congruence,

\[
\Gamma(U\rho U^*)=O^T\Gamma(\rho)O.
\]

Admissibility and purity survive, as the previous paper’s orthogonal-congruence theorem already says at the matrix level. One hopping gate applied to an occupation state therefore has an explicitly computable covariance. The notes record that example; it is not needed below except as the mechanism that implements rotations.

The Kitaev on-site covariance uses one virtual mode on each side and one physical mode. Its only nonzero entries pair \(x_C\) with \(x_A\) and \(y_C\) with \(x_B\), each with product of signs \(-1\). It is admissible and not pure: \(1-\Gamma_K^T\Gamma_K\) is the projector onto the two unused virtual labels \((y_A,y_B)\). For every \(N\ge 1\), the periodic chain of this matrix is defined, \(\det(1-D\beta_N)=1\), and the chain covariance \(K_N\) is pure and translation invariant. In momentum space,

\[
\Sigma(k)=\begin{pmatrix}0&-\omega_k\\ \overline{\omega_k}&0\end{pmatrix}
\]

on the two physical labels. A pure completion of \(\Gamma_K\), which fills in the missing virtual pair, defines the chain only for odd \(N\), and then gives the same \(K_N\). The non-pure \(\Gamma_K\) is the choice that works for every length. The nonzero entries of \(K_N\) pair \(y_i\) with \(x_{i+1}\).

## Quadratic Hamiltonians, ground states, and thermal states

For a real antisymmetric matrix \(h\) on the Majorana labels, the quadratic Hamiltonian is

\[
H_h=\frac{i}{4}\sum_{a,b}h_{ab}\,c_a c_b.
\]

It is Hermitian. The energy of a Hermitian state is the pairing \(\operatorname{Tr}(\rho H_h)=\tfrac14\sum_{ab}h_{ab}\Gamma(\rho)_{ab}\). If \(U\) implements an orthogonal \(O\), then \(U H_h U^*=H_{O^T h O}\).

Every real antisymmetric matrix has a normal form \(h=O\,\mathrm{D}(\varepsilon)\,O^T\) with \(OO^T=1\), \(\det O=1\), and \(\mathrm{D}(\varepsilon)\) the block-diagonal matrix whose \(j\)-th \(2\times 2\) block is \(\varepsilon_j\) times the one-mode standard block. The rotation group is generated by plane rotations, and every such rotation is implemented by a Gaussian unitary. In that canonical form the Hamiltonian is diagonal in the occupation basis. The ground configuration occupies mode \(j\) or not according to the sign of \(\varepsilon_j\), and the ground energy of the canonical form is \(-\tfrac12\sum_j\lvert\varepsilon_j\rvert\).

Realization follows. If \(\Gamma\) is admissible, write \(\Gamma=O\,\mathrm{D}(\varepsilon)\,O^T\) with \(\lvert\varepsilon_j\rvert\le 1\). The product mixture with those Bernoulli parameters, rotated by a unitary that implements \(O\), is a density operator with covariance \(\Gamma\). If \(\Gamma\) is pure then \(\lvert\varepsilon_j\rvert=1\) and the state is a pure rotated occupation state. Combined with the admissibility theorem, the covariances of density operators on \(n\) modes are exactly the admissible \(2n\times 2n\) matrices, and every pure covariance is the covariance of a pure state.

The ground state of \(H_h\) is that construction applied to the signs of the normal-form eigenvalues. The minimum of \(\operatorname{Tr}(\rho H_h)\) over density operators exists, equals \(-\tfrac12\sum_j\lvert\varepsilon_j\rvert\), and is attained by a pure state whose covariance is pure. If no \(\varepsilon_j\) vanishes, the minimizer is unique, and the same matrix is the unique admissible covariance minimizing the energy pairing. In that nondegenerate case the ground covariance is \(i\,\operatorname{sgn}(ih)\) in the sign convention of the covariance used here.

A pure covariance determines the state: two density operators with the same pure covariance are equal. A covariance that is not pure does not. On one mode, every \(\rho=\tfrac12(1+t X)\) with \(\lvert t\rvert\le 1\) has covariance \(0\).

Thermal states are the Gibbs states of a rescaled Hamiltonian. For real inverse temperature \(\tau\),

\[
\rho_{\tau h}=\frac{e^{-\tau H_h}}{\operatorname{Tr} e^{-\tau H_h}}.
\]

If \(h=O\,\mathrm{D}(\varepsilon)\,O^T\), the thermal covariance is \(O\,\mathrm{D}(-\tanh(\tau\varepsilon/2))\,O^T\), and the energy is \(-\tfrac12\sum_j\varepsilon_j\tanh(\tau\varepsilon_j/2)\). The partition function is positive. For finite \(\tau\) the thermal covariance is strictly admissible: \(1-\Gamma^T\Gamma\) is positive definite. At \(\tau=0\), or at \(h=0\), the state is \(2^{-n}\) times the identity and the covariance is \(0\). As \(\tau\to\infty\), if no \(\varepsilon_j\) vanishes, the thermal covariance tends entrywise to the ground covariance and the energy tends to the ground energy. For a canonical form with every \(\varepsilon_j>0\), that limit is the vacuum covariance \(-\Omega_n\).

Unitary evolution \(e^{-it H_h}\) implements the rotation \(e^{-th}\) of the Majorana operators: each plane of the normal form rotates at a speed set by \(\varepsilon_j\). The Gibbs family is stationary under that evolution. The thermal state at inverse temperature \(\tau\) is the Gibbs state of \(\tau h\), so the same formulas cover both.

## Wick’s rule and determination of a Gaussian state by its covariance

The two-point matrix of a state is \(\mathrm{G}(\rho)=1-i\Gamma(\rho)\), so \(\operatorname{Tr}(\rho\,c_a c_b)=\mathrm{G}(\rho)_{ab}\). Wick’s rule builds a higher moment from these pairings. For vectors \(v_1,\ldots,v_m\) the Wick expansion pairs \(v_1\) with each later vector, multiplies by the two-point contraction, and recurses on the remaining vectors with the sign of the position. The empty expansion is \(1\). Odd orders vanish. Even orders are the Pfaffian of the antisymmetric matrix of two-point contractions. A density operator is Gaussian when every moment \(\operatorname{Tr}(\rho\,(v_1\cdot c)\cdots(v_m\cdot c))\) equals the Wick expansion of its own two-point matrix.

The rule at orders \(0\) and \(2\) holds for every density operator. Higher orders are a genuine condition. On one mode, \(\tfrac12(1+c_{x_1})\) is a density operator whose first moment does not vanish. On two modes, \(\tfrac14(1+c_{x_1}c_{y_1}c_{x_2}c_{y_2})\) has covariance \(0\) and fourth moment \(1\), while the Wick expansion of the identity two-point matrix on those four labels is \(0\).

The rotated product mixtures are Gaussian, and with them the pure rotated occupation states, the Gibbs states, and the thermal states. A Gaussian unitary transports the rule: it acts on the vectors by the orthogonal matrix it implements.

Majorana monomials, the ordered products of distinct Majorana operators, form a basis of all operators on \(\mathcal{F}_n\). The moments against that basis determine the state. Therefore a Gaussian state is determined by its covariance. Every Gaussian state is a rotated product mixture, and the Gibbs state with a given covariance is unique.

## Partial trace, contraction of states, and the Gaussian fMPS

Split the modes into a retained set and an eliminated set, with the retained modes written first. The partial trace onto an initial or final block of modes, in that ordering, sends a Gaussian state to a Gaussian state, and the covariance of the marginal is the corresponding principal submatrix. The notes prove this for the first modes and for the last modes. They do not prove it for an arbitrary subset.

Contraction of states is the normalization of \(\rho\) against a state \(\sigma\) on the eliminated modes: one multiplies, takes the partial trace over the eliminated factor after the pair projection, and divides by the overlap factor \(\mathcal{N}(\rho,\sigma)\). When \(\rho\) and \(\sigma\) are Gaussian, \(\sigma\) has covariance \(\beta\), and \(1-D\beta\) is invertible, that factor is positive and the contracted state is the Gaussian state whose covariance is the matrix contraction \(\Gamma\star\beta\). The Gaussian fMPS of a periodic chain is this operation applied to the input state and the bond state. The input state is the Gaussian state with covariance equal to the input matrix of the previous paper. The bond state is the Gaussian state with covariance \(\beta_N\). Both exist and are unique. When the chain inverse exists, the fMPS is the Gaussian state on the physical modes with covariance \(\Gamma_N\).

The notes expect the closed form \(\mathcal{N}(\rho,\sigma)=2^{-m}\sqrt{\det(1-D\beta)}\), with the positive square root. For no retained modes this is Bravyi’s overlap of two Gaussian states. They verify it numerically for every pair of mode counts with \(n+m\le 4\), and they do not prove it. The expectation remains a conjecture. The numerical check is not a Lean proof of that square root. The notes also do not prove that a tensor product of even Gaussian states, after the Jordan–Wigner reordering of the chain, is the input state. The fMPS is defined from the Gaussian state that has the input covariance, which the determination theorem already fixes.

## Gaussian fMPS purity and the Kitaev-chain ground state

An idempotent Gaussian state has a pure covariance, and a pure covariance determines a pure Gaussian state. Contracting a pure Gaussian state against a pure bond, when the inverse exists, yields a pure state. The same holds at the matrix level: the contraction of two pure covariances is pure. Therefore, if every on-site covariance is pure and \(1-D\beta_N\) is invertible, the Gaussian fMPS is pure and \(\Gamma_N\) is a pure covariance.

For any pure covariance \(\Gamma\) on \(n\) modes, the ground energy of \(H_{-\Gamma}\) is \(-n/2\). Every density operator of that energy equals the Gaussian state with covariance \(\Gamma\). Every state orthogonal to that ground state has energy at least \(-n/2+1\), and the bound is attained by flipping one mode of the ground configuration. The gap is \(1\), independent of \(n\) and of which pure \(\Gamma\) was chosen. The ground covariance of \(H_{+\Gamma}\) is \(-\Gamma\).

The Kitaev Hamiltonian is \(H_{-K_N}\) on \(\mathcal{F}_N\). Explicitly,

\[
H_{-K_N}=\frac{i}{2}\sum_{i\in\mathbb{Z}/N}c_{x_{i+1}}c_{y_i}.
\]

The Gaussian fMPS built from \(\Gamma_K\) at every site is well defined and pure, its covariance is \(K_N\), and its energy \(-N/2\) is the ground energy. Every density operator of that energy equals this state. The gap of \(H_{-K_N}\) is \(1\), independent of \(N\). In Kitaev’s normalization the same Hamiltonian at positive hopping differs by a gauge: the unitary that is the product of the \(x\) Majoranas sends \(K_N\) to \(-K_N\) and matches the positive-\(t\) convention. The pairing of \(y_i\) with \(x_{i+1}\) is the same for both signs. The on-site matrix \(\Gamma_K\) is not pure, so the input state is mixed. Purity of the chain is produced by the contraction. This identification is a statement about the finite quadratic Hamiltonian on Fock space. It is not a device claim, and it is not the sealed comparator declaration of the same name.

## The cut entanglement-rank bound

Let \(S\) be a set of sites on the ring, and let \(b(S)\) be the number of bonds with exactly one end in \(S\). A block of consecutive sites, neither empty nor the whole ring, cuts two bonds. The cross block of \(\Gamma_N\) between the physical labels of \(S\) and the physical labels of the complement has rank at most \(2Mb(S)\). The input matrix has no entries between different sites, so the only virtual entries that connect \(S\) to its complement are the cut bonds, and each cut bond contributes at most \(2M\) independent rows.

If in addition \(\Gamma_N\) is pure, the block covariance \(\Gamma_S\) is admissible and \(1+\Gamma_S^2\) equals the product of the cross block with its transpose. In a normal form \(\Gamma_S=O\,\mathrm{D}(\lambda)\,O^T\) with \(\lvert\lambda_j\rvert\le 1\), the number of modes with \(\lvert\lambda_j\rvert<1\) is half the rank of \(1+\Gamma_S^2\), hence at most \(Mb(S)\). Those are the entangled modes of the cut. A bond of \(M\) virtual modes lets at most \(M\) modes be entangled across it. This is the cut entanglement-rank bound.

The name is justified when the reduced state of \(S\) is Gaussian: a mode with \(\lvert\lambda_j\rvert=1\) is pure and splits off the pure state of the chain, and a mode with \(\lvert\lambda_j\rvert<1\) is mixed, hence entangled with the complement. The notes prove the marginal theorem only for an initial or final block of modes, so this reading is not claimed for a general cut. Each entangled mode can contribute a factor of at most \(2\) to a Schmidt rank, which suggests the Schmidt rank is at most \(2^{Mb(S)}\), the usual bond-dimension bound for a matrix-product state of bond dimension \(2^M\). That Schmidt bound is not proved in the notes.

For the Kitaev chain, \(M=P=1\) and \(\Gamma_N=K_N\). A block of \(k\) consecutive sites, \(1\le k\le N-1\), has exactly one entangled mode, with \(\lambda=0\). The \(k-1\) pairs inside the block are pure modes of the normal form, and the two boundary labels, paired with sites outside the block, form the single mixed mode. The chain does not attain the bound \(Mb(S)=2\). The notes state that this block-mode computation is not formalized, and that a sufficient condition recorded beside it was observed numerically and not proved. Both sentences stay at that status. They are not a device target.
