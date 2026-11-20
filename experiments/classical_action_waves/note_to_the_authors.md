# Note to the authors of "On computing quantum waves exactly from classical action"

Draft for the author's review. Not sent.

To: Winfried Lohmiller and Jean-Jacques Slotine

Re: Proc. R. Soc. A 482: 20250413 (2026), Lemma 3.1 and Theorem 3.2

Dear Dr Lohmiller and Professor Slotine,

I have checked the nonrelativistic branch construction and would like to clarify the scope of Lemma 3.1. Your September reply distinguishes a distributional kernel from a wave obtained by integrating kernels against initial data, and acknowledges the harmonicity assumption. I accept that distinction. I do not claim that Theorem 3.2 is false. I have also read your October paper on nonlinear potentials (arXiv:2609.14480, version 2). Its abstract states that the earlier method requires the propagated square-root density to be harmonic along each path. That is the criterion derived below, so on this point we agree; my remaining concern is the printed lemma.

For constant $m,\hbar>0$, no vector potential, real $\varphi,V$ and a smooth positive density, write $a=\sqrt\rho$, $E=e^{i\varphi/\hbar}$ and

$$H=\partial_t\varphi+\frac{|\nabla\varphi|^2}{2m}+V,\quad
C=\partial_t\rho+\nabla\cdot(\rho\nabla\varphi/m),\quad
S[\psi]=i\hbar\partial_t\psi+\frac{\hbar^2}{2m}\Delta\psi-V\psi.$$

Product and chain rules give

$$aS[aE]=E\left(\frac{i\hbar}{2}C-a^2H+\frac{\hbar^2}{2m}a\Delta a\right).$$

**Derived, conditional algebra:** a proof checker verifies the corresponding identity in one and three dimensions over a commutative ring with derivations, supplied inverse elements and a supplied phase derivative rule. The real-function interpretation uses the stated analytic assumptions; it is not constructed by that proof. With $H=C=0$, a branch is exact if and only if $\Delta a=0$.

My concern about the printed statement is the following normalised single-branch example. Fix initial momentum $p_0=0$, let $V=0$, and let initial positions have density

$$\rho_0(x)=\frac{e^{-x^2/(2\sigma^2)}}{\sqrt{2\pi}\sigma},\qquad \sigma>0.$$

The paths are $x(t)=x_0$, the action is zero, and your density path integral leaves $\rho=\rho_0$. Thus both classical equations hold, whereas the constructed static wave satisfies

$$S[\psi]=\frac{\hbar^2}{8m\sigma^4}(x^2-2\sigma^2)\psi.$$

This is not identically zero: at $x=0$ it is $-\hbar^2\psi(0)/(4m\sigma^2)\ne0$. Normalisation, both classical equations, the path-density formula and the residual are **Witnessed** by exact symbolic computation.

The example has a smooth Hamiltonian, fixed initial momentum, a smooth classical extremal action, no active constraint or branch point, a density of integral 1 and a smooth wave. It therefore contradicts the broad initial-density reading of Lemma 3.1 as printed. It is not a point-source kernel and does not contradict the later kernel restriction. In particular, an exact free propagator acting on these initial data gives a spreading packet.

I would appreciate five clarifications:

1. Is a corrected statement of the printed Lemma 3.1 planned, and what is it, including the admissible initial density or distributional data?
2. For which stated class of potentials is harmonic amplitude of the classical kernel proved in the original variables?
3. Which precise fixed-energy operator-equivalence theorem, with its measure and domain hypotheses, supports the Duru–Kleinert step used in your construction?
4. Which propagator theorem establishes Theorem 3.2 for the proposed kernels, including its initial and boundary hypotheses?
5. In the October paper, write $\psi=e^{iW/\hbar}$ and $K[W]=\partial_tW+\nabla W\cdot\nabla W/(2m)+V-(i\hbar/2m)\Delta W$. Here $\nabla W\cdot\nabla W=\sum_j(\partial_jW)^2$ is the complex bilinear square of your transpose form; no conjugation is taken. As you note, a smooth $W$ satisfies $K[W]=0$ exactly when $\psi$ solves the Schrödinger equation. For $W=\varphi-i\hbar\ln a$ with real $\varphi$ and $a>0$ I find $K[W]=(H+Q)-i\hbar C/(2a^2)$, where $Q=-\hbar^2\Delta a/(2ma)$ (**Witnessed** by exact symbolic computation, constant mass, no vector potential). Is the statement that the Bohm term is always zero a statement about this bookkeeping, in which the term is carried by the imaginary part of the action, or a further claim?

Question 3 concerns the stationary mapping described in your reply, not a substitution of position-dependent time into a time-dependent amplitude. A general exact stationary eigenfunction need not have harmonic amplitude: the oscillator ground state has $H+Q=0$ with both $H$ and $Q$ nonzero. Your kernel expansion for the oscillator is also distinct from importing an eigenfunction as initial data.

I have not checked the complete relativistic or hydrogen derivations, continuous superposition, behavior at zeros of the amplitude, or the eigenvalue procedure and worked examples of the October paper. The proofs, exact computations, source references and reproduction instructions are available on request.

With respect,

Jeremy Carroll