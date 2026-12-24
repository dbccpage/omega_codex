# A short-time kernel with a unique classical path

Draft companion to the 0.3 manuscript, for independent mathematical review. The two propositions below address the real point-source prescription and a fixed-energy change of coordinates, respectively.

## A bounded test of the complete real branch sum

**Claim.** On the line, let the Hamiltonian be kinetic energy plus the real scalar potential
\[
 V(x)=V_0\frac{u^4}{(1+u^2)^2},\qquad u=x/L,\qquad V_0,L,m,\hbar>0.
\]
For every sufficiently small positive time and every pair of endpoints there is exactly one real Newton trajectory. With a flat launch-momentum weight, endpoint action, and the usual nonzero constant kernel prefactor, the sum over all these trajectories fails the interior Schrödinger equation. At source and arrival zero its undoubled residual divided by the candidate wave is exactly
\[
 \frac{3 V_0\hbar^2}{10 L^4m^2}t^2.
\]

**Holds on.** The configuration space is the full real line, the source is a position, and the endpoint map is indexed by all real initial momenta. The amplitude is the positive square root of the pushforward momentum density, up to a nonzero constant phase and normalization. The density of the flat measure need only be constant near the tested momentum for the central calculation. For the distributional conclusion take smooth nonzero source normalization, for example the usual free normalization. There are no walls or path constraints.

**Proof of uniqueness.** The dimensionless potential shape has derivatives
\[
 F'(u)=4u^3/(1+u^2)^3,\qquad
 F''(u)=12u^2(1-u^2)/(1+u^2)^4.
\]
Since \(|1-u^2|\le1+u^2\) and \(4u^2\le(1+u^2)^2\), we have \(M=3V_0/L^2\ge\sup |V''|\). The force is globally Lipschitz. Fix any source and momentum and write \(J=\partial_p X\). Its integral equation is
\[
 J(t)=t/m-\frac1m\int_0^t(t-s)V''(X(s))J(s)\,ds.
\]
Set \(A_t=\sup_{s\le t,\ s\ge0}|J(s)|\) and \(\eta=Mt^2/m\). Then \(A_t\le t/m+\eta A_t/2\). For \(\eta\le1/2\) this gives
\[
 |J(t)-t/m|\le (t/m)\,\eta/(2-\eta)\le t/(3m).
\]
The bound is uniform in source and momentum. For each fixed source, the endpoint map has derivative at least \(2t/(3m)>0\) everywhere. Integrating this lower bound in momentum gives both strict increase and limits of opposite infinite sign at the two ends. The map is onto and has a smooth inverse. This step excludes returning high-momentum paths for the specified boundary-value problem. Local regularity at the central ray alone would leave that possibility open.

**Proof of the residual.** The trajectory with source and momentum zero stays at zero. There \(V''=V'''=0\) and \(d=V^{(4)}=24V_0/L^4\). On this ray the variational equations (6) give
\[
 J=t/m,\quad W=X_{pp}=0,\quad Z=X_{ppp}=-d\,t^5/(20m^4).
\]
For the transported amplitude, (5) now gives \(a_{xx}/a=-Z/(2J^3)=d\,t^2/(40m)\). Multiplying by \(\hbar^2/(2m)\) proves the displayed value. These integrations are exact at the equilibrium. The global uniqueness estimate supplies the time window for identifying this branch with the entire real branch sum.

**Consequence and countermodel.** On any open positive-time subinterval within that window the candidate kernel and its PDE residual are smooth near the central endpoints. After multiplying by a constant phase, the real part of the residual has one strict sign on a small product neighbourhood in source, arrival and time. Pair it with nonnegative smooth compactly supported test functions in each variable whose supports lie there. The pairing is nonzero. Thus the candidate fails even the distributional kernel equation, and for some smooth compactly supported initial state the proposed integral fails the evolution equation. The bounded smooth real potential admits the usual self-adjoint Schrödinger Hamiltonian on \(H^2(\mathbb R)\). Equality with its propagator would force that interior equation. This argument uses no delta-limit interchange or Hilbert norm assertion about a point-source column.

**Scope of the inference.** A different amplitude, a sum over extra complex branches, or a stationary transformation changes the candidate being tested. An extension invoking any of those ingredients must specify its measure, phases, branch selection and reconstruction map. The original quartic on the full line has unbounded Hessian. The global uniqueness bound above applies to the bounded replacement.

## A positive fixed-energy calculation

**Claim.** In two real dimensions write \(z=w^2\), so \((x,y)=(u^2-v^2,2uv)\). For a smooth test function away from zero, \(\chi(w)=f(w^2)\) satisfies
\[
 \Delta_w\chi=4|w|^2(\Delta_z f)(w^2).
\]
The coordinate components are harmonic. The two Jacobian rows are orthogonal and each has squared length \(4|w|^2\). Apply the second-order chain rule. The same Jacobian determinant gives \(d^2z=4|w|^2d^2w\) locally.

**Application.** For the planar stationary Coulomb expression \((-\hbar^2\Delta_z/(2m)-\kappa/|z|)f=Ef\), multiplication after pullback gives
\[
 \left[-\frac{\hbar^2}{2m}\Delta_w-4E|w|^2\right]\chi=4\kappa\chi.
\]
For \(E<0\) this has an oscillator potential. Single-valued physical waves pull back to even functions of \(w\). On the full covering plane their physical squared norm is \(\tfrac12\int 4|w|^2|\chi(w)|^2d^2w\). The factor one-half removes double counting.

**Terms still owed.** Start on compactly supported smooth test functions off the origin. Extending this identity to physical operators requires the chosen domain at the collision, boundary behaviour at infinity, the weighted space and even sector, normalization of the Green function source, and the inverse map. Recovering physical-time evolution also needs sufficient spectral data and its measure. The planar calculation is a benchmark for the fixed-energy logic of the authors' reply, distinct from their three-dimensional hydrogen construction. Its singularity and two-to-one cover provide concrete tests for a proposed full proof.

## Evidence

The Rust test target `point_source_review` differentiates the rational potential in the exact polynomial engine, checks the fourth derivative, and tests the square-map Laplacian on a nonlinear polynomial. The Lean module `PhaseKernels.PointSourceCurvature` proves the denominator-cleared coefficient identities over the rationals and the Hessian contraction for the square map. The real ODE, global inverse, and distributional conclusions above have written proofs. These are distinct evidence entries.
