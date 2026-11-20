# Holonomy, quantization and the expanded action: PDF pages 76–85

This is a provisional dissection of PDF pages 76–85. The accompanying [claim ledger](holonomy_quantization_claims.md) presents 69 assessments, their exact source fragments, premises, repair costs and formalization status; the [structured record](holonomy_quantization_claims.json) preserves their machine-readable bindings. All 428 substantive extracted fragments on these pages are mapped; 20 further fragments are page numbers or running headers. That accounting does not establish semantic completeness. All ten pages were inspected visually. The original PDF and raw extraction are unchanged.

The decisive distinction is between a geometric construction and the physical theory assigned to it. A bundle, an operator and a selected representation do not by themselves supply a quantum state, dynamics, a four-dimensional reduction or an interacting partition function. Several passages on these pages cross those boundaries without defining the necessary maps. The counterexamples below identify particular failed steps; they do not settle every possible completion of the proposed theory.

## 1. The Higgs and torsion identifications still need typed maps

On p. 76, a scalar polynomial in field amplitudes is identified with a differential operator on forms through a standing-wave analogy. These have different domains and output types. A reduction map, effective action and approximation estimate would make this a mathematical proposal; the analogy alone does not. In particular, a Beltrami operator acting on coexact one-forms has no scalar-function eigenmode in that domain. If “scalar” instead means physical spin zero after reduction, the representation and reduction must be specified.

The conventional relation \(m_H^2=2\lambda v^2\) also shows what remains unpaid by the supplied unit \(v\): unless the dimensionless coefficient \(\lambda\) is computed independently, the mass is not predicted. A quartic potential is not a quadratic Taylor polynomial in its field amplitude. A claim about a quadratic mode operator could be made, but it would require another calculation.

The contact form does not automatically define the frame-connection torsion. The top contact form in dimension \(2n+1\) is \(\alpha\wedge(d\alpha)^n\); \(\alpha\wedge d\alpha\) is a volume form only when \(n=1\). Similarly, the displayed effective-torsion and effective-curvature formulas need a definition of each projection \(\Pi\), with its domain, tensor degree, transformation law and physical units. Nontrivial holonomy alone does not force the proposed local torsion term: flat connections can have nontrivial holonomy on suitable bases.

The chirality argument repeats a sign error already found on p. 73:

\[
(-\alpha)\wedge d(-\alpha)=\alpha\wedge d\alpha.
\]

Thus reversing \(\alpha\) does not reverse this three-form. Inverting a circle character changes its integer charge, but a fermionic charge-conjugation operation additionally requires an antilinear spinor map. Neither operation follows merely by renaming an orientation.

**Repair price:** define the field types, reduction maps and kinetic operators first; derive masses and couplings from the resulting action. Later spin and mass sections remain independent review obligations.

## 2. A Chern number is not the holonomy of every loop

Theorem 33 says that the horizontal lift of a closed base curve fails to close by an angle \(2\pi c_1=2\pi\). This confuses a curvature period on a two-cycle with a connection's loop holonomy. A phase of \(2\pi\) is the identity in \(U(1)\), so it does not itself describe failure to close.

There is a direct written witness using the local potential printed on p. 82. In a local trivialization, take

\[
\eta=d\psi+\cos^2\theta\,d\phi.
\]

For a loop at fixed \(\theta\), with \(\phi\) increasing from zero to \(2\pi\), horizontality gives \(d\psi=-\cos^2\theta\,d\phi\). Its endpoint phase is therefore

\[
\exp(-2\pi i\cos^2\theta).
\]

At \(\theta=\pi/4\) this is \(-1\), while latitudes approaching \(\pi/2\) have holonomy approaching the identity. The bundle's Chern class has not changed. Local gauge representatives may change the written angle by full periods; they do not remove this distinction between the resulting phases. The connection calculation is written, not yet formalized. The previously checked `GaugeChargePhaseDescent.same_circle_phase` supplies only the exact periodic-phase statement.

The Reeb vector is unique **given a contact form** and both defining equations \(\alpha(R)=1\), \(\iota_Rd\alpha=0\). It is not the unique transverse complement to \(\ker\alpha\): adding any horizontal vector field gives another transverse field. A uniqueness claim under a specified symmetry could be investigated, but the manuscript must state that additional condition and prove it.

A physical Hamiltonian generally changes relative phases and the ray of a state. A common scalar Hopf phase leaves that ray fixed. Identifying the latter with all temporal evolution therefore needs a separate dynamical construction. Wick rotation alone supplies neither a global identification of a periodic circle with noncompact physical time nor a thermodynamic arrow.

## 3. Forgetting global phase does not mix a pure state

Corollary 10 writes a partial trace over the fiber and claims a nonzero entropy lower bound from \(c_1\ne0\). A bundle fiber is not, by that fact alone, a Hilbert tensor factor. A partial trace requires the factorization or an equivalent algebraic subsystem, a state and the channel being applied.

For a normalized vector \(v\), define \(P_v=vv^\dagger\). For every unit-circle phase \(z\),

\[
P_{zv}=zv\,(zv)^\dagger=|z|^2vv^\dagger=P_v.
\]

Moreover \(P_v^\dagger=P_v\), \(P_v^2=P_v\) and \(\operatorname{tr}P_v=1\). Any finite probability mixture of these global phases has exactly the same matrix. The assignment from a unit vector to its rank-one projector descends through the Hopf quotient; a nontrivial phase bundle therefore does not force the projector to be mixed. Interpreting this normalized rank-one projector as a pure state gives zero von Neumann entropy. This last interpretation and the extension to continuous phase averaging are written bridges here.

`lean4/GaugePhaseInformationLoss.lean` checks the five matrix statements: circle-phase invariance, Hermitian symmetry, normalized idempotence, normalized trace and invariance of finite normalized weighted averages. The weights theorem is stronger than a probability-mixture statement in one limited respect: it requires their sum to be one, but not positivity. Its probability interpretation restricts to nonnegative weights. The receipt binds the checked source and lists `propext`, `Classical.choice` and `Quot.sound` as the only printed axioms. There is no formal Hopf-bundle, partial-trace or entropy theorem in this module.

This witness does not deny decoherence of an entangled subsystem. It shows why that mechanism must be supplied, rather than inferred from forgetting a common phase. A lower entropy bound would also need a quantitative theorem for the supplied states and channel. Monotone entropy growth needs a time evolution and its hypotheses; repeating a full global phase does not add an irrecoverable information unit to this projector.

**Repair price:** distinguish a gauge quotient from an environmental trace, specify the subsystem and state, prove any entropy bound, and separately establish conditions for monotonicity. The repository already has exact partial-trace code in `linear_algebra/tensor_proj.rs`; this review adds no duplicate implementation.

## 4. The proposed cosmological term has a degree defect

On p. 79 the argument invokes noncontractible cycles of the Hopf geometry. For \(n\ge1\), both \(S^{2n+1}\) and \(\mathbb{CP}^n\) are simply connected. A fiber circle need not be contractible **in that circle**, but it is contractible in the total sphere. Curvature can produce holonomy around contractible loops; such holonomy does not require a nontrivial fundamental group.

The expression \(\Lambda_{\mathrm{hol}}\sim\int_{S^1}F_{S^1}\) cannot be the asserted scalar when \(F\) is the ordinary curvature two-form. Pulling it back to a one-dimensional fiber gives zero. Fiber integration of a general two-form instead has degree one on the base; a basic curvature form has no vertical leg and integrates to zero along that fiber. Neither operation yields the proposed nonzero scalar cosmological constant.

**Repair price:** supply a dimensionally valid scalar functional and derive its stress tensor by variation. A holonomy invariant can be an input to such a model, but a displayed integral of the wrong degree is not that derivation.

## 5. The Verlinde data do not solve the displayed full action

The compact-Lie-group embedding step is conditionally sound: a faithful unitary representation can be enlarged by the inverse determinant to obtain a faithful special-unitary representation. It does not identify the resulting gauge theories or their partition functions. The tautological line bundle has first Chern class minus the conventional positive hyperplane generator; the opposite sign can be a convention. For higher-dimensional projective bases, an integer Chern number needs a specified two-cycle.

Disjoint fibers do not imply linking number one. Ordinary integer linking for a \(p\)-cycle and a \(q\)-cycle in an \(m\)-manifold requires \(p+q=m-1\), with the usual homological hypotheses. Two circles meet that dimension condition in three dimensions, not in every higher Hopf sphere. Even in three dimensions, disjoint circles can be unlinked.

Equation (40) is a twist phase. Calling it the Verlinde formula does not derive the fusion sum (42). The displayed \(SU(2)_k\) modular matrix and fusion sum are conditional imported structures with their own level and representation data. The exponents \(m_\alpha\) in (43), identified as Beltrami multiplicities, have not been derived from a path integral, a conformal-block construction or a specified three-manifold invariant.

The original Chern–Simons derivation distinguishes its action from the metric-dependent Yang–Mills term. It gives \(Z(\Sigma\times S^1)=\dim\mathcal H_\Sigma\), with the relevant gluing and framing conventions, and \(Z(S^3)=S_{00}\). The latter equation (4.38) was verified visually on PDF p. 39, printed p. 389. The manuscript's use of \(k+1\) as the three-sphere partition function confuses this with the count of integrable \(SU(2)_k\) labels, which gives the torus state count. See [Witten, *Quantum Field Theory and the Jones Polynomial*, equations (4.30), (4.38) and (4.39)](https://www.ias.edu/sites/default/files/sns/%5B115%5DCommMathPhys121-1989.pdf).

Using the matrix already printed in the manuscript,

\[
S_{00}=\sqrt{\frac2{k+2}}\sin\frac\pi{k+2}.
\]

At \(k=1\), this is \(1/\sqrt2\), whereas \(k+1=2\). A different partition-function normalization would have to be stated and justified; it would not establish that the full interacting action has been quantized by this formula.

Compactness does not make a field Hilbert space finite: even a compact circle has infinitely many linearly independent Fourier modes. Nor does compactness by itself quantize a Chern–Simons coefficient; the usual integer-level condition uses large-gauge invariance and a trace normalization. The manuscript's full action contains metric-dependent kinetic terms. It needs a reduction theorem before topological-theory formulas can be applied to that action.

Finally, the spectral theorem for a free or linear operator does not calculate every interacting correlator. An algebraic equation for torsion, even when valid, does not independently solve all other field equations. These are separate missing constructions, not three established proofs of exact solvability. The broad novelty claim about an unidentified geometric foundation also needs revision in light of the original geometric surgery construction.

## 6. The Standard Model correspondence remains conditional and has explicit mismatches

Theorem 35 collects earlier unproved identifications and future results into a claim of identical Standard Model terms and no free coefficients. Its dependencies are recorded as source citations, not endorsed proofs. “Axiom 1” is ambiguous in this section: the introductory electromagnetic assumption and the later unit-identification axiom have different content. Both occurrences retain separate identities in the inventory.

The claimed chirality projector \(1+\gamma_5\) lacks the factor \(1/2\) if \(\gamma_5^2=1\). A coefficient elsewhere could absorb that factor in a vertex, but the unnormalized matrix is not itself a projector. The p. 81 photon argument also upgrades a vanishing diagonal expectation to annihilation by \(V_T\); the former does not imply the latter without further hypotheses. A line bundle's vanishing second Chern class does not imply \(c_1^2=0\), nor does it constrain a separately introduced color connection's \(\operatorname{tr}(F\wedge F)\) to vanish.

The p. 82 expression \(A=\cos^2\theta\,d\phi\), if asserted as the full Abelian connection potential at every level, has curvature proportional to \(d\theta\wedge d\phi\), so \(F\wedge F=0\). It cannot represent the full canonical Hopf curvature on higher projective bases where the top Chern power is nonzero. It can describe a suitable \(\mathbb{CP}^1\) slice; the restriction and missing coordinates must then be explicit.

### Spin and sphere symmetry

The round sphere's isometries need not preserve a fixed complex Hopf fibration. Here is an elementary witness in \(\mathbb R^{10}\). Let \(J\) be the standard complex structure on coordinate pairs. Let \(Q\) reverse \(e_2,e_3\) and fix the other basis vectors, so \(Q\in SO(10)\). For \(x=(e_1+e_5)/\sqrt2\),

\[
Qx=x,\qquad QJx=(-e_2+e_6)/\sqrt2,
\qquad JQx=(e_2+e_6)/\sqrt2.
\]

The last two vectors are not parallel, so this isometry does not even preserve the vertical tangent line at \(x\). Passing to the spin cover does not fix that defect. If the complex structure is itself transformed as extra data, that is a different construction and must be stated.

The homogeneous presentation \(S^9=\operatorname{Spin}(10)/\operatorname{Spin}(9)\) is valid. A tangent spin bundle, however, has the isotropy spin group in its fiber construction; it does not automatically supply a chosen internal grand-unified representation. A 16-component \(\operatorname{Spin}(10)\) matter representation is a conditional model choice until the claimed identification, chirality and anomaly conditions are derived. Minimality must state which alternative representations and groups are permitted.

Likewise, the full round-sphere Killing algebras have dimensions six for \(S^3\) and fifteen for \(S^5\), unlike the proposed three-dimensional \(\mathfrak{su}(2)\) and eight-dimensional \(\mathfrak{su}(3)\). Selected subalgebras can act, but are not the full Killing algebras. The statement about universal spin covers also needs the exception \(\operatorname{Spin}(2)\to SO(2)\), which is a double cover, not the universal cover. None of these repairs by itself selects the fifth shell or provides a Lorentzian four-dimensional reduction.

### The printed photon kinetic term

For an Abelian potential, expansion gives

\[
-\tfrac14F_{\mu\nu}F^{\mu\nu}
=-\tfrac12\partial_\mu A_\nu\partial^\mu A^\nu
+\tfrac12\partial_\mu A_\nu\partial^\nu A^\mu.
\]

The printed p. 85 kinetic term includes only the first summand. For a static periodic pure gradient, for example \(A=d(\cos x^1)\), \(F=0\), but the integral of that printed summand is nonzero. The omitted term is therefore not merely a boundary term. A Lorenz-gauge fixing term can cancel it after integration by parts, but that requires an explicit gauge prescription and its quantization data; it conflicts with the preceding assertion that no gauge fixing is needed. Restoring the field-strength form is another repair.

### The printed neutral quark current

The displayed neutrino and electron coefficients, with the common prefactor \(ig/(4c_w)\), fix the convention

\[
2T_3(1+\gamma_5)-4Q s_w^2.
\]

For \((T_3,Q)=(1/2,2/3)\) and \((-1/2,-1/3)\), this gives respectively

\[
1+\gamma_5-\tfrac83s_w^2,\qquad
-1-\gamma_5+\tfrac43s_w^2.
\]

The p. 85 quark terms instead print

\[
\tfrac43s_w^2-1+\gamma_5,\qquad
-\tfrac23s_w^2+1+\gamma_5.
\]

In particular, both printed quark axial signs are positive, despite the opposite weak-isospin eigenvalues in the charged-current doublet. An overall sign convention or reversal of \(\gamma_5\) cannot repair that relative error while keeping the displayed lepton and charged-current conventions fixed. The coefficient comparison and obstruction to a common axial repair are now linked to the existing checked statements in [GaugeActionFoundationChecks.lean](../../../../lean4/GaugeActionFoundationChecks.lean). The same module checks a derivative-table counterexample to the photon kinetic identity. The periodic field realization above remains written evidence, and the full Standard Model is not formalized by these component checks.

### The repeated gauge coefficients are retained conditionally

The two weak cubic and four weak quartic groups on p.85 repeat the checked expressions on p.60. Five groups match after whitespace normalization; the sixth also matches after removing the earlier equation label (17). The [component expansion](action_interaction_review.md#3-the-six-weak-sector-interaction-groups-also-match) fixes the real gauge components, \(W^+=(a-ib)/\sqrt2\), \(W^-=(a+ib)/\sqrt2\), \(N=s_wA+c_wZ\), the metric contraction and Hermitian conjugation. Its existing Lean statements establish the local coefficient comparison, including the mixed AZWW term.

These six groups should be retained. Their derivation from the proposed universal action, their physical field map and their numerical couplings remain separate obligations. Correct interaction coefficients do not repair the missing quadratic cross term or the neutral-current mismatch. The readable [69-claim ledger](holonomy_quantization_claims.md) now separates those conclusions and links eight assessments to nineteen existing declarations; no new proof implementation is introduced.

The displayed \(H^3\), \(H^4\) and fermion–Higgs terms still need a derivation from the proposed operator if the Higgs mechanism is claimed to be replaced. Finally, varying only \(A\) does not supply equations for independently displayed coframes, spinors and scalars without explicit definitions making them functions of \(A\).

## Status and next work

All 247 source pages now have initial fragment mapping, including the later arguments referenced here. That coverage is not final semantic completeness. This section's source assignments and mathematical objections remain unchanged except for the resolved coefficient comparison and more precise formal-evidence links. The phase claims now name the five existing matrix/circle declarations explicitly: finite phase averaging preserves a normalized outer-product matrix, while the quantum-state, continuous-channel and entropy interpretations remain written bridges. The separate circle-period identity does not calculate arbitrary-loop holonomy.

The [spectral review](mass_spectrum_pending_review.md) assesses pp.86–95, including the later Theorem 39 used above. The full [topic map](reader_evidence_guide.md#topic-map) leads to the remaining sections. Final atomic completeness, semantic citation support, applicable formal specializations and the finished source and reader editions remain open.
