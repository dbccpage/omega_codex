# Neutrino, massless-mode and magnetic-moment arguments: PDF pp. 136–145

All ten pages were read as extracted text and inspected as page images. The tables on pp. 141, 143 and 144 and the boxed formula on p. 140 are visible. The accompanying neutrino_massless_claims.json and readable claim ledger contain 177 provisional assessments covering all 462 substantive fragments on these pages; 24 layout fragments are classified separately. Explicit references and inferred support are distinguished in the preserved source graph. Fragment coverage does not prove semantic atomic completeness. Source errors are retained in the transcription rather than silently corrected. The magnetic-moment derivation continues after p. 145.

## 1. The displayed norm does not have a Laplace Hessian

**P1, p. 136 lines 3–20; p. 137 lines 19–21.** Equation (130) is S[T]=gamma9 times the squared L2 norm of a two-form T. If T is the varied field and the metric is fixed, its second variation is

    D²S[T](h,k) = 2 gamma9 <h,k>_L2.

Its Hessian relative to the L2 pairing is therefore 2 gamma9 times the identity, including on a linear coexact subspace. It is not the Hodge Laplacian. Mathlib already supplies the first derivative of the squared Hilbert norm; the new formal check differentiates that actual derivative and evaluates the resulting bilinear form. It does not substitute a finite matrix for the functional.

A Laplace-type Hessian can arise from derivative terms such as ||dA||²+||delta A||², after specifying fields, gauge conditions, pairing and boundary/domain data. If the author intends T=T(A,e) to be a derivative of a connection or coframe, then A or e is the variational variable, and the chain rule must be carried through. That is different from the supplied Gaussian over independent coexact two-forms T. It may also alter the form degree of the resulting operator.

The degree count for C wedge dC on S9 is correct: a two-form gives a five-form, not a nine-form. It does not prove that the displayed L2 norm is the unique available action. The earlier S5 use of C wedge dC also remains a zero global real action.

**Repair cost:** define the fundamental field and admissible variations; derive the quadratic operator rather than naming it. Then reconstruct its domain, gauge treatment, determinant and physical mass observable.

## 2. Fermionic statistics and framing sixteen are additional inputs

**P1, p. 136 lines 21–48; p. 137 lines 3–33; p. 138 lines 7–17.** An L2 action does not become fermionic because it is not Chern–Simons. A commuting positive quadratic field gives an inverse square-root determinant; Grassmann variables require a specified bilinear operator and integration measure, with determinant or Pfaffian rules depending on the field type. Neither spin-statistics nor a square-root determinant with positive exponent follows from the norm in (130).

The half-spin representations of Spin(10) do have complex dimension sixteen. They are representations of the ambient even-dimensional spin group, not automatically two intrinsic chiral spinor bundles on the odd-dimensional S9. Intrinsic Spin(9) spinors and a chosen Spin(8) contact reduction must be distinguished. The complete round-sphere isometry group also includes orientation-reversing transformations; SO(10) is its connected orientation-preserving part. None of these representation dimensions turns into a determinant framing denominator without a coupling and measure argument. The equality 2^6=2*32=64 is arithmetic, not an identification of the proposed bosonic and fermionic state sets.

An isometric circle action can support an orthogonal Fourier decomposition once a unitary action and domains are defined. It does not automatically remove the zero and negative weights, make a global Hopf angle available, or reduce each weight to one eigenvalue. Local expressions t_n(x) exp(in theta) must transform as sections of the appropriate associated bundle between trivializations. The factor n+1 from an S3/SU(2) calculation also needs a new representation restriction for S9.

The scale calculation then uses p=4 from a middle-degree Beltrami operator while the determinant is declared to be Delta2 on two-forms. The arithmetic 16/4=4 is correct, but changing the field degree in the exponent prescription without changing the determinant is an unpaid model choice.

**Repair cost:** choose commuting or Grassmann fields, their spin/gauge representation, kinetic operator, global sectors and measure. Derive the determinant power and normalization. Prove the relevant branching and mode multiplicities before identifying generations.

## 3. The supplied S9 spectrum needs a regulated calculation

**P2, p. 137 lines 37–51 and p. 138 lines 3–10.** The proposed coexact two-form eigenvalues (k+2)(k+6), k>=1, agree with the standard spherical form spectrum after changing the index. See [Dowker, equation (1)](https://arxiv.org/pdf/math/0601334). This is a statement about that Laplacian; it does not make it the Hessian of (130).

The printed multiplicity has lowest value 120. Setting j=k+4 rewrites its numerator as

    j² (j²-16)(j²-9)(j²-1).

These exact polynomial checks are recorded formally. A full Weyl-representation derivation of every multiplicity remains to be checked. In particular, the first spectral value is 21, not zero, for this supplied operator.

The sum written as minus the sum of d(k)[log(k+2)+log(k+6)] is divergent as an ordinary series. The text evidently intends regularization. A valid calculation must define the spectral zeta in its convergence half-plane, continue it, establish the derivative at zero and justify any splitting of regularized factors. Finite logarithm identities alone do not license every regularized determinant identity. This review does not assert that a multiplicative anomaly is nonzero in this particular odd-dimensional problem; that must be calculated or ruled out. The claimed value -0.41364 and the full boxed mass formula have not yet been independently replayed.

**Repair cost:** publish the actual continuation formula and error-controlled numerical evaluation, with sign, zero-mode and scale conventions. Retain the correct spectral facts separately from their unproved physical interpretation.

## 4. A linear-in-generation change cannot be absorbed by one prefactor

**P1, p. 138 lines 21–41 and p. 139 lines 3–9.** The stated factors give

    a9 = exp(-0.41364/16) sqrt(5),

which is strictly smaller than sqrt(5). The source calls the factor approximately 0.97447 and then takes the leading coefficient to be exactly sqrt(5), saying the change is absorbed in an O(1) determinant prefactor. In a mass formula containing exp(a9*n), replacing a9 by a different value changes mass ratios. A single common scale cannot absorb it for both n=1 and n=2, let alone all three generations.

The formal check proves the general statement: if nonzero A and some B satisfy A exp(a)=B exp(b) and A exp(2a)=B exp(2b), then a=b. It also proves the strict inequality for the printed rational exponent. This does not establish the correctness of -0.41364; it proves an inconsistency even if that supplied number is accepted. A separate prefactor for each n could absorb the difference, but would have to be defined and would change the asserted formula.

The prose says it includes the framing factor sixteen, while the displayed product includes sixteen only in the exponent denominator. Its intended role also needs clarification. A 2.6-percent coefficient correction is not an exponentially small error in an identified asymptotic parameter merely because its expression uses an exponential.

**Repair cost:** retain the actual coefficient, quantify its effect on mass ratios and recompute the comparison. If a sector-dependent normalization is intended, state and derive it.

## 5. Triality does not calculate the proposed quadratic correction

**P1, p. 139 lines 10–41.** The rank-eight contact distribution supplies a dimension, not the coefficient -zeta(3)/8. The asserted sign rule is also inconsistent as stated: S3 and S9 are odd-dimensional real manifolds, while their complex ambient dimensions are two and five. The displayed n-values one and four have different parity. A differential-form orientation calculation is needed instead of the phrase “odd-complex-dimensional shells.”

There are many equivalent embedded S7 sub-shells; no distinguished one follows from inclusion alone. The quaternionic Hopf fibration S3 -> S7 -> S4 is not itself the complex Hopf fibration S1 -> S7 -> CP3. A comparison requires the additional quaternionic structure and maps.

Triality is an order-three automorphism of the Lie algebra so(8), lifting to Spin(8); see [Mikosz–Weber, introduction and sections 1–2](https://arxiv.org/pdf/1311.0507). The three eight-dimensional representations are those of Spin(8). The cyclic permutation moves the three distinct central kernels, so it does not descend to the particular SO(8) quotient through which the vector representation factors. This last descent obstruction is the review's group-theoretic inference from the representation/kernel distinction, not a quotation from that paper.

Even with the group corrected to Spin(8), an outer automorphism does not prove equality of determinants for the specific bundles, operators and domains on the fixed round S7. Those require intertwining data. Equality of three contributions would also not imply division by the 28-dimensional adjoint algebra. No spectral calculation produces the claimed product -zeta(3)^2/(8*28). Calling it a second-order effect does not supply a perturbative expansion.

**Repair cost:** specify the sub-shell and reduction, construct the three relevant operators and intertwiners, then calculate the correction with a remainder. The stated improvement of experimental agreement is not evidence for the missing derivation.

## 6. The neutrino data comparison uses the wrong splitting

**P1, p. 140 lines 3–38 and p. 141 lines 3–15.** The reused torsion values 1,4,3 inherit the coefficient-system and Hopf-link defects of pp. 130–131. The factor-of-two change in the torsion exponent and universal beta term still need determinant identities. The full mass formula remains unverified numerically, so the following check is explicitly of its printed output strings.

Those strings give, in eV squared,

    m2²-m1² = 0.000074888364,
    m3²-m1² = 0.002459615916,
    m3²-m2² = 0.002384727552.

The [2024 PDG neutrino listing, p. 33](https://pdg.lbl.gov/2024/listings/rpp2024-list-neutrino-mixing.pdf) reports the normal-ordering fit for Delta m32² as (2.455 +/- 0.028)*10^-3 eV². The manuscript instead labels its comparison Delta m31² and quotes (2.453 +/- 0.033)*10^-3. These are different observables: Delta m31²=Delta m32²+Delta m21². The printed masses' Delta m32² falls below the cited edition's one-standard-deviation interval, even allowing half a unit in the final printed mass digits. Thus the advertised “+0.2 sigma” agreement is not the stated PDG comparison. This is not a complete statistical exclusion of a theory with unquantified model errors.

The printed masses are normally ordered and sum to 0.059282 eV. Comparison with 0.12 eV is conditional: [Planck 2018 VI, equation (63b)](https://arxiv.org/pdf/1807.06209) gives that 95-percent bound for its specified cosmological model and CMB+lensing+BAO combination. It is not a model-independent particle-mass theorem.

**Repair cost:** independently reconstruct the predicted masses, match the same observable and data edition, propagate rounding and model errors, and state the cosmological assumptions.

## 7. A Chern number does not leave only one circle Fourier mode

**P1, p. 141 lines 40–49 and p. 142 lines 3–23.** For the unit circle, star d on scalar functions has exp(in theta) as an eigenfunction with eigenvalue in for every integer n. The n=1 computation is correct; its asserted uniqueness is false. The first Chern class belongs to the bundle over its base, and does not truncate the fiber's Fourier function algebra to n=1. Restricting a degree-two class to a one-dimensional circle also cannot establish such a restriction.

The formal check reuses Mathlib's actual continuous Fourier modes on the quotient circle R/(2pi Z). It proves their derivatives, their nonzero value at the identity, and the explicit n=2 counterexample to uniqueness. No fresh circle or Fourier implementation is introduced.

Real and imaginary parts of one eigenvalue are numbers, not automatically two independent force-carrying eigenmodes. A purely imaginary eigenvalue need not imply zero physical mass: even at the elementary algebraic level i has real part zero but -i²=1. A positive physical operator, observable and state representation must be specified. Nonzero Chern class concerns curvature; identifying it with Cartan torsion requires a separate argument. A vanishing signed integral would not by itself show that a kinetic spectral gap vanishes.

Multiplication by i has order four, but this neither reverses ambient orientation nor fixes a knot's crossing number. A round unknot has fourfold rotational symmetry and no minimal crossings. The uniqueness of the prime alternating four-crossing knot only applies after those extra properties have been established. The source gives no such derivation of a graviton knot, spin-two states or Einstein dynamics here.

**Repair cost:** replace eigenvalue uniqueness by the full mode family, identify a justified physical restriction, and construct the field/particle and topology maps explicitly.

## 8. The proposed color quotient does not establish confinement

**P1, p. 142 lines 24–45 and p. 143 lines 3–4.** An inclusion S3 -> S5 -> S7 does not induce the asserted canonical projection in the reverse direction. For the standard SU(3) subgroup acting on S7 in C3 plus C, write a point as (z,w). The action is (Az,w). Its orbits are classified by w in the closed complex unit disk: for fixed w with |w|<1, SU(3) acts transitively on the z-sphere of radius sqrt(1-|w|²); at |w|=1, z=0. Thus this standard quotient is a disk, not S3. No alternative action that would justify the printed quotient is specified.

Haar averaging is an invariant projection for an appropriate continuous representation. It annihilates a nontrivial irreducible representation with no invariant vectors, not every representation that is merely nontrivial. A direct sum of a trivial and a nontrivial summand retains the first component; a state with both components can be noninvariant and have nonzero average. The expression pr*(pr_*Phi) also requires definitions of pullback, pushforward, measure and bundle, rather than being inferred from an inclusion.

Even a valid singlet projection is kinematical. It does not establish an area law, a confining energy cost or absence of asymptotic colored states. The proof's final sentence explicitly leaves its dynamical consequences for future work, which is incompatible with calling confinement proved. Similarly, absence of a specified symmetry-breaking mechanism does not prove a zero spectral threshold. The canonical coexact three-form curl introduced on p. 145 has a positive first level four; if a different operator governs the connection modes, its zero modes must be constructed.

**Repair cost:** define the actual quotient or projection and its invariant sections, state the representation hypothesis correctly, and supply a dynamical confinement criterion and proof. Keep masslessness and confinement distinct.

## 9. The proof-summary tables do not close the missing arguments

**P2, p. 143 lines 5–76 and p. 144 lines 3–18.** The tables repeat earlier assertions whose defects are already recorded: the HUP/nontriviality equivalence, Beltrami/horizontal-flow identification, knot filtration, cutoff, helicity uniqueness, determinant factorization, coupling normalization and mass derivations. A reference to those statements is not new evidence. The p. 143 HUP row visibly has i/hbar times omega; the extracted product-like text must not be treated as a corrected source formula.

The continuation on pp.146–155 has now been read and visually checked; see flavor_constants_pending_review.md. It finds incorrect form degrees and selection rules, uncontrolled CKM approximations, a formal common-phase obstruction to the proposed CP violation, and missing PMNS basis and propagation premises. The five earlier forward-reference labels in the provisional ledger and both graph views are now updated to those continuation assessments; the alpha theorem remains partial because p.156 is unread. The shell-assignment table similarly imports both the massless-mode and color-projection failures just discussed.

**Repair cost:** link every summary row to its actual assumptions and current verdict. Audit each future proof before claiming that its table row is established.

## 10. Magnetic-moment dressing introduces new coefficients and counts

**P1/P2, p. 144 lines 20–48 and p. 145.** Equation (152) defines g/2 as a ratio of phases. No coupling to an external magnetic field, spin operator or energy splitting is supplied to identify that ratio with a measured gyromagnetic factor. A U(1) connection form is not automatically a contorsion form, and the claimed implication c1 nonzero implies a nonzero anomalous moment repeats the curvature/torsion gap. The mass-dependent logarithm also needs a dynamical derivation.

The S3 attenuation multiplies a torsion coefficient by thirteen using the integers from -6 to 6, while the generation ladder was previously three positive sectors. A new mode-counting rule and change in normalization have been introduced. The S5 paragraph now names sigma5=zeta(5)/(4pi²), whereas p. 130 used sigma5=zeta(3)/(16pi²). If these are different invariants, they need different definitions and a derived relation. The power alpha squared is asserted rather than obtained by an interaction expansion.

On S7, the printed multiplicity (j²-1)(j²-4)(j²-9)/18 is twice the positive-branch multiplicity of the self-adjoint curl: [Bär, Theorem 5.2](https://arxiv.org/pdf/1702.02044) gives denominator 36 per sign. The printed expression can describe an absolute-spectrum count, provided the operator and determinant are changed accordingly. The value 1.748452 still needs independent replay with that convention.

The count choose(8,3)=56 belongs to ambient three-forms in R8. Intrinsic three-form fibers on S7 have dimension choose(7,3)=35, and horizontal three-form fibers for a rank-six contact distribution have dimension twenty. Coexact spectral subspaces have their own level-dependent multiplicities. The number 56 therefore does not count independent components of a generic coexact three-form on S7 and does not define a determinant framing by itself. Choosing a 56-dimensional representation is possible, but requires its own field and coupling data.

Finally, identifying the S7 factor with hadronic vacuum polarization requires a physical correlator and matching calculation. The S9 fourth-order factor reuses the unverified determinant number and unexplained framing. Neither shell labels nor zeta values determine perturbative powers of the electromagnetic coupling.

**Repair cost:** define the magnetic observable and compute its response from the action, with one consistent field content and perturbative expansion. Resolve the sigma5 collision, operator multiplicities and component counts. Continue through the following magnetic-moment pages before assessing the complete prediction.

The formal source for the new checks is GaugeNeutrinoModeObstructions.lean. All sixteen printed declarations now have successful Lean 4.35.0 kernel and axiom checks, bound to the source in neutrino_mode_lean_receipt.json. The only reported axioms are propext, Classical.choice and Quot.sound; the finite component-count declaration reports no axioms. Full spin geometry, representation branching, smooth operator domains, quotient topology, confinement, and the physical observable maps remain written imports or open work. No complete manuscript verification is claimed.
