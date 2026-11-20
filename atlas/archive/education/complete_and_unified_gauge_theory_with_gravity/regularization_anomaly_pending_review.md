# Torsion sources, regularization and anomaly claims: pages 196–205

This review covers all extracted text on PDF pp.196–205 and the corresponding ten rendered pages. All ten pages were visually inspected; no additional clipped-page limitation was found. The original PDF and raw transcription remain unchanged. Source anchors below use PDF page and extracted-page-line numbers. This is a substantive review, not a completed atomic mapping or full formalization. It completes the reading of Remark 45 and examines the previously pending Theorems 77–79.

The central defects are now more specific than the preceding summaries allowed. The proposed Newtonian source contains a vanishing divergence of a curl; the logarithmic potential is evaluated using incompatible radial geometries and source normalizations; the dark-energy exponent uses an unproved determinant decomposition and an overgeneralized one-loop claim; and the anomaly proof substitutes quadratic traces for the required chiral cubic calculation. Correct conditional arithmetic is retained below.

## 1. Theorems 77–78 do not derive the claimed galactic source

**Source: 196:3–48; 197:3–16.**

Remark 45 finishes by asserting that other configurations give different profiles without additional parameters. Theorem 77 then writes
\[
 \nabla^2\Phi=4\pi G\rho_{\rm baryon}+\rho_{\rm geom},\qquad
 \rho_{\rm geom}=\nabla\!\cdot
 [\lambda_\Omega^2\nabla\times\Omega+\lambda_\tau^2\nabla\dot\tau].
\]
The displayed Einstein–Cartan equation does not derive this particular spatial expression. The connection, torsion components, Newtonian expansion, projection, coefficient units and imaginary-time field equation need to be supplied. Calling the coefficients quantized by a Chern period does not compute them: an integral flux constraint does not determine every dimensionful coupling.

For a \(C^2\) Cartesian vector field and constant \(\lambda_\Omega\),
\[
 \lambda_\Omega^2\nabla\cdot(\nabla\times\Omega)=0.
\]
The new Lean module reuses the existing second-Fréchet-derivative calculation and checks the constant multiple and its incompatibility with the printed positive density. It does not assert an identity for an unspecified torsionful covariant derivative. If that is intended, the paper must replace its ordinary Newtonian operators and derive the extra terms. Spatially varying coefficients would also introduce additional terms and inputs. Singular currents do not produce a smooth nonzero \(1/r^2\) bulk divergence of a curl by this argument; a consistent distributional formulation still requires the relevant differential identities and boundary terms.

The \(\tau\) term has not been evaluated. If the static reduction makes \(\dot\tau\) spatially constant, it vanishes as well. Static ordinary sources alone do not establish that condition for an undefined imaginary-time field, so the review does not silently assume it. Theorem 78 nevertheless drops that term and identifies the curl-divergence term itself with \(v_0^2/(4\pi G r^2)\), which is already incompatible with the smooth constant-coefficient reading for \(v_0\ne0\), \(G>0\) and \(r>0\).

A surface flux through a base two-cycle is not automatically the circulation or current needed for the proposed cylindrical Biot–Savart solution. A \(1/r\) magnitude requires a particular source geometry, orientation, boundary conditions and normalization. Since equation 216 allows negative \(n\), the magnitude formula \( |\Omega|=n/r \) also needs \(n\ge0\) or an absolute value. Corollary 21 later restricts \(n\) to positive integers; that restriction should be carried through the theorem.

There is an independent radial mismatch. For a cylindrically symmetric, axially invariant potential,
\[
 \Delta_{\rm cyl}\Phi=\Phi''+\Phi'/r,\qquad
 \Delta_{\rm cyl}(a\log(r/r_0))=0\quad(r>0).
\]
For a spherically symmetric potential,
\[
 \Delta_{\rm sph}\Phi=\Phi''+2\Phi'/r,\qquad
 \Delta_{\rm sph}(a\log(r/r_0))=a/r^2.
\]
Lean checks the actual first and second derivatives and both one-variable radial operators. These are the standard radial reductions supplied as definitions; the manuscript's full spatial geometry is not formalized. The paper invokes cylindrical symmetry but uses the spherical \(1/r^2\)-source inference. Even in the spherical reading, equation 214 inserts \(\rho_{\rm geom}\) without the \(4\pi G\) factor multiplying a mass density, whereas the later density contains \(1/(4\pi G)\). With the displayed coefficient \(a=v_0^2\), the two source expressions agree only if the extra normalization \(4\pi G=1\) is imposed. The manuscript has not adopted that normalization.

The final conditional kinematic step is valid: \(\sqrt{r\Phi'}=|v_0|\) for the proposed logarithmic potential, and it equals \(v_0\) for nonnegative speed. This does not repair the source equation. Likewise \(v_0\propto\sqrt n\) follows if the preceding relation and a common fixed positive coefficient are supplied; integrality alone has not derived that coefficient or excluded continuous state amplitudes.

**Price:** derive the effective connection and source, keep the coefficient and time dependence explicit, choose a consistent radial geometry, correct the source units, and solve a specified boundary-value problem. A flat-speed potential can be stipulated; the printed proof does not derive it for every admissible eigenmode or galaxy.

## 2. Corollary 22 imports the mass–radius correlation

**Source: 197:17–27; summary 202:20.**

Matching at \(r_0\) gives the conditional relation \(M_b=v_0^2r_0/G\). The unusual printed expression \(\lambda_\Omega^2nr_0/[1/(4\pi)]\) is algebraically compatible with the supplied \(v_0^2=4\pi G\lambda_\Omega^2n\); it is not a factor error.

For fixed core radius this is a quadratic mass–speed relation. A fourth-power relation requires \(r_0\propto n\), equivalently \(r_0\propto v_0^2\) under a fixed coefficient. Lean checks that conditional algebra. The claimed bound \(2\le p\le4\) does not follow by “averaging” unspecified radii. For example, \(r_0\propto n^2\) gives \(M_b\propto n^3\propto v_0^6\). The exact normalized two-point example \(n=1,4\) has speed ratio two and mass ratio 64, not 16. This is a counterexample to the unrestricted inference, not a proposed galaxy population.

The summary table drops the radius-correlation condition and advertises \(v_{\rm flat}^4\propto M_{\rm baryon}\) directly from quantization. Restore the missing premise and derive its population distribution, scatter, normalization and observational selection before claiming the empirical relation.

## 3. Theorems 79–80 do not establish the cosmological exponent

**Source: 197:28–48; 198:3–45; 199:3–26.**

The text excludes an auxiliary instanton construction on architectural grounds, then places a contact connection and a Chern–Simons partition function on the even-dimensional base \(\mathbb{CP}^n\). The Hopf contact form belongs to the odd-dimensional total space. An ordinary three-form Chern–Simons action needs an appropriate three-dimensional integration domain; a higher-dimensional generalization also needs its degree and action specified. A global principal connection on the total space is legitimate, but its local base potentials cannot simply be identified with a globally defined one-form on a nontrivial Chern sector. The claimed base evaluation has not resolved these domains.

A path integral is an integral or sum over configurations, not universally one classical Boltzmann factor times one determinant. Wick rotation, contour, coupling conventions, gauge fixing, ghosts, zero modes, saddle selection and sums over sectors remain inputs. The standard level shift \(k\mapsto k+h^\vee\) does not by itself evaluate the classical contact-connection action as \(h^\vee=2\), nor identify the level or coupling with \(1/\alpha\). Three Lie-algebra generators do not automatically produce a prefactor three: independent sectors and independent integration variables combine differently and need an explicit counting argument.

The unrestricted claim that Chern–Simons theory has no corrections beyond one loop is not supported by the cited works. Reference 238 explicitly studies nontrivial two-loop knot contributions; that defeats a blanket claim about the theory, although it is not by itself a calculation of this manuscript's selected vacuum sector. [Bar-Natan, chapter 4](https://www.math.toronto.edu/drorbn/papers/thesis/thesis.pdf)

The cited SU(2) result on \(S^3\), with a chosen framing convention, is
\[
 Z(S^3)=S_{00}=\sqrt{\frac2{k+2}}\sin\frac{\pi}{k+2}.
\]
Relative to its leading large-level factor, the sine quotient is not identically one. Lean checks \(\sin x/x<1\) for \(x=\pi/(k+2)>0\). Identifying perturbative orders requires the stated convention, but the exact formula certainly does not license the manuscript's unproved two-factor evaluation. [Witten, equations 4.38–4.39](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/witten.pdf)

Theorem 74's scale-independence premise already failed in the nonzero-kernel case; Theorem 79 does not supply a new zero-mode or normalization cancellation. The earlier Lemma 6/Nash–O'Connor determinant identification also remains unresolved. Repeating it is not new evidence.

### Lemma 10 changes the spectral problem

The manuscript correctly quotes the unit-sphere scalar eigenvalues \(\ell(\ell+1)\) with multiplicity \(2\ell+1\), but then substitutes a Chern-sector sequence \(m^2\) with unit multiplicity. These are different assignments. In fact the nonzero scalar Green trace has terms
\[
 \frac{2\ell+1}{\ell(\ell+1)}=\frac1\ell+\frac1{\ell+1},
 \qquad \ell\ge1,
\]
so it diverges. Lean checks the partial fractions and non-summability. In contrast, the separately defined sequence \(\sum_{m\ge1}m^{-2}=\pi^2/6\) is a valid Mathlib sum. That identity does not identify the artificial sector operator with the geometric Laplacian or its determinant.

The phrase “\(s=\mathrm{dim}/\mathrm{order}\); on the two-dimensional base \(s=2\)” also conflicts with the second-order Laplacian just quoted, for which the critical ratio is one. Determinants use the zeta derivative at zero after analytic continuation; an operator's dimension does not direct every relevant evaluation to \(s=\mathrm{dim}\). The Chern sectors \(mc_1\) are bundle sectors, not automatically mutually orthogonal fluctuation modes in the fixed \(c_1=1\) sector.

No general determinant factorization follows just from a nontrivial fibration. Even the printed additive relation for logarithmic determinants does not imply multiplication of the two purported contributions. The later cancellation
\[
 \frac{\zeta(3)}{4\pi^2}\frac{\pi^2}{6}=\frac{\zeta(3)}{24}
\]
is correct algebra, checked separately in Lean; it leaves the spectral identification and the operation combining contributions unpaid. A pure phase has unit modulus in a single amplitude, but phases can affect interference between sectors. Excluding an eta term from a final vacuum-energy calculation requires the actual effective-action prescription.

The numerical expression \(3e^{-(2+\zeta(3)/24)/\alpha}\) is now explicit, but the exponential and spectral \(\alpha\) have not been independently replayed with certified bounds in this pass. Its quoted observational value, 1.9% uncertainty, choice of Planck units, \(\Omega_\Lambda\), conversion constants and covariance also remain inputs. The printed relative offset is \(600/361\approx1.662\) nominal standard deviations if 1.9% of 2.85 is the sole standard deviation; rounding that to 1.7 is consistent. The printed Hubble comparisons instead give 2.2 and 4.5 from the supplied rounded values, rather than exactly 2 and 4.4. Lean checks those rational calculations only. The later Planck-side \(68.5\) prediction differs in formulation from the earlier \(69.5\pm1.0\) tension-resolution claim; both should be reconciled explicitly.

**Price:** specify the geometric domain, action, coupling, measure and vacuum-energy map; prove any selected localization/exactness theorem; compute the actual operators and determinants; derive the prefactor and physical units; then replay the number and uncertainty. Preserve the valid sum and cancellation as conditional mathematics.

## 4. Topological regularization is not supplied by compactness

**Source: 199:27–43; 200:3–42.**

The unification table lists different scales and projections of one bundle. The shared origin is a modeling proposal until the mass, coupling, torsion and holonomy maps are constructed. The scale \(\hbar c/v\) also requires \(v\) to be the intended energy scale and a consistent unit convention.

Theorem 81 treats \(\int\operatorname{Tr}(F\wedge *F)\) as a Chern number. The Hodge star depends on a metric; Yang–Mills energy is not generally a topological period. Smoothness on a fixed compact domain can make this particular integral finite without making it topological or proving all quantum sums finite.

A concrete spherical family separates these issues. On the unit sphere, restrict the global one-form
\[
 A_t=\frac t2(x\,dy-y\,dx)
     =\frac t2\sin^2\theta\,d\phi.
\]
It is smooth even at the coordinate poles, and
\(F_t=t\cos\theta\sin\theta\,d\theta\wedge d\phi\).
Every member has zero flux, while its ordinary squared-curvature integral is
\(4\pi t^2/3\). Lean evaluates the actual angular integrals and checks equal zero flux with different energies at \(t=1,2\). The global-form and Hodge identification is a written geometric calculation, not claimed as a complete formal bundle construction. This already disproves the general inference from compactness and a fixed Chern number to fixed curvature energy.

Theorem 82 assumes smooth global fields and nondegenerate admissible geometry, then treats those assumptions as a dynamical absence-of-singularities proof. It needs existence, preservation of admissibility, uniform curvature bounds and control of limits. A polynomial evolution law without point sources can blow up: \(u'=u^2\), \(u(t)=1/(1-t)\), spatially constant on any compact manifold. Lean checks the actual derivative and the sequence \(t_n=1-1/(n+1)<1\), \(u(t_n)=n+1\). This does not claim the TUFT equations equal that ODE; it refutes the proposed general safeguard.

A nonvanishing contact volume does not alone give a uniformly nondegenerate physical metric or global evolution. Hodge duals themselves require metric data. A finite-dimensional shell still carries infinitely many field modes, and \(*d\) requires the appropriate degree, sign and restricted domain before ellipticity or self-adjointness can be invoked. The infinite hierarchy needs additional estimates. Literature in which torsion modifies singular behavior cannot replace that missing model-specific proof.

**Price:** distinguish topological integrals from metric energies, derive scale dependence, and prove a well-posed global evolution with preserved analytic bounds. Excluding singular configurations by definition is a restricted configuration choice, not yet a theorem that evolution never reaches their boundary.

## 5. The anomaly proof uses the wrong cancellation test

**Source: 200:43–46; 201:3–31; 202:26–28.**

Contractibility of the universal total space does not prove anomaly freedom of an effective theory on its quotient, gauge-field configuration domain or mapping tori. Universal bundles have contractible total spaces even for representations with anomalies. The polynomial description \(H^*(\mathbb{CP}^{\infty};\mathbb Z)=\mathbb Z[c_1]\) also leaves \(c_1^3\) nonzero. The new Lean check is precisely the corresponding polynomial-ring fact, not a formal identification of that ring with geometric cohomology. Vanishing of odd cohomology does not kill a degree-six polynomial. Other gauge factors and mixed terms require their own analysis.

Self-adjointness makes an appropriate spectrum real; it does not force equal \(\pm\lambda\) multiplicities. Lean gives a Hermitian identity matrix with a positive eigenvector and no nonzero negative partner. This addresses the algebraic inference only. There are also genuine geometric counterexamples: Bär's lens-space example gives asymmetric curl spectrum, and the Berger-sphere analysis exhibits spectral asymmetry even on a smooth \(S^3\). Thus the claimed theorem of all odd-dimensional geometry is false. The actual untwisted round shell may have extra symmetry, which must be proved to survive the chosen torsion and reduction. [Bär, Example 5.9](https://arxiv.org/pdf/1702.02044), [Capoferri–Vassiliev, Appendix D](https://arxiv.org/pdf/2309.02015)

Commutation with a symmetry group makes eigenspaces invariant; it does not identify different eigenspaces as equivalent representations. The text first says the representations at opposite eigenvalues are identical, then pairs a left-handed \(R\) with a right-handed \(\bar R\). Those statements require reconciliation. An orientation choice of a circle is not by itself a four-dimensional chiral representation or a spin-statistics theorem.

For the four-dimensional perturbative gauge anomaly, the group factor is a symmetrized cubic trace with opposite signs for opposite chirality. A left-handed U(1) charge \(q\) and a right-handed charge \(-q\) contribute \(q^3-(-q)^3=2q^3\), although the quadratic difference printed in the manuscript vanishes. Lean checks this distinction and the unit-charge witness. Equal numbers of left and right modes are insufficient; a same-representation vectorlike pair has a different cancellation pattern. [Bilal, section 7](https://arxiv.org/pdf/0802.0634)

The count of three colored quark doublets plus one lepton doublet is even. Lean preserves that arithmetic for any number of supplied generations. It is conditional on deriving that representation content and addresses the familiar doublet parity test, not every global anomaly. Neither the asserted vanishing heat coefficient nor the absence of one odd-dimensional chirality operator proves the absence of parity anomalies or of anomalies after four-dimensional reduction.

**Price:** construct the chiral spectrum and intertwining maps, calculate every cubic and mixed coefficient, and evaluate the relevant global anomaly invariant with its gauge, spin, mapping-torus and zero-mode data. Replace the quadratic test and prove any required spectral pairing.

## 6. The summary table hides conditions and changes Theorem 76

**Source: 202:3–33.**

The table repeats claims 74–83, Corollaries 21–22 and the earlier measurement theorem. It is an index of asserted dependencies, not additional proof. The fourth-power Tully–Fisher entry omits the radius correlation. Its acceleration row attributes positive cosmological acceleration to Theorem 76, while that theorem was framed as apparent acceleration with an erroneous constant-H baseline. A nonzero Chern integer alone also does not establish the sign of a physical cosmological term. Each row needs the actual conditional result, its open bridges and any failed inference retained in the final graph.

## 7. The Kähler normalization is internally inconsistent

**Source: 202:36–56; 203:3–17.**

The homogeneous formula uses \(i\partial\bar\partial/2\), but its affine expression omits the one-half. With the standard convention for those operators, these are different normalizations. The printed sphere integral then equates \(2\pi\cdot2\) to \(2\pi\). Lean evaluates the actual \(\sin\theta\) integral over \(0\le\theta\le\pi\) and obtains \(4\pi\) after the azimuthal factor, proving the displayed equality false. A factor one-half in the area form could repair that line, but all formulas must use the same choice.

The symbol \(F=\omega/(2\pi)\) appears to denote a normalized class representative here, whereas earlier \(F\) was a curvature with period \(2\pi n\). Distinguish raw curvature from its normalized representative. With the usual complex orientation the tautological line has the negative hyperplane class; the positive generator belongs to its dual. An opposite convention is possible but must be stated consistently.

The extension \(\int_{\mathbb{CP}^k}(\omega/(2\pi))^k=1\) is a standard generator normalization if adopted consistently. It does not vindicate the preceding incompatible coordinate formulas. Nor is it the volume integral without the customary \(k!\) factor. Repairing this normalization requires propagating it through the spectral volumes, Chern periods and proposed physical constants rather than changing one isolated number.

## 8. The eta argument has both a definition gap and an extra factor of \(i\)

**Source: 203:18–44; 204:3–5.**

The determinant-line description names the right kind of global issue but does not calculate its holonomy. The operator, representation, spin structure, mapping torus, reduced eta convention and zero modes are unspecified. The spectral series generally requires analytic continuation from a convergent region; a literal limit of an unevaluated infinite sum is not enough. The cited fermion-path-integral treatment makes this continuation and the regularization-dependent phase explicit. [Witten, equations 2.17–2.21](https://arxiv.org/pdf/1508.04715)

The manuscript writes \(\Delta S_{\rm eff}=i\pi\eta\) and then \(e^{i\Delta S_{\rm eff}}=1\). For real eta, the first formula instead gives \(e^{-\pi\eta}\), a real positive magnitude. Lean checks this exact complex exponential identity and shows that even \(\eta=2\pi\), a value meeting the printed multiple-of-\(2\pi\) claim, does not give one. A real action shift \(2\pi m\) has unit phase; that repaired periodicity is separately checked. Which factor belongs in the actual effective action must be derived, not chosen to force invariance.

Metric independence of a classical action does not by itself show that a regulated quantum measure has no local anomaly. A universal topology slogan similarly cannot replace the determinant-line calculation.

## 9. Quantization and the infinite measure remain constructions to perform

**Source: 204:6–50; 205:3–44.**

BRST/BV terminology, ghost assignments and a diffeological groupoid do not by themselves construct a measure. The action, brackets, differential, classical and quantum master equations, gauge fixing, regularization and measure compatibility must be specified. A Clifford algebra for spin indices does not alone derive canonical anticommutation of field operators or a Fock representation. The proposed Spin(10) reduction retains its earlier representation and physical-identification obligations.

A compact finite-dimensional shell is not a finite-dimensional configuration domain: smooth connections and fields on it still have infinitely many modes. A genuine finite truncation needs a stated mode or lattice cutoff. A family of finite-dimensional measures has a projective limit only after specifying compatible projection maps and the needed measure-theoretic hypotheses. Lean exhibits two genuine Dirac probability measures whose proposed marginal projection disagrees; finite-dimensional existence alone does not imply consistency. Complex oscillatory weights also need convergence and variation control, not merely probability-extension terminology. Consistent probabilities need not be supported on smooth configurations.

The inclusion \(\mathbb{CP}^n\to\mathbb{CP}^{\infty}\) is an inclusion of bases; it is not automatically a projection of field configurations or a restriction to rank-\((n+1)\) bundles. The Hopf fiber remains U(1). Finite truncations retain only the cohomology detectable in their degrees, so preservation of all invariants needs a qualified statement. Compactness and a fixed integer class do not yield beta functions, exclude Landau poles, or prove asymptotic freedom. Gauge symmetry and unitarity require their own regulator and limit arguments. The blanket comparison with all lattice constructions is unsupported.

The printed coefficient-change sequence for cohomology requires hypotheses beyond “any abelian group” on an unspecified infinite configuration domain. The general cohomology UCT is expressed through \(\operatorname{Ext}(H_{n-1}(X),G)\) and \(\operatorname{Hom}(H_n(X),G)\). Tensor/Tor versions can be valid with suitable free/finite-type cochain conditions, so the displayed pattern is not rejected merely because it uses Tor. Those conditions and the comparison of coefficient cochains have not been established here. [Hatcher, Theorem 3.2](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf)

One explicit reason finite-type conditions matter is a countably infinite discrete domain. Its degree-zero rational cohomology consists of arbitrary rational sequences. The image of \((\prod\mathbb Z)\otimes\mathbb Q\) has a uniform denominator for each element, whereas the sequence \(1/(n+1)\) does not. Lean checks the elementary divisor obstruction; the tensor-image and cohomology identifications remain a written argument. This illustrates failure of an unrestricted coefficient-change claim without asserting that the manuscript's unspecified configuration domain is that discrete example.

Reference 244 discusses a proposed cohomological quantization approach; its existence does not prove this paper's infinite-dimensional measure or physical state assignments. Its targeted UCT passages were consulted, not accepted as a substitute for the missing construction. [Patrascu](https://arxiv.org/pdf/1404.1800)

Finally the displayed expectation value lacks division by \(Z\), unless the measure has already absorbed that normalization. Setting the observable to one returns \(Z\), not necessarily one. Lean checks the two-state unit-weight example and the normalized repair. An arbitrary abelian coefficient group supplies neither a complex inner product nor probabilities, dynamics or a physical observable map. Those structures and the identification of states with cohomology classes are additional inputs.

**Price:** construct the finite regulated theory and its compatibility maps, prove the master equations and convergence, define normalized expectations and physical states, and then establish the claimed symmetry and unitary limit. The pages describe a program; they do not yet provide the claimed rigorous quantization.

## Evidence and remaining work

The accompanying Lean module uses actual derivatives, interval integrals, infinite-series results, matrices, complex exponentials and measure pushforwards. It reuses the existing Cartesian div-curl implementation. Its receipt distinguishes formal results from the geometric identifications, primary-source imports and physical models that remain written or open. No replacement Rust implementation is needed for these checks; the existing graph validator remains the owner of the next structural replay.

The main source and the ten page images have been checked against each other. Corrections restore mathematical transcription without silently repairing false source equalities. Primary-source reading was targeted: cited Chern–Simons formulas and perturbative examples, anomaly signs, eta conventions, curl asymmetry and the UCT. It was not a full audit of those external works.

Mapping follow-up: 164 provisional assessments assign all 431 substantive fragments on pp.196–205; 22 layout fragments are classified separately. All 41 new declarations and three reused black-hole regularity declarations are linked with their limits. The ledger records 33 explicit named-statement or equation references and 193 inferred support links. Twelve existing named headings are assessed, including the completed continuation of Remark 45. Seven earlier continuation assessments are updated. Structural replay is recorded separately. Continue from p.206, then close the earlier source-coverage gaps, certified numerical replays, full formalization and final readable edition. The full goal remains active.


Reference disambiguation: a targeted render of p.95 confirms that page_095_line_033 is the “Derived in” cell of the coefficient table, not a new Lemma 6. The original candidate and source fragment are retained with a rejected-heading verdict. The explicit Sector Determinant Lemma references in this passage point to the actual statement at 109:18. This check does not complete the outstanding pp.86–95 fragment mapping.
