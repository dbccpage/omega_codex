# Renormalization and experimental predictions: pages 206–215

This review covers the complete extracted text on PDF pp.206–215. All ten page images were inspected during the preceding reading pass; the temporary renders have since been removed. No new clipped-layout limitation was observed. Source anchors use PDF page and extracted-page-line numbers. The original PDF and raw transcription are preserved. This is a substantive review with bounded formal checks; a provisional individual claim ledger and fragment mapping now accompany it; full semantic completeness and formalization remain open.

The main failures are a reversed spectral-gap argument, an undefined renormalization map, missing propagation and experimental-response constructions, a misnormalized connection, and incorrect empirical comparisons. Several numerical steps are correct conditional on supplied formulas. Those are retained rather than treating every conclusion as an arithmetic error.

## 1. Shell nesting is not an integration-out construction

**Source: 206:3–41; 208:3–17, 38–47.**

The universal circle bundle and the integer second homotopy group of its base do not determine fermion masses, physical couplings, a quantum measure or unitarity. Earlier sections have not supplied those bridges. Diffeology and BRST/BV terminology alone do not supply them either.

The arrows \(S^{2n+1}\to S^{2n-1}\), and in particular \(S^9\to S^7\to S^5\to S^3\), require actual maps and fibers before they can be called a fibration sequence. Standard coordinate inclusions run the other way. Deleting coordinates and normalizing is undefined where every retained coordinate vanishes. This does not prove that no continuous map between these spheres exists; it shows that the advertised canonical reduction has not been defined. A corresponding projective reduction has its own undefined locus. Neither a decrease in dimension nor a gap in a spectrum is an integral over selected field variables.

A usable RG step must name the field domain, measure or regulated integral, high/low decomposition, effective action, matching observables and rescaling. The hypercharge example gives no coupling normalization, matter content, threshold masses or computed coefficient to compare with a known beta function. The assertions of exact threshold matching and rigorous coarse graining therefore remain unproved.

There is also a calculable coordinate issue. If
\[
 x=\log(\mu/\mu_0),\qquad \tau_1=ax+b,\qquad \beta_\tau=dk/d\tau_1,
\]
then \(dk/dx=a\beta_\tau\). The relation \(\tau_1\sim\log\mu\) neither fixes \(a=1\) nor specifies the reference energy needed to make the logarithm dimensionless. The new Lean chain-rule result uses an actual derivative of the composition \(k(ax+b)\), with the derivative of \(k\) supplied at the appropriate point.

Equation 229 introduces a finite quotient where p.206 used a derivative. For \(k(t)=t^2\) and nonzero step \(h\),
\[
 [k(t+h)-k(t)]/h=2t+h\ne k'(t).
\]
Lean checks the derivative and the unequal finite quotient. A limiting procedure or a special affine dependence would repair this identification. Equation 230 is a third definition: for a scalar derivative \(\beta I\) on an \(N\)-dimensional domain, the ordinary trace is \(N\beta\), not \(\beta\). That trace identity and a concrete disagreement are checked. Infinite-dimensional traces additionally require a trace-class operator, domain and regularization prescription. None is provided here.

If \(k\) is literally a stable integer topological class, continuous variation on a connected scale interval keeps it constant; the existing continuous-discrete-invariant theorem already covers this obstruction. If it is a continuously varying holonomy parameter instead, it must be distinguished from the integer class. Calling either quantity a running coupling does not compute a physical beta function.

Page 207 calls \(\tau_1\) a real part, while p.209 writes \(\omega_1=t_1-i\tau_1\). Its coordinate role and sign convention must be made consistent before it is used as an RG parameter.

**Price:** define and prove the reduction and integration maps, choose the scale coordinate and coupling normalization, distinguish derivatives from finite differences and traces, and perform at least one complete threshold calculation.

## 2. A positive gap does not remove the ultraviolet tail

**Source: 207:39–44; 208:3–29, 38–47; 214:20–33.**

The statement on p.208 is mathematically wrong as a general inference from compactness and a positive spectral gap. A gap is a lower separation from zero; it is not an upper bound on eigenvalues. On the compact circle, the nonconstant Fourier modes have Laplacian eigenvalues \(n^2\), with gap one and no upper bound. The new module reuses the existing Mathlib Fourier maps on the quotient circle, derives their actual second derivatives, and proves both the positive lower bound and arbitrarily large eigenvalues of nonzero modes. This is not a finite list standing in for the full family. The coordinate identification of minus the second angular derivative with the circle Laplacian is an explicit geometric bridge.

The scalar Laplacian also has a constant zero mode; obtaining a strictly positive lower bound requires removing its kernel or specifying a different operator. The manuscript has not done that in this paragraph. Earlier checks of the supplied \(S^9\) spectrum and of the non-summable sphere Green trace provide additional relevant obstructions; they are not reimplemented here. Compactness does not make a field's mode count finite.

Consequently, neither ultraviolet finiteness of the path integral nor the absence of counterterms follows. A defined regulator and estimates or cancellations for the actual interacting amplitudes are still required. Topological invariance, compactness and nonperturbative notation do not replace that analysis.

The cylindrical-measure assertion repeats an unfinished construction from p.205. One needs a compatible projective family, positivity or a specified complex-measure alternative, suitable extension/tightness hypotheses, a treatment of gauge stabilizers and the relation to BV/BRST data. The existing incompatible-finite-marginals witness shows why independently specified finite measures do not automatically assemble. No new measure is constructed on pp.206–215.

Reference 245 can now be identified: [Sacasa-Céspedes, arXiv:2508.00885v1](https://arxiv.org/html/2508.00885v1), whose affiliation and bibliography support the attribution to Costa Rica and its citation of Nielsen. This limited attribution is valid. Its citation is not an independent verification of the present path integral, and its separate framework has not received a full proof audit here. Add its identifier to the bibliography; do not describe the reference as missing or nonexistent.

**Price:** separate infrared gaps from ultraviolet estimates, retain zero modes explicitly, construct the measure, and prove finiteness for specified observables and interactions.

## 3. Propagators and monodromy need operator and scattering data

**Source: 207:3–37; 208:12–15; 214:26–33.**

The operator \(\hat\tau=\hbar k(-i\partial_\theta)\) is ambiguous between multiplication by \(k\) and functional calculus in the angular momentum operator. Specify which, the domain, boundary conditions, reality and self-adjointness. If \(k\) varies with the angular coordinate, ordering matters. Even a self-adjoint generator gives unitary evolution for real time; arbitrary complex-time continuation is not unitary. The existing checked example \(\|\exp(-1)\|\ne1\) already defeats that general assertion.

The three-entry bracket in equation 228 is not a defined inner product or matrix element. A repair might be \(\langle\phi_x,U(t,t')\phi_{x'}\rangle\), but the time argument, units in the exponent, states and normalization must then be supplied. An evolution kernel is not automatically the Green inverse of the kinetic operator: one must state the differential equation, delta source and causal or other boundary prescription.

A scattering matrix further requires an asymptotic state construction, interaction dynamics, appropriate limits and normalization. Monodromy supplies transport data; preservation of the physical inner product requires an appropriate Hermitian connection and identification of that product. Topological invariance alone does not imply the optical theorem or agreement with QFT amplitudes.

The later appeal to Chern–Simons Wilson loops and Jones polynomials does not identify four-dimensional energy- and angle-dependent scattering amplitudes. A Gaussian integral is exact for a quadratic action; this does not show that the full displayed action is quadratic. Finite-dimensional topological state spaces require their surface and level to be specified and do not imply a finite local field-mode expansion on a compact sphere. Perturbation theory is also not restricted to ultraviolet-divergent theories.

**Price:** define the operator, evolution and Green problem, then derive the scattering prescription and its unitarity. Restrict exact-solvability statements to the theory and observables actually solved.

## 4. Connection, Planck time and resonance condition

**Source: 207:42; 209:3–46.**

For the printed form
\[
 A=i\sum_{j=0}^4(\bar z_j\,dz_j-z_j\,d\bar z_j)
\]
on the unit sphere, evaluation on the fundamental vertical vector \(v=iz\) gives \(-2\), rather than one in the usual real-valued normalization for the action \(z\mapsto e^{it}z\). Lean checks an actual unit point in five complex coordinates, its vertical tangent vector and the value \(-2\). The standard real form is \((2i)^{-1}\sum(\bar z\,dz-z\,d\bar z)\); changing the generator convention is possible only if the period, charge and Chern normalization are changed consistently. The printed connection, covariant derivative and first Chern number have not been reconciled.

Equation 231 uses an anti-Hermitian-style \(iF/(2\pi)\) convention, whereas p.209's \(A\) is real-valued. A globally defined connection on the total bundle is not a global base potential for a nonzero Chern class. Identify the base two-cycle and descended curvature before applying the integral. Orientation conventions may change signs; they do not silently remove the factor of two.

The formula \(t_P=\sqrt{G\hbar/c^5}\) is dimensionally correct. The accompanying number \(1.616\times10^{-35}\,\mathrm{s}\) is not. [CODATA 2022, table of constants, PDF p.45](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf) gives \(t_P=5.391247(60)\times10^{-44}\,\mathrm{s}\); \(1.616255(18)\times10^{-35}\) is the Planck length in metres. Lean bounds the ratio of the printed and supplied correct time values between \(2\times10^8\) and \(4\times10^8\). The fluctuation law itself remains an imported phenomenological relation: citing an analogy does not derive it from this connection.

The degree of \(e^a\wedge T^b\wedge F\wedge\chi_{ab}\) is five if \(\chi_{ab}\) is a zero-form, so integration over \(S^5\) is not rejected merely by degree counting. Its tensor type, spin contraction, dimensions and gauge invariance still need specification. A divergence equation \(\nabla_\mu T^{\mu a}=J^a\) alone supplies neither a hyperbolic wave operator nor preservation of cohomology. The objects in the proposed fluctuation operator, including \(\pi_{\mu\nu}\), and the degree/type of \(D\) need definitions before its sum and equation can be checked.

Finally \(\langle D\delta\Phi,F\rangle=0\) does not generally imply \(F(\delta\Phi)=0\). If \(F\) is identified with a covector, this says \(F\circ D\) vanishes on the variation. A two-coordinate swap \(D\), variation \((0,1)\) and covector selecting the second coordinate give \(F(D\delta\Phi)=0\) but \(F(\delta\Phi)=1\). Lean checks that actual matrix/covector example. If \(F\) is instead the curvature two-form, the printed pairing and proposed kernel must first be typed; that ambiguity is not resolved by the counterexample.

**Price:** repair the normalization and units, define all field types, derive the propagation equation, and supply the extra operator relation needed for the kernel inference.

## 5. Complex time does not itself settle fluid regularity

**Source: 209:47–54; 210:3–17.**

The general claim of smooth global complex-time solutions and a well-posed real-time projection requires an equivalence with the stated Navier–Stokes initial-value problem, a domain containing the required real times, incompressibility, initial data, energy estimates and control of the projection. These are not given here. Analytic continuation along paths avoiding a singularity does not remove that singularity: \(u(z)=1/(1-z)\) illustrates the distinction. The already checked real polynomial-ODE blowup witness is relevant to the insufficiency of smooth local evolution, not a Navier–Stokes counterexample.

A smooth restriction of a smooth solution remains smooth wherever that restriction is defined. Turbulence and sensitive dependence do not by themselves mean loss of differentiability. Conversely, naming turbulence a projection effect supplies no error estimate or global continuation theorem. Shock formation, vortex shedding and laminar instability are different mathematical phenomena; an identification with changes of bundle sections needs a model for each.

Reference 247's full text was unavailable through the attempted PhilArchive/PhilPapers routes (HTTP 403). No independent verification or rejection of that separate proof is claimed. Pin the exact version and theorem; references 248–249 also require identifiable manuscripts. The present manuscript's global-regularity claim remains unverified.

**Price:** supply the exact PDE equivalence, projection and global estimates; separate regularity, chaos, turbulence and shock claims.

## 6. The quantum tensor does not establish the proposed vacuum signals

**Source: 210:18–39; 211:3–22; 212:3–30.**

For a normalized differentiable state family, the QGT is a positive semidefinite Gram tensor after removing the state-parallel derivative. A circle connection alone does not determine that state family or the real quantum metric. The printed identification of that metric with affine torsion, and of band-state geometry with spacetime geometry, is additional input. Berry curvature is infinitesimal curvature; it is not identical to every finite-loop holonomy.

The sign of the imaginary part is convention dependent and is not treated as an error by itself. The norms \(|g|\) and \(|\Omega|\) in equation 233 have no defined coordinate or norm convention. There is a useful conditional consistency test: if the intended two-parameter components are \(g_{11}=g_{22}=w^2\), \(g_{12}=0\), \(\Omega_{12}=w\), then
\[
 Q=\begin{pmatrix}w^2&iw/2\\-iw/2&w^2\end{pmatrix},\qquad
 (1,i)^*Q(1,i)=2w^2-w<0\quad(0<w<1/2).
\]
Lean checks Hermiticity, the quadratic value and its sign. Such a matrix cannot be a QGT Gram matrix. This is a conditional obstruction to that component reading, not an unconditional disproof of the undefined norm notation. Repair requires specifying the state family and components, and checking positivity.

Equations 234–236 have dimensionless acceleration factors \(aT^2/L\) and \(aT/c\), but their prefactors and coupling to the apparatus are not derived from a field equation or effective interaction. The scalar dependence on arm length does not determine a transverse phase profile. A beam-steering derivation must connect a transverse eikonal gradient to the wavevector; differentiating with respect to the baseline is not that derivation. Wavelength independence and equal effects for photons and neutral matter require separate demonstrations.

The assertion that torsion-free GR always gives zero vacuum polarization rotation is too broad: [Sereno's GR calculation](https://arxiv.org/abs/astro-ph/0401295v1) studies gravitational rotation of polarization from an isolated source. This does not predict a nonzero signal in every laboratory configuration. It requires the claimed null baseline to specify the metric, observer frames, paths and subtraction procedure. A residual rotation is not uniquely evidence for this model.

[Sala et al., primary preprint](https://arxiv.org/html/2407.06659v1) concerns nonlinear magnetoresistance in LaAlO3/SrTiO3 interfaces. Its model has a nonzero quantum metric even when Berry curvature vanishes; a planar magnetic field activates the response discussed there. It does not report the proposed accelerated vacuum-interferometer signal or establish a universal spacetime connection. The claim of direct confirmation on p.212 must be withdrawn or replaced with the much narrower material result.

[Deng et al.](https://arxiv.org/abs/2508.12893v2) study dispersive optical media and a magnetoplasmon-polariton example; the published article is PRL 136, 066301 (2026), rather than the bibliography's incomplete 2025 journal entry. [Yang's perspective](https://arxiv.org/abs/2512.24553v1) discusses material QGT reconstruction and its limitations. Neither source supplies the missing universal vacuum-response map.

References 259–260 also need metadata repair. The relevant [Kang et al. primary paper](https://arxiv.org/abs/2412.17809) is titled “Measurements of the quantum geometric tensor in solids.” The [Kim et al. author publication record](https://physics.snu.ac.kr/en/boards/news?bbsidx=14706&md=v) identifies “Direct measurement of the quantum metric tensor in solids” as Science 388, 1050–1054 (2025), not Science 389, 987–991 with the listed author names. These are targeted attribution checks, not complete audits of the cited experiments.

**Price:** construct a positive QGT from specified states, derive the effective interaction and apparatus response, establish the GR baseline, and keep material evidence separate from the unproved spacetime identification.

## 7. Correct table arithmetic, unsupported sensitivity claims

**Source: 211:23–39; 212:13–20; 214:38–41; 215:3–33.**

Using the table's supplied \(C=4.238\times10^{-6}\), \(D=4.922\times10^{-9}\), \(c=299792458\) m/s, \(g=9.81\) m/s² and listed durations and lengths, all fifteen entries lie within the ordinary half-unit rounding intervals of their printed two-significant-digit values. Three Lean theorems each verify all five rows using exact rational arithmetic. This verifies substitution and rounding, not the fundamental derivation of \(C,D\), their uncertainties, or the physical formulas.

The free-fall row is not justified by the cited apparatus. [Müntinga et al., main paper and supplementary drop-tower description](https://arxiv.org/pdf/1301.5883) give 4.7 s as the capsule free-fall duration, with residual acceleration at parts per million of local \(g\). The interferometer pulse sequence and atom expansion occupy defined portions of that interval. Equation 234 instead asks for an arm's proper acceleration. A freely falling arm has zero ideal proper acceleration; putting \(g\) in that slot requires a specified supported element, force or relative-trajectory calculation. Treat the \(a=g,T=4.7\) row as a hypothetical substitution, not an established ZARM configuration.

The AION-labelled rows have the same need to identify whose acceleration and which pulse-sequence interval enter. Their exact proposed operating parameters and angular-response sensitivities have not been independently validated in this pass. An atom-interferometer phase sensitivity cannot simply be assigned as an angular-deflection sensitivity for photons.

A noise amplitude in rad/\(\sqrt{\mathrm{Hz}}\) is not directly a detection threshold in rad without a measurement bandwidth, integration time and response function. The asserted reach of AION, MAGIS, ZAIGA, nanoradian polarimetry, Belle II and CLIC needs a specified observable, uncertainty budget and proposal reference. No such reach is certified here.

The p.212 falsification table also mixes the bench phase and polarization values with the AION-10 steering value. Label each setup. Null thresholds must specify confidence, systematic controls and the fixed auxiliary assumptions under which the model predicts a detectable effect. Table 15's cavity frequency range, phase-systematic bound and cosmic bundle-cycle correlation similarly lack a complete observable-to-geometry map. A frequency interval alone cannot be universal without cavity radius, dispersion and boundary conditions.

**Price:** keep the checked arithmetic; replace apparatus labels and claimed reach with derived response models, validated parameters and explicit statistical thresholds.

## 8. Neutrino comparison: corrected index, incorrect direct-test claim

**Source: 212:31–45; 215:40–51.**

Here the larger splitting is labelled \(\Delta m_{31}^2\), correcting the earlier \(\Delta m_{32}^2\) mismatch. Reuse of the existing exact mass-square identities gives
\[
 \Delta m_{21}^2=0.000074888364,\quad
 \Delta m_{31}^2=0.002459615916,\quad
 \sum_i m_i=0.059282\ {\rm eV}.
\]
The new comparison theorem verifies that both splittings fall within the intervals printed on p.212, and that the sum lies below the supplied 0.12 eV bound. The roughly \(-0.2\sigma,+0.2\sigma\) offsets are consistent with these supplied inputs. The mass formula's derivation and independent numerical replay, and the cosmological assumptions behind the sum bound, remain separate obligations.

Beta-decay endpoint experiments constrain an effective mass \(m_\beta^2=\sum_i|U_{ei}|^2m_i^2\), not the lightest mass by itself. [Project 8's collaboration proposal](https://arxiv.org/abs/2203.07349v1) states a 40 meV sensitivity goal. [KATRIN's 2025 result](https://www.katrin.kit.edu/1271.php) reports a 0.45 eV bound. Neither result supports the assertion that these experiments will directly test \(m_1=0.97\) meV. Inferring \(m_1\) needs the mixing weights and splittings as well as adequate sensitivity; do not equate the observables.

An established inverted ordering would contradict the stated normal-ordering prediction. A sufficiently high lightest mass is also a sufficient falsifier, but the paper must not treat its loose 0.01 eV criterion as an uncertainty on the exact prediction.

The later \(S^9\) “curl” formula needs an actual operator. The ordinary three-dimensional vector curl cannot simply be used in nine dimensions; \(*d\) on one-forms has degree seven there, whereas a degree-preserving middle-form construction is different. The supplied spectral checks from the neutrino review remain relevant. Assigning three fiber weights does not prove that they give three physical neutrinos, and electric neutrality does not establish absence of all gauge couplings. The energy \(\hbar c\lambda/R_9\) must be identified with \(mc^2\), or an explicit natural-unit mass convention adopted.

**Price:** retain the corrected conditional comparison, derive the eigenmode/particle map, and specify the actual mass observable and experimental sensitivity.

## 9. Electron and muon comparisons require correction

**Source: 213:3–19; 215:34–39; bibliography 247:22–26.**

[Fan et al.'s measurement](https://arxiv.org/abs/2209.13084v2) implies
\[
 a_e=1.15965218059(13)\times10^{-3}.
\]
The manuscript's \(1.159652181(13)\times10^{-3}\) uses an uncertainty \(1.3\times10^{-11}\), one hundred times the cited \(1.3\times10^{-13}\). For the literal predicted point \(1.159652180\times10^{-3}\), the offset from the measured central value is \(59/13=4.538\ldots\) experimental standard deviations. If that prediction was rounded to the nearest \(10^{-12}\), its allowed rounding interval instead has a minimum offset \(9/13=0.692\ldots\). Lean checks all three facts. Thus the claimed \(0.08\sigma\) does not survive the corrected input even under this rounding convention. Do not declare the unrounded model excluded from the rounded table alone: supply its additional digits and theory/input uncertainties. Reference 263 also has the wrong author list; the cited measurement is by X. Fan, T. G. Myers, B. A. D. Sukra and G. Gabrielse.

For the muon, the [2025 collaboration result](https://arxiv.org/abs/2506.03069v1) distinguishes the FNAL combined result \(1165920705(148)\times10^{-12}\) from the world average \(1165920715(145)\times10^{-12}\). The paper uses the latter central value, calls it the final FNAL measurement, and gives 146 instead of 145. Its predicted \(1165920747\times10^{-12}\) has a world-average offset \(32/145=0.221\ldots\) experimental standard deviations; that rounded comparison is valid after relabelling.

[WP25](https://arxiv.org/abs/2505.21476v3) gives \(116592033(62)\times10^{-11}\), while [WP20](https://arxiv.org/abs/2006.04822v2) gives \(116591810(43)\times10^{-11}\). Against the same world-average central value, the absolute-residual ratios are \(385/32=12.03125\) and \(2615/32=81.71875\). The factor twelve is reproducible; 107 is not. These are ratios of central-value distances, not significance or model-selection scores; the theoretical uncertainties must also be considered.

The predicted shift relative to WP20 is \(2.647\times10^{-9}\), and relative to WP25 is \(0.417\times10^{-9}\). Neither is p.215's \(2.3\times10^{-9}\). Its quoted \((2.51\pm0.59)\times10^{-9}\) is not the same comparison as the 2025 table. Name and date the experimental average and SM baseline rather than mixing them. Lean checks the exact arithmetic on the supplied primary-source numbers. The proposed tau value remains an unevaluated prediction with an unverified sensitivity claim, not an observed agreement.

**Price:** correct the measurement metadata and uncertainties, retain enough prediction digits, propagate input/theory errors, use one declared comparison baseline and independently replay the proposed formula.

## 10. Dark-sector and uniqueness claims remain conditional

**Source: 213:20–39; 214:3–19, 34–37; 215:52–59.**

The dark-sector list repeats earlier claims whose geometric source and stress-tensor derivations failed or remain incomplete. A first Chern class alone does not fix a metric-dependent stress tensor or constant \(w=-1\). A conditional spherical \(1/r^2\) density can give a flat rotation curve, but the actual proposed source has not been derived. Flux integrality alone does not fix every velocity amplitude across galaxies.

Theorem 78 concerns a proposed rotation-curve construction; it is not a theorem excluding all dark matter particles or indirect signals. That exclusion is an extra model postulate. Null searches with finite sensitivity do not establish nonexistence of particles with unspecified couplings. Likewise, shared inputs and normalization parameters can correlate the proposed observables; independence must be defined and checked, not inferred from using different apparatus.

Agreement with a finite collection of measurements can support a specified model under stated alternatives and uncertainties. It does not prove that its topology is the only viable one. The cross-regime torsion and holonomy identifications on p.215 are useful proposed consistency tests only after the maps, units, coefficients and joint uncertainty model are supplied.

Section 16.2 starts at 215:57–59 and continues on p.216. Its distinction between inputs, calibration targets and predictions is not yet completely read or assessed. Keep this continuation explicitly open.

## Evidence and remaining work

The new module is `lean4/GaugeRenormalizationPredictionObstructions.lean`, with 23 checked declarations. The receipt binds the source, unchanged reused neutrino module, compiled import and dependency configuration. All declarations report only `propext`, `Classical.choice` and `Quot.sound`. No Rust implementation was duplicated. The existing graph validator remains the owner; the graph mapping now records these pages with explicit versus inferred support distinguished.

This pass does not certify the full cited literature, the manuscript's physical interpretation, the numerical mass and coupling programs, or the entire source transcription. Next: continue from p.216, including the unfinished input/calibration section, while retaining the earlier mapping and review gaps.


## Mapping follow-up

The provisional ledger contains 212 assessments. All 421 substantive fragments are assigned; 26 running headers, page numbers and isolated manuscript line numbers are separately classified. There are 28 explicit named-statement or equation-reference links and 279 marked inferred support links. No new named statement or decomposition is inferred from the section headings or tables. All 23 new declarations and the reused checks are linked with their scope limits. Three earlier flavor-comparison assessments now retain their original verdicts in history alongside the corrected empirical-input account. Section 16.2 remains a partial continuation. Bibliography tokens are preserved, but the full reference audit remains open.
