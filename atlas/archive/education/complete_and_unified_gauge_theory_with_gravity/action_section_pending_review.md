# Action and connection foundations: substantive review of pages 56–65

Status: provisional review, awaiting human review. All 450 extracted fragments on these ten pages have been read against the page images. Figure 9 has ten boxes and nine downward arrows; Table 4 has ten rows. The preceding preliminary note is preserved verbatim, with its hash, in action_foundation_reading_receipt.json. Initial atomic mapping is recorded in action_foundation_claims.json and action_foundation_claims.md: 283 assessments cover 424 substantive fragments, with 26 layout fragments separately classified. Final semantic atomic completeness remains open. The source PDF and raw extraction are unchanged.

The valid associated-line-bundle transport formulas are retained. They do not identify a connection with a coexact section, a tangent frame or an eigenvalue problem. Twelve new Lean declarations check selected algebraic consequences; existing bundle, Hodge/Hessian, spectral, torsion-quadratic and numerical results are reused. Geometric constructions, analytic domains, physical identifications and quantum dynamics retain separate proof obligations.

## 1. What Figure 9 actually asserts (56:3–33)

The diagram orders these ten assertions: nonzero first Chern class; contact; horizontal distribution; connection as gauge potential; coexact forms as horizontal potentials; a Reeb eigenfield; unique curl; a connection eigen-equation; equality of frame/potential transport with Beltrami flow; and particle masses. All nine arrows are claimed to be forced.

Some individual objects exist in the standard round Hopf model, but existence in that model does not establish every forcing arrow. A Chern class does not determine a connection, metric or everywhere nondegenerate curvature. A horizontal distribution is connection data subject to equivariance. Coexactness is a differential condition, whereas horizontality is pointwise. A Reeb vector is vertical. An operator, its argument and an eigenvalue are different mathematical types.

The displayed higher-dimensional Reeb identity also has a degree problem: for a one-form on dimension 2n+1, star d gives a (2n−1)-form. It can equal a multiple of that one-form as written only at n=1. Higher-dimensional identities involving powers of dα require a different formula. The final Kaluza–Klein attribution imports an action, mode decomposition, normalization and a physical mass interpretation. Naming that framework does not supply those constructions here.

**Repair price:** type every node and arrow, distinguish the standard chosen round Hopf connection from a consequence of the Chern class, and state each dynamical and observational bridge. The ten boxes and all cited references must remain separately traceable in the ledger.

## 2. Orthogonal connections and horizontal lifts (57:4–9)

Given a principal action preserving a Riemannian metric, the metric-orthogonal complement to the vertical distribution defines a principal connection. On the round Hopf bundle this is the standard contact distribution. These are valid conditional facts.

The existence of an invariant metric does not make an arbitrary connection equal to that orthogonal connection. Connections form an affine family. Nor is a rank-two horizontal distribution a single vector field with a single flow: a horizontal lift is specified after choosing a curve in the base and an initial point. Calling all such curves the Beltrami flow supplies no differential equation or eigenvalue.

**Repair price:** specify the selected connection and base paths, then prove any restricted relation to solutions of a particular curl equation. The reference to a knotted Maxwell construction is not itself such a theorem.

## 3. Coexact does not mean horizontal (57:10–15, 57:42–44)

The equation δA=0 says coclosed, not in general coexact. On the closed round three-sphere the missing harmonic one-form term vanishes, so coclosed and coexact one-forms agree. This still does not impose A(R)=0.

A direct counterexample is the standard Hopf contact form α on unit round S3, with orientation chosen so that star dα=2α. Since the codifferential on two-forms is star d star, one has

\[
\alpha=\delta(\tfrac12\star\alpha).
\]

Thus α is coexact, but α(R)=1. Its metric-dual vector is vertical, not horizontal. A full principal connection form must reproduce the vertical generator; a horizontal tensorial one-form vanishes on that generator. They cannot be the same form. Local gauge potentials on the base, or differences between connections, must be distinguished from the full principal connection form.

The existing pointwise Lean checks in GaugeIntroductionChecks and GaugeGroupGravityChecks cover the incompatible horizontal/Reeb evaluations. The Hodge identity and global round-sphere realization above remain written geometry.

**Repair price:** retain the genuine coexact domain for curl, define any horizontal subdomain separately and prove it is invariant under the operator. Hodge duality alone also does not make an arbitrary torsion tensor coexact.

## 4. What Proposition 4 proves (57:17–38)

For the Hopf principal U(1) bundle P over S2 and the associated Hermitian line E, each p determines a unitary frame ι_p of E at its base point, after fixing the representation and associated-bundle convention. The horizontal lift of a given base curve transports this frame. Differentiating a section's components in the transported frame gives the covariant derivative. Holonomy is obtained from the endpoint displacement of the lifted loop. Items (i), (ii), and this part of (iii) are standard conditional constructions.

This identifies P with the unitary frame bundle of E. The full complex frame bundle instead has structure group C×. Neither is the oriented orthonormal tangent frame bundle of S3. The proposition supplies no proof that horizontal lifts are Beltrami eigenflow lines.

**Repair price:** restrict the title to the associated line's unitary frames; retain the transport formulas and remove the unsupported identification with curl dynamics. No criticism of the valid formulas is needed.

## 5. Remark 21 changes bases and fibers (57:39–50)

Left translation does trivialize the cotangent bundle of SU(2), and the round three-sphere is parallelizable. An oriented orthonormal tangent frame bundle can consequently be presented as S3×SO(3), with the indicated trivial spin lift S3×SU(2).

These bundles are over S3, whereas the associated line in Proposition 4 is over S2. Their fibers and total dimensions differ. A section of T*S3 is a covector field; a section of the oriented frame bundle is a full frame. Coexact forms are not pointwise fibers of a vector subbundle defined merely by imposing δA=0. Via a metric one can embed the dual contact distribution as covectors annihilating the Reeb field, but that is a separate pointwise condition.

**Repair price:** give maps between specified bundles over specified bases, with their representation and rank data. A shared use of the word “frame” does not prove gauge–gravity unification.

## 6. Contact data, coframes and torsion (58:4–23, 62:30–40)

The finite complex Hopf bundles and their universal limit are legitimate constructions. Identifying their gauges, shell reductions, matter and gravity is additional structure. A gauge choice is ordinarily a local section of a specified principal bundle; “cross-sections on the total space” needs an explicit new projection.

A contact distribution does not select a unique coframe. A round metric selects a Levi-Civita connection, but coframes retain orthogonal gauge freedom and other metric-compatible connections have contorsion freedom. With an orthonormal coframe and its Levi-Civita connection, de^A+ω^A_B∧e^B is zero even though the Hopf first Chern class is nonzero. Nonzero Hopf curvature is not the same tensor as tangent-bundle torsion.

The source uses a frame-valued torsion two-form T^A and a scalar contact three-form T=α∧dα. Their degree and coefficient types differ. Equating them or transferring a Hodge identification between them requires an explicit map.

**Repair price:** define the tangent/associated bundle, soldering form, chosen connection, metric and allowed variations. A contact connection with torsion can be specified, but its torsion must be calculated rather than inferred from c1 alone.

## 7. The unified algebra and the twelve generators (58:12–16, 58:24–41)

The Pauli and Gell-Mann generator formulas, with Hermitian-generator conventions and their factors of i, describe familiar representations. They do not prove the claimed uniqueness of the shell actions or select particle representations. The earlier group-action and obstruction-class criticisms remain relevant.

Distinct simple ideals in a specified reductive decomposition commute because their bracket lies in their zero intersection. Killing-form orthogonality by itself does not imply commutation: distinct orthogonal basis vectors in su(2) can have a nonzero bracket. The center also has zero Killing form, so its orthogonality cannot select the hypercharge normalization.

One must distinguish an SU(2) subgroup embedded in SU(3) from a separate commuting weak SU(2) factor. The nested subgroup need not commute with all eight color generators. The prior “entwine” noncommutation claims and the twelve commuting Standard Model generators can coexist only after specifying which factors and brackets each claim concerns.

The algebra so(2n+1) also cannot carry twelve independent generators on every shell: so(3) has dimension three and so(5) has dimension ten. A tower restriction could have different content at different n, but the source must state that construction. The quotient by Z6 and a nonzero bundle-lifting obstruction require an actual principal bundle and obstruction calculation; a bare c1 label does not establish them.

**Repair price:** provide one consistent group, representation, reduction and embedding diagram, including central identifications and shell restrictions. The existing exact Rust Lie-algebra and Gell-Mann implementations were inspected; no duplicate implementation was added.

## 8. A functional is not an equation, and its variables matter (59:5–29, 60:62–63, 62:39–47)

Equation (15) defines a proposed functional. The condition δS/δA=0 is its equation of motion once a field domain and admissible variations are defined. A single symbol A can package multiple independent components, so calling the condition one equation does not itself derive relations among their couplings.

The source alternates between an independent connection, a contact datum from which e and ω are induced, and independent variations with respect to both e and ω. These are different variational problems. If fields are functions of α, stationarity on that restricted family tests only variations tangent to the family. In general it does not imply stationarity under all independent field variations. For example S(x,y)=y is stationary on the family (t,0), while its y derivative is one.

**Repair price:** state independent fields and constraints, or give the induced-field maps and apply the chain rule. Deriving the conventional component action is then a separate calculation, not a consequence of writing several symbols as components of A.

## 9. The contact prefactor gives Term I the wrong degree (59:11, 62:45, 64:42, 65:3–8)

On dimension m=2n+1, T^A∧star T_A already has degree m. If α is the contact one-form, the printed prefactor makes degree m+1 under exterior multiplication, and the result is zero as a differential form. Without exterior multiplication the product is not a defined scalar top-form. Page 65 explicitly says that this contact prefactor supplies the required degree, so the conflict is present in the argument, not only its typography.

The later torsion theorem uses a scalar coefficient. Reading the prefactor as a scalar repairs this degree defect, but conflicts with page 63's identification of α as the connection one-form and does not establish uniqueness or Einstein dynamics.

**Repair price:** use a separately named scalar coefficient, or supply a different explicitly contracted top-form. Preserve the printed expression in the transcription rather than silently repairing it.

## 10. Term III has an uncontracted internal index (59:15, 60:46–61, 62:45)

For Lie-algebra-valued F, the form α∧F∧(dα)^(n−1) remains Lie-algebra valued. Integration does not produce the scalar action claimed here until an invariant linear functional is supplied.

Infinitesimal adjoint invariance of a linear functional ℓ gives ℓ([x,y])=0. If brackets linearly span the sector, ℓ vanishes. The new Lean theorem proves this implication with the spanning hypothesis explicit. The matrix trace of every commutator also vanishes. For ordinary traceless simple matrix sectors, an invariant linear trace cannot supply the advertised non-Abelian interactions. A central component may survive; that does not generate all color and weak matter vertices.

Even before that obstruction, the display supplies no spinor, Grassmann, flavor or Higgs variables in Term III. If α is fixed and the connection components are inserted linearly, F=dA+A∧A is at most quadratic in those components; further field maps are needed to obtain the displayed cubic and quartic scalar interactions.

**Repair price:** supply a correctly typed invariant pairing and all fields. Pairing two curvatures or using additional representation-valued matter changes the action and must be acknowledged.

## 11. Killing forms do not fix all quadratic terms (65:18–24, 65:44–47)

For a compact reductive Lie algebra, invariant symmetric bilinear forms include arbitrary symmetric bilinear data on the center, as well as independent scales on the simple ideals. For a compact simple real algebra the invariant form is one-dimensional, conditional on the representation and invariance class. This is narrower than the claim for every compact group.

In particular, the Abelian Killing form is zero. The new Lean checks use Mathlib's actual Killing form and exhibit the positive invariant pairing B_a(x,y)=a x y on the one-dimensional real Abelian algebra for every a>0. It is not a scalar multiple of the zero Killing form. Thus “Killing normalization on U(1)” cannot determine a nonzero Maxwell term.

**Repair price:** specify a positive central pairing, relative simple-factor scales, generator conventions and the physical normalization of fields and charges. A mathematical trace convention is not, by itself, a derived measured coupling.

## 12. Degree counting does not exhaust the action (63:40–46, 64:38–65:32)

The alternative

\[
\alpha\wedge\operatorname{Tr}(F\wedge F)\wedge(d\alpha)^{n-2},
\qquad n\ge2,
\]

has degree 1+4+2(n−2)=2n+1. It is gauge invariant with an invariant quadratic trace. The source itself acknowledges this contact pairing on page 65, but does not show it equals a linear combination of its three displayed terms. Calling it classified by Term III does not prove equality to a term linear in F.

For fixed α, scaling F separates a quadratic expression from a linear one. On a higher Hopf shell the canonical Abelian curvature already provides a nonzero top contact power, so a vanishing rank-one c2 cannot dismiss the expression. On S3, a four-form does vanish for dimensional reasons; that valid low-dimensional observation does not extend unchanged to higher shells.

The theorem's proof continues on page 66. Its later exhaustiveness step is already assessed in action_operator_review.md; this review does not treat the page break as the end of the argument.

A separate energy-uniqueness sentence begins at 65:48–49 and ends at 66:3: it singles out Yang–Mills by second-order Euler–Lagrange equations. The existing p.66 ledger assesses the adjacent instanton/index-theorem claims; it does not prove this energy-uniqueness claim. The continuation in [action_interaction_review.md](action_interaction_review.md), section 4, now rejects the unqualified uniqueness assertion using a nonlinear gauge-invariant energy with second-order equations. A restriction to quadratic curvature is an additional premise. The new mapping records the complete sentence and its continuation without treating the page break as a defect.

**Repair price:** define the allowed local fields, derivative order, polynomial degree, symmetries and equivalence modulo exact forms, then classify that class. Any new restriction excluding this candidate must be stated and justified.

## 13. Metric dependence and the gravity identifications (58:9, 63:41–43, 65:9–17)

For a fixed k-form and metric rescaling g↦r²g, the integrated Hodge norm scales as r^(m−2k). For a two-form on odd dimension m, this is r^(m−4), which is generally nonconstant. The presence of Hodge star therefore needs an explanation before this is called metric independent. If the metric itself is made a function of other variables, its variation must be included; it has not disappeared.

The TEGR comparison is with a specific combination of three torsion contractions, not the bare norm. [Maluf, equations (25)–(27)](https://arxiv.org/pdf/1303.3897) gives coefficients 1/4, 1/2 and −1 and the boundary-divergence relation to scalar curvature. The existing matrix counterexample and written global construction in action_operator_review.md already address uniqueness of the frame-valued torsion quadratic.

The Rarita–Schwinger identification also lacks the needed fields and contractions. [Torres-Gomez and Krasnov, section 3.1, equation (17)](https://arxiv.org/pdf/1212.3452) explicitly uses a spinor- and Grassmann-valued one-form, its conjugate, a soldering form and an antisymmetric derivative contraction. That is a useful primary comparator, not a full verification of manuscript references [120] and [121]. The Deser–Zumino report was located, but its PDF was blocked by a browser challenge and was not read. No full equivalence to its action is claimed here.

**Repair price:** choose the gravitational variables, signature, connection constraints and correct contractions; derive the equations including boundary terms. For a supergravity claim, also supply the spinor representation, statistics and local symmetry.

## 14. The displayed kinetic terms omit the Maxwell cross term (59:49, 60:4–6)

Writing D_μν=∂_μA_ν gives

\[
-\tfrac14F_{\mu\nu}F^{\mu\nu}
=-\tfrac12D_{\mu\nu}D^{\mu\nu}
+\tfrac12D_{\mu\nu}D^{\nu\mu}.
\]

The second term is absent from the printed photon expression; the gluon and vector kinetic lines require the corresponding check. The new exact matrix witness takes the symmetric derivative table D=I₂: its antisymmetric curvature is zero but Tr(DᵀD)=2.

This is not merely a pointwise objection to integration by parts. On an Euclidean patch choose a nonconstant smooth compactly supported scalar φ and A=dφ. Maxwell curvature is identically zero, while the integral of the derivative-squared term is a nonzero multiple of the squared Hessian norm for a suitable φ. The omitted term cannot be discarded as a pure boundary term without further conditions.

A gauge-fixing term or an explicitly imposed gauge constraint can account for such simplified kinetic expressions. Page 62 instead says gauge-fixing terms are absent.

**Repair price:** restore the full invariant kinetic terms, or state the gauge-fixed action and its quantization. Metric and sign conventions must be fixed before auditing all remaining coefficients.

## 15. The neutral quark current has a relative axial error (60:51–54)

With the displayed common prefactor ig/(4c_w), the neutrino and electron lines fix the vector/axial convention

\[
(v,a)=(2T_3-4Qs,\;2T_3),\qquad s=\sin^2\theta_W.
\]

For the up and down members of a weak doublet this gives

\[
(1-\tfrac83s,\;1),\qquad(-1+\tfrac43s,\;-1).
\]

The printed quark lines instead give (4s/3−1,1) and (−2s/3+1,1). The down axial coefficient is wrong for every s. A common nonzero sign or normalization of γ5 cannot convert two equal printed axial coefficients into the opposite doublet coefficients while retaining the lepton convention.

Four new Lean declarations verify the lepton convention, both quark coefficient formulas, the all-s down-current mismatch and the common-convention obstruction. These are exact representation-coefficient comparisons, not a complete Standard Model formalization. The same source error recurs in the later expanded action.

**Repair price:** fix the coefficients under one convention and derive them from the stated representations. The continuation in [action_interaction_review.md](action_interaction_review.md), sections 1–3, now verifies all eight displayed cubic/quartic pure-gauge coefficient groups under one explicit convention. This positive result does not repair the neutral quark current.

## 16. Spinor kinetics and statistics are additional obligations (59:38–47, 60:19–61, 61:18–26)

On S3 the cotangent fiber is the spin-one adjoint representation under frame rotation. Having SU(2) as a manifold, or invoking Peter–Weyl decomposition of functions, does not automatically turn a chosen coexact one-form into a spin-one-half fermion with Grassmann statistics. A Clifford module and an intertwining map to a Dirac operator need to be constructed.

The display also calls 1+γ5 a projector. If γ5²=1, its square is twice itself; the normalized projector is (1+γ5)/2. Vertex coefficients can absorb a factor, but that does not make the unnormalized matrix idempotent. The proposed α↦−α change leaves α∧dα unchanged on S3, so it is not the claimed chirality-sign argument by itself.

The Higgs is described as a scalar mode while the operator domain on S3 is coexact one-forms. Spin, mode and representation maps are needed for that identification. Its self-couplings and fermion couplings are displayed rather than derived from the three-term action here.

**Repair price:** specify representations, statistics, field maps, kinetic operators and normalized overlaps. Reuse the earlier mass-spectrum and chirality audits rather than treating these labels as new derivations.

## 17. The generalized curl requires parity and domain corrections (60:19–45, 61:12–17, 62:21–29)

On a (2n+1)-manifold, star d preserves n-form degree. This explains the middle-degree choice; it does not follow merely from the contact distribution having dimension 2n. A restriction to horizontal forms still needs a well-defined invariant domain.

For n even, including S5 and S9, star d on middle-degree forms is formally skew-adjoint. [Bär, Lemma 2.1 and Definition 2.2](https://arxiv.org/pdf/1702.02044) inserts i in these dimensions to obtain the self-adjoint curl on complex forms. The unrestricted operator is not elliptic because it annihilates exact forms; its coexact constrained realization has the relevant spectral properties. The source's unconditional ellipticity and self-adjointness statements need these distinctions.

GaugeFiveSphereObstructions already checks the algebraic skew-adjoint consequences and the even-degree action identity under explicit Stokes/Leibniz hypotheses. Those results are reused. Choosing i star d changes the displayed operator and must also be carried through the mass formula and real/complex field conventions.

**Repair price:** define the Hilbert domain, inner product, parity-dependent factor, constraints and boundary conditions before using spectral or perturbation theorems.

## 18. Strong CP does not follow from rank-one c2=0 (61:42–62:7, 65:28–32)

A complex line has no second Chern class. This does not say that its curvature square vanishes. In Chern–Weil notation, c2 involves a combination of (Tr F)² and Tr(F²); for rank one those terms cancel. Tr(F²) by itself can represent a nonzero multiple of c1². On CP2 the hyperplane class has a nonzero square.

For an SU(3) bundle, the trace-square expression has the usual second-Chern interpretation with a chosen normalization. The source changes to a U(1) structure group without supplying the map that would transfer this conclusion to the color bundle. Even a vanishing topological integral in one sector would make that contribution vanish; it would not algebraically force its coefficient θ to be zero.

The physical strong-CP parameter also requires the quantum color and fermion theory and its chiral mass phases. Those are not supplied by the rank of an unrelated line bundle.

**Repair price:** define the color bundle and representation, retain the full Chern–Weil polynomial, and derive the quantum parameter and allowed sectors. The existing polynomial/Chern and determinant-information-loss checks are reused with their stated interpretation limits.

## 19. The zero-Chern/contact implication is too strong (63:3–11, 63:32–34)

The standard Hopf contact form satisfies dα=2π*ω_FS with a matching normalization convention. This is a fact about that selected connection and metric.

On the same nontrivial Hopf bundle, change the connection by a pulled-back one-form supported in a base chart. Choose its exterior derivative to cancel the original curvature on a smaller chart. The Chern class is unchanged, but the modified connection is not contact there. Thus c1≠0 does not force every connection to be contact.

Conversely, on the trivial circle bundle S1×T2, with periodic coordinates θ,x,y, set α=dθ+sin x dy. It reproduces the circle generator and is invariant under that action, but

\[
d\alpha=\cos x\,dx\wedge dy,\qquad
\alpha\wedge d\alpha=\cos x\,d\theta\wedge dx\wedge dy
\]

is not identically zero, even though c1=0. It vanishes at some x, so this is deliberately not a globally contact connection over a closed base. It refutes the source's stronger assertion that the three-form vanishes identically. The new derivative check verifies only the sine coefficient at zero; the bundle/form construction is written mathematics.

**Repair price:** distinguish topology, selected curvature, pointwise nondegeneracy and global contact. A genuine prequantization theorem must state its symplectic curvature and integrality hypotheses.

## 20. Table 4 lists inputs as if they were conclusions (63:12–28)

The ten rows require different qualifications:

| Row | What remains valid or supplied | Missing cost |
| --- | --- | --- |
| α | Standard Hopf connection after normalization | Select the connection; c1 alone does not select it |
| dα | Curvature of that connection | Fix Fubini–Study and circle conventions |
| ξ | Its kernel; orthogonal for the selected round data | Distinguish all other connections and coexactness |
| R | Circle generator/Reeb field for the selected form | Restrict the printed curl identity to its valid degree |
| e,ω | Coframe and connection choices/constructions | State gauge freedom, connection choice and variations |
| T^A | Covariant exterior derivative of a coframe | Nonzero c1 does not force tangent torsion |
| F | Curvature once a group and connection are supplied | Define the unified algebra and bundle |
| β-shell coefficients | Normalizations can be assigned | Central pairing and relative scales are not forced by Killing forms |
| B | Specified curl realization | Fix parity/domain; exclude lower-order alternatives if claiming uniqueness |
| n | Integer Fourier character or shell index once defined | Neither is automatically the fixed bundle's Chern class |

A Fourier mode label can vary while a given Hopf bundle's Chern class remains fixed. Overloading n as shell dimension, winding and Chern number conceals this distinction. The table's references are locators, not independent proofs of each row.

## 21. The claimed full Standard Model derivation remains incomplete (61:5–11, 62:8–15, 63:29–64:25)

The ten-page display repeats the earlier claim that every conventional term is obtained with no choices. The typed-action, variable, kinetic and neutral-current defects above already prevent that conclusion as printed.

Page 64 points to equations (6)–(11), although the local component action is numbered (16)–(21). That reference needs correction independently of the mathematics. Einstein–Cartan dynamics, vector masses, Clebsch–Gordan overlaps, the Higgs identification and the generation threshold each require their own derivation, already examined in the corresponding later review sections.

Absence of ghosts or gauge-fixing terms is not a defect in a purely classical gauge-invariant action. It becomes an obligation when claiming a conventional quantum gauge theory or using a gauge-fixed component expression. A gauge-orbit measure or another demonstrated quantization must replace, rather than merely omit, the usual construction.

**Repair price:** produce one typed component calculation, with field maps and convention choices, and then a separate quantization. The existence of a proposed classical spectral operator does not establish QED, QCD or electroweak quantum dynamics.

## 22. Mass, mixing and Higgs assertions reuse later obligations (61:12–41, 64:12–21)

The assignment of shells to leptons, quarks, gluons and neutrinos is physical input until the representation and observable map is derived. An unperturbed coexact curl kernel does not provide the claimed zero modes on higher odd spheres with vanishing middle cohomology; a perturbation must be explicitly defined and its kernel proved.

The W/Z relation, 246220 MeV threshold, CKM/PMNS cycles and Higgs couplings refer to later calculations. The calibration, flavor, five-sphere and neutrino reviews already distinguish supplied scales, exact arithmetic, failed formulas and observational comparisons. Their receipts are reused rather than converted into a new claim that every mass is within error. In particular, the checked bottom-quark interval counterexample survives the rounding convention recorded in GaugeFiveSphereObstructions.

The Higgs–fermion equality to m_f/v is explicitly presented as a prediction still to be calculated. Preserve that honest conditional status rather than silently making it an established coefficient.

**Repair price:** connect each displayed quantity to its actual formula, units, normalization, independent inputs and observational uncertainty. A determinant is not by itself an individual eigenvalue.

## 23. The observer and energy arguments import their conclusion (64:26–37)

The 3+1 conclusion assumes atoms, the electron-shell assignment, bound color-singlet nucleons, propagation on S3 and a time construction. Counting dimensions after these assignments is conditional; it does not derive those assignments from a bare Hopf bundle.

Likewise, a determinant weight exp(−ζ(3)n²), an eigenvalue, a mode's energy and an experimental production threshold are different quantities. Higher-shell motion as charge or flavor change needs a dynamical map. “Only S3 modes are accessible” also needs a precise meaning given ordinary production and detection of neutrinos and hadrons.

The three residual numerical orders are claims to map to their later calculations, not new independent measurements or derivations.

**Repair price:** define observer states, propagation, energy and detector coupling. Keep the already audited determinant and prediction formulas separate from these interpretations.

## 24. Formal status and order of repair

GaugeActionFoundationChecks contains twelve new checked declarations: zero Abelian Killing form; invariant and positive central pairings; their nonproportionality to the Killing form; the bracket-spanning obstruction to invariant linear functionals; zero trace of matrix commutators; the symmetric-derivative kinetic witness; lepton and quark neutral coefficients; the down-current mismatch; the common axial-convention obstruction; and the derivative used in the trivial-bundle example. The last example's global geometry is not formalized by that derivative theorem.

Existing modules supply the horizontal/Reeb contradiction, subgroup/action distinctions, torsion quadratic counterexample, norm Hessian, skew-curl consequences, determinant information loss, calibration and flavor evidence. Existing Rust exact matrix and Lie routines remain the owners of those implementations; this pass adds no Rust implementation.

Repair the bundle and field types first, then the scalar top-form action and admissible variations, then the kinetic/vertex coefficients, operator domains and physical maps. Formalizing a corrected conditional result does not retroactively prove the printed stronger theorem.

The initial pp.56–65 atomic ledger and graph mapping now account for all 450 raw fragments, the ten diagram boxes and ten table rows. Final semantic completeness remains open. The cubic/quartic pure-gauge component audit is now supplied in action_interaction_review.md. Complete citation support, full geometric formalization, quantum construction and the final corrected readable edition remain open. The earlier “next unread page 116” notices are historical; forward reading has already reached the bibliography.

## 24. Retained gauge interactions and the energy-uniqueness counterexample

The [action continuation](action_interaction_review.md) closes the nine explicitly pending assessments: eight coefficient groups in (16)–(17) match the normalized curvature-square expansion; the unrestricted energy-uniqueness sentence on pp.65–66 fails for the written |F|²+lambda|F|⁴ energy. Sixteen Lean declarations check the local algebra, weighted index exchange, normalization/conjugation and real derivatives. The bundle-level variation and integration argument remain written, and the claimed physical origin remains unproved.
