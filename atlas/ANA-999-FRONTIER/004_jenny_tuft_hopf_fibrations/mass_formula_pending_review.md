# Mass formulas and coupling claims: PDF pp. 116–125

This continues the provisional audit through p. 125. All ten extracted pages and their rendered images were read. The trefoil torsion rows on pp. 119 and 122 extend beyond the right page edge; their mathematical formula is recoverable, but the complete visible row layout is not verified. Selected appendix passages on pp. 221–226 were consulted to check the numerical claims; those pages have not received a full review. The original PDF and raw extraction remain unchanged. A source-fragment ledger accompanies this review; neither its coverage nor the Lean witnesses establish complete semantic or physical validation.

## 1. Theorem 51 does not establish a unique helicity coefficient

**P1, p. 116, extracted lines 3–49.** The hypotheses do not define the allowed class of functions of the invariants or fix the action, measure and field normalization. The three factors in the proposed coefficient therefore need separate derivations.

The first factor again equates a Chern–Simons level, an orbit self-linking number and total holonomy. These are different data. The generation cutoff and the stated self-linking were already challenged in the preceding review. The second factor asserts that the Clifford torus is invariant under all of SU(2) left and right translations. This is impossible: left translations alone act transitively on SU(2). Any nonempty left-invariant subset is the entire group. The generic group statement is checked in GaugeTorusSpectralChecks.left_invariant_nonempty_eq_univ; identification of the unit three-sphere with SU(2) is a written geometric import. Invariance under a smaller torus subgroup is a possible corrected statement, but does not prove uniqueness of a helicity normalization.

An orbit being contained in a torus does not fix the amplitude of its field. Scaling the field by two preserves its unparametrized trajectories and multiplies nonzero quadratic helicity by four. Nor does it establish the printed product of an orbital integral and a transverse scale. A repair requires an actual normalized eigenfield and an integral calculation, including the extension away from the torus.

The third factor omits the nonzero logarithmic term from the printed positive-branch zeta derivative. Equation (90) on p. 120 restores that term, making this an internal inconsistency, not merely a disagreement with an external convention. The Gaussian sign on p. 116 is also wrong: if log det B = −ζ′(0), then log Z = −S₀ + ζ′(0)/2, up to a specified measure normalization. A unit-modulus framing phase cannot yield the real factor exp(ζ(3)/(24π²)) without an additional continuation or normalization prescription. GaugeTorusSpectralChecks.framing_phase_not_positive_dressing checks that obstruction for positive real strength.

The decomposition 4π² = Vol(S²)·π uses a unit two-sphere and a half-period fiber range. The standard Riemannian Hopf submersion from the unit three-sphere instead has base radius 1/2 and fiber period 2π. A chosen connection can still have helicity 4π²; the printed area-times-range explanation needs its metric, connection and period conventions stated consistently. The final multiplication giving a = 6√2 exp(ζ(3)/(24π²)) is correct conditional algebra. It does not prove that the three factors are forced.

**Repair cost:** specify admissible actions, field normalization, framing convention and Gaussian measure; replace the false symmetry statement; compute the helicity and determinant with those choices. A finite algebraic repair cannot supply those missing geometric and physical steps.

## 2. The determinant in equation (89) contradicts its claimed dependence on n

**P1, pp. 116–117 and 119–121.** The manuscript now defines a third spectral selection: all positive modes j ≥ n with full multiplicity j(j+2). This is neither a single continuous fiber weight nor the earlier congruence selection j ≡ 0 modulo n. The geometric identification with a lens quotient remains unproved.

For the newly printed series itself, the finite-tail calculation is valid. Define

    Zₙ(s) = ζ(s−2) − ζ(s) − Σ₀≤j<n j(j+2)/(j+1)^s.

On Re(s)>3 this is exactly the infinite series in (89). At zero,

    Zₙ′(0) = Z₁′(0) + Σ₁≤j<n j(j+2) log(j+1).
    log detₙ₊₁ − log detₙ = −n(n+2) log(n+1).
    det₂/det₁ = 1/8;       det₃/det₁ = 1/52488.

These identities, including the convergent series relation and complex derivative, are kernel checked using the existing Mathlib zeta function. They are not a new implementation of zeta. The common constant cancels in both ratios. Under the additional positive-Gaussian interpretation, the corresponding partition-function ratios would be 2√2 and 162√2, respectively; this last physical identification is not part of the Lean theorem.

The exact first difference is not the first difference of a quadratic polynomial with coefficient −ζ(3). Summing its growth gives order −n³ log n for the log determinant, not a quadratic plus a bounded remainder. The asymptotic order is a written comparison argument, while the recurrence and small-n ratios are checked. A large-n approximation also cannot be treated as an exact formula at n = 1,2,3 without a remainder bound. Cheeger–Müller does not remove the need to identify the twisted complex and its determinant factors.

The β n(n+1)/2 term has the same polynomial order as ζ(3)n², despite being called subleading. Its ζ(5) coefficient is attributed to an uncomputed heat coefficient. The actual zeta in (89) has shifts zero and minus two, plus a finite subtraction; it does not supply a derivative at minus four. A local heat coefficient alone does not establish the asserted global determinant correction on every shell.

**Repair cost:** choose one operator and sector definition, determine its complete multiplicities and domains, and calculate its determinant. Either retain (89) and replace the mass derivation, or replace (89) with a justified spectrum and recompute. The numerical mass model cannot be retained merely by changing a sign or absorbing one common constant.

## 3. Transverse factors and mass extraction remain modeling choices

**P1, pp. 117–121.** Equation (82) has the correctly typed three-form A ∧ ⋆BA, unlike the earlier A ∧ ⋆dA. This repairs a local type error, not the indefinite signed-curl Gaussian or its gauge/domain problems. The action on p. 117 omits the explicit half used on p. 120, so measure and determinant normalizations must be reconciled.

Equation (84) defines φ as a determinant ratio. A Gaussian partition-function ratio would carry its inverse square root. Inserting φ directly into a mass needs an additional observable map. No covariance calculation derives a fluctuation amplitude α, its division into six equal units, or the exponential exp(nα/6). Multiplying one factor α per winding gives αⁿ, whereas adding nα/6 to a logarithm gives the claimed exponential; these are different prescriptions. The small-α expansion requires nα/6 to be small and is not uniform in n.

Similarly, the determinant value does not determine a pole of a propagator. The existing finite positive-matrix witness already separates determinant data from spectral data. A particle mass requires a specified propagator, physical parameter and pole prescription. The listed six scalar factors do not encode complete spectral information. The three-term winding decomposition also leaves unexplained why all other weights are absent.

**Repair cost:** supply the field/sector definition, gauge fixing, fluctuation covariance, determinant-to-observable map, and controlled approximation. Treat the displayed mass formula as a proposed model until those obligations are discharged.

## 4. The trefoil regularization argument contains a false root count

**P1, p. 119 lines 41–54; pp. 121–122 and 125.** The trefoil polynomial t²−t+1 does vanish at exp(iπ/3). It has one other root, not n−1 = 2 other roots at n = 3. GaugeTorusSpectralChecks.trefoil_quadratic_unique_other_root proves uniqueness of that other root conditional on any chosen root of the printed quadratic. The claim Φ₂ₙ(t)=t²−t+1 for general n is also false. Thus the printed root-count justification for replacing an exponent 1/2 by 1/n fails at the case it is intended to explain.

The published [Dubois paper, §6.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9EA68AEAF526449023C6DB7AA5BBFE28/S0008439500004483a.pdf/non_abelian_twisted_reidemeister_torsion_for_fibered_knots.pdf) treats sign-determined nonabelian torsion with cohomological normalization. Its irreducible SU(2) trefoil computation gives −1/3. This is a different object from the manuscript's proposed positive regularization of an abelian Alexander zero; it supplies no identified map to 3 raised to 1/(3−σ₃√2). The mismatch is a missing identification, not a direct numerical contradiction between two definitions of the same invariant.

A tubular boundary being topologically a torus does not give it the metric radius of the Clifford torus. The proposed shift of the denominator by σ₃√2 requires an actual boundary operator and calculation. On p. 125 a different trefoil quantity, 2/3, is called both torsion and a normalized character, again without a relation to the lepton invariant. Unknot and Hopf-link torsion values also require a representation and basis/regularization convention, not just a knot label. Poincaré duality does not by itself multiply a determinant exponent by four.

**Repair cost:** identify the coefficient representation, twisted complex, boundary conditions and cohomological bases; handle the nonacyclic point explicitly; prove any comparison with analytic torsion or characters. The root-count and metric substitutions must be removed.

## 5. The displayed empirical agreement is overstated

**P1, p. 122 lines 8–14, compared with p. 112.** The printed muon prediction is 105.661 MeV. The cited [2024 PDG listing](https://pdg.lbl.gov/2024/listings/rpp2024-list-muon.pdf) reports 105.6583755 ± 0.0000023 MeV. Even the lowest value rounding to 105.661 at three decimal places exceeds the reported mean by more than 900 reported experimental error units. The exact rational inequality, including the rounding interval, is kernel checked. This refutes agreement within that experimental error; it is not a combined experimental-and-theoretical significance estimate, since no theory uncertainty was supplied.

The [2024 tau listing](https://pdg.lbl.gov/2024/listings/rpp2024-list-tau.pdf) gives 1776.93 ± 0.09 MeV. The manuscript compares to the older 1776.86. The displayed prediction remains compatible with the newer error bar, but the advertised near-exact central-value comparison is not the cited edition's comparison.

The electron row is labeled an anchor, conflicting with the assertion that v alone fixes all masses. The targeted appendix passages sharpen this conflict: p. 221 lines 4–9 claim all diagnostics are resolved; p. 223 lines 26–29 print fixed strings reporting an unanchored scale offset and then an electron-anchored comparison; p. 226 lines 10–21 print different residuals and explicitly unfinished corrections. These strings are not computed assertions. The appendix code has not been executed in this audit, and the boxed formulas have not yet received an independent numerical replay. Its own reference table on p. 221 already distinguishes the newer and older tau values.

For the bosons, the displayed Z pull and combined χ² do not reproduce exactly from the rounded inputs on p. 123. Unrounded predictions could explain the small differences, so this is an evidence request, not an established arithmetic defect. **Repair cost:** publish the actual evaluated inputs, unrounded outputs, rounding policy, uncertainties and any calibration. Remove the muon error-bar claim; separate anchored and unanchored predictions and recompute the tables.

## 6. Boson factors lack the required boundary and statistical derivations

**P1, pp. 122 and 124–125.** The closed-three-sphere SU(2) Chern–Simons partition function does not automatically become a scalar partition function on a knot exterior with torus boundary. Boundary states, representations, framings and normalization are missing. Multiplying that scalar by v is an additional mass prescription.

The dual Coxeter number of SU(2) is two, but that fact does not establish a contribution −α per charged generator to this determinant. The source then says the boundary-density correction is 1/(4π) per Coxeter generator, while the displayed exponent adds it only once. A heat-kernel calculation and multiplicity count are needed.

The displayed sine ratios are valid conditional arithmetic. Their interpretation mixes an unshifted level k for W and H with k+2 for Z; a consistent quantum Wilson-loop calculation is absent. The continuous replacement r by r+√3α/(2π) is not an integer SU(2) Chern–Simons level. It needs to be labeled and justified as a different effective or analytically continued model. A normalized character is not automatically a Reidemeister torsion or a knot invariant of the required connection.

Finally, a bosonic versus fermionic determinant sign depends on the integration variables and action. The preceding lepton integral also used an ordinary one-form Gaussian. Renaming the particle does not make those variables Grassmann-valued. No operator computation supplies aB or ζB. **Repair cost:** define the boundary quantum theory, physical observables and statistics, then compute these factors with common conventions.

## 7. Bundle topology does not fix all gauge couplings

**P1, pp. 123–124, Theorem 54.** A trivial bundle can have nonzero curvature. On the trivial U(1) bundle over the two-torus, take A = i sin(x) dy. Then F = i cos(x) dx∧dy is nonzero, while its total Chern period is zero. This is a written smooth counterexample, not yet a Lean differential-form theorem. Further, multiplying a gauge kinetic term by any positive coefficient leaves the bundle's Chern class unchanged. Quantizing a period does not determine that coefficient.

Gauss–Bonnet supplies the curvature integral 4π, but not the identification of a coupling ratio with dim SU(2)/(4π). An inner product on the gauge algebra, hypercharge normalization and kinetic coefficients are extra data. The subsequent formulas for g and g′ are conditional algebra; the SI expression for e must be reconciled with the natural units used in the dimensionless formulas.

The [PDG 2024 electroweak review, Table 10.2](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-standard-model.pdf) lists the low-scale MS angle as 0.23873 ± 0.00005, the Z-scale MS angle as 0.23129 ± 0.00004, and the on-shell angle as 0.22348 ± 0.00010. These are scheme-specific quantities. The manuscript's different values need their actual editions and definitions. Subtracting an observed angle from 3/(4π) defines a residual; it does not predict a spectral correction.

A discrete spectrum can still contain infinitely many growing eigenvalues and produce an ultraviolet divergence. Discreteness alone proves neither finiteness nor absence of renormalization-group dependence. The later Theorem 74 remains unread here. Likewise, c₁ of a U(1) bundle does not force the stated SU(3) second Chern number without an extension map. Substitution into (103) gives αs = 4αeff/(3π). The claimed value near one therefore requires αeff near 3π/4, not an unspecified small electromagnetic coupling. No mode sum establishes the proposed decrease to 0.118.

**Repair cost:** retain independent kinetic parameters until an explicit construction fixes them; define schemes and physical probes; calculate the finite or divergent sums and their scale dependence. Separate those missing calculations from fitted residuals.

## Scope and next obligations

The module now has 21 successfully checked declarations, 13 more than its preceding receipt, with only propext, Classical.choice and Quot.sound. The source-bound receipt preserves the earlier check. No manuscript-wide Lean proof, numerical mass replay, complete corrected edition, or acceptance score is claimed. Continue from p. 126, then return to preliminary-only page ranges, appendix code, source references and the final completeness audit.

## Newly exposed source-reference cycle

The source graph contains the cycle Theorem 45 → Theorem 51 → Theorem 52 → Theorem 45, and the longer route through Theorem 50. Pages 104:19–20 and 107:9–10 cite the later mass theorem; p. 116:17–21 uses the generation cutoff; p. 119:31–32 uses the helicity theorem. These are source cross-references in proof passages. The first two might be intended as nonessential comparisons rather than premises, so this does not by itself prove unavoidable logical circularity. The repair is to make that distinction explicit and supply the independent geometric derivations already missing.

The existing Rust validator refused the uncondensed graph with Cycle. Every original node and edge is preserved in source_dependency_graph.json. source_dependency_cycles.json retains all five internal references and two explicit cycle witnesses. claim_dag.json now displays the four named statements under one cycle node for external dependency routing, retaining their individual statement-decomposition links. Its successful structural replay certifies only this condensed view; it must not be reported as proof that the source argument is acyclic.
