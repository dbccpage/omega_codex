# Calibration, conclusion and numerical appendix: provisional review

Scope: PDF pp.216–225 in full, plus the numerical-suite continuation at p.226 lines 3–22. Page/line references use the preserved extraction coordinates in source_units.jsonl, not the faint manuscript line numbers. All eleven pages were rendered and inspected. Some long code comments/strings at the right edge of pp.222–223 are clipped; extraction supplies those tails, which are not claimed as fully visually verified. The original PDF and raw transcription are unchanged. Individual claim decomposition and graph integration are pending.

This review is not acceptance of the manuscript. The numerical replay evaluates printed formulas, conditional on their coefficients and physical identifications. Agreement with a reference is not a derivation of that formula, and a conditional normalized residual is not a complete statistical test.

## 1. Inputs, calibration and the conclusion

At 216:3–39 Table 16 classifies v, c, hbar, e, alpha and G as numerically fixed predictions from topology only. At 221:5–8, 34 and 37 the appendix instead explicitly supplies v = 246220 MeV as its single empirical input. At 225:5–6 it also supplies hbar, c and an MeV-to-kilogram conversion. These last quantities include unit definitions and truncated conversion constants; they should not all be called independent empirical fit parameters. But reading their numerical values into the program does not derive their SI values.

Repair: list measured scale inputs, unit conventions, mathematical constants, supplied spectral coefficients, apparatus settings, theory outputs and comparison data separately. At fixed dimensionless coefficients the mass formulas are proportional to v and G is proportional to v^-2. The Lean scale/anchor identities record this algebra. A topological normalization of a Chern class is not itself a dimensional mass calibration. Existing scaling obstructions remain applicable.

The table's statement that apparatus choices do not alter the theory is reasonable. Interpreting its “Set SNR” entry as their only effect is not: the preceding interferometer equations explicitly depend on length, area and interrogation time. They are predictions conditional on an apparatus, not apparatus-independent numbers. A repair must propagate their uncertainties through the actual response.

The reproducibility claim at 216:40–49 exceeds this appendix. Its finite list of numerical formulas does not reconstruct every geometric spectrum, all figures, all state families or a quantum field theory. Label the numerical slice and distinguish formula evaluation from proof of its spectral premises.

The rhetoric at 216:50–217:14 asserts uniqueness, anomaly freedom and stochasticity without supplying the missing classification, probability or dynamics bridges. Earlier foundation, anomaly and measurement reviews apply. Literary quotations do not discharge those obligations. At 219:20–220:44 the theological prose, acknowledgments, dedication and poem are retained as editorial material, not converted into scientific propositions or treated as evidence. This review makes no biographical findings about the named people.

## 2. Theorem index and repeated global claims

The index at 217:15–48 calls its Ref column a page reference, but the displayed numbers are theorem references: e.g. the lepton entry points to 52, and alpha to 66. Repair that label and resolve each reference against the actual theorem rather than using the table entry as a new theorem heading. Its “all within PDG” lepton and boson summaries do not follow from the printed appendix values below. The six-quark and neutrino-splitting arithmetic statements do hold for the appendix's supplied reference table; the geometric derivations remain a separate issue.

The conclusion at 218:4–17 and 219:3–19 calls charge quantization and gauge unification measured facts that uniquely imply this finite Hopf bundle. “Unification” needs an operationally specified observation and an actual classification theorem. Earlier reviews already distinguish a universal bundle, finite approximation, fixed base and physical gauge group. An equivalence relation, admissible class and exclusions are required before “no alternative” can follow. Falsifying one proposal does not falsify every unified theory without that missing exhaustive uniqueness premise.

At 218:18–21 the compactness-to-UV-finiteness inference remains false: the existing Lean circle family has a positive spectral gap and unbounded eigenvalues. At 218:22–26 the asserted metric-independent topological theory, exact GR reduction and singularity exclusion retain the earlier dynamics and regularity debts. The mass, constants, anomaly, dark-sector and measurement summaries at 218:27–38 do not repair their earlier proofs.

The statistical paragraph at 218:39–47 asserts thirty independent observables, a mean residual near 0.1 sigma, accidental agreement below 10^-24 and a Bayes factor near 10^30 despite a 10^-6 prior. The numerical replay already contradicts a universal small-residual summary for the listed formulas and supplied errors. However, the later Bayesian appendix has not yet been audited here. Preserve its claims as pending, not as a fully assessed likelihood calculation. Required work includes the exact observable list, dependencies, selection rule, theory-error model, alternatives, priors and marginal likelihoods. Bayes factor and prior odds must be distinguished.

## 3. What the numerical replay actually checks

The executable adapter code/rust/src/wdp/examples/replay_gauge_appendix.rs evaluates the real expressions in Appendix A, sections 1–10. It reuses engine_kernel's rational Interval and elementary functions and engine_quantum_physics's existing zeta3/zeta5 enclosures. No floating-point arithmetic, new transcendental-function implementation or duplicate zeta engine is introduced. The adapter widens intermediate results to a rational dyadic grid to bound denominator growth and asserts containment at every such step.

The report calibration_appendix_numeric_replay.json contains 39 exact rational endpoint pairs, including the constants, three zeta-derivative expressions, masses, mixing approximations and supplied comparisons. It also records two explicitly calibrated charged-lepton values. The three zeta derivatives are evaluated through the printed analytic identities, not independently rederived by that numerical computation. The earlier Lean zeta module supplies the separate identity/continuation discussion.

At the original replay checkpoint, the normal offline Cargo build failed because code/rust/.cargo/config.toml pointed to stale external patch paths. Direct rustc compilation used cached libraries, whose exact bytes remain bound in calibration_appendix_rust_receipt.json. The subsequent [source-build audit](calibration_source_build.md) compiles the unchanged adapter and full dependency crates from an empty target directory using a temporary package and a recorded lockfile. All three adapter tests pass and all 39 interval rows reproduce byte for byte. This closes the cached-library limitation for this replay; compiler/toolchain trust, full mathematical verification and incomplete engineering scores remain explicit.

The tests cover signed/extreme interval widening, a tiny positive square root, exp/log round trips including -281, invalid logarithm/root/division refusal, and an independent sine identity plus a false-value separation. An initially broad Planck-length interval exposed an insufficient absolute square-root tolerance; the adapter now requests 224 absolute bits for roots and the regression test checks a small positive root. This was a replay precision repair, not a change to the author's formula.

Working precision is not physical accuracy. The author's 40-digit setting does not supply missing digits for v, -0.41364, 1.748452, hbar or the mass conversion. Our output reports exact enclosures at the stated algorithmic tolerances; it makes no 40-correct-digit or full mpmath-execution-equivalence claim. Reference errors below are supplied experimental standard uncertainties only, with all printed theory inputs held fixed. Covariance and uncertainty propagation remain open.

## 4. Charged leptons and the fixed “accuracy” messages

The formulas at 222:45–223:20 give approximately:

| Quantity | Replayed value, MeV | Appendix reference | Conditional residual |
|---|---:|---:|---:|
| electron | 0.512185454295414 | 0.51099895069 ± 0.00000000016 | +7,415,647.53 sigma |
| muon | 105.906309508607 | 105.6583755 ± 0.0000023 | +107,797.40 sigma |
| tau | 1780.99003156020 | 1776.93 ± 0.09 | +45.11 sigma |

The relative errors are +0.232193%, +0.234656% and +0.228486%. Thus 223:27's fixed +0.22%, +0.24%, +0.23% string is only a rough, partially inaccurate summary. The continuation at 226:11 prints a different fixed set, +0.10%, -0.17%, -0.025%, that does not describe these formulas. The two messages are not calculated from the result dictionary.

The computed muon/electron ratio differs from the supplied ratio by +0.00245761%; tau/electron by -0.00369864%, not the latter printed -0.006% for this reference version. Anchoring the electron changes the scale and produces muon 105.660972166411 MeV (about +1128.99 supplied sigma) and tau 1776.86427774206 MeV (-0.73025 supplied sigma). The tau comparison supports the modest anchored statement in 223:29; the muon is still not within its quoted uncertainty. The measured electron used for anchoring is an additional calibration, not an independent successful prediction.

The Lean theorem one_tenth_percent_electron_error_exceeds_three_million_sigmas checks why a small percentage is inadequate at this precision. It does not formalize the full lepton transcendental formula. Missing finite-n corrections at 226:15–21 are explicitly unfinished and cannot support “all diagnostics resolved” at 221:9,21. Earlier determinant and torsion derivation failures are not cured by adjusting a scale.

Repair: compute every displayed deviation from the same versioned arrays; add a comparison policy that can report failure; supply uncertainty/covariance and the finite-n derivation before claiming precision agreement.

## 5. Alpha: an independent formal countercheck

The expression at 221:33 and 224:48 is

alpha = [9/(8 pi^4)] (pi^5/1920)^(1/4).

The replay gives inverse alpha = 137.036082448164… . The source's quoted comparison is 137.035999178 ± 0.000000021, a difference of about +3965.246 quoted sigma. The NIST 2022 recommended value is 137.035999177 ± 0.000000021; the last-digit correction increases the discrepancy slightly, rather than removing it. Source: [NIST complete 2022 constants](https://physics.nist.gov/cuu/Constants/Table/allascii.txt).

GaugeCalibrationAppendixChecks.lean independently defines this actual positive-root formula and proves its inverse fourth power, then proves

137.036082448 < inverse alpha < 137.036082449.

This uses Mathlib's proved 20-decimal pi bounds, not the Rust output or an assumed decimal value of alpha. Two further theorems prove a discrepancy greater than 3965 times the supplied uncertainty for both reference centers. These are kernel-checked mathematical statements conditional only on those experimental comparison numbers; the measurement itself is not proved by Lean.

The table's rounded 1/137.036 is not adequate evidence of precision agreement. Repair requires a justified correction to the actual formula or withdrawal of its precision/parameter-free empirical claim, not more computational digits.

## 6. Bosons, quarks and neutrinos: retain both agreements and failures

At 223:34–51 the replay gives W = 80367.085869 MeV, Z = 91185.101961 MeV and H = 125221.391742 MeV. These do not regenerate the printed table values 80369.5, 91187.8 and 125225. Against the supplied references the residuals are approximately -0.159, -1.449 and +0.194 sigma respectively. The Z value falls outside the stated one-sigma interval. The program's reference to a Section 11 diagnostic does not provide a numerical correction there; it prints a derivation-status paragraph.

All six quark mass intervals from 224:6–25 fall within the supplied one-sigma intervals, with largest absolute residual below 0.350. This is a positive conditional arithmetic result. Scheme, renormalization scale, correlated uncertainties, source provenance and the spectral-to-mass map are separate obligations; it is not a proof of six physical predictions.

The neutrino formulas at 224:30–43 give approximately (0.000969545201, 0.008708052845, 0.049604012253) eV. Their squared differences are 0.0000748901664495 and 0.002459618013657 eV^2, approximately -0.228 and +0.201 supplied sigma. These confirm the narrow two-splitting arithmetic statement, including the corrected 31 index. The spectral value -0.41364 is supplied, not computed by this suite; its precision and geometric derivation must be priced. Normal ordering is built into the assignment being checked, not uniquely inferred by this replay.

## 7. Gravity, cosmology, moments and mixing

At 225:5–11 the formula gives G = 6.67478451645e-11 in SI units and Planck length = 1.61631368835e-35 m. This reproduces the paper's coarsely rounded G quote. Against 6.67430e-11 ± 0.00015e-11, however, the conditional G residual is about +3.23 sigma. The sigma comes from the [NIST constants table](https://physics.nist.gov/cuu/Constants/Table/allascii.txt); the printed script only computes a relative deviation for G. The numerical units and conversion constants are supplied, not derived. Holding them fixed is a replay convention, not a propagated theory error.

At 225:16–19 the cosmological exponential gives 2.93961915521e-122. It agrees with the rounded 2.94e-122 quote. The claimed 1.7-sigma comparison is merely a fixed string here: no observational uncertainty or likelihood is evaluated in this section. This does not establish the earlier dynamical dark-energy interpretation.

At 225:24–35 the actual moment formula, with its own computed mass ratios, gives a_e = 0.00115965217994917… and a_mu = 0.00116592082211954… . The conditional pulls against the appendix table are approximately -4.92944 and +0.73370. The source appendix correctly uses the tighter electron error 1.3e-13, unlike the earlier p.214 prose. The earlier rounded a_e prediction was insufficient to determine an exact unrounded pull; this appendix now supplies a formula and a bounded replay. Its muon value differs from the 1.165920747e-3 printed earlier. The appendix's muon uncertainty also retains the previously identified 146-versus-145 last-unit issue. Correcting it slightly changes the pull; it does not turn this into the earlier stated 0.22-sigma calculation. The tau value 0.00117736467389667… reproduces the rounded quote, conditional on the formula, without a precision measurement validation.

At 225:41–45 the approximate mixing relations give |V_us| = 0.2232701834 and |V_cb| = 0.0426315212. Relative to the supplied comparisons these are about -1.537 and +0.664 sigma. The two Weinberg expressions give 0.238732414638 and 0.223200985631. They are different scheme-dependent expressions; the earlier renormalization/scheme bridge remains necessary. Two magnitudes and a real formula are not a full CKM matrix or a CP-violation derivation.

## 8. Code and reference repairs still required

The row function at 222:20–29 formats numbers and pulls. It does not assert tolerances or return a failing verdict. “FULLY DERIVED” and “ACCURACY ACHIEVED” are strings, not proofs or dynamic validation. A successful process exit therefore cannot establish experimental agreement.

The displayed program uses typographic apostrophes, and extraction strips indentation and interleaves line numbers. A runnable source artifact needs a reviewed transcription and source binding; the PDF's typesetting alone is not a byte-identical executable script. The adapter is an explicit mathematical transcription, not an assertion that the raw extracted Python ran unchanged.

Internal references also drift: section 6 says Theorem 56 for alpha, while the main text/index uses 66; section 8 labels the cosmological constant Theorem 66, while the index uses 79. These must be resolved individually, not silently relabeled as proof evidence. Likewise, “PDG 2024” labels should be replaced by dated per-entry citations rather than treating all historical values as one current table.

Repair costs are distinct: formatting and dynamic reporting are local edits; reference versioning and covariance require a documented data specification; missing spectra, determinant factors, torsion regularization, physical parameter identification and uncertainty bounds require mathematics or new modeling assumptions. The present replay supplies neither those assumptions nor a new repaired physical theory.

The source mapping now records 240 provisional assessments covering all 379 scientific/code fragments in this reviewed segment. Another 66 fragments are layout and 76 are editorial material; the latter classification does not verify quotations, attributions, funding or biography. The 441 relationships distinguish explicit references, inferred support, code dependencies and review evidence. The graph preserves the printed theorem references and labels proposed intended targets separately. Eight earlier assessments retain their prior versions alongside the new appendix findings. Every new formal declaration and all 39 numerical rows are linked with their evidence limits.

Historical next-step note: the Lean/statistics and bibliography continuations now supply initial coverage, and the later source-build audit closes the cached-dependency gap. Complete formalization and the final corrected readable edition remain open.


## Lean and Bayesian appendix continuation

The formal_bayes_pending_review.md continuation checks the reconstructed conditional classifier and ring/holonomy kernels without promoting them to physical completeness. The Bayesian appendix is now read: its listed counts total 22 rather than 30, its residual vector and covariance are absent, its likelihood convention and category factors are inconsistent, and its posterior gap is arithmetically wrong. The valid conditional lower bound is retained. Eight earlier ledger assessments preserve their prior versions alongside these findings; the introductory/foundation fragment and full physical-specialization audits remain open.

## Fresh source-build continuation

The [build receipt](calibration_source_build_receipt.json) records 161 compiler-artifact events across 105 compiled packages, with no pre-existing compiler artifact reused. The 4,611 recorded source/manifest hashes match before and after the build. Three adapter tests pass, and [the new output](calibration_appendix_source_replay.json) has the same SHA-256 as the original 39-row report. No formula, measurement input, source claim, Lean declaration or Rust implementation changed. This is independent reproduction from recorded current dependency sources, not proof of the original cached binaries’ historical build inputs.
