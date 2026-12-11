# KcsA binding pilot: observed result

**Unadmitted; AuthorityEffect: None.**

Acquisition status: **INCOMPLETE**. Retained 27/960 candidate receipts; 0 met the frozen convergence criteria.

Model screen: **MODEL_UNVALIDATED**. Physical prediction gate: **not passed**. Search target over all six complete systems: **not established**.

The elapsed-clock ledger exceeded its deadline by **881.09 seconds** during a long tool/host interruption. Its cause was not independently established. The worker refused further evaluations when control resumed. The run is not described as satisfying an eight-hour wall-clock ceiling. Postmortem reporting and replay use retained data only, with zero additional backend evaluations.

## Physical accuracy and model screen

| Ion | Predicted distance (Å) | Distance error (Å) | Interaction energy (kcal/mol) | Energy error (kcal/mol) | Result |
|---|---:|---:|---:|---:|---|
| K | 2.620 | 0.020 | -17.899 | 0.099 | Pass |
| Na | 2.242 | 0.018 | -24.641 | 0.341 | Pass |
| Ba | Not estimable | Not estimable | Not estimable | Not estimable | ValueError:DIMER_NONCONVERGED |

These reference values were used in fitting the ion force field. Agreement is a consistency screen, not independent validation. The Ba dimer stopped on the declared polarization/convergence criterion; no equilibrium distance or energy error is invented for it.

The finite-difference force checks passed for all three ion–water systems. A passed force calculation does not imply that channel minimizations converged.

## Numerical coverage and search

| System | Recorded | Converged / admissible | Random queries | Space-filling queries | Omega queries | Reduction vs strongest baseline |
|---|---:|---:|---:|---:|---:|---:|
| 1K4C-Ba | 0 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |
| 1K4C-K | 27 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |
| 1K4C-Na | 0 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |
| 1K4D-Ba | 0 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |
| 1K4D-K | 0 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |
| 1K4D-Na | 0 | 0 / 160 | Not estimable | Not estimable | Not estimable | Not estimable |

Every policy used seeds 0–19 and the same feasibility flags. Every oracle lookup counts, including cached numerical failures. Query savings refer only to the finite table; physical acquisition time is separate. No target can be defined for a condition with zero converged energies, so its search performance is not estimable.

Failures: CANDIDATE_EVALUATION_LIMIT: 3, DEADLINE: 1, GRADIENT_OR_POLARIZATION_LIMIT: 23.

## Barium geometry

**1K4C:** No eligible barium basins; distances to predicted basins are not estimable.

**1K4D:** No eligible barium basins; distances to predicted basins are not estimable.

Primary 1K4D/S4 median distance: Not estimable Å. Primary threshold 1.5 Å; sensitivity outcomes at 1.0, 1.5, 2.0 Å are retained in `report.json`. The five related structures are repeated observations, not independent experiments.

Predictions were sealed before the reserved structures were downloaded. Alignment used only filter backbone atoms. Missing or rejected predictions do not imply that experimental barium binding is absent.

## Resource use and evidence

Cumulative active runtime: 29681.09 / 28,800 seconds. Backend energy/force calls: 73,775 / 1,000,000. Paid API calls: 0. Cloud cost: $0. The platform was NVIDIA RTX 3050 Laptop GPU, OpenCL double precision, with one worker and four numerical CPU threads.

Candidate acquisition time: 29007.62 seconds. Table search time: 0.978 seconds. These are different measurements, not a runtime speedup ratio.

The first preparation failed when serializing a NumPy boolean. The second prepared a CPU backend after an ambiguous OpenCL selection. The third froze the RTX 3050 but stopped after 160 candidates because the driver reordered platform indices between processes. The fourth binds physical platform/device names and records the resolved indices in every candidate receipt. All earlier time and evaluations were inherited; all attempt files are retained.

Frozen source revision: `95a3fe7f8339c99174cea24b5578c6a647c483f4`. Manifest: `274efa3877adfab99155155c3b6302379f71488ee824d7bbea9a224d6ac26892`. Final receipt: `4e0939f07334f16538fb9d38110ef8c98a609cdbd340460c718349e722a00b3e`.

The full Cargo target was attempted with `-j 1` and remains blocked by six existing errors in `omega_functional`. Five direct Rust kernel tests and 19 focused Python tests passed. Four evidence mutations were detected: altered force-field bytes, swapped ion labels with a rehashed receipt, barium coordinates shifted by 10 Å, and a removed candidate receipt. The exhausted budget refused a new session. All 415 prior claim-hygiene evidence files are unchanged. Exact logs and final replay evidence accompany this report.

## Interpretation

This run tests the specified numerical protocol. Nonconvergence and polarization failures prevent physical and search-performance conclusions for uncovered conditions; they do not refute barium binding or establish that the published force field is generally inaccurate. Changing the minimizer, polarization constraints, water treatment or tolerances requires a new identified experiment with new frozen predictions.

The result concerns conditional isolated-cluster potential energies. It establishes no binding probabilities, conductance, blockade rates, gate accessibility or planarian adaptation.

![Energy profiles](energy-profiles.png)

![Search comparison](search-comparison.png)

![Numerical coverage](numerical-coverage.png)
