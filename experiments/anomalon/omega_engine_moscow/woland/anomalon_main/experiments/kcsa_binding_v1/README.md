# KcsA binding pilot v1

Local assessment of CHARMM 2023 Drude conditional potential energies and finite-table search. All results are **Unadmitted; AuthorityEffect: None**. No provider calls or cloud compute.

## Delivered status

The current evidence is `runs/pilot-004/report.json`, with a human report and figures in `delivery/`. It is **INCOMPLETE**: 27/960 current-run candidate receipts, zero converged energies. Across retained attempts, 187 receipts cover 160 distinct candidates. The Ba dimer screen failed and physical/search conclusions are not estimable. The elapsed-clock ledger is 29,681.09 seconds, an 881.09-second overrun during a long tool/host interruption; its cause is not independently established. This is not claimed to satisfy the eight-hour wall-clock ceiling. No further numerical evaluation is authorized by the exhausted ledger.

Replay the delivered result without new backend calls:

```powershell
& .venv-ion-filter/Scripts/python.exe -B -m omega_engine_woland.infrastructure.ion_filter.runner replay --directory omega_engine_woland/experiments/kcsa_binding_v1/runs/pilot-004
```

The narrow `omega_engine_woland.infrastructure.kcsa_postmortem` command can finalize an expired run from retained data, without opening a numerical budget session. It seals predictions before fetching scoring structures. Its source is retained and hashed separately so the frozen scientific implementation stays unchanged. The ordinary `report` command requires remaining session time.

The archive contains original failed/interrupted attempts, source snapshots, prepared systems, package hashes, candidate receipts, coordinates, scoring sources and validation. An exhausted run cannot be resumed. The example commands below describe a fresh authorized experiment; do not overwrite archived run directories. `--previous-run` carries consumed time/evaluations when preparing a successor attempt in the same budget.

## Reproduction

From the repository root, create an experiment-specific Python environment and install the exact versions in `requirements.txt`. The executed run retains the full environment lock, installed package metadata/native-library hashes, force-field XML, prepared OpenMM systems, original structural files and source hashes.

```powershell
& .venv-ion-filter/Scripts/python.exe -B -m omega_engine_woland.infrastructure.ion_filter.runner prepare --directory omega_engine_woland/experiments/kcsa_binding_v1/runs/pilot-001
& .venv-ion-filter/Scripts/python.exe -B -m omega_engine_woland.infrastructure.ion_filter.runner run --directory omega_engine_woland/experiments/kcsa_binding_v1/runs/pilot-001
& .venv-ion-filter/Scripts/python.exe -B -m omega_engine_woland.infrastructure.ion_filter.runner report --directory omega_engine_woland/experiments/kcsa_binding_v1/runs/pilot-001
& .venv-ion-filter/Scripts/python.exe -B -m omega_engine_woland.infrastructure.ion_filter.runner replay --directory omega_engine_woland/experiments/kcsa_binding_v1/runs/pilot-001
```

`prepare` refuses an existing directory. Resume with `run` in the same directory before reporting; limits cannot be changed. After a supervisor crash, `recover` requires a dead owner and conservatively charges elapsed wall time. A reported run is immutable. Replay requires the pinned scientific sources and performs zero backend evaluations. Change the protocol only in a new identified experiment; the original evidence is retained.

## Frozen choices

- Input assemblies: 1K4C and 1K4D, all four KcsA chains, residues 74–80. Deposited ions are excluded. ACE/CT3 heavy atoms come from adjacent peptide units. Asp80 is deprotonated. Protein and test-ion heavy atoms are fixed; hydrogens, waters and Drudes relax in an isolated NoCutoff cluster.
- Crystallographic waters within 6 Å of filter heavy atoms are fixed in inventory, not position: 44 for 1K4C, 56 for 1K4D. Alternate atoms use occupancy then stable identifiers. The force-field templates supply every hydrogen and extra particle; missing heavy atoms refuse preparation.
- The axis joins the Thr75 hydroxyl and Gly79 carbonyl planes, with 2 Å extensions. The first Thr75 hydroxyl fixes transverse orientation. Each geometry has 32 axial positions and five transverse offsets. A declared 0.75 Å ion–protein-heavy-atom exclusion is applied identically to every policy; it is a domain restriction, not proof of physical impossibility.
- All 960 candidates start from identical prepared coordinates within their system. L-BFGS-B has a 500 energy/force-evaluation cap, with every backend call charged before execution. Convergence additionally requires RMS mobile force ≤10 kJ/mol/nm and maximum Drude displacement ≤0.02 nm. Nonconvergence has no scored energy. The cumulative cap is 28,800 active seconds and 1,000,000 evaluations; 120 seconds are reserved for closing analysis. One killable worker and at most four numerical CPU threads are used. The platform is selected by an analytic probe before freezing; no mid-run platform fallback.
- Dimer reference values (potential energy, not enthalpy) are transcribed from Table 2 of Yu et al.: Na −24.3 kcal/mol at 2.26 Å, K −17.8 at 2.64 Å, Ba −34.0 at 2.73 Å. These data were used in force-field fitting. Acceptance is distance error ≤0.2 Å and energy error ≤max(2 kcal/mol,15%). Force central differences are checked independently. A failed screen is MODEL_UNVALIDATED.
- The finite energy table is acquired once. Policies see only coordinates, shared constraint flags, and their own queried observations. Every lookup counts, including failed values. Seeds 0–19 are paired. The strongest random/space-filling baseline is selected by median queries; Omega must reduce that median at least 25% without lower success at budgets 8,16,32,64,128,160. Missing values limit conclusions to covered data.
- Basins are finite-grid local minima over the declared axial/cross neighbors, greedily separated by ≥1 Å, with at most three reported. Basin recovery means querying its representative. Incomplete neighborhoods make these provisional.
- Predictions are sealed before downloading 6W0A–6W0E. Filter backbone alignment tries all chain permutations, choosing the least RMSD with stable ties; barium positions never determine alignment. Sites are assigned from protein coordination planes. The primary statistic is the median nearest-top-three-basin distance for repeated S4 observations aligned to 1K4D, threshold 1.5 Å; 1.0 and 2.0 Å are sensitivity checks. All individual distances are retained. Related structures are repeated observations, not independent experiments.

## Evidence ceiling and ownership

Omega Chemistry owns the dependency-free Rust geometry/search kernel. Woland owns the narrow OpenMM adapter, budgets, worker supervision and receipts. Existing scaffold calculations supply no energies. The native command is built directly from the same Rust module when unrelated workspace crates block Cargo; that does not establish a passing full crate build.

This assesses binding geometry and finite-table query efficiency. Conditional potential energies are not free energies or binding probabilities; raw totals are not compared between ions. Two filter structures are not a controlled gate comparison. Closed-gate soaking absence cannot establish unfavorable equilibrium binding. Successful search cannot validate a failed physical model, and query savings are not end-to-end runtime savings. No conductance, blockade-rate or planarian-adaptation conclusion follows.

## Sources

- [1K4C](https://www.rcsb.org/structure/1K4C), [1K4D](https://www.rcsb.org/structure/1K4D): independent input geometries.
- [Yu et al., ion parameterization](https://pmc.ncbi.nlm.nih.gov/articles/PMC2838399/): Table 2 reference data; DOI 10.1021/ct900576a.
- [KcsA barium study](https://pmc.ncbi.nlm.nih.gov/articles/PMC7453360/): held-out structures 6W0A–6W0E and accessibility caveat.
- [OpenMM polarizable force fields](https://docs.openmm.org/latest/userguide/application/02_running_sims.html): backend and extra-particle support. This is a new assessment of the bundled 2023 model, not an exact reproduction of the older study.
