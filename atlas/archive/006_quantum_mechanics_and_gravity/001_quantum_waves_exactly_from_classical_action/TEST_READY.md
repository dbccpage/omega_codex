# Reproducing the classical-action wave paper

Run the commands from the **root of the extracted ZIP** or the full Omega checkout. Keep the archive folders intact. The root `REPRODUCTION.json` names the exact manuscript commit and gives the SHA-256 of every exported Git file. The ZIP comment repeats that commit. The public Omega revision `a69ef5b335b321d9b97da6b15d4e906f7deea80a` supplies the historical Rust inputs. [Public crate at that revision](https://github.com/dbccpage/omega_codex/tree/a69ef5b335b321d9b97da6b15d4e906f7deea80a/code/rust/src/classical_action_wave) · [Source map](source_map.yaml)

Use Python 3.11 or newer. In a fresh Python environment install the two verification dependencies with `python -m pip install sympy==1.14.0 PyYAML==6.0.3`. The image dependencies are needed only to render Figure 1.

## 1. Check the manuscript and recorded sources

```shell
python -B atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/tools/verify_paper.py
```

The verifier uses Python 3.11 or later and PyYAML. It compares the human and structured claim IDs, checks the dependency graph and section pointers, and locates the local sources. It also compares the publisher PDF and the sources named in the Rust and Lean receipts against their recorded SHA-256 values. An optional `--tfqm-root PATH` checks the historical TFQM records and crate tree in a local checkout at the Git revision recorded in the map. Web links are checked for form. [Structured claims](paper_claim_ledger.yaml)

## 2. Replay the analytic calculations

```shell
python -B atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/code/replay_paper.py --check-receipt atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/docs/proof_artifacts/analytic_checks.json
python -B atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/tools/replay_review.py
```

The first command uses SymPy to reconstruct two endpoint-action transport polynomials, differentiate in the source at fixed arrival position, and compare the curvature coefficients. A quintic test makes the fourth derivative vary with the source. A sextic gives zero leading curvature at the origin and positive leading curvature at other sources. The cubic test retains arbitrary linear and quadratic terms. Quadratic controls give zero. Separate calculations integrate the Gaussian moment and differentiate the overlap formula. The 15 results and the checker’s source hash must match the recorded JSON. [Checker](code/replay_paper.py) · [Exact quantities](docs/proof_artifacts/analytic_checks.json)

The second command replays the reviewer’s unchanged Newton-flow checker against the seven files named in the original v0.2 receipt. Four historical text files are bundled separately. The publisher PDF, author’s checker and analytic receipt supply the other three. The runner checks all seven hashes, the reviewer’s script hash and the reproduced receipt, including all 27 results. These calculations include the two curvature coefficients and the phase-minimized Gaussian distance at small time. The flow regularity, integrated remainders, all-source implication and operator-domain arguments are written proofs. [Main proof](paper.md#point-source-classification) · [Reviewer archive](docs/proof_artifacts/classical_action_review_checks.zip)

## 3. Replay the Rust tests

The extracted archive uses the paper crate and its own lockfile. Offline execution needs the five registry dependencies in the Cargo cache. On a fresh machine, run `cargo fetch --locked --manifest-path atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/code/rust/Cargo.toml` once with network access. In PowerShell, clear the evidence-writing flag and run the release tests.

```powershell
$env:TFQM_WRITE_EVIDENCE = $null
cargo test --offline --locked --release --manifest-path atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/code/rust/Cargo.toml -- --include-ignored
```

In a full Omega checkout, the same suite also runs through the root workspace. Its original Cargo manifest and lockfile are included in the ZIP for comparison.

```shell
cargo test --offline --locked --release --manifest-path code/rust/Cargo.toml -p tfqm_classical_action_wave -- --include-ignored
```

On a POSIX shell, use `unset TFQM_WRITE_EVIDENCE` before either command. The paper copy contains the same sources, tests, contracts and active manifest. Its archived `Cargo.toml.tfqm` records the original upstream build dependency. The tests read three fixtures from the repository’s DAG evidence directory. Step 1 checks the paper copy against the corresponding workspace files. [Paper crate](code/rust/Cargo.toml) · [Upstream manifest](code/rust/Cargo.toml.tfqm) · [Fixture locations](source_map.yaml)

The earlier workspace release receipt records 103 passing tests and binds 15 inputs, including the five published-example checks and the independent quartic endpoint-action test. DER-11514, DER-15101 and DER-336 have separate historical Lean receipts. [Rust replay](../../../../dag/derivations/integration/tfqm/classical_action_wave_boundary_replay.json) · [DAG evidence](../../../../dag/derivations/integration/tfqm/classical_action_wave_boundary_examples.md)

**Rust review scope.** A subsequent implementation review reports 103 passing example tests and three open issues. The public draft API accepts edits to built-in coordinate derivatives, can discard unrecognized or repeated derivative entries, and its opt-in fixture writers use legacy paths. A passing example suite supports the specific supplied presentations. Evaluating a new coordinate model requires checking its derivative table. The command above exercises the fixture readers in comparison mode. [Presentation implementation](code/rust/wave.rs) · [Row fixture](code/rust/tests/reference_agreement.rs) · [Mutation fixture](code/rust/tests/mutation_campaign.rs)

## 4. Reproduce Figure 1

```shell
python -B atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/code/plot_gaussian.py --output gaussian_transport.png
```

The supplied PNG was rendered using Matplotlib 3.11.2 and NumPy 2.5.4. Panel A compares the zero-momentum ensemble with the quantum position density at $\theta=1$. Panel B evaluates the fixed-phase wave distance and residual bound for $0\le\theta\le2$. Equation (14a) gives the phase-minimized distance. The exact moment and distance-coefficient checks are in step 2. [Figure](docs/figures/gaussian_transport.png) · [Source](code/plot_gaussian.py)

## 5. Compile the cited Lean sources

With the toolchain named by `lean-toolchain` installed, build just the three cited modules and their local imports.

```shell
lake build +PhaseKernels.ClassicalBranchResidual +ClassicalActionWave +WitnessedDifference.DiscreteFisher
```

The three historical declaration receipts record 91, 4 and 32 checks, respectively, with dependencies contained in `propext` and `Quot.sound`. Step 1 checks their source hashes. This Lake command compiles the modules. Theorem 3.1 and its analytic remainder estimates are manuscript proofs. [DAG evidence](../../../../dag/derivations/integration/tfqm/classical_action_wave_boundary_examples.md)

## 6. Rebuild the distribution

From a full Omega checkout containing the manuscript commit, replace `REVISION` with the full `omega_revision` from the ZIP’s `REPRODUCTION.json`.

```shell
python -B atlas/archive/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/tools/pack_review.py --revision REVISION --output classical-action-waves.zip
```

The exporter reads committed Git blobs, preserves their repository paths, and prints the ZIP’s SHA-256. Running step 1 from the extracted tree also compares every listed file with the distribution manifest. [Exporter](tools/pack_review.py)
