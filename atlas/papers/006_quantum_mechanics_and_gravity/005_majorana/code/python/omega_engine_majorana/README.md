# omega-majorana-gf2-terminalizer — M0–M7 Milestones

Polynomial-time GF(2) terminalizer and exact algebraic verifier for finite Majorana-parity readout schedules and obstruction verification.

This repository implements the following milestones:

*   **M0–M2: Core GF(2) Matrix & Terminalizer (Completed)**
    *   Ragged-matrix-validated `GF2Matrix` type for row operations, transposition, and exact Gaussian elimination over $\mathbb{G}\mathbb{F}(2)$.
    *   Boundary validation checking $D_1 \cdot D_0 = 0 \pmod 2$.
    *   Exact polynomial solver classifying schedules as `Exact`, `ClosedResidual`, or `OpenObstruction`.
*   **M3: Replayable Certificate Ledger (Completed)**
    *   Standardized JSON schema including stable hashes, certificate IDs, and replay verification.
*   **M4: Quotient Obstruction Dashboard (Completed)**
    *   Dashboard metric calculator evaluating zero rate, mean $Q^1$ norm, status distribution, and assigning distinct algebraic class IDs.
*   **M5: Parity Schedule Examples (Completed)**
    *   `GraphToComplexAdapter` mapping graph/cycle structures to GF(2) chain complexes.
    *   Predefined **Triangle**, **Plaquette**, and **Prism** cell complexes.
*   **M6: Experimental Exact-Algebra Verification Seed (Seeded)**
    *   Exact rational cyclotomic field $\mathbb{Q}(\zeta_{16})$ arithmetic rejecting binary floats.
    *   Verification of Yang-Baxter braid relation, $F^2=I$, and specialized Ising $\sigma$ hexagon equations without floating-point error.
*   **M7: Microsoft Technical Bridge Note (Completed)**
    *   Azure Quantum engineering artifact detailing theorems and examples.
*   **M8: Homology-correct tetron residual classifier (Completed 2026-08-05)**
    *   `carriers/surface_carrier.py` — tetron arrays on a disk / cylinder / torus with **measured** $\dim H^1 = 0 / 1 / 2$. A tetron *is* a 2-cell: one island, four MZMs on its boundary, total parity pinned by charging energy.
    *   `engines/harmonic.py` — exact $\ell^1$ harmonic projection $\Phi_1([r]) = \min_\alpha \operatorname{wt}(r + d_0\alpha)$, $H^1$ basis, class coordinates, and code distance.
    *   `engines/classifier.py` — five terminals: `Exact`, `OpenObstruction`, `ClosedResidual`, `TypedHarmonic`, `RepresentationInvalid`.
    *   `demos/tetron_homology_benchmark.py` — structure, terminal census, and timing against the dense Hilbert baseline.

## M8: the homology-correct classifier

The previous tetron carrier had $\dim H^1 = 0$ at **every** array size — its graph
cycle rank grew as $T-1$, but it emitted exactly one 2-cell per independent
cycle, so every closed residual was `Exact`. The new carrier fixes that, and the
Betti number is now the topology's:

| topology | $\chi$ | $\dim H^1$ | hardware reading |
|---|---|---|---|
| `disk` | $1$ | $0$ | open tetron array; no protected logical parity error |
| `cylinder` | $0$ | $1$ | tetron ring / H-junction ladder |
| `torus` | $0$ | $2$ | periodic array; two independent logical parity classes |

The terminals carry physics, not just algebra:

| terminal | algebra | physical reading |
|---|---|---|
| `Exact` | $r \in \operatorname{im} d_0$ | pure gauge: an MZM reference-frame relabelling |
| `OpenObstruction` | $d_1 r \neq 0$ | a localized **declared island parity relation is violated**, named by the witness; cause **undetermined** (see the interpretation fence) |
| `ClosedResidual` | closed, non-exact, $\Phi_1$ capped | a logical parity error whose minimum weight was not certified |
| `TypedHarmonic` | closed, non-exact, $\Phi_1$ certified | the same, **identified** in the $H^1$ basis with a minimum-weight witness |

`TypedHarmonic` is earned, not a rename: if the $\ell^1$ search hits its budget
the terminal degrades to `ClosedResidual` rather than assert a minimum it did
not compute.

```bash
python -m omega_engine_majorana.demos.tetron_homology_benchmark \
    --json artifacts/tetron_homology_report.json \
    --ledger artifacts/tetron_certificate_ledger.jsonl
```

See [`docs/tetron_homology_design.md`](docs/tetron_homology_design.md) for the
construction and [`docs/tetron_homology_claim_ledger_20260805.md`](docs/tetron_homology_claim_ledger_20260805.md)
for what is finite-exact, what is conditional, and what is explicitly not claimed.

## Non-claims and Bounded Interpretation

This codebase does not claim physical Majorana particle generation, Majorana hardware construction, noisy intermediate-scale quantum (NISQ) hardware compatibility, room-temperature topological operation, or universal quantum speedup. All topological braiding and fusion verifications represent algebraic consistency validations in a simulated discrete model, and do not constitute empirical evidence of physical anyon dynamics.

## Authority Status

This is a prototype replay demo, not the full strict Omega authority runtime. See [AUTHORITY_STATUS.md](AUTHORITY_STATUS.md).

## Run

Run the parity complex demo:

```bash
python majorana_gf2_terminalizer.py --demo
```

Generate replay artifacts and ledger data:

```bash
python majorana_gf2_terminalizer.py \
  --demo \
  --write-demo-json artifacts/demo_output.json \
  --write-ledger artifacts/certificate_ledger.jsonl

python majorana_gf2_terminalizer.py \
  --verify-ledger artifacts/certificate_ledger.jsonl \
  > artifacts/ledger_verification.json
```

Generate dashboard report:

```bash
python majorana_dashboard.py --ledger artifacts/certificate_ledger.jsonl
```

Run exact algebraic verifications and graph tests:

```bash
python -m unittest discover -s tests
```

## Expected Demo Classes

```text
Exact
ClosedResidual
OpenObstruction
```

## License

Apache-2.0.

### Interpretation fence (added under review, 2026-08-05)

`OpenObstruction` is an **algebraic** verdict: `d_1 r != 0` says a *declared*
island parity relation does not hold for the supplied 1-cochain. It does **not**
identify a physical cause, and the earlier wording ("a localized
quasiparticle-poisoning event") asserted one. Removed.

The same syndrome is produced by, at least: measurement error, a schedule
disturbance, calibration drift, or a wrong carrier model. The algebra cannot
separate these, and nothing here attempts to.

There is also **no joint-measurement model**. Adjacent edge bilinears
`i*gamma_a*gamma_b` and `i*gamma_b*gamma_c` share an MZM and therefore
*anticommute*; their outcomes cannot be treated as one simultaneous classical
1-cochain without a measurement schedule and back-action semantics, neither of
which is supplied. The builder additionally makes neighbouring faces share whole
edges and both endpoint MZMs, not a single coupler MZM.

Read `d_1 r != 0` as: **a declared relation is violated; cause undetermined.**
