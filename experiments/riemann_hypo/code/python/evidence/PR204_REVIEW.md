# PR #204 review and repair

AuthorityEffect: None.

## Object and custody

Review started at head `7086b91d3e24322252e9842b5468eb361cabed84`
against main `860ebf6cfdb46ad60316d58579afdcc7f76655b3`.
Concurrent RH repair `098348df03830192c91e6c88a0ccc98448e642c9` and
the unrelated `d9ac15cd864dc6986db513718fdecb9b29c58c9e` update are
preserved in the integrated history. This review covers the RH package,
not the unrelated deposit changes.

The original 48 result blobs are preserved, byte-for-byte, in
`historical/pr204_7086_results.tar`. The 48 result files currently under
`experiments/` retain the concurrent 098348df snapshot. Both populations
are independently hash-bound in `pr204_review_assessments.json`.
The archive is inspected in memory, never extracted by the gate.

Those concurrent files add producer hashes retrospectively: 46 match
CRLF-transformed script bytes, two match Git LF bytes. That is not independent
execution provenance. No source-to-output execution claim is inferred from
either snapshot. The corrected outputs are separate files in `reviewed/`;
the original bet texts/hashes and operator authority are unchanged.

## Confirmed repairs

- The zero-infimum argument failed to control derivative constants uniformly
  in the number of cancelled zeros. The critical-line square sum also assumed
  the zero location it purported to avoid. I_N, its sign, and the claimed
  spectral consequences remain OPEN; raw coefficient-matrix eigenvalues do
  not determine an L2-normalized infimum.
- A constructive simple-nonreal-Fourier-zero counterexample refutes the
  stated real-even factorization and fixed-support square-to-full-slice
  density. This does not refute general autocorrelation factorization or RH.
- The sparse origin-jet obstruction does not apply to the full cardinal
  carrier. A separate proof candidate, EC-C2-GENERATOR-REVIEW, establishes
  C2 density for the implemented full-cardinal generator class and its square
  image. It establishes neither full-slice density nor the broader weighted
  Fourier completion.
- The Hs continuity constants now use the declared Fourier normalization,
  an analytic global digamma majorant, interval arithmetic, and an exact
  integer prime-power cutoff. No unproved Besov identification is imported.
- The advertised Path-A matrix and eigensign enclosures were not computed.
  Corrected outputs expose those missing stages instead of recycling a
  hardcoded eigenvalue as a certificate. The perturbation inequality now
  includes evaluation, assembly, and eigensolver errors.
- Bounded panel searches now reject exhaustion before binary search.
  Even-panel searches use an integer-indexed grid and terminate when a
  feasible upper endpoint exists. The C006/C011 zero-side APIs reject unavailable
  zero counts instead of silently reporting the requested count.
- Direct command-line experiment entrypoints route through the explicit-packet
  execution gate before numerical work. STOP alone blocks execution.
  This is cooperative routing, not a security sandbox for arbitrary Python.
- Review predicates bind current source, proof, and corrected outputs and
  cannot be removed together with their assessment rows to manufacture DONE.
  Dependent steps cannot stay DONE when prerequisites regress. An unresolved
  infimum is not added as a successful acceptance value.
- Existing Lean declarations are unchanged; comments now identify them as
  natural-number arithmetic and supplied predicates, not the advertised
  analytic Fourier, Gram, Simpson, or continuum theorems.

## Review and replay boundary

The 48-writer/result census was checked. Eleven corrected writers
(C042 and C044-C053) are replayed through the gated route and compared
byte-for-byte. Historical large matrix assemblies were not all rerun.

Byte replay is scoped to the recorded Python/platform/package versions and
one-thread BLAS/OpenMP settings in `reviewed_replay_bindings.json`.
The suite itself uses eight workers. Unlike runtimes explicitly skip only
the byte-snapshot comparisons; independent semantic/numerical tests still run.
This is not a claim of cross-BLAS or cross-machine bitwise invariance.
The first integrated run caught C050's environment-sensitive minimizer:
coefficient shifts and eigenvector sign changes left the OPEN claim unchanged.
A controlled fresh replay and a second independent repeat agreed byte-for-byte.

Thirteen proof documents were repaired: the ten changed proof documents in
the reviewed PR plus three inherited consumers. The remaining 24 proof
documents were inventoried, not independently re-proved. The new analytic
arguments have an independent reading, not a Lean formalization.

The original full suite exposed a failing test; the repaired suite adds
negative/recovery controls for false certificate labels, actual entrypoint
routing, numerical assumptions, snapshot tampering, missing census members,
and dependency regression. Test count is not production coverage. In
particular, copied-fixture routing probes do not execute the legacy numerical
bodies as measured production code.

## Validation

Final integrated-tree validation (2026-09-06):

- Full suite: **448 passed, zero skipped, 40.20 seconds**, eight workers.
  All eleven gated corrected-output byte replays passed.
- Coverage: **1,633/6,218 statements (26.2625%)** and
  **546/1,626 branches (33.5793%)**. This measures 63 of the 64 production
  files bound in the manifest. `rh_program.py` is unmeasured despite the
  coverage request; copied CLI/replay subprocess coverage is not included.
  There is no 95% claim and no claim of exhaustive legacy validation.
- `lake build`: both modules pass, four jobs, eleven reports within
  `{propext, Quot.sound}`; forbidden-source scan has no matches.
  These are the arithmetic declarations described above.
- `rh_program.py --check`: expected exit 1;
  DONE=7, FAILED_ACCEPTANCE=4, BLOCKED_BY_DEPS=6.
- Both 48-output custody populations and all current source/proof/output
  bindings pass. Original bet inscriptions/hashes and authority file are unchanged.
- Repair diff against incoming `d9ac15cd` passes `git diff --check`;
  unrelated incoming files are byte-identical. Formatting warnings already in
  the incoming commits are not silently described as repaired.

The run used the recorded replay environment with one numerical-library
thread per worker and `PYTHONDONTWRITEBYTECODE=1`. Reproduction command:

```text
python -m pytest tests -n 8 -q -p no:cacheprovider --basetemp <fresh-external-dir> --junitxml <external-report.xml> --cov=experiments --cov=src --cov=omega_integrity --cov=rh_execute --cov=rh_program --cov-branch --cov-report=term --cov-report=json:<external-coverage.json>
```

The ordered raw-byte hash map over 64 production and 14 test files had digest
`96e70d22928ce73c4ec8ce3d1d16207e931986f51d5e4505eda1d0baf34c0e09`
before and after the final run. Testing was on the resolved integration of
checkpoint `111a75d1` and incoming `d9ac15cd`, before the merge commit;
the source/proof bindings identify the tested content independently of that
later commit metadata. Validation artifact SHA256 values:

- JUnit XML: `55ac47f3c21e4a245cca05a3abde9e3467a563379d53432775f5261e48f51126`
- Coverage JSON: `16b004a769aa08d6517309b8431d859b7cf730408455ee1b737b8959e2ee4803`
- Lean log: `7dcc95909b296f1ae4806eb5fb464b3ac01efd2f8231fc2a9466c422e75a4c16`

Hosted CI is separate evidence; no hosted green or whole-program completion
is claimed from the local run.

The mathematical work board must remain nonzero while these obligations are
open. A green regression suite is compatible with that honest refusal.
Prior 17/17 DONE, zero-infimum barrier, and aggregate HIT/MISS headlines are
withdrawn; original bet inscriptions remain unchanged.
