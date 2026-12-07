# CURRENT_STATUS — riemann_hypothesis

**AuthorityEffect: None.** Current review supersedes the PR #204 campaign's
completion and bet-scoring headlines.

The [Python laboratory](../code/python) holds the execution records. Its two Lean modules are in the [laboratory Lake project](../lean4/rh-main). Historical receipts retain the paths used for their original checks.

The [MSS-N research notes](mssn_tower_arithmetic_research/README.md) hold quarantined MSS-N arithmetic/zeta/RH
research notes. They do not determine CLAIM-RH and are not laboratory
certificates.

## External Dirichlet GRH result

The checked Alpöge–Sernau route establishes classical RH and the four accompanying statements about zeta and Dirichlet zeros. The imported contest edition has the accepted score of 49,372. The local Rust comparison checks Sernau’s full compact proof export against the independently specified five statements. CLAIM-RH below tracks this laboratory’s own operator and continuum argument. [Reproduction and scope](grh-replay.md) · [Comparison of Lean editions](grh-compression.md)

## Current result

- CLAIM-RH is OPEN. The continuum infimum I_N, its sign, and its normalized
  spectral consequences have not been determined by the finite experiments.
- The claimed real-even square-to-slice factorization and fixed-support H^s
  density are refuted by the explicit simple-nonreal-Fourier-zero example in
  [the controlling definition](../code/python/proof/a_n_controlling_definition.md). This is an analytic argument,
  not a Lean-mechanized theorem or a result about every possible RH route.
- Sparse origin/margin carriers and the full even-cardinal carrier are distinct.
  The former origin-jet obstruction cannot be transferred to the latter.
  A separate analytic proof candidate now establishes C2 density in the
  declared C2 generator class (EC-C2-GENERATOR-REVIEW); the weighted-Fourier
  completion and transfer to the full positive-type slice are not thereby proved.
- Corrected numerical outputs are in [reviewed evidence](../code/python/evidence/reviewed). They distinguish
  interval or finite diagnostics from absent validated matrix/eigensign
  computations. No finite PSD certificate is currently claimed by that repair.
- Historical experiment outputs are preserved with separate snapshot custody;
  original bet text/hash files are unchanged. Review assessments veto unsupported completion; hashing
  adjacent source and output files is not verified producer provenance.
- Both Lean modules compile, but their declarations concern supplied predicates
  and natural-number arithmetic. They do not formalize the advertised analytic
  Fourier, Simpson-error, Gram, Sobolev, or continuum bridge theorems.

## Operational evidence and limits

`rh_execute.py` and the inventoried direct experiment entrypoints now enforce
the disk-authorized execution route with explicit packet selection, STOP and
Active checks. This is cooperative command-line routing, not a sandbox against
arbitrary Python or edits to source. The operator authority file is unchanged.

From [the Python laboratory](../code/python), `python -m pytest tests` runs the regression suite. Test coverage of the
legacy numerical bodies remains partial and must be reported separately from
the number of passing tests. The independent review and final evidence are
recorded in [the PR 204 review](../code/python/evidence/PR204_REVIEW.md).

`python rh_program.py --check` is expected to remain nonzero while current
evidence fails mathematical acceptance. That is not a reason to weaken those
requirements or restore the old 17/17 DONE headline. A research obligation
remaining open does not imply the regression-test suite should fail.
