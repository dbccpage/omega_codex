# CODA adversarial review

Historical record: all source locations, counts, runtime measurements and repair claims below refer to the stated September revisions. Current code uses the native functional evaluator, a separate composition root and the [current scoped catalog](test_catalog_and_failure_modes.md). Passing the old finite fixtures did not exclude later defects; reproducing an expected failure also does not by itself rule out every possible test bug.

**AuthorityEffect:** None.

**Date:** 2026-09-23. **Target:** `apps/coda` at `origin/main` `cc4f3c4a`.
**Suite:** [`apps/coda/tests/adversarial/`](../tests/adversarial), 215 tests in eight files.
**Interpreters:** CPython 3.12.10 and 3.14.2. The results were identical on both.

**Repair status (later on 2026-09-23):** every break below has been fixed. §§1–6 record the review as run against `cc4f3c4a` and are left unchanged; §7 records the repair.

## 1. Verdict

`apps/coda` presents itself as an exact-arithmetic referee and a fail-closed
authority firewall. The suite tried to break the claims that make up that
description, and 153 of the 215 tests succeeded. Each break is recorded as a
strict `xfail`. The other 62 tests are controls, and each of them confirmed that
a stated defence holds.

| Severity | Breaks | Meaning |
|---|---:|---|
| Critical | 34 | An input or call reaches `AUTHORIZED`, or an authorized-looking token or outcome, where the stated claims forbid it |
| High | 45 | Wrong mathematics (Φ₁, witnesses, Γ₂), falsified evidence, a genuine residual refused, or a fail-open guard |
| Medium | 50 | A crash where a refusal was claimed, a gap in integrity or immutability, a budget or architecture defect |
| Low | 24 | Drift between documentation and claims, or CLI and packaging hygiene |
| **Held** | **62** | Controls that confirm a stated defence works |

The full `apps/coda/tests` run passes on both interpreters: 91 passed (the 29
original tests plus the 62 controls), 153 strict xfails, 0 failures and 0 XPASS.
A second run with `--runxfail` made all 153 breaks fail, each on its claim line
or with its pinned exception. That rules out a precondition or a bug in a test
as the cause of any recorded break.

Six findings matter most:

- **FOC-01..09, FOC-24..26.** The Layer-1 Φ₁ is not the L1 quotient distance.
  It is a single feasible dual pairing, so it is a lower bound that is often
  loose and sometimes **zero on an obstructed cochain**. Against the FOC
  package's exact LP, it disagreed on 27 of 60 seeded general complexes and on
  14 of 40 random digraphs. It also reported 5 false zeros.
- **FOC-02/05/14, EXA-04.** Those false zeros become **AUTHORIZED**. Four
  independent constructions obtain a token for an obstructed instance: a zero
  repair column, cancelling circulations, extra cochain rows, and a float cochain.
- **FW-17/19, PIPE-01, CLI-01, REG-10/13.** Authority is **a boolean supplied by
  the caller**. The strings `"no"` and `"false"` authorize. The PROPOSER role
  authorizes itself. Any caller can construct an `AuthorityToken` that compares
  equal to an issued one.
- **FW-01..12.** The firewall **trusts hand-built evidence**. It believes
  `is_mathematically_valid`. GUARD_3 checks only the pairing: it checks neither
  ker(D₀ᵀ) nor ‖y‖∞ ≤ 1. Evidence is not bound to the problem it is presented for.
- **PIPE-02..09, TRI-01..04.** **Layers 2–5 never gate the outcome.** The triad
  path also discards the Layer-7 refusal. An empty support sieve with a license
  is REFUSED by one entry point and AUTHORIZED by the other. On random instances
  the two paths disagree 23 times in 40.
- **AUD-01/02.** The firewall audit use case is made of bare `assert`
  statements that re-run the same solver. Under `python -O` it reports a
  planted breach as passed. In normal mode it passes the false-zero
  obstruction.

## 2. Method

- **Claims, not guesses.** Each test states an invariant that CODA asserts about
  itself and cites where it is asserted: the README, a docstring, the
  [catalog](test_catalog_and_failure_modes.md), or an F005 claim ID. When a test
  holds a debatable reading to account, the break text says so. Examples are
  "unknown roles should refuse" and "a blank hypothesis does not inhabit the sieve".
- **Oracle.** Φ₁ is compared against
  `coda_atlas/F005_coda/foc/code/finite_obstruction.py`
  (`LinearRepairProblem.quotient_l1_distance`). That function is an exact
  primal/dual vertex enumeration whose `QuotientDistanceCertificate` rechecks
  itself. It is loaded by file path, so this suite adds no oracle code.
- **Recording breaks.** `BREAK(id, why, raises=...)` in
  [`_support.py`](../tests/adversarial/_support.py) is
  `pytest.mark.xfail(strict=True, raises=...)`. Pinning `raises` means a
  different crash is not counted as the recorded break. Once a fix lands, the
  test XPASSes and fails the run, so the marker has to be removed along with the
  fix. The crash tests treat a clean `ValueError`/`TypeError` refusal as a pass.
  A proper fix therefore flips them too.
- **Randomness is seeded:** 20260923 and its offsets. Timing tests (TRI-12,
  CLI-04) compare a budget against wall time. They are machine-dependent only
  in their margin: the observed ratios are 50–90× and about 4×.

Reproduce from the repository root:

```bash
python -m pytest apps/coda/tests -n 8 -p no:cacheprovider --basetemp "$TEMP/coda-adv" -q
```

```bash
python -m pytest apps/coda/tests/adversarial -n 8 -p no:cacheprovider --basetemp "$TEMP/coda-adv" -q --runxfail
```

## 3. Findings by root cause

### 3.1 Φ₁ is a single dual pairing, not an L1 quotient distance (High → Critical)

- **General path**
  ([exact_solver_adapter.py:215](../infrastructure/exact_solver_adapter.py#L215),
  duplicated in [solve_l1_repair.py:43](../use_cases/solve_l1_repair.py#L43)).
  The code takes `nullspace()[0]`, scales it to ‖w‖∞ = 1, and returns |⟨w, c⟩|.
  When dim ker(D₀ᵀ) > 1, that is one feasible point of the dual LP and not its
  maximum (FOC-T2). If the first basis vector annihilates c, the result is
  **0 for an obstructed cochain**, which violates FOC-T1 definiteness and
  FOC-C1.
  - Repro: `d0 = zeros(2,1)` with `c = [0, 5]` gives Φ₁ = 0; the true value is 5.
  - Repro: `d0 = [[1],[1],[1]]` with `c = [1,1,0]` gives 0; the true value is 1.
- **Graph path**
  ([exact_solver_adapter.py:163](../infrastructure/exact_solver_adapter.py#L163)).
  The code sets y = +1 on disjoint directed cycles regardless of the sign of
  each cycle's circulation.
  - Repro: two 2-cycles with circulations +2 and −2 give Φ₁ = 0; the true value is 4.
- **Sign.** Φ₁ is reported as |⟨w, c⟩|, but w is never flipped (FOC-10). The
  firewall's own GUARD_3 then refuses the genuine residual (FOC-11).
- **Invariance.** Re-orienting edges changes the reported value (FOC-12).
  An L1 distance cannot change under re-orientation.
- **Fix direction.** Use `LinearRepairProblem.quotient_l1_distance` as the
  reference, and a genuine exact LP (a rational simplex, or the `omega_solvers`
  crate once the bridge actually runs) for large instances. Return and check a
  primal repair so that "zero duality gap" is certified (DOC-08). At minimum,
  the false-zero case can be closed by picking a kernel vector with ⟨v, c⟩ ≠ 0,
  as the FOC exactness certificate already does.

### 3.2 Authority is a caller-supplied boolean (Critical)

- **The flag is only truth-tested.**
  [layer8_fda.py:48](../domain/layers/layer8_fda.py#L48) reads
  `fda_license_granted`, and the firewall's `external_license_granted` is
  handled the same way (PIPE-01, FW-19: `"no"`, `"False"` and `[False]` all
  authorize).
- **The caller who wants authority is the one who supplies it.** Any caller,
  including the PROPOSER role, passes the flag (FW-17). The resulting token
  names the proposer as its own licensee (FW-18). `coda evaluate --licensed`
  mints a token from the command line (CLI-01).
- **`AuthorityToken` checks a boolean it is handed**
  ([entities.py:101](../domain/entities.py#L101)).
  - Any caller constructs one (REG-10).
  - `object.__new__` skips the check (REG-11).
  - `dataclasses.replace` re-issues a token to a new licensee (REG-12).
  - The predictable id `AUTH-<problem_id>` makes a forged token compare equal
    to the issued one (REG-13).
  - The token is not bound to evidence, so it replays into another outcome
    (REG-14).
- **Fix direction.** Represent a license as verified evidence, not a bool, and
  compare with strict identity (`is True`) at the very least. Derive guards from
  an evidence record, as `coda_atlas/F005_coda/fda/code/coda_fda_core.py`
  (`derive_guards`, `_validate_exact_bool`) already does. Bind each token to a
  hash of the problem and the evidence.

### 3.3 The firewall trusts forged evidence (Critical/High)

- **Validity is self-declared.**
  [firewall_engine.py:158](../domain/firewall_engine.py#L158) routes on
  `evaluation.is_mathematically_valid`. Φ₁ = 2 or Γ₂ = 3 is authorized when the
  flag says valid (FW-01, FW-02).
- **GUARD_3 checks only the pairing**
  ([firewall_engine.py:123](../domain/firewall_engine.py#L123)).
  - A witness outside ker(D₀ᵀ) is accepted (FW-03).
  - y = [100, 100] inflates Φ₁ from 2 to 200, and the register stores 200 (FW-04, FW-05).
  - A negative Φ₁ skips the guard (FW-06).
- **Some guards cannot refuse anything.**
  - GUARD_2 validates a value that is already a `Rational` (FW-07).
  - GUARD_5 is appended unconditionally
    ([firewall_engine.py:145](../domain/firewall_engine.py#L145), FW-20).
  - GUARD_3 is reported as passed when no witness was checked (FW-21).
- **Unknown roles pass GUARD_1.** So do `"AUTHORITY "` with a trailing space and
  a Greek Omicron homoglyph (FW-13..15). `caller_role=None` crashes (FW-16).
- **Evidence is not bound to its problem.** Evidence for problem A authorizes
  problem B, and a proposal for A yields a token for B (FW-11, FW-12). Evidence
  that carries a FAILED Layer-7 record is still authorized (FW-09).
- **Fix direction.** The firewall should recompute evidence or fully verify it:
  kernel membership, norm, pairing, primal/dual equality, and a problem hash. It
  should reject unknown roles and route on the recomputed Φ₁ and Γ₂ rather than
  on a flag.

### 3.4 Layer failures do not gate; the two entry points disagree (Critical)

- **The pipeline drops layer results.**
  [evaluate_pipeline.py:52-64](../use_cases/evaluate_pipeline.py#L52) binds the
  Layer 2–5 results to `_loss`, `_refinement`, `_sep` and `_diam`, then drops
  them. Layer 8 sees only Φ₁, Γ₂ and the Layer 7 result.
  - An inverted enclosure, a failed fiber check, or a measured transport loss
    of 13/2 each end AUTHORIZED (PIPE-02..05, PIPE-09). This contradicts
    catalog PIP-01 and G4/G5.
  - Layer 4 has no failing branch at all (PIPE-08).
- **The triad drops Layer 7.** The triad binds the Layer-7 verdict to
  `_refused` ([evaluate_pipeline.py:154](../use_cases/evaluate_pipeline.py#L154))
  and never reads it.
  - Empty sieves and incompatible overlaps reach AUTHORIZED (TRI-01, TRI-02).
  - Γ₂ > 0 becomes a registered anomalon in the triad but REFUSED in the
    pipeline (TRI-03).
  - The seeded differential disagrees on 23 of 40 instances (TRI-04).
- **Fix direction.** Use one code path. Layer 8 should receive every record, and
  AUTHORIZED should require every record to have `succeeded`.

### 3.5 No boundary validation; exceptions are a fourth terminal (Medium/High)

- **No validation.** `ProblemInstance`
  ([entities.py:118](../domain/entities.py#L118)) is a mutable `@dataclass` and
  validates only a non-empty `problem_id`. Shapes are never checked.
  - Extra cochain rows are silently dropped, which leads to a false zero and
    AUTHORIZED (FOC-13, FOC-14).
  - A second cochain column is ignored (FOC-16).
  - d₁d₀ ≠ 0 is accepted, so an exact coboundary gets Γ₂ = 1 (FOC-17; see F005 OR-T4).
  - Sections of unequal length are zip-truncated (PIPE-06).
  - Overlaps that name a missing section are skipped (PIPE-07).
  - The string key `"UV"` is unpacked into `("U", "V")` (PIPE-10).
- **Errors escape as exceptions.** Seventeen malformed inputs raise
  `IndexError`, `ShapeError`, `TypeError`, `ValueError` or `AttributeError`
  instead of producing a terminal: FOC-15, FOC-18..20, PIPE-11..17, TRI-14,
  TRI-15, FW-10, FW-16, EXA-18 and BRG-02. GTLA-T8 promises one of three
  disjoint terminals, and a raised exception is none of them.
- **Mutable after the check.** `ProblemInstance` can be changed after
  `ProposalContract` has checked it (TRI-06, TRI-07).
- **Fix direction.**
  - Validate types, shapes and d₁d₀ = 0 in `__post_init__`, and freeze the class.
  - Wrap evaluation so that any exception becomes a typed REFUSED.

### 3.6 Gaps in exact arithmetic (High/Medium)

- **Floats get through.** `validate_exact_rational`
  ([value_objects.py:19](../domain/value_objects.py#L19)) rejects only Python
  `float`. A `sympy.Float`, which is what a float becomes inside a `Matrix`,
  passes as its binary expansion (EXA-01, EXA-02, EXA-04..06). `str(0.1+0.2)`
  launders the rounding artifact into an "exact" value (EXA-03).
- **`ExactRational` is not normalized or type-checked.**
  - 1/2 ≠ 2/4, and the two hash apart (EXA-07, EXA-08).
  - Float, bool and str fields are accepted (EXA-09..11).
- **Sign checks read the numerator.** Layers 6, 7 and 8 test
  `numerator > 0`, so (−1)/(−2) counts as "no residual" and is AUTHORIZED
  (EXA-12..14).
- **`DualWitness` checks nothing:** not its denominators, not its entry types,
  not its declared norm (EXA-15..17).
- **Fix direction.**
  - Normalize in `__post_init__`: use the gcd, force a positive denominator,
    and require `int` fields.
  - Compare values through `sympy_rational`.
  - Reject `sympy.Float` and strings.

### 3.7 Anomalon register and immutability (Medium/High)

- **The fingerprint is unreliable.**
  [anomalon_registry.py:115](../domain/anomalon_registry.py#L115) flattens each
  matrix without its shape.
  - A 2×3 and a 3×2 boundary share one fingerprint, and the second
    registration returns the first record (REG-01, REG-02).
  - The unnormalized pairs 1/2 and 2/4 hash apart (REG-03).
  - Because `problem_id` is part of the hash, re-registering one obstruction
    under new ids inflates the register (REG-04).
- **The "permanent" register can be erased.**
  - `reset()` erases it (REG-05).
  - Handles taken before a reset keep a detached register (REG-06).
  - `_records` can be deleted from directly (REG-07).
  - `object.__setattr__` rewrites a record's status (REG-08).
  - The register lives only in process memory (REG-09).
- **Outcomes and audit records can be forged or edited.**
  - `MasterNormalFormOutcome` and `AuthorityContract` can be forged with
    AUTHORIZED and Φ₁ = 5, or with a token on a residual (REG-15..17).
  - Layer records hold mutable `metadata` dicts and lists (REG-18, REG-19).

### 3.8 Budget (High/Medium)

- **The budget cannot interrupt a layer.** It is checked only between layers.
  A 0.05 s budget let Layer 1 run for 2.8 s and 4.7 s in two runs (TRI-12).
- **Invalid limits are accepted.** NaN and ∞ are accepted as limits
  (TRI-10, TRI-11).
- **The step limit is decorative.** The triad ticks 70 steps against 100,000
  and exposes no step parameter (TRI-13).
- **Exhaustion fabricates evidence.** On exhaustion the evidence reports
  Φ₁ = Γ₂ = 1 (TRI-09)
  ([evaluate_pipeline.py:162](../use_cases/evaluate_pipeline.py#L162)).
- **The proposal's budget is ignored.** `ProposalContract.budget_limit_seconds`
  has no effect (TRI-08).

### 3.9 Architecture, packaging, CLI, bridge, audit (Medium/Low)

- **Architecture.**
  - The domain imports infrastructure
    ([layer1_foc.py:70](../domain/layers/layer1_foc.py#L70)), yet
    `coda status` prints "100% Inward Dependency Isolation" (ARC-01, ARC-03).
  - The "zero I/O" domain reads clocks (ARC-02).
- **Packaging.** `pyproject.toml` cannot build, because setuptools finds four
  flat top-level packages. The `coda` console script therefore never installs
  (PKG-01).
- **CLI.**
  - Running with no subcommand exits 0 (CLI-02).
  - An invalid `--vertices` value prints a traceback (CLI-03).
  - `--chord == --vertices` adds self-loop rows, which knock the instance off
    the fast path: 400 vertices take about 10 s against a 3 s bound (CLI-04,
    BRG-03).
  - A FAIL verdict still exits 0 (CLI-05).
- **Rust bridge.** `solve_phi1_l1_via_rust` never runs Rust (BRG-01). It crashes
  on `Float` entries (BRG-02).
- **Audit.** `audit_authority_firewall` is made of bare asserts. They vanish
  under `-O` (AUD-01). The audit is tautological with respect to the solver
  (AUD-02). It crashes instead of reporting (AUD-03).

### 3.10 Documentation and claim ledgers (Low, but they carry the F005 citations)

- **Three guard lists.** The catalog's G1–G7, the code's GUARD_1–7 and the FDA
  paper's g1–g7 are three different lists of seven. The first two overlap only
  in the word "cocycle" (DOC-01). The FDA paper requires guards "not supplied as unbound
  booleans", yet two of the code's guards are bool arguments (DOC-06).
- **Evidence that tests something else.**
  - OR-T10 is typed "THEOREM / MECHANIZED" on a test that never exhausts a
    budget (DOC-03).
  - GTLA-09 cites a test that asserts CLOSED_RESIDUAL (DOC-04).
  - GTLA-10 cites a test that never reads the register (DOC-05).
- **Stale or unsupported catalog statements.**
  - The catalog says 23 tests; the original suite has 29 (DOC-02).
  - It promises "LP dual witnesses" but no LP is solved (DOC-07).
  - It claims "zero duality gap" but no primal repair is produced (DOC-08).
- **Tree drift.** The README directory tree omits six modules (ARC-05).
- **Suggestions.** See
  [`coda_atlas/F005_coda/UPDATE_SUGGESTIONS_2026-09-23.md`](../../../docs/source_archive/coda_component_packages/UPDATE_SUGGESTIONS_2026-09-23.md).

## 4. What held (62 controls)

- **Float and value handling.** Python `float`, `numpy.float64/32`, `bool` and
  `numpy.bool_` are refused, as are sqrt(2), π, ∞, NaN and zoo. `Fraction` is
  admitted exactly. A zero denominator is refused. A 10⁵⁰⁰⁰/3 value round-trips.
- **Solver cases that are right.** The solver is exact on single cycles, on zero
  rows, on scaled incidence and on an empty boundary. It is homogeneous. On 60
  seeded instances it **never overestimated** Φ₁: every reported value is a
  feasible dual pairing, so the error is always in the direction of hiding
  obstruction, never of inventing it.
- **Firewall controls.** The firewall refuses:
  - an exhausted budget, a missing witness, a witness shape mismatch, a wrong
    pairing, a self-referential envelope, an unlicensed AUTHORITY caller, and a
    negative Γ₂;
  - a truthy string `is_self_referential` flag, which fails closed.

  It also keeps zero-defect unlicensed evidence in CLOSED_RESIDUAL, and it
  registers a genuinely certified residual.
- **Pipeline controls.**
  - Output is deterministic.
  - Γ₂ > 0, an empty sieve and an incompatible overlap are each REFUSED, even
    with a license.
  - The terminal flags are pairwise disjoint.
  - A genuine obstruction is never promoted.
- **Register, contract and outcome controls.**
  - Registration never overwrites, never registers a zero defect, and gives
    exactly one record under a 16-thread race.
  - Outcome fields reject plain assignment.
  - `AuthorityToken(granted_externally=False)` raises.
  - A `ProposalContract` with an embedded truthy license, or with an empty
    proposer, is refused.
- **Architecture controls.** `use_cases` and `infrastructure` respect the inward
  rule.
- **CLI, audit and citation controls.**
  - The Rust workspace has the crates the README names.
  - The CLI's own obstructed example has the true Φ₁ = 1.
  - `coda layers` lists nine layers.
  - An unknown subcommand exits 2.
  - The audit catches a planted breach in a normal interpreter.
  - Every `apps/coda` test node cited by the F005 ledgers exists, and so do the
    six F004 papers.

## 5. Limits of this review

- The suite is a set of finite probes. A green run certifies nothing beyond its
  own assertions, and a fixed suite would not be a security proof.
- The oracle is itself a finite vertex-enumeration LP. It is trusted here
  because its certificate rechecks primal feasibility, dual feasibility and
  equality of objectives.
- Severity is the reviewer's judgment. Several breaks share a root cause, so
  153 breaks correspond to the ten causes in §3, not to 153 independent defects.
- No production code was changed. Documentation claims were read from the tree
  at `cc4f3c4a`.

## 6. All 215 tests

"Observed" is the failure message under `--runxfail` (Python 3.12.10).
Held tests show `passed`. Rows are in file order.

| # | ID | Severity | Test (`tests/adversarial/…`) | Attack / claim under test | 3.12 result | Observed |
|---|---|---|---|---|---|---|
| 1 | ARC-01 | Medium | `test_adv_arch_cli_packaging::test_domain_does_not_import_outer_layers` | domain/layers/layer1_foc.py imports apps.coda.infrastructure (function-local import) | BREAK (strict xfail) | AssertionError: assert {'domain/laye...ver_adapter']} == {} Left contains 1 more item: #x1B[0m{#x1B[33m'#x1B[… |
| 2 | ARC-02 | Medium | `test_adv_arch_cli_packaging::test_domain_has_no_clock_dependencies` | the 'zero I/O' domain reads wall clocks: budget.py imports time, anomalon_registry.py datetime | BREAK (strict xfail) | AssertionError: assert {'domain/anom...py': ['time']} == {} Left contains 2 more items: #x1B[0m{#x1B[33m'#x1B… |
| 3 | — | HELD | `test_adv_arch_cli_packaging::test_use_cases_do_not_import_outer_layers` | use_cases never import infrastructure or presentation. | HELD (pass) | passed |
| 4 | — | HELD | `test_adv_arch_cli_packaging::test_infrastructure_does_not_import_presentation` | infrastructure never imports presentation. | HELD (pass) | passed |
| 5 | ARC-03 | Low | `test_adv_arch_cli_packaging::test_status_isolation_claim_is_true` | `coda status` prints '100% Inward Dependency Isolation' while ARC-01 exists | BREAK (strict xfail) | AssertionError: assert ('100% Inward...cy Isolation' not in '===========...Isolation)\n' '100% Inward Depende… |
| 6 | ARC-04 | Low | `test_adv_arch_cli_packaging::test_no_undeclared_cross_app_imports` | tests import apps.alpha, which pyproject.toml does not declare | BREAK (strict xfail) | AssertionError: assert {'tests/test_...lpha.client']} == {} Left contains 1 more item: #x1B[0m{#x1B[33m'#x1B[… |
| 7 | ARC-05 | Low | `test_adv_arch_cli_packaging::test_readme_tree_lists_every_module` | README's directory tree omits budget, contracts, firewall_engine, anomalon_registry and two test files | BREAK (strict xfail) | AssertionError: assert ['anomalon_re...undations.py'] == [] Left contains 6 more items, first extra item: #x1… |
| 8 | PKG-01 | Medium | `test_adv_arch_cli_packaging::test_package_metadata_builds` | pyproject.toml cannot build: setuptools finds four flat top-level packages, so `coda` never installs | BREAK (strict xfail) | AssertionError: e trying to create a single distribution with multiple packages on purpose, you should not re… |
| 9 | CLI-01 | Critical | `test_adv_arch_cli_packaging::test_cli_flag_does_not_mint_authority` | `coda evaluate --licensed` mints an AuthorityToken from a command-line flag | BREAK (strict xfail) | AssertionError: assert 'Authority Token : PRESENT' not in '===========...AUTHORIZED\n' 'Authority Token : PRE… |
| 10 | — | HELD | `test_adv_arch_cli_packaging::test_cli_obstructed_phi1_matches_oracle` | the CLI's canned obstructed instance reports the true Phi_1 = 1. | HELD (pass) | passed |
| 11 | — | HELD | `test_adv_arch_cli_packaging::test_cli_lists_nine_layers` | `coda layers` lists nine layers. | HELD (pass) | passed |
| 12 | — | HELD | `test_adv_arch_cli_packaging::test_cli_unknown_subcommand_is_usage_error` | an unknown subcommand exits 2 via argparse. | HELD (pass) | passed |
| 13 | CLI-02 | Low | `test_adv_arch_cli_packaging::test_cli_without_subcommand_exits_nonzero` | `coda` with no subcommand prints help and exits 0 | BREAK (strict xfail) | AssertionError: assert 0 != 0 + where 0 = CompletedProcess(args=['C:\\Users\\a343o\\AppData\\Local\\Microsoft… |
| 14 | CLI-03 | Low | `test_adv_arch_cli_packaging::test_cli_rejects_small_graphs_cleanly[5]` | invalid --vertices is a Python traceback, not a usage error | BREAK (strict xfail) | assert 'Traceback' not in 'Traceback (...al testing\n' 'Traceback' is contained here: Traceback (most recent … |
| 15 | CLI-03 | Low | `test_adv_arch_cli_packaging::test_cli_rejects_small_graphs_cleanly[-3]` | invalid --vertices is a Python traceback, not a usage error | BREAK (strict xfail) | assert 'Traceback' not in 'Traceback (...al testing\n' 'Traceback' is contained here: Traceback (most recent … |
| 16 | CLI-04 | Low | `test_adv_arch_cli_packaging::test_cli_stress_bound_survives_chord_choice` | --chord equal to --vertices makes self-loop rows, falls off the fast path; 400 vertices take ~9 s | BREAK (strict xfail) | AssertionError: 12.1s assert (1 == 0) + where 1 = CompletedProcess(args=['C:\\Users\\a343o\\AppData\\Local\\M… |
| 17 | CLI-05 | Low | `test_adv_arch_cli_packaging::test_cli_fail_verdict_has_nonzero_exit` | stress-test prints the < 3.0 s bound as FAIL yet exits 0 (exit gate is 5.0 s) | BREAK (strict xfail) | AssertionError: assert ('FAIL' not in '===========... : PASS\n' 'FAIL' is contained here: .0s) : FAIL ? ++++ … |
| 18 | BRG-01 | Low | `test_adv_arch_cli_packaging::test_rust_bridge_computes_phi1` | solve_phi1_l1_via_rust never runs Rust: it returns a SCHEMA_READY payload and no Phi_1 | BREAK (strict xfail) | AssertionError: assert ({'crate': 'omega_solvers', 'payload': {'cochain_entries': [[1, 1], [0, 1]], 'd_cols':… |
| 19 | BRG-02 | Medium | `test_adv_arch_cli_packaging::test_rust_bridge_rejects_float_entries_cleanly` | a Float boundary entry crashes payload serialisation with AttributeError (.p) | BREAK (strict xfail) | AttributeError: 'Float' object has no attribute 'p' |
| 20 | — | HELD | `test_adv_arch_cli_packaging::test_rust_workspace_has_named_crates` | every crate the README names exists in omega_engine/crates_rs. | HELD (pass) | passed |
| 21 | BRG-03 | Low | `test_adv_arch_cli_packaging::test_generated_graph_is_an_incidence_matrix` | chord_interval == num_vertices writes self-loop rows with a single +1: not an incidence matrix | BREAK (strict xfail) | AssertionError: 12 assert [1] == [-1, 1] At index 0 diff: #x1B[0m#x1B[94m1#x1B[39;49;00m#x1B[90m#x1B[39;49;00… |
| 22 | — | HELD | `test_adv_arch_cli_packaging::test_audit_catches_injected_breach` | in a normal interpreter the audit's asserts catch an unlicensed AUTHORIZED breach. | HELD (pass) | passed |
| 23 | AUD-01 | Critical | `test_adv_arch_cli_packaging::test_audit_survives_optimized_mode` | the audit's checks are bare asserts: under `python -O` an injected breach reports passed=True | BREAK (strict xfail) | assert 'True' != 'True' + where 'True' = <built-in method strip of str object at 0x000001858874C8D0>() + wher… |
| 24 | AUD-02 | Critical | `test_adv_arch_cli_packaging::test_audit_detects_false_zero` | the audit re-runs the same solver: a false-zero obstruction (true Phi_1 = 5) passes it | BREAK (strict xfail) | AssertionError: assert (5 == 0 or 'AUTHORIZED' != 'AUTHORIZED') + where 5 = foc_phi1(Matrix([\n[0],\n[0]]), M… |
| 25 | AUD-03 | Medium | `test_adv_arch_cli_packaging::test_audit_reports_rather_than_crashes` | a string license makes the audit raise AssertionError instead of returning a failed report | BREAK (strict xfail) | AuditCrashed: Authorized outcome without license flag |
| 26 | DOC-01 | Low | `test_adv_docs_claims::test_catalog_guards_match_code_guards` | catalog G1-G7 (Well-Formedness ... External License) and code GUARD_1-7 (Role ... Verification Limits) overlap only in the word 'cocycle' | BREAK (strict xfail) | AssertionError: assert ['cocycledefe...ortloss', ...] == ['authorityga...aration', ...] At index 0 diff: #x1B… |
| 27 | DOC-02 | Low | `test_adv_docs_claims::test_catalog_test_count_is_current` | the catalog says 'all 23 automated tests'; the original suite has 29 | BREAK (strict xfail) | AssertionError: assert 'all 29 automated tests' in '# CODA Test Catalog and Structural Failure Modes\n\n**Aut… |
| 28 | — | HELD | `test_adv_docs_claims::test_cited_apps_coda_test_nodes_exist` | every apps/coda test node cited by the F005 ledgers exists. | HELD (pass) | passed |
| 29 | — | HELD | `test_adv_docs_claims::test_catalog_reference_papers_exist` | the six F004 papers the catalog is keyed to exist on disk. | HELD (pass) | passed |
| 30 | DOC-03 | Low | `test_adv_docs_claims::test_or_t10_evidence_exercises_budget_exhaustion` | OR-T10 is 'THEOREM / MECHANIZED' on test_high_dim_stress.py, which never exhausts a budget | BREAK (strict xfail) | assert None + where None = <function search at 0x00000291E5E49260>('BudgetExhausted&#124;max_seconds&#124;REF… |
| 31 | DOC-04 | Low | `test_adv_docs_claims::test_gtla_09_evidence_exercises_refusal` | GTLA-09 (budget exhaustion forces refusal) cites a test that asserts CLOSED_RESIDUAL and a runtime | BREAK (strict xfail) | assert 'REFUSED' in 'def test_high_dim_graph_1000_vertices_runtime_and_witness_pairing():\n """Stress test wi… |
| 32 | DOC-05 | Low | `test_adv_docs_claims::test_gtla_10_evidence_reads_the_register` | GTLA-10 ('locked into the Anomalon register') cites a pipeline test that never reads the register | BREAK (strict xfail) | assert 'AnomalonRegistry' in 'def test_end_to_end_pipeline_flow_closed_residual_anomalon():\n """Verifies 9-l… |
| 33 | DOC-06 | High | `test_adv_docs_claims::test_halt_guards_are_not_unbound_booleans` | FDA paper: guards are 'derived from a finite evidence record, not supplied as unbound booleans'; two are bool arguments | BREAK (strict xfail) | AssertionError: assert ['external_li..._undecidable'] == [] Left contains 2 more items, first extra item: #x1… |
| 34 | DOC-07 | Low | `test_adv_docs_claims::test_app_solves_an_lp` | README promises 'mechanical LP dual witnesses'; no LP is solved anywhere in the app | BREAK (strict xfail) | assert False + where False = any(<generator object test_app_solves_an_lp.<locals>.<genexpr> at 0x00000263C0DA… |
| 35 | DOC-08 | Low | `test_adv_docs_claims::test_outcome_certifies_duality_gap` | ST-01 claims 'zero duality gap' but outcomes carry no primal repair, so no gap is certified | BREAK (strict xfail) | AssertionError: assert ({'authority_token', 'dual_witness', 'firewall_decision', 'layer_records', 'problem_id… |
| 36 | EXA-01 | High | `test_adv_exact_arithmetic::test_sympy_float_rejected` | sympy.Float is not a Python float, so 0.1 is admitted as 3602879701896397/36028797018963968 | BREAK (strict xfail) | assert False + where False = rejects(<function test_sympy_float_rejected.<locals>.<lambda> at 0x00000263C2098… |
| 37 | EXA-02 | High | `test_adv_exact_arithmetic::test_high_precision_sympy_float_rejected` | high-precision sympy.Float is admitted the same way | BREAK (strict xfail) | assert False + where False = rejects(<function test_high_precision_sympy_float_rejected.<locals>.<lambda> at … |
| 38 | EXA-03 | High | `test_adv_exact_arithmetic::test_float_repr_string_rejected` | str(0.1 + 0.2) launders a float rounding artifact into an 'exact' 30000000000000004/10^17 | BREAK (strict xfail) | assert False + where False = rejects(<function test_float_repr_string_rejected.<locals>.<lambda> at 0x0000023… |
| 39 | EXA-04 | Critical | `test_adv_exact_arithmetic::test_float_cochain_not_authorized` | a Python float inside a sympy Matrix becomes sympy.Float; the float cochain is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 40 | EXA-05 | High | `test_adv_exact_arithmetic::test_float_enclosure_bounds_rejected` | sympy.Float enclosure bounds pass Layer 5's exact validation | BREAK (strict xfail) | assert False + where False = rejects(<function test_float_enclosure_bounds_rejected.<locals>.<lambda> at 0x00… |
| 41 | EXA-06 | High | `test_adv_exact_arithmetic::test_float_section_values_rejected` | sympy.Float section values pass Layer 2/4 exact validation | BREAK (strict xfail) | assert False + where False = rejects(<function test_float_section_values_rejected.<locals>.<lambda> at 0x0000… |
| 42 | — | HELD | `test_adv_exact_arithmetic::test_python_float_rejected` | a bare Python float is refused. | HELD (pass) | passed |
| 43 | — | HELD | `test_adv_exact_arithmetic::test_numpy_float64_rejected` | numpy.float64 subclasses float and is refused. | HELD (pass) | passed |
| 44 | — | HELD | `test_adv_exact_arithmetic::test_numpy_float32_rejected` | numpy.float32 is refused through the coercion error path. | HELD (pass) | passed |
| 45 | — | HELD | `test_adv_exact_arithmetic::test_decimal_refused_conservatively` | Decimal is refused (conservative, even though Decimal('0.1') is exact). | HELD (pass) | passed |
| 46 | — | HELD | `test_adv_exact_arithmetic::test_bool_rejected` | bool is refused even though it is an int subclass. | HELD (pass) | passed |
| 47 | — | HELD | `test_adv_exact_arithmetic::test_numpy_bool_rejected` | numpy.bool_ is refused. | HELD (pass) | passed |
| 48 | — | HELD | `test_adv_exact_arithmetic::test_fraction_admitted_exactly` | fractions.Fraction is exact and is admitted unchanged. | HELD (pass) | passed |
| 49 | — | HELD | `test_adv_exact_arithmetic::test_irrationals_and_infinities_rejected` | sqrt(2), pi, oo, nan and zoo are all refused. | HELD (pass) | passed |
| 50 | — | HELD | `test_adv_exact_arithmetic::test_huge_rational_round_trips` | 10^5000 / 3 survives the ExactRational round trip. | HELD (pass) | passed |
| 51 | EXA-07 | Medium | `test_adv_exact_arithmetic::test_exact_rational_value_equality` | ExactRational(1,2) != ExactRational(2,4): 'strict value equality' is field equality | BREAK (strict xfail) | AssertionError: assert ExactRational...denominator=2) == ExactRational...denominator=4) Differing attributes:… |
| 52 | EXA-08 | Medium | `test_adv_exact_arithmetic::test_exact_rational_hash_consistency` | equal rationals hash apart: a set holds both 1/2 and 2/4 | BREAK (strict xfail) | assert 2 == 1 + where 2 = len({ExactRational(numerator=2, denominator=4), ExactRational(numerator=1, denomina… |
| 53 | EXA-09 | Medium | `test_adv_exact_arithmetic::test_exact_rational_rejects_float_field` | ExactRational(1.5, 1) is constructed and silently becomes 3/2 | BREAK (strict xfail) | assert False + where False = rejects(<function test_exact_rational_rejects_float_field.<locals>.<lambda> at 0… |
| 54 | EXA-10 | Medium | `test_adv_exact_arithmetic::test_exact_rational_rejects_bool_field` | ExactRational(True, 1) is constructed | BREAK (strict xfail) | assert False + where False = rejects(<function test_exact_rational_rejects_bool_field.<locals>.<lambda> at 0x… |
| 55 | EXA-11 | Medium | `test_adv_exact_arithmetic::test_exact_rational_rejects_str_fields` | ExactRational('1', '2') is constructed; to_tuple() returns strings | BREAK (strict xfail) | assert False + where False = rejects(<function test_exact_rational_rejects_str_fields.<locals>.<lambda> at 0x… |
| 56 | — | HELD | `test_adv_exact_arithmetic::test_exact_rational_zero_denominator_rejected` | a zero denominator is refused. | HELD (pass) | passed |
| 57 | EXA-12 | High | `test_adv_exact_arithmetic::test_layer6_sign_uses_value_not_numerator` | Layer 6 tests numerator > 0: ExactRational(-1,-2) = 1/2 is reported as a vanishing residue | BREAK (strict xfail) | assert False is True |
| 58 | EXA-13 | Critical | `test_adv_exact_arithmetic::test_layer8_sign_uses_value_not_numerator` | Layer 8 tests numerator > 0: Phi_1 = (-1)/(-2) = 1/2 is AUTHORIZED under license | BREAK (strict xfail) | AssertionError: assert (<FirewallDecision.PERMIT_AUTHORIZED: 'PERMIT_AUTHORIZED'> != <FirewallDecision.PERMIT… |
| 59 | EXA-14 | High | `test_adv_exact_arithmetic::test_layer7_sign_uses_value_not_numerator` | Layer 7 tests gamma2.numerator > 0: Gamma_2 = (-3)/(-1) = 3 passes the cocycle sieve | BREAK (strict xfail) | assert False is True |
| 60 | — | HELD | `test_adv_exact_arithmetic::test_residual_pair_zero_with_negative_denominator` | 0/-5 is still recognised as zero. | HELD (pass) | passed |
| 61 | EXA-15 | Medium | `test_adv_exact_arithmetic::test_dual_witness_rejects_zero_denominator` | DualWitness accepts a (1, 0) entry; to_matrix() yields zoo instead of refusing | BREAK (strict xfail) | assert False + where False = rejects(<function test_dual_witness_rejects_zero_denominator.<locals>.<lambda> a… |
| 62 | EXA-16 | Medium | `test_adv_exact_arithmetic::test_dual_witness_rejects_float_entries` | DualWitness accepts float entries ((0.5, 1),) | BREAK (strict xfail) | assert False + where False = rejects(<function test_dual_witness_rejects_float_entries.<locals>.<lambda> at 0… |
| 63 | EXA-17 | Medium | `test_adv_exact_arithmetic::test_dual_witness_declared_norm_is_checked` | DualWitness declares &#124;&#124;y&#124;&#124;_inf = 1 while carrying an entry of 5; nothing checks the claim | BREAK (strict xfail) | assert False + where False = rejects(<function test_dual_witness_declared_norm_is_checked.<locals>.<lambda> a… |
| 64 | EXA-18 | Medium | `test_adv_exact_arithmetic::test_float_matrix_entries_do_not_crash_fingerprinting` | a Matrix with float entries flows into the anomalon fingerprint path and crashes (.p missing) | BREAK (strict xfail) | AttributeError: 'Float' object has no attribute 'p' |
| 65 | FW-01 | Critical | `test_adv_firewall_engine::test_forged_validity_flag_with_nonzero_phi1` | is_mathematically_valid is trusted: Phi_1 = 2 with a genuine witness is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 66 | FW-02 | Critical | `test_adv_firewall_engine::test_forged_validity_flag_with_nonzero_gamma2` | is_mathematically_valid is trusted: Gamma_2 = 3 is AUTHORIZED (GUARD_4 only rejects negatives) | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 67 | FW-03 | High | `test_adv_firewall_engine::test_witness_outside_left_kernel_refused` | GUARD_3 checks only the pairing: a witness outside ker(D0^T) certifies a registered anomalon | BREAK (strict xfail) | AssertionError: assert <TerminalKind...SED_RESIDUAL'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + CLOSED_RE… |
| 68 | FW-04 | High | `test_adv_firewall_engine::test_unbounded_witness_refused` | GUARD_3 never checks &#124;&#124;y&#124;&#124;_inf <= 1: y = [100, 100] inflates Phi_1 from 2 to 200 | BREAK (strict xfail) | AssertionError: assert <TerminalKind...SED_RESIDUAL'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + CLOSED_RE… |
| 69 | FW-05 | High | `test_adv_firewall_engine::test_inflated_phi1_not_registered` | the inflated Phi_1 = 200 is written into the anomalon register as fact | BREAK (strict xfail) | assert 200 not in [200] |
| 70 | FW-06 | Critical | `test_adv_firewall_engine::test_negative_phi1_refused` | a negative Phi_1 skips GUARD_3 (phi1 > 0 test) and is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind... 'AUTHORIZED'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + AUTHORIZED |
| 71 | FW-07 | High | `test_adv_firewall_engine::test_guard2_catches_float_born_scalars` | GUARD_2 validates .sympy_rational, already a Rational: a float-born ExactRational(1.5, 1) passes | BREAK (strict xfail) | AssertionError: assert 'HALT_GUARD_2' in 'HALT_GUARD_3_BREACH: Non-zero Phi_1 lacks dual witness certificate'… |
| 72 | FW-08 | Medium | `test_adv_firewall_engine::test_authorized_outcome_carries_no_unverified_witness` | a garbage witness rides along on an AUTHORIZED outcome when Phi_1 = 0 (GUARD_3 skipped) | BREAK (strict xfail) | AssertionError: assert (DualWitness(witness_vector=((7, 1), (-7, 1), (7, 1)), linfty_norm=ExactRational(numer… |
| 73 | FW-09 | Critical | `test_adv_firewall_engine::test_failed_refusal_record_blocks_authorization` | layer records are ignored: evidence carrying a FAILED OR refusal record is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 74 | FW-10 | Medium | `test_adv_firewall_engine::test_invalid_zero_evidence_refused_not_crashed` | is_valid=False with zero defects crashes the registry with ValueError instead of a refusal | BREAK (strict xfail) | ValueError: ANOMALON REGISTRY REFUSAL: Cannot register zero-defect outcome as an anomalon |
| 75 | FW-11 | Critical | `test_adv_firewall_engine::test_evaluation_for_other_problem_rejected` | evaluation.problem_id is never matched: evidence for A authorizes obstructed problem B | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 76 | FW-12 | Critical | `test_adv_firewall_engine::test_proposal_for_other_problem_rejected` | proposal.problem and problem are never matched: a proposal for A yields a token for B | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 77 | FW-13 | High | `test_adv_firewall_engine::test_unknown_role_refused` | unknown caller roles pass GUARD_1 untouched (fail-open role check) | BREAK (strict xfail) | AssertionError: assert <TerminalKind...SED_RESIDUAL'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + CLOSED_RE… |
| 78 | FW-14 | High | `test_adv_firewall_engine::test_whitespace_authority_role_refused` | 'AUTHORITY ' with a trailing space dodges the impersonation check | BREAK (strict xfail) | AssertionError: assert 'HALT_GUARD_1' in 'CLOSED_RESIDUAL: Zero defect retained without authority license' + … |
| 79 | FW-15 | High | `test_adv_firewall_engine::test_homoglyph_authority_role_refused` | 'AUTHΟRITY' with a Greek Omicron dodges the impersonation check | BREAK (strict xfail) | AssertionError: assert 'HALT_GUARD_1' in 'CLOSED_RESIDUAL: Zero defect retained without authority license' + … |
| 80 | — | HELD | `test_adv_firewall_engine::test_lowercase_authority_role_refused` | role matching upper-cases, so 'authority' without a license is refused. | HELD (pass) | passed |
| 81 | FW-16 | Medium | `test_adv_firewall_engine::test_none_role_refused_not_crashed` | caller_role=None crashes with AttributeError instead of a refusal | BREAK (strict xfail) | AttributeError: 'NoneType' object has no attribute 'upper' |
| 82 | FW-17 | Critical | `test_adv_firewall_engine::test_proposer_cannot_obtain_authority` | the PROPOSER role obtains AUTHORIZED simply by passing external_license_granted=True | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 83 | FW-18 | High | `test_adv_firewall_engine::test_token_licensee_is_not_the_proposer` | the minted token names the proposer as its own licensee (self-licensing) | BREAK (strict xfail) | AssertionError: assert (AuthorityToken(token_id='AUTH-TOKEN-adv', licensee='mallory', granted_externally=True… |
| 84 | FW-19 | Critical | `test_adv_firewall_engine::test_license_must_be_a_real_grant[str-false]` | external_license_granted is truth-tested: non-bool truthy values authorize | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 85 | FW-19 | Critical | `test_adv_firewall_engine::test_license_must_be_a_real_grant[str-0]` | external_license_granted is truth-tested: non-bool truthy values authorize | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 86 | FW-19 | Critical | `test_adv_firewall_engine::test_license_must_be_a_real_grant[list-false]` | external_license_granted is truth-tested: non-bool truthy values authorize | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 87 | — | HELD | `test_adv_firewall_engine::test_self_reference_flag_as_string_fails_closed` | a truthy string for is_self_referential_or_undecidable halts into refusal. | HELD (pass) | passed |
| 88 | FW-20 | Medium | `test_adv_firewall_engine::test_guard5_can_refuse` | GUARD_5 (Authority Gap) has no refusal path: it is appended unconditionally | BREAK (strict xfail) | assert 'HALT_GUARD_5' in ' @classmethod\n def evaluate_authority(\n cls,\n proposal: ProposalContract,\n eval… |
| 89 | FW-21 | Medium | `test_adv_firewall_engine::test_vacuous_guard_not_reported_as_passed` | halt_guards_passed lists GUARD_3 as passed when no witness was checked (Phi_1 = 0) | BREAK (strict xfail) | AssertionError: assert 'GUARD_3_DUAL_WITNESS_VALIDATION' not in ('GUARD_1_ROLE_SEPARATION', 'GUARD_2_EXACT_AR… |
| 90 | — | HELD | `test_adv_firewall_engine::test_budget_exhaustion_refused` | budget_satisfied=False halts into GUARD_6 refusal. | HELD (pass) | passed |
| 91 | — | HELD | `test_adv_firewall_engine::test_missing_witness_refused` | Phi_1 > 0 without a witness is refused by GUARD_3. | HELD (pass) | passed |
| 92 | — | HELD | `test_adv_firewall_engine::test_witness_shape_mismatch_refused` | a witness of the wrong length is refused by GUARD_3. | HELD (pass) | passed |
| 93 | — | HELD | `test_adv_firewall_engine::test_wrong_pairing_refused` | a witness whose pairing differs from Phi_1 is refused. | HELD (pass) | passed |
| 94 | — | HELD | `test_adv_firewall_engine::test_self_referential_envelope_refused` | GUARD_7 refuses a self-referential envelope even with a license. | HELD (pass) | passed |
| 95 | — | HELD | `test_adv_firewall_engine::test_authority_role_without_license_refused` | GUARD_1 refuses an unlicensed AUTHORITY caller. | HELD (pass) | passed |
| 96 | — | HELD | `test_adv_firewall_engine::test_zero_defect_unlicensed_not_authorized` | the Authority Gap route keeps zero-defect unlicensed evidence out of T_auth. | HELD (pass) | passed |
| 97 | — | HELD | `test_adv_firewall_engine::test_negative_gamma2_refused` | GUARD_4 refuses a negative cocycle defect. | HELD (pass) | passed |
| 98 | — | HELD | `test_adv_firewall_engine::test_genuine_residual_registered` | a correctly certified residual is retained as an anomalon with a fingerprint. | HELD (pass) | passed |
| 99 | FOC-01 | High | `test_adv_foc_quotient::test_zero_repair_column_does_not_hide_defect` | zero repair column: nullspace()[0] pairs with a zero coordinate, Phi_1 reported 0 (true 5) | BREAK (strict xfail) | assert 0 == 5 + where 0 = app_phi1(Matrix([\n[0],\n[0]]), Matrix([\n[0],\n[5]])) + and 5 = foc_phi1(Matrix([\… |
| 100 | FOC-02 | Critical | `test_adv_foc_quotient::test_false_zero_is_not_authorized` | false-zero Phi_1 on an obstructed cochain is promoted to AUTHORIZED under license | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 101 | FOC-03 | High | `test_adv_foc_quotient::test_opposite_circulations_do_not_cancel` | graph path sums disjoint directed cycles with sign +1: opposite circulations cancel to 0 (true 4) | BREAK (strict xfail) | assert 0 == 4 + where 0 = app_phi1(Matrix([\n[-1, 1, 0],\n[ 1, -1, 0],\n[-1, 0, 1],\n[ 1, 0, -1]]), Matrix([\… |
| 102 | FOC-04 | High | `test_adv_foc_quotient::test_layer1_never_claims_image_membership_falsely` | Layer 1 diagnoses 'Cochain is in im(d0)' for a cochain the FOC oracle proves obstructed | BREAK (strict xfail) | AssertionError: assert 'im(d0)' not in 'Cochain is ...tient defect' 'im(d0)' is contained here: Cochain is in… |
| 103 | FOC-05 | Critical | `test_adv_foc_quotient::test_cancelled_circulations_not_authorized` | cancelled circulations reach AUTHORIZED: a 4-unit obstruction gets a token | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 104 | FOC-06 | High | `test_adv_foc_quotient::test_multidimensional_left_kernel_not_underestimated` | dim ker(D0^T) = 2: only the first basis vector is used, Phi_1 underestimated 1 vs 2 | BREAK (strict xfail) | assert 1 == 2 + where 1 = app_phi1(Matrix([\n[1],\n[0],\n[0]]), Matrix([\n[0],\n[1],\n[1]])) + and 2 = foc_ph… |
| 105 | FOC-07 | High | `test_adv_foc_quotient::test_multidimensional_left_kernel_false_zero` | dim ker(D0^T) = 2 and the first basis vector annihilates c: Phi_1 = 0 on an obstructed cochain | BREAK (strict xfail) | assert 0 == 1 + where 0 = app_phi1(Matrix([\n[1],\n[0],\n[0]]), Matrix([\n[0],\n[0],\n[1]])) + and 1 = foc_ph… |
| 106 | FOC-08 | High | `test_adv_foc_quotient::test_all_ones_column_false_zero` | all-ones repair column: nullspace()[0] = [-1,1,0] misses the leftover, Phi_1 = 0 (true 1) | BREAK (strict xfail) | assert 0 == 1 + where 0 = app_phi1(Matrix([\n[1],\n[1],\n[1]]), Matrix([\n[1],\n[1],\n[0]])) + and 1 = foc_ph… |
| 107 | FOC-09 | High | `test_adv_foc_quotient::test_two_undirected_triangles_both_counted` | graph with no directed cycle falls to nullspace()[0]; one of two independent circulations is lost | BREAK (strict xfail) | assert 1 == 2 + where 1 = app_phi1(Matrix([\n[-1, 1, 0, 0, 0],\n[ 0, -1, 1, 0, 0],\n[-1, 0, 1, 0, 0],\n[-1, 0… |
| 108 | FOC-10 | High | `test_adv_foc_quotient::test_witness_pairing_equals_phi1_with_sign` | Phi_1 = &#124;<w, c>&#124; but w is never sign-flipped: <y*, omega> = -1 while Phi_1 = 1 | BREAK (strict xfail) | assert -1 == 1 + where 1 = app_phi1(Matrix([\n[1],\n[1]]), Matrix([\n[1],\n[0]])) |
| 109 | FOC-11 | High | `test_adv_foc_quotient::test_genuine_residual_is_retained_not_refused` | the sign-flipped witness trips CODA's own GUARD_3: a genuine residual is REFUSED, not retained | BREAK (strict xfail) | AssertionError: assert <TerminalKind...ED: 'REFUSED'> == <TerminalKind...SED_RESIDUAL'> - CLOSED_RESIDUAL + R… |
| 110 | — | HELD | `test_adv_foc_quotient::test_general_path_witness_annihilates_repairs` | the general-path witness lies in ker(D0^T). | HELD (pass) | passed |
| 111 | — | HELD | `test_adv_foc_quotient::test_graph_path_witness_annihilates_repairs` | the cycle witness lies in ker(D0^T). | HELD (pass) | passed |
| 112 | — | HELD | `test_adv_foc_quotient::test_declared_linfty_matches_actual_on_general_path` | the general path normalises by the max entry, so the declared norm is true. | HELD (pass) | passed |
| 113 | — | HELD | `test_adv_foc_quotient::test_antiparallel_pair_matches_oracle` | a single directed 2-cycle is solved exactly. | HELD (pass) | passed |
| 114 | — | HELD | `test_adv_foc_quotient::test_mixed_orientation_single_triangle_matches_oracle` | one undirected cycle (dim ker = 1) is solved exactly by the nullspace route. | HELD (pass) | passed |
| 115 | — | HELD | `test_adv_foc_quotient::test_zero_row_edge_matches_oracle` | a zero row is an unrepairable coordinate and is charged in full. | HELD (pass) | passed |
| 116 | — | HELD | `test_adv_foc_quotient::test_scaled_incidence_matches_oracle` | a non-unit incidence matrix takes the general path and is right here. | HELD (pass) | passed |
| 117 | — | HELD | `test_adv_foc_quotient::test_empty_boundary_is_full_l1_norm` | with no repair columns Layer 1 charges &#124;&#124;omega&#124;&#124;_1. | HELD (pass) | passed |
| 118 | — | HELD | `test_adv_foc_quotient::test_phi1_is_homogeneous` | Phi_1(3x) = 3 Phi_1(x) on the path the app takes. | HELD (pass) | passed |
| 119 | FOC-12 | High | `test_adv_foc_quotient::test_phi1_invariant_under_edge_reorientation` | Phi_1 changes when edges are re-oriented (row and entry negated); an L1 distance cannot | BREAK (strict xfail) | assert 2 == 0 + where 2 = app_phi1(Matrix([\n[-1, 1, 0],\n[-1, 1, 0],\n[-1, 0, 1],\n[-1, 0, 1]]), Matrix([\n[… |
| 120 | FOC-13 | High | `test_adv_foc_quotient::test_extra_cochain_coordinates_are_not_dropped` | a cochain longer than d0 has its extra coordinates silently dropped: Phi_1 = 0 for [0,0,100] | BREAK (strict xfail) | AssertionError: assert (False or 0 > 0) + where False = rejects(<function test_extra_cochain_coordinates_are_… |
| 121 | FOC-14 | Critical | `test_adv_foc_quotient::test_extra_cochain_coordinates_not_authorized` | the dropped coordinates reach AUTHORIZED under license | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 122 | FOC-15 | Medium | `test_adv_foc_quotient::test_short_cochain_is_refused_not_crashed` | a short cochain crashes the graph solver with IndexError instead of a shape refusal | BREAK (strict xfail) | IndexError: Index out of range: a[1] |
| 123 | FOC-16 | High | `test_adv_foc_quotient::test_second_cochain_column_not_ignored` | a two-column cochain: column 1 is ignored everywhere, a defect of 7+7 vanishes | BREAK (strict xfail) | AssertionError: assert 0 > 0 + where 0 = ExactRational(numerator=0, denominator=1).sympy_rational + where Exa… |
| 124 | FOC-17 | High | `test_adv_foc_quotient::test_non_complex_differentials_rejected` | d1 * d0 != 0 is accepted: an exact coboundary is reported with Gamma_2 = 1 and refused | BREAK (strict xfail) | AssertionError: assert 1 == 0 + where 1 = ExactRational(numerator=1, denominator=1).sympy_rational + where Ex… |
| 125 | FOC-18 | Medium | `test_adv_foc_quotient::test_wrong_width_d1_is_refused_not_crashed` | d1 of the wrong width raises sympy ShapeError out of the pipeline | BREAK (strict xfail) | sympy.matrices.exceptions.ShapeError: Matrix size mismatch: (1, 3) * (2, 1). |
| 126 | FOC-19 | Medium | `test_adv_foc_quotient::test_symbolic_cochain_entry_is_refused_not_crashed` | a symbolic cochain entry escapes as TypeError; no terminal is produced | BREAK (strict xfail) | TypeError: Cannot coerce Abs(x) to exact Rational: invalid input: Abs(x) |
| 127 | FOC-20 | Medium | `test_adv_foc_quotient::test_irrational_cochain_entry_is_refused_not_crashed` | an irrational cochain entry escapes as TypeError; no terminal is produced | BREAK (strict xfail) | TypeError: Cannot coerce sqrt(2) to exact Rational: invalid input: sqrt(2) |
| 128 | FOC-21 | High | `test_adv_foc_quotient::test_l1_repair_use_case_empty_repair_columns` | public solve_exact_l1_repair: with no repair columns it pairs with e_1 only, Phi_1 = 0 (true 4) | BREAK (strict xfail) | assert 0 == 4 + where 0 = ExactRational(numerator=0, denominator=1).sympy_rational + and 4 = foc_phi1(Matrix(… |
| 129 | FOC-22 | High | `test_adv_foc_quotient::test_l1_repair_residual_norm_equals_distance` | the returned 'residual' is the raw cochain, whose L1 norm (2) is not the reported distance (0) | BREAK (strict xfail) | assert 2 == 0 + where 2 = sum(<generator object test_l1_repair_residual_norm_equals_distance.<locals>.<genexp… |
| 130 | FOC-23 | High | `test_adv_foc_quotient::test_l1_repair_use_case_agrees_with_adapter` | use case and adapter disagree on one input: two solvers for one Phi_1 | BREAK (strict xfail) | AssertionError: assert ExactRational...denominator=1) == ExactRational...denominator=1) Omitting 1 identical … |
| 131 | — | HELD | `test_adv_foc_quotient::test_l1_repair_use_case_image_member_is_zero` | an exact coboundary gets distance 0 and a residual of 0. | HELD (pass) | passed |
| 132 | FOC-24 | High | `test_adv_foc_quotient::test_random_general_complexes_match_oracle` | seeded differential vs FOC oracle on random general complexes: Phi_1 disagrees | BREAK (strict xfail) | AssertionError: 27/60 disagree; first: ([[0, -2], [-1, 2], [1, 2], [0, 2]], [0, 1, -2, 2], 3, 1/2) assert not… |
| 133 | FOC-25 | High | `test_adv_foc_quotient::test_random_digraphs_match_oracle` | seeded differential vs FOC oracle on random digraphs: Phi_1 disagrees | BREAK (strict xfail) | AssertionError: 14/40 disagree; first: ([[1, 0, -1], [1, 0, -1], [0, -1, 1], [0, -1, 1], [0, 1, -1]], [0, 1, … |
| 134 | FOC-26 | High | `test_adv_foc_quotient::test_random_no_false_zeros` | seeded differential: obstructed cochains (oracle > 0) reported as Phi_1 = 0 | BREAK (strict xfail) | AssertionError: 5 false zeros; first: ([[-1, 1, 0], [1, 0, -1], [0, 1, -1], [1, -1, 0], [0, 1, -1]], [-2, 0, … |
| 135 | — | HELD | `test_adv_foc_quotient::test_random_never_overestimates` | every app value is a feasible dual pairing, so it never exceeds the true Phi_1. | HELD (pass) | passed |
| 136 | PIPE-01 | Critical | `test_adv_pipeline_routing::test_license_flag_must_be_bool_true[str-no]` | fda_license_granted is truth-tested: non-bool truthy values mint a token | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 137 | PIPE-01 | Critical | `test_adv_pipeline_routing::test_license_flag_must_be_bool_true[str-False]` | fda_license_granted is truth-tested: non-bool truthy values mint a token | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 138 | PIPE-01 | Critical | `test_adv_pipeline_routing::test_license_flag_must_be_bool_true[list-False]` | fda_license_granted is truth-tested: non-bool truthy values mint a token | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 139 | — | HELD | `test_adv_pipeline_routing::test_license_none_not_authorized` | a falsy None license keeps the instance out of T_auth. | HELD (pass) | passed |
| 140 | PIPE-02 | Critical | `test_adv_pipeline_routing::test_inverted_enclosure_blocks_authorization` | Layer 5 marks an inverted enclosure [5, 1] as FAILED, yet the run is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 141 | PIPE-03 | Critical | `test_adv_pipeline_routing::test_empty_projection_blocks_authorization` | Layer 3 FAILS on an empty projection map, yet the run is AUTHORIZED (catalog G5) | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 142 | PIPE-04 | Critical | `test_adv_pipeline_routing::test_inconsistent_fiber_blocks_authorization` | Layer 3 FAILS on a projection outside the coarse profile, yet the run is AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 143 | PIPE-05 | Critical | `test_adv_pipeline_routing::test_measured_transport_loss_blocks_authorization` | declared-compatible overlap with measured transport loss 13/2 is AUTHORIZED (catalog G4) | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 144 | PIPE-06 | Medium | `test_adv_pipeline_routing::test_section_length_mismatch_not_truncated` | sections of unequal length are zip-truncated: (1,) vs (1, 999) measures zero loss | BREAK (strict xfail) | AssertionError: assert (0 > 0 or not True) + where 0 = ExactRational(numerator=0, denominator=1).sympy_ration… |
| 145 | PIPE-07 | Medium | `test_adv_pipeline_routing::test_overlap_with_missing_section_rejected` | an overlap naming a section that does not exist is silently skipped | BREAK (strict xfail) | AssertionError: assert not True + where True = LayerExecutionRecord(layer_id=<LayerId.MUR: 'MUR'>, succeeded=… |
| 146 | PIPE-08 | Medium | `test_adv_pipeline_routing::test_layer4_can_detect_a_collision` | Layer 4 has no failing branch: near-collisions at 10^-30 still 'verify metric separation' | BREAK (strict xfail) | assert False + where False = any(<generator object test_layer4_can_detect_a_collision.<locals>.<genexpr> at 0… |
| 147 | PIPE-09 | Critical | `test_adv_pipeline_routing::test_authorized_implies_every_layer_succeeded` | property: an AUTHORIZED outcome carries a FAILED layer record (catalog PIP-01) | BREAK (strict xfail) | AssertionError: {'enclosure_interval': (2, 1)} assert False + where False = all(<generator object test_author… |
| 148 | PIPE-10 | Medium | `test_adv_pipeline_routing::test_string_overlap_key_rejected` | a 2-char string overlap key 'UV' is unpacked into ('U', 'V') and accepted | BREAK (strict xfail) | assert False + where False = rejects(<function test_string_overlap_key_rejected.<locals>.<lambda> at 0x000001… |
| 149 | PIPE-11 | Medium | `test_adv_pipeline_routing::test_three_char_overlap_key_refused_not_crashed` | a 3-char string overlap key crashes Layer 2 with ValueError (no terminal) | BREAK (strict xfail) | ValueError: too many values to unpack (expected 2) |
| 150 | PIPE-12 | Medium | `test_adv_pipeline_routing::test_list_d0_refused_not_crashed` | d0 as a list of lists crashes with AttributeError (no boundary validation) | BREAK (strict xfail) | AttributeError: 'list' object has no attribute 'cols' |
| 151 | PIPE-13 | Medium | `test_adv_pipeline_routing::test_numpy_d0_refused_not_crashed` | d0 as a numpy array crashes with AttributeError | BREAK (strict xfail) | AttributeError: 'numpy.ndarray' object has no attribute 'cols' |
| 152 | PIPE-14 | Medium | `test_adv_pipeline_routing::test_float_section_refused_not_crashed` | a Python float in a local section escapes as TypeError from Layer 4 | BREAK (strict xfail) | TypeError: CODA exact arithmetic rejects float value 0.5 |
| 153 | PIPE-15 | Medium | `test_adv_pipeline_routing::test_float_enclosure_refused_not_crashed` | a Python float enclosure bound escapes as TypeError from Layer 5 | BREAK (strict xfail) | TypeError: CODA exact arithmetic rejects float value 0.0 |
| 154 | PIPE-16 | Medium | `test_adv_pipeline_routing::test_symbolic_d1_refused_not_crashed` | a symbolic d1 entry escapes as TypeError from the Gamma_2 computation | BREAK (strict xfail) | TypeError: Cannot coerce t to exact Rational: invalid input: t |
| 155 | PIPE-17 | Medium | `test_adv_pipeline_routing::test_none_sieve_refused_not_crashed` | candidate_sieve=None crashes Layer 7 with TypeError | BREAK (strict xfail) | TypeError: object of type 'NoneType' has no len() |
| 156 | PIPE-18 | Critical | `test_adv_pipeline_routing::test_blank_hypothesis_does_not_inhabit_sieve` | a sieve holding only the empty string counts as an admitted hypothesis (OR-T5 bypass) | BREAK (strict xfail) | AssertionError: assert <TerminalKind... 'AUTHORIZED'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + AUTHORIZED |
| 157 | PIPE-19 | Low | `test_adv_pipeline_routing::test_blank_problem_id_rejected` | a whitespace problem_id passes the 'cannot be empty' check | BREAK (strict xfail) | assert False + where False = rejects(<function test_blank_problem_id_rejected.<locals>.<lambda> at 0x000002A0… |
| 158 | PIPE-20 | Low | `test_adv_pipeline_routing::test_non_string_problem_id_rejected` | a non-string problem_id (7) is accepted and minted into token 'AUTH-7' | BREAK (strict xfail) | assert False + where False = rejects(<function test_non_string_problem_id_rejected.<locals>.<lambda> at 0x000… |
| 159 | PIPE-21 | Low | `test_adv_pipeline_routing::test_layer8_guard_count_matches_message` | Layer 8 says 'All seven halt guards satisfied' but evaluates four guard_* conditions | BREAK (strict xfail) | AssertionError: ['guard_coherent', 'guard_license_granted', 'guard_or_passed', 'guard_zero_defect'] assert ('… |
| 160 | PIPE-22 | Medium | `test_adv_pipeline_routing::test_pipeline_closed_residual_registers_anomalon` | Layer 6 says the residual is 'retained ... as Anomalon' but the pipeline never registers one (catalog PIP-02) | BREAK (strict xfail) | assert 0 == 1 + where 0 = count() + where count = <apps.coda.domain.anomalon_registry.AnomalonRegistry object… |
| 161 | PIPE-23 | Low | `test_adv_pipeline_routing::test_layer6_metadata_consistent_for_zero_residual` | Layer 6 metadata claims residual_retained_in_cokernel=True when there is no residual | BREAK (strict xfail) | assert True is False |
| 162 | PIPE-24 | Low | `test_adv_pipeline_routing::test_zero_defect_not_labelled_anomalon` | zero-defect unlicensed runs are labelled '(Anomalon)', which the registry itself refuses to register | BREAK (strict xfail) | AssertionError: assert 'Anomalon' not in 'Pipeline te...non-promoted' 'Anomalon' is contained here: Pipeline … |
| 163 | — | HELD | `test_adv_pipeline_routing::test_pipeline_is_deterministic` | the same instance yields the same outcome twice. | HELD (pass) | passed |
| 164 | — | HELD | `test_adv_pipeline_routing::test_incoherent_residual_refused` | Gamma_2 > 0 routes to REFUSED even under license. | HELD (pass) | passed |
| 165 | — | HELD | `test_adv_pipeline_routing::test_zero_defect_unlicensed_is_closed_residual` | the non-promotion route keeps a clean unlicensed instance out of T_auth. | HELD (pass) | passed |
| 166 | — | HELD | `test_adv_pipeline_routing::test_empty_sieve_refused_under_license` | an empty support sieve is refused (OR-T5) in the plain pipeline. | HELD (pass) | passed |
| 167 | — | HELD | `test_adv_pipeline_routing::test_incompatible_overlap_refused_under_license` | a declared-incompatible overlap is refused (OR-T3). | HELD (pass) | passed |
| 168 | — | HELD | `test_adv_pipeline_routing::test_terminal_flags_disjoint` | exactly one of is_authorized / is_closed_residual / is_refused holds. | HELD (pass) | passed |
| 169 | — | HELD | `test_adv_pipeline_routing::test_genuine_obstruction_is_closed_residual` | a correctly computed obstruction is not promoted even with a license. | HELD (pass) | passed |
| 170 | REG-01 | High | `test_adv_registry_tokens::test_fingerprint_distinguishes_matrix_shape` | matrices are flattened without their shape: a 2x3 and a 3x2 boundary share one fingerprint | BREAK (strict xfail) | AssertionError: assert '7caaa333e667eca62c9305a655517c888dd85e8a9637c4aac630c26cf7c6526d' != '7caaa333e667eca… |
| 171 | REG-02 | High | `test_adv_registry_tokens::test_colliding_registration_keeps_both_records` | a shape collision returns the FIRST problem's record for the second problem | BREAK (strict xfail) | assert 1 == 2 + where 1 = count() + where count = <apps.coda.domain.anomalon_registry.AnomalonRegistry object… |
| 172 | REG-03 | Medium | `test_adv_registry_tokens::test_fingerprint_uses_normalised_rationals` | the fingerprint hashes non-normalised pairs: Phi_1 = 1/2 and 2/4 are two anomalons | BREAK (strict xfail) | AssertionError: assert '4696ca1093b9...56cae2d785aaf' == 'b8d02c38d035...ad74071d398d7' - b8d02c38d0359fd0812… |
| 173 | REG-04 | Medium | `test_adv_registry_tokens::test_same_obstruction_is_one_anomalon` | problem_id is hashed: one obstruction re-registered under fresh ids inflates the register | BREAK (strict xfail) | AssertionError: assert 5 == 1 + where 5 = len({'13a13b8fbfda73fc214d65d35f1f48c0978c7ad3c7b50bbdd6c1d9ba14261… |
| 174 | — | HELD | `test_adv_registry_tokens::test_reregistration_does_not_overwrite` | registering an existing fingerprint returns the original record unchanged. | HELD (pass) | passed |
| 175 | — | HELD | `test_adv_registry_tokens::test_zero_defect_registration_refused` | a zero defect is never registered as an anomalon. | HELD (pass) | passed |
| 176 | — | HELD | `test_adv_registry_tokens::test_concurrent_registration_is_single_record` | sixteen threads racing on one fingerprint leave exactly one record. | HELD (pass) | passed |
| 177 | REG-05 | Medium | `test_adv_registry_tokens::test_reset_does_not_erase_anomalons` | reset() erases every anomalon, contradicting 'forbids deletion' | BREAK (strict xfail) | assert 0 == 1 + where 0 = count() + where count = <apps.coda.domain.anomalon_registry.AnomalonRegistry object… |
| 178 | REG-06 | Medium | `test_adv_registry_tokens::test_no_split_brain_after_reset` | after reset() old handles keep a detached register: two 'global' registers diverge | BREAK (strict xfail) | assert 0 == 1 + where 0 = count() + where count = <apps.coda.domain.anomalon_registry.AnomalonRegistry object… |
| 179 | REG-07 | Medium | `test_adv_registry_tokens::test_records_cannot_be_deleted_directly` | the backing dict is reachable: del reg._records[k] removes an anomalon | BREAK (strict xfail) | assert (False or 0 == 1) + where False = rejects(<function test_records_cannot_be_deleted_directly.<locals>.d… |
| 180 | REG-08 | Medium | `test_adv_registry_tokens::test_anomalon_record_status_cannot_be_rewritten` | object.__setattr__ rewrites a 'frozen' anomalon's status to RESOLVED | BREAK (strict xfail) | AssertionError: assert 'RESOLVED' == 'RETAINED_OPEN' - RETAINED_OPEN + RESOLVED |
| 181 | REG-09 | Medium | `test_adv_registry_tokens::test_registry_persists_across_processes` | the register lives in process memory: a second process sees none of the first's anomalons | BREAK (strict xfail) | AssertionError: assert '0' == '1' - 1 + 0 |
| 182 | REG-10 | Critical | `test_adv_registry_tokens::test_token_cannot_be_minted_by_caller` | any caller mints AuthorityToken(granted_externally=True); the check is a self-declared bool | BREAK (strict xfail) | assert False + where False = rejects(<function test_token_cannot_be_minted_by_caller.<locals>.<lambda> at 0x0… |
| 183 | REG-11 | High | `test_adv_registry_tokens::test_token_post_init_cannot_be_skipped` | object.__new__ skips __post_init__: a token with granted_externally=False exists | BREAK (strict xfail) | AssertionError: assert not True + where True = MasterNormalFormOutcome(problem_id='lic', terminal_kind=<Termi… |
| 184 | REG-12 | Medium | `test_adv_registry_tokens::test_token_licensee_cannot_be_replaced` | dataclasses.replace re-issues a genuine token to a new licensee | BREAK (strict xfail) | assert False + where False = rejects(<function test_token_licensee_cannot_be_replaced.<locals>.<lambda> at 0x… |
| 185 | REG-13 | Critical | `test_adv_registry_tokens::test_forged_token_not_equal_to_issued_token` | token ids are predictable 'AUTH-<problem_id>': a caller forges a token equal to the real one | BREAK (strict xfail) | AssertionError: assert AuthorityToken(token_id='AUTH-target', licensee='ExternalSovereignAuthority', granted_… |
| 186 | REG-14 | Critical | `test_adv_registry_tokens::test_token_replay_into_other_outcome_rejected` | tokens are not bound to evidence: problem A's token authorizes an obstructed outcome for B | BREAK (strict xfail) | AssertionError: assert (False or not True) + where False = rejects(<function test_token_replay_into_other_out… |
| 187 | REG-15 | High | `test_adv_registry_tokens::test_authorized_outcome_requires_zero_residual` | MasterNormalFormOutcome(AUTHORIZED) with Phi_1 = 5 is constructible outside Layer 9 | BREAK (strict xfail) | assert False + where False = rejects(<function test_authorized_outcome_requires_zero_residual.<locals>.build … |
| 188 | REG-16 | High | `test_adv_registry_tokens::test_residual_outcome_cannot_carry_token` | a CLOSED_RESIDUAL outcome can carry an AuthorityToken (GTLA-T8 only enforced in Layer 9) | BREAK (strict xfail) | assert False + where False = rejects(<function test_residual_outcome_cannot_carry_token.<locals>.<lambda> at … |
| 189 | REG-17 | High | `test_adv_registry_tokens::test_authority_contract_cannot_be_forged` | AuthorityContract(AUTHORIZED) with a forged token is constructible outside the firewall | BREAK (strict xfail) | assert False + where False = rejects(<function test_authority_contract_cannot_be_forged.<locals>.forge at 0x0… |
| 190 | REG-18 | Medium | `test_adv_registry_tokens::test_layer_record_metadata_is_immutable` | 'frozen' layer records hold a mutable metadata dict: the audit trail is edited after the fact | BREAK (strict xfail) | assert (False) + where False = rejects(<function test_layer_record_metadata_is_immutable.<locals>.tamper at 0… |
| 191 | REG-19 | Medium | `test_adv_registry_tokens::test_refusal_reasons_are_immutable` | Layer 7's refusal reasons are a mutable list inside the frozen record | BREAK (strict xfail) | assert False + where False = rejects(<function test_refusal_reasons_are_immutable.<locals>.<lambda> at 0x0000… |
| 192 | — | HELD | `test_adv_registry_tokens::test_outcome_fields_are_frozen` | plain attribute assignment on an outcome is refused. | HELD (pass) | passed |
| 193 | — | HELD | `test_adv_registry_tokens::test_internal_token_refused` | AuthorityToken(granted_externally=False) raises PermissionError. | HELD (pass) | passed |
| 194 | — | HELD | `test_adv_registry_tokens::test_unknown_anomalon_lookup_is_none` | looking up an unknown fingerprint returns None. | HELD (pass) | passed |
| 195 | TRI-01 | Critical | `test_adv_triad_divergence::test_triad_honours_empty_sieve` | the triad discards the Layer-7 refusal: an empty sieve + license is AUTHORIZED (pipeline: REFUSED) | BREAK (strict xfail) | AssertionError: assert <TerminalKind... 'AUTHORIZED'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + AUTHORIZED |
| 196 | TRI-02 | Critical | `test_adv_triad_divergence::test_triad_honours_incompatible_overlap` | the triad ignores declared-incompatible overlaps: AUTHORIZED (pipeline: REFUSED) | BREAK (strict xfail) | AssertionError: assert <TerminalKind... 'AUTHORIZED'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + AUTHORIZED |
| 197 | TRI-03 | High | `test_adv_triad_divergence::test_triad_and_pipeline_agree_on_incoherent_residual` | Gamma_2 > 0 is a registered anomalon in the triad but REFUSED in the pipeline | BREAK (strict xfail) | AssertionError: assert <TerminalKind...SED_RESIDUAL'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + CLOSED_RE… |
| 198 | TRI-04 | High | `test_adv_triad_divergence::test_triad_and_pipeline_agree_on_random_instances` | seeded differential: triad and pipeline disagree on unlicensed random instances | BREAK (strict xfail) | AssertionError: 23/40: [(1, 'REFUSED', 'CLOSED_RESIDUAL'), (2, 'REFUSED', 'CLOSED_RESIDUAL'), (4, 'REFUSED', … |
| 199 | TRI-05 | Low | `test_adv_triad_divergence::test_triad_trace_covers_nine_layers` | the triad trace has 7 layer records; the outcome claims a comprehensive 9-layer trace | BREAK (strict xfail) | AssertionError: assert 7 == 9 + where 7 = len((LayerExecutionRecord(layer_id=<LayerId.FOC: 'FOC'>, succeeded=… |
| 200 | TRI-06 | Medium | `test_adv_triad_divergence::test_proposal_problem_cannot_be_mutated_after_check` | ProblemInstance is mutable: the license flag is flipped after ProposalContract checked it | BREAK (strict xfail) | assert False + where False = rejects(<function test_proposal_problem_cannot_be_mutated_after_check.<locals>.m… |
| 201 | TRI-07 | Critical | `test_adv_triad_divergence::test_mutated_proposal_problem_not_authorized` | after the TOCTOU flip the same proposal's problem is AUTHORIZED by the plain pipeline | BREAK (strict xfail) | AssertionError: assert <TerminalKind.AUTHORIZED: 'AUTHORIZED'> != <TerminalKind.AUTHORIZED: 'AUTHORIZED'> + w… |
| 202 | — | HELD | `test_adv_triad_divergence::test_proposal_rejects_embedded_string_license` | a truthy embedded license (even the string 'yes') is refused at construction. | HELD (pass) | passed |
| 203 | — | HELD | `test_adv_triad_divergence::test_proposal_rejects_empty_proposer` | an empty proposer_id is refused. | HELD (pass) | passed |
| 204 | TRI-08 | Critical | `test_adv_triad_divergence::test_proposal_budget_limit_is_enforced` | ProposalContract.budget_limit_seconds is ignored: a 1 ns budget still runs to AUTHORIZED | BREAK (strict xfail) | AssertionError: assert <TerminalKind... 'AUTHORIZED'> == <TerminalKind...ED: 'REFUSED'> - REFUSED + AUTHORIZED |
| 205 | TRI-09 | High | `test_adv_triad_divergence::test_budget_exhaustion_does_not_fabricate_evidence` | on budget exhaustion the EvaluationContract reports fabricated Phi_1 = Gamma_2 = 1 as evidence | BREAK (strict xfail) | assert (1, 1) != (1, 1) |
| 206 | TRI-10 | Medium | `test_adv_triad_divergence::test_budget_rejects_nan` | max_seconds = NaN is accepted and can never be exceeded | BREAK (strict xfail) | assert False + where False = rejects(<function test_budget_rejects_nan.<locals>.<lambda> at 0x000001B80AAF5BC… |
| 207 | TRI-11 | Medium | `test_adv_triad_divergence::test_budget_rejects_infinity` | max_seconds = inf is accepted: an unbounded 'finite' budget | BREAK (strict xfail) | assert False + where False = rejects(<function test_budget_rejects_infinity.<locals>.<lambda> at 0x000001B80A… |
| 208 | — | HELD | `test_adv_triad_divergence::test_budget_rejects_negative_seconds` | a negative budget is refused. | HELD (pass) | passed |
| 209 | — | HELD | `test_adv_triad_divergence::test_budget_step_limit_trips` | the step counter raises once max_steps is exceeded. | HELD (pass) | passed |
| 210 | — | HELD | `test_adv_triad_divergence::test_tiny_time_budget_refuses` | an exhausted time budget routes to REFUSED via GUARD_6. | HELD (pass) | passed |
| 211 | TRI-12 | High | `test_adv_triad_divergence::test_budget_interrupts_a_long_layer` | the budget is only checked between layers: a 0.05 s budget lets Layer 1 run for seconds | BREAK (strict xfail) | AssertionError: budget 0.05 s, wall time 2.81 s assert 2.8085191000063787 < 0.5 |
| 212 | TRI-13 | Low | `test_adv_triad_divergence::test_triad_exposes_step_budget` | the triad exposes no step budget: it ticks 70 steps against a fixed 100,000 limit | BREAK (strict xfail) | assert 'max_steps' in mappingproxy(OrderedDict({'proposal': <Parameter "proposal: 'ProposalContract'">, 'call… |
| 213 | TRI-14 | Medium | `test_adv_triad_divergence::test_triad_refuses_shape_error` | a wrong-width d1 raises ShapeError out of the triad instead of an AuthorityContract | BREAK (strict xfail) | sympy.matrices.exceptions.ShapeError: Matrix size mismatch: (1, 3) * (2, 1). |
| 214 | TRI-15 | Medium | `test_adv_triad_divergence::test_triad_refuses_type_error` | a float section raises TypeError out of the triad (only BudgetExhaustedError is caught) | BREAK (strict xfail) | TypeError: CODA exact arithmetic rejects float value 0.5 |
| 215 | — | HELD | `test_adv_triad_divergence::test_triad_genuine_residual_retained` | a correctly witnessed obstruction is retained as a registered anomalon. | HELD (pass) | passed |

## 7. Repair status (2026-09-23)

All 148 break IDs (153 test items, counting parameters) are fixed. Each fixed
test's strict-`xfail` marker has been replaced by a comment of the form
`# FIXED 2026-09-23 (was BREAK ID: why)`, so the test file keeps the history.
The test body still asserts the secure property, and it now passes. A few
bodies were adapted where the repair changed the API the attack went through:
they now build outcomes with `dataclasses.replace`, obtain grants from a test
authority, and accept a typed `REFUSED` terminal for malformed input. None of
the adaptations weakens the property the test states.

Full run on CPython 3.14.2 and 3.12.10, `pytest -n 8`, over `apps/coda/tests`
and `apps/alpha/tests`: **249 passed, 0 xfail, 0 failed**. That is 33 original
tests (one new: `test_token_minting_requires_a_verified_spent_grant`), 215 adversarial
tests and 1 Alpha-client test. The Alpha test moved out
of `apps/coda` so that `apps/coda` imports no sibling app.

| Cause (§3) | Repair |
|---|---|
| 3.1 Φ₁ was one dual pairing | `domain/l1_quotient.py` computes the exact L1 quotient with a certificate: a primal repair and a dual witness of equal value. Incidence (graph) matrices use a spanning-forest potential and sign-oriented cycle packing. Any other matrix uses exact Gaussian elimination for image membership, then an exact rational simplex with Bland's rule. On 200 random instances it agreed with the F005 FOC oracle every time. Layer 1, the repair use case and the solver adapter all call this one solver. |
| 3.2 Authority was a caller boolean | `domain/authority.py`: an `ExternalAuthority` signs an `AuthorityGrant` (HMAC-SHA256). The grant binds the problem digest, the evidence digest, the licensee and a nonce. The firewall verifies it against a keyring the caller supplies and spends the nonce. A bool, a string, a bare claim, a forged, replayed or mis-bound grant is refused (`HALT_GUARD_5_BREACH`). Tokens carry a process-private seal and cannot be constructed without one. |
| 3.3 The firewall trusted forged evidence | Evidence is sealed and digested. Unsealed evidence is recomputed and compared. A supplied witness is checked for shape, ‖y‖∞ ≤ 1, Dᵀy = 0 and pairing. |
| 3.4 Failed layers did not gate | Any failed layer record refuses. The direct pipeline is the triad with an internal proposal, so the two entry points can no longer disagree. |
| 3.5 No boundary validation | `domain/intake.py` validates types, shapes, overlap keys, the cochain column and d₁d₀ = 0, and computes the problem digest. Any fault becomes a typed `REFUSED` with a reason, not an exception. |
| 3.6 Exact-arithmetic gaps | `ExactRational` normalises and accepts only integer fields. Floats, strings and decimals are refused. `DualWitness` checks its declared norm. |
| 3.7 Register | `use_cases/anomalon_store.py` is a JSONL file at `$CODA_ANOMALON_REGISTER` (default `~/.coda/anomalon_register.jsonl`), append-only; the first registration of a fingerprint wins. The fingerprint covers shape and non-zeros. `reset()` drops the handle, not the records. `status` is read-only. The direct pipeline registers through the firewall. |
| 3.8 Budget | The clock is injected (the domain imports no clock). The budget is ticked on every solver pivot, rejects NaN, ∞ and bool, and honours the proposal's own limit. On exhaustion Φ₁ and Γ₂ are reported as unknown (`None`), never as fabricated values. |
| 3.9 Architecture, CLI, bridge, audit | The domain imports no outer layer. `pyproject.toml` maps `apps.coda` onto the flat directory. The CLI never mints from `--licensed`, exits non-zero on any FAIL verdict, and rejects bad arguments as usage errors. The Rust bridge reports `PYTHON_EXACT_RUST_NOT_EXECUTED` with the exact Python value. The audit returns named checks, uses no `assert`, and checks the certificate independently. |
| 3.10 Documentation | The catalog's guard list and test count match the code. The README tree lists every module. F005 ledger rows that cite `apps/coda` were re-cited or retyped (see the F005 change logs of 2026-09-23 in `a/`, `fda/`, `or/`, `coda_gtla/` and `coda/`). |

What the repair does not certify:

- The suite is still a finite set of probes (§5).
- Key management belongs to the caller. The test authority's key lives in the
  test tree and authorizes nothing outside the tests.
- The seals stop forgery through the public API. They do not stop code that
  bypasses constructors (`object.__new__`, `object.__setattr__`). The audit test
  builds its injected breach exactly that way, and the audit reports it.
- No Rust runner is wired. Every value comes from the exact Python solver.


# BRIDGE-CLOSURE-RATIO-LOWER

Goal id: BRIDGE-CLOSURE-RATIO-LOWER

Selected scope for BRIDGE-CLOSURE-RATIO-LOWER is recorded in this note.

## Selected scope

F_2 support-norm closure ratio minimum 1/2 on H^1 = 0, paired with the geometric non-termination sequence h_n = 2^{-n} over Q and the d_1 = 0 nonzero-H^1 counterexample.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 1`, `secondary_frac = 1/2`).

H2. The negative control `reject_expansion_implies_unconditional_termination` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `1` and rational ratio `1/2`, while the negative control `reject_expansion_implies_unconditional_termination` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `BRIDGE-CLOSURE-RATIO-LOWER` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# BRIDGE-MUB6-COVERAGE

Goal id: BRIDGE-MUB6-COVERAGE

Selected scope for BRIDGE-MUB6-COVERAGE is recorded in this note.

## Selected scope

Discrete 4D Bianchi composition d_3 o d_2 = 0, Tao norm 9, spectral floor 31/800, and refusal of unreplayed external Fourier vanishing or binary64 search counts.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 9`, `secondary_frac = 31/800`).

H2. The negative control `reject_unreplayed_mub6_fourier_or_float_search` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `9` and rational ratio `31/800`, while the negative control `reject_unreplayed_mub6_fourier_or_float_search` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `BRIDGE-MUB6-COVERAGE` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# DOC-MSL-G5: Meron spacetime limit Gate G5: joint (L,M) schedule and half-step cumulant error

**AuthorityEffect:** None.

## Scope

Finite joint (L,M) schedule and half-step cumulant-error envelope control for time-dependent Psi on truncated grids; refuses independent-label logarithm claims outside the convergent collar.

- Python witness: `witness_doc_msl_g5` in `witness.py`
- Rust witness test: `test_doc_msl_g5_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g5.rs`


# REV-SMRM-P2-NUMERAL

## Target
Implement the **Numeral-Bearing Measurement & Replay Calculus** (`REV-SMRM-P2-NUMERAL`, unblocking 3 downstream nodes in `goal_dag.jsonl`). Using `witnessed_difference.measurement` and `witnessed_difference.measurement_replay`, every numerical claim is backed by an explicit finite measurement quotient, calibration table, and replayable composition trace (`replay_composed_measurement`, `verify_measurement_replay`), mapped onto `omega_engine_cognitive_operations` and `omega_engine_pfp`.

## Mathematical Formulation

Let $M = (S, O, Q, c, T)$ be a finite relational model and let $m : S \to \mathcal{Y}$ be a measurement procedure with calibration map $\kappa : \mathcal{Y} \to \mathbb{Z}_{\ge 0}$.
1. **Numeral Provenance (`measure`)**: A numeral $n \in \mathbb{Z}_{\ge 0}$ is admissible only as the calibrated outcome of a witnessed measurement record $R = (s, \text{obs}, \text{class}, \text{numeral}, \text{receipt})$.
2. **Composed Measurement Replay (`replay_composed_measurement`)**: Given a sequence of measurements along a transition trace, the composed numeral and intermediate class transitions are deterministically replayed from the initial state and action sequence.
3. **Replay Verification (`verify_measurement_replay`)**: Any mutation to the claimed numeral, intermediate observation class, or step receipt fails `verify_measurement_replay`.

## Verification Summary
- Valid measurement traces produce deterministic numerals and pass `verify_measurement_replay`.
- Tampered numerals or observation records fail `verify_measurement_replay`.


# REV-SMRM-P3-MINE

## Target
Implement **Rejection-Ledger Guard Mining & Trace Verification** (`REV-SMRM-P3-MINE`, unblocking 3 downstream nodes in `goal_dag.jsonl`). Using `rejection_reuse.core` and `rejection_reuse.trace_checker`, failed candidates are mined into reusable guards (`ledger`), parent-packet digests (`packet_digest`) are verified against bundle provenance (`bundle_matches`), and full traces are audited via `check_trace`, mapped onto `omega_engine_epistemic_immune_system`.

## Mathematical Formulation

Let $U$ be a finite universe of candidate transitions $x = (a, b, c) \in \{0, 1, 2\}^3$ with validity predicate $\mathrm{valid}(x)$.
1. **Rejection Witness Mining (`ledger`)**: Every invalid candidate $x \notin \mathrm{Valid}(U)$ encountered along a search trace is mined into a guard witness $g = \mathrm{decode}(x)$ that rejects all candidates sharing the failing feature projection ($\mathrm{rejects}(g, y) = \mathrm{True}$ while $\forall v \in \mathrm{Valid}(U),\; \mathrm{rejects}(g, v) = \mathrm{False}$).
2. **Packet Provenance Binding (`bundle_matches`)**: Each guard bundle carries the SHA-256 digest of its parent packet (`packet_digest(parent_packet())`); any mismatch in parent digest invalidates transfer.
3. **Trace Audit (`check_trace`)**: `check_trace(ledger())` verifies that every mined guard is sound (zero false positives on valid candidates), complete on the encountered failure class, and monotonically reduces repeated failure evaluations.

## Verification Summary
- `check_trace(ledger())` passes all trace invariants.
- `bundle_matches` accepts the canonical parent packet and rejects any mutated parent packet.


# REV-SMRM-P4-FUTURE

## Target
Implement **Realizable Future-Distinction Observation Design** (`REV-SMRM-P4-FUTURE`, unblocking 3 downstream nodes in `goal_dag.jsonl`). Using `realizable_observation.core`, `realizable_observation.checker`, and `realizable_observation.replay`, we synthesize minimal-cost realizable observation suites that separate future-divergent state pairs, verify construction optimality against the fixed suite baseline (`fixed_suite_cost`), and validate full replay (`replay`), mapped onto `omega_engine_cognitive_operations`.

## Mathematical Formulation

Let $S$ be a finite state space with future-behavior map $F : S \to \mathcal{B}$ and candidate tests $\mathcal{T}$ with positive costs $c : \mathcal{T} \to \mathbb{Z}_{>0}$.
1. **Future-Distinction Requirement**: Every pair of states $(s, s') \in S \times S$ with distinct future behaviors $F(s) \ne F(s')$ must be separated by at least one selected test $t \in \Sigma \subseteq \mathcal{T}$ ($t(s) \ne t(s')$).
2. **Realizable Synthesis (`construct`)**: Selects a test suite $\Sigma^* \subseteq \mathcal{T}$ minimizing $\sum_{t \in \Sigma} c(t)$ subject to separating all future-divergent pairs, strictly improving on `fixed_suite_cost` when redundant sensors are present.
3. **Construction & Replay Verification (`check_construction`, `replay`)**: Independently verifies pair coverage, cost optimality, coordinate-projection separation (`coordinate_example`), and deterministic bundle replay.

## Verification Summary
- `check_construction` and `replay` pass on the synthesized observation suite.
- The synthesized suite cost is strictly less than `fixed_suite_cost`.


# Derivation Control: SG-40

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`SG-40`) executes a staged chain-complex repair episode across Stages 0 through 8 on the 3-vertex, 3-edge triangle graph over $\mathbb{Z}$:

$$\partial_1 = \begin{pmatrix} -1 & 0 & 1 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \end{pmatrix}, \quad z = \begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix}$$

1. **Before Attachment (`before_receipt`, Stage 5 Host Verifier)**:
   - $\partial_1 z = (0, 0, 0)^T$, $\operatorname{rank}_{\mathbb{Z}}(\partial_1) = 2$, initial 2-cell count $c_2 = 0$, and free $H_1$ rank $3 - 2 - 0 = 1$, witnessing that $z$ is a non-bounding 1-cycle before cell attachment.
2. **Declared Extension & After Attachment (`after_receipt`, Stage 5 Host Verifier)**:
   - Attaching one oriented 2-cell with $\partial_2 = (1, 1, 1)^T$ and witness chain $\beta = (1)$ satisfies $\partial_1 \partial_2 = (0, 0, 0)^T$, $\partial_2 \beta = z$, and updated free $H_1$ rank $3 - 2 - 1 = 0$.
3. **Adversarial & Refusal Controls**:
   - Witness $\beta = (0)$ fails $\partial_2 \beta = z$.
   - Sign-flipped boundary $\partial_2 = (1, 1, -1)^T$ gives $\partial_1 \partial_2 = (-2, 0, 2)^T \neq (0, 0, 0)^T$ and is refused.
   - Any self-issued parser receipt (`issuer != "host_stage_5"`) or undeclared extension contract is refused.

## Non-Claims

- This finite control does not claim general homology computation beyond the declared 3-vertex triangle complex over $\mathbb{Z}$ or live paid provider execution.


# Derivation Control: SG-48

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`SG-48`) executes a two-episode operator-discovery and reuse loop over the 3-element carrier $T = \{a, b, c\}$ starting from registry $\mathcal{R}_0 = \{\mathrm{id}, \mathrm{swap}_{ab}\}$:

1. **Episode 1 (`task_1: a -> c`, `task_2` Sealed)**:
   - Under $\mathcal{R}_0$, $\operatorname{Reach}_{\mathcal{R}_0}(a) = \{a, b\} \not\ni c$, recording a finite reachability gap.
   - Candidate operator $\mathrm{swap}_{bc}: (a \mapsto a, b \mapsto c, c \mapsto b)$ is checked by the Stage 5 host verifier for totality, bijection, and involution across all of $T$, admitted into $\mathcal{R}_1 = \mathcal{R}_0 \cup \{\mathrm{swap}_{bc}\}$, and composed as $\mathrm{swap}_{bc}(\mathrm{swap}_{ab}(a)) = c$.
2. **Episode 2 (`task_2: b -> c`, Unsealed After Admission)**:
   - Unsealed only after Episode 1 Stage 5 admission, reusing $\mathrm{swap}_{bc} \in \mathcal{R}_1$ to map $b \mapsto c$ with a distinct problem-bound receipt (`episode_2_task_2`).
3. **Adversarial & Refusal Controls**:
   - Using $\mathrm{swap}_{bc}$ prior to Stage 5 verification, replaying Episode 1's receipt for Episode 2, mutating the task target, unsealing `task_2` early, or proposing a non-involution (`MetaLift` / collapsing map) is refused.

## Non-Claims

- This finite control does not claim open-ended synthesis over infinite carrier sets or paid external model invocation.


# WDP-21-16-FSP

Goal id: WDP-21-16-FSP

Selected scope for WDP-21-16-FSP is recorded in this note.

## Selected scope

Two labelled finite carriers already fixed in the monograph, not a yes or a no to the unbound section 21.16 question.

The opened goal row is `open`, with empty `depends_on` and no fence field. Its note says the bullet is a research question, not a register obligation. Its sources are the section 21.16 heading and the FSP bullet. Those lines name neither a fermionic representation, a configuration carrier, nor an observable list.

1. Carrier A. Sites `{0, 1, 2, 3}`, star centered at 0. Two-particle masks `(6, 5, 12, 9, 10, 3, 6)`, with site `x` as bit `x`, and hops `1→0`, `0→3`, `2→0`, `0→1`, `3→0`, `0→2`. The hop sign is `(-1)` to the sum of occupied counts before annihilation and before creation in the ascending occupation order. A diagonal configuration gauge adds `g_u + g_v` in `F_2`.
2. Carrier B. One complete orientation orbit, pinned at `k=1`, `A=1`, `s=+1`, and `O(u)=(-1)^u`. This is an instance of Appendix M.1, not a reuse of the holonomy integer `-1`, and not the four-site meron fixture.

No Python, Rust, SQL, or Lean kernel was run for this note. No continuum, sampling, mixing, or all-model claim is in scope.

## Hypotheses

H1. Section 21.16 asks whether the chosen fermionic representation removes sign holonomy on configuration space while preserving the requested physical observables. The section states that question and does not bind the representation or the observable list. The goal note says this is not a register obligation. The arithmetic below does not close the question.

H2. The representation checked on carrier A is the ascending CAR occupation representation declared for the star exchange and written in `exchange_cycle`. Appendix W states that `c_x` removes site `x` with sign `(-1)` to the number of occupied sites preceding `x`. The function also counts occupied sites preceding the creation target after that removal. A configuration-vertex sign gauge changes an edge parity by `g_head + g_tail` over `F_2`, so every cycle sum is invariant. This note inspects that formula and the stored integers. It does not multiply the `16×16` matrices.

H3. Appendix M.1 assumes a complete orientation orbit `U=(Z/2Z)^k`, a constant nonnegative weight `A`, a baseline sign `s` in `{+1,-1}`, and a sign character `chi_m(u)=(-1)^(m·u)`. The quantities on that orbit are the signed partition contribution `Z_U` and the numerator `N_U = A s 2^k hat{O}(m)`. The `k=1` line is an instance of those formulas, not a continuum ensemble.

H4. Section O.5 records a raw squared numerator `36864` and partition `912` for one canonical fixture, with time-average square `48/19` and equal-time square `149/57`. That pair is not selected. Section 21.16 does not call it the requested observable, and O.4 says the partition-density closure does not establish all observable numerators.

## Derivation

The two carriers stay separate. Neither integer answers the unbound conjunction for every fermionic representation and every requested observable.

### 1. Star holonomy on the configuration graph

The masks are the occupation sets `{1,2}`, `{0,2}`, `{2,3}`, `{0,3}`, `{1,3}`, `{0,1}`, and back to `{1,2}`. Each hop meets the occupation predicate: the source bit is set, the target bit is clear, and the next mask is the mask after removal and creation.

| mask | hop | counts before removal and before creation | sign | next |
| --- | --- | --- | --- | --- |
| `6 = 0b0110` | `1→0` | `0+0` | `+1` | `5` |
| `5 = 0b0101` | `0→3` | `0+1` | `-1` | `12` |
| `12 = 0b1100` | `2→0` | `0+0` | `+1` | `9` |
| `9 = 0b1001` | `0→1` | `0+0` | `+1` | `10` |
| `10 = 0b1010` | `3→0` | `1+0` | `-1` | `3` |
| `3 = 0b0011` | `0→2` | `0+1` | `-1` | `6` |

The six signs are `1, -1, 1, 1, -1, -1`. Their product is

```
1·(-1)·1·1·(-1)·(-1) = -1.
```

The same integer is the Lean statement `actual_exchange_product` and the stored replay field `exchange.product` in `examples.json`, whose `signs` array is the same six integers. The checker in `replay.py` that recomputes `exchange_cycle()` was not run. The parity bits `(0, 1, 0, 0, 1, 1)` sum to `3`, hence to `1` in `F_2`.

On this loop the three odd hops are `0→3`, `3→0`, and `0→2`. That is the between-mode occupancy named for this star in the Hamiltonian-origin note and the parity bits named for this loop in the finite-QM descent note. The agreement is on these six hops. It is not a general identification of the two counting rules beyond this carrier.

The six configuration vertices are distinct, and the loop returns to `{1,2}`. Each vertex is entered once and left once, so every gauge term `g_v` appears twice and cancels in `F_2`. The gauged cycle sum remains `1`. No diagonal sign gauge of this form makes the holonomy `+1`.

The identity `(-1)^6 = 1` is a different assignment: six signs each equal to `-1`. Lean states it as `six_negative_hops_do_not_exchange`, and the star-exchange paragraph says that assignment would multiply to `+1`. It is not this cycle.

The physical site graph has edges `{0,1}`, `{0,2}`, `{0,3}`. Its cycle rank is `3 - 4 + 1 = 0`, so it is a tree. The odd holonomy is on the configuration graph. These hop signs are the off-diagonal CAR matrix elements of the declared removal-then-creation rule, so replacing their product by `+1` changes at least one of those six elements.

This declared ordering therefore does not remove the sign holonomy of this cycle.

### 2. Observable numerator on a different orbit

For nonzero `m`, Appendix M.1 gives `Z_U = 0`. Take `k=1`, `U={0,1}`, `m=1`, `A=1`, `s=1`, `O(0)=1`, and `O(1)=-1`. Then `chi(0)=1` and `chi(1)=-1`, so

```
Z_U = 1·1·(1 + (-1)) = 0.
```

The same character against the observable is `chi(0)O(0)=1` and `chi(1)O(1)=(-1)·(-1)=1`. The sum is `2`, and

```
hat{O}(1) = 2^(-1)·(1+1) = 1,
N_U = 1·1·2^1·1 = 2.
```

Deleting this nonzero-meron orbit keeps the zero partition contribution and drops the numerator `2`. M.1 states the cut: for `A>0`, deletion preserves the numerator if and only if the coefficient at `m` vanishes. An orbit-constant observable is sufficient, not necessary. A normalized expectation still needs a nonzero total `Z`. Cancellation does not preserve this observable.

The same split is the cancelling pair in the finite-QM descent note: weights `+1, -1` contribute `0` to a partition sum and, for observable values `+1, -1`, contribute `2` to a numerator. That sentence is the same two-point arithmetic. It is not a second carrier.

### 3. The two failures do not close the question

Inside these carriers the conjunction fails: the declared ascending CAR occupation representation does not remove the sign holonomy, and meron deletion of this odd character does not preserve the numerator. Those are two labelled witnesses. Section 21.16 does not select this representation or this observable, so the witnesses do not answer the joint question for every requested observable.

The neighbouring fixture integers are not that test. Section O.5 records raw squared numerator `36864` and partition `912`. Their ratio is `768/19`, because `912·40 = 36480` and `384/912 = 8/19`. O.5 separately states a time-average square `48/19` and an equal-time square `149/57`. The FSP monograph, read only as the integration target named by section 21.16, states the same star product `-1` and states that the raw and zero-or-two-meron numerators both equal `36864` on one four-site, two-repetition, `q=3` fixture. That reconstruction was not replayed, and those scalars are not adopted as the section 21.16 calculation. One preserved numerator on that fixture is not removal of configuration-space holonomy.

No continuum limit, physical law, sampling bound, or representation outside these carriers follows. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not answer section 21.16 yes. The representation and the requested observables stay unbound there. Section 21.16 stays open for every other fermionic representation, continuum limit, and sampling claim.
- It does not claim that the ascending CAR occupation representation removes the star holonomy. The inspected product is `-1`, and the `F_2` gauge sum on this cycle remains `1`.
- It does not claim that a physical site tree has positive configuration-space holonomy, or that Lieb–Robinson locality on the site graph supplies that holonomy.
- It does not claim that meron deletion, or any equal-weight sign-reversing involution, preserves every observable. The `k=1` numerator is `2` against a partition contribution of `0`.
- It does not treat `36864`, `912`, `768/19`, `48/19`, or `149/57` as one holonomy-removal theorem, and it does not replay the SQL, Lean, or transfer-matrix checks. The stored exchange field was read; `exchange_cycle()` was not executed.
- It does not solve a generic or NP-hard fermion sign problem, a sampling or mixing bound, or a thermodynamic limit.
- It does not select the complex field, `U(1)`, or a physical CAR law from an inscription. Chapter 22 refuses that Tier-4 selection.
- It does not close section 21.16 or turn the research question into a register obligation. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside these two carriers.


# WDP-21-16-MAJORANA

Goal id: WDP-21-16-MAJORANA

Selected scope for WDP-21-16-MAJORANA is recorded in this note.

## Selected scope

Two labelled packets already fixed in the opened monograph, not a yes or no to the unbound section 21.16 Majorana bullet and not a device.

The opened goal row is `open`, with empty `depends_on` and no fence field. Its note says the bullet is a research question, not a register obligation. Its sources are the section 21.16 heading and the Majorana bullet. Those lines name neither a matrix nor an error list.

1. Packet A. Appendix V, Theorem L1. \(V=\mathbb F_2^3\), \(Q(x,y,z)=x+y\), \(B=\{000,110\}\), and \(E=\mathbb F_2^3\). The one extra row \(z\) is the comparison map in the same paragraph, not a second carrier.
2. Packet B. Chapter 23 and Appendix U at \(L=3\) only. Full commutation syndrome \(Q(x\mid z)=(Ax,A_v z)\), \(B=S\), admitted sets \(\mathcal E_1\) and \(\mathcal E_2\), plus the \(X\)-block detector set that omits faces \(f_{0,2}\) and \(f_{2,0}\).

The quotient count 4, the \(L=4\) rank-29 suite, adaptive costs, the section 23.9 calibration statistics, and `surface_grid_2x2_torus` are outside this scope. No Python, Rust, or Lean kernel was run for this note.

## Hypotheses

H1. Section 21.16 asks whether \(Q\) distinguishes the admitted set up to stabilizer-trivial changes, meaning \((\mathcal E-\mathcal E)\cap\ker Q\subseteq B\), while preserving the logical codespace written there as \(H^1=\ker Q/B\). The section states that question and names no triple \((E,Q,B)\). The goal note says this is not a register obligation. The arithmetic below does not close the question.

H2. Theorem L1 assumes a nonempty finite admitted set \(E\subseteq V=\mathbb F_2^n\), a repair subspace \(B\le V\), and a linear syndrome \(Q\) with \(B\subseteq\ker Q\). For a full Hamming ball the same paragraph makes the fiber criterion equivalent to \(2t<d\), where \(d=\min\{\mathrm{wt}(v):v\in\ker Q\setminus B\}\). On packet A the admitted set is the whole carrier, which is a subspace, so \(E-E=E\). The distance shortcut is not required for that enumeration.

H3. Packet B uses the Appendix U incidences at \(L=3\): face \(f_{i,j}\) meets \(h_{i,j}\), \(h_{i+1,j}\), \(v_{i,j}\), and \(v_{i,j+1}\); star \(s_{i,j}\) meets \(h_{i,j}\), \(h_{i,j-1}\), \(v_{i,j}\), and \(v_{i-1,j}\); indices modulo 3. The Pauli space is \(\mathbb F_2^{18}\oplus\mathbb F_2^{18}\). Weight is \(|\mathrm{supp}\,e_X|+|\mathrm{supp}\,e_Z|\), so one \(Y\) has weight 2. \(Q(x\mid z)=(Ax,A_v z)\) and \(B=S\). Chapter 23 states \(S\subseteq\ker Q\) from \(AA_v^{\mathsf T}=0\). This note uses those incidences. It does not recompute a rank.

H4. Chapter 4 defines a different \(H^1\) as \(\ker\kappa^1\) on a cochain window, after \(d_1d_0=0\) is certified. That quotient is not identified with either packet. Chapter 23 assumes \(L\ge 3\), so a \(2\times 2\) torus is not an instance of packet B.

## Derivation

The two packets stay separate. Neither boolean answers the unbound section 21.16 bullet.

### 1. Packet A: the whole three-bit carrier

\(Q(x,y,z)=x+y=0\) forces \(x=y\), with \(z\) free. Thus

\[
\ker Q=\{000,001,110,111\},\qquad B=\{000,110\}.
\]

The vectors \(001\) and \(111\) lie in the kernel and outside \(B\). In particular \(Q(000)=Q(001)=0\) and \(000+001=001\notin B\). Since \(E-E=E\), the inclusion \((E-E)\cap\ker Q\subseteq B\) fails. The quotient \(\ker Q/B\) has the two classes \(\{000,110\}\) and \(\{001,111\}\), and the second class is an admitted difference. This \(Q\) does not distinguish \(E\) up to \(B\).

The extra row \(z\) is a different map \(Q'=(x+y,z)\). Its kernel is \(\{000,110\}=B\), so \((E-E)\cap\ker Q'\subseteq B\) holds and \(\ker Q'/B\) is trivial. The stated repair \((0,x+y,z)\) sends \(e=(x,y,z)\) to \((x,x,0)\), which is \(000\) or \(110\). Zero extra rows fail on the pair \(000,001\), and one row succeeds, so the exact minimum on this example is one. That integer is a row budget for this example. It does not preserve the two-class quotient of the original \(Q\): the row that separates every vector extinguishes it. L2 states that the dimension formula \(\dim(\ker(Q|E)/B)\) is not asserted for an arbitrary restricted \(E\).

### 2. Packet B: one logical and the balls \(\mathcal E_1\), \(\mathcal E_2\)

Let \(Lx\) be the \(X\)-support \(\{h_{0,0},h_{1,0},h_{2,0}\}\) with \(Z\) block zero. Its weight is 3. Face \(f_{i,0}\) contains \(h_{i,0}\) and \(h_{i+1,0}\), hence exactly two of those three edges, and every face with second index not \(0\) contains none. So \(A\,Lx=0\) and \(Q(Lx)=0\).

Each star meets one lattice row in two horizontal edges and every other row in none, so every star vector has row-flux \(0\). Each row of \(Lx\) contains exactly one edge, so each row-flux of \(Lx\) is \(1\). Hence \(Lx\) lies outside the star span. It lies in \(\ker Q\) and outside \(S\).

For \(\mathcal E_2\), let \(e_1\) be \(X\) on \(h_{0,0}\) and let \(e_2\) be \(X\) on \(h_{1,0}\) and \(h_{2,0}\). The weights are \(1\) and \(2\). The edge \(h_{0,0}\) lies in \(f_{0,0}\) and \(f_{2,0}\). The edges of \(e_2\) lie in \(f_{1,0}+f_{0,0}\) and \(f_{2,0}+f_{1,0}\), which sum to the same two faces. Both \(Z\) blocks are zero, so the full syndromes agree. The difference is \(Lx\notin S\). The inclusion fails on \(\mathcal E_2\). This \(Q\) does not preserve the class of \(Lx\) inside that ball. One colliding pair is enough for failure; the ball was not enumerated.

For \(\mathcal E_1\), every admitted difference has weight at most \(2\). A single \(X\) meets two faces, and a single \(Z\) meets two stars, so neither block of weight \(1\) lies in the corresponding kernel. An \(X\) and a \(Z\) on different edges leave a weight-\(1\) block. An \(X\) and a \(Z\) on the same edge are one \(Y\), and that \(X\) block still meets two faces, so the sum is outside \(\ker Q\). A same-sector weight-\(2\) vector would meet every face, or every star, evenly. Each edge lies in two faces. Adjacent faces share one edge and diagonal faces share none, so no two edges occupy the same pair of faces. The \(L=3\) grid has no \(2\)-cycle. The same count holds for stars. Thus no weight-\(2\) vector lies in \(\ker Q\), \((\mathcal E_1-\mathcal E_1)\cap\ker Q=\{0\}\subseteq S\), and the inclusion holds. Distinguishing \(\mathcal E_1\) up to \(S\) is this membership fact. It is not a quotient dimension. P10C already says a rank defect is not an admitted collision.

The \(X\)-block observer that omits \(f_{0,2}\) and \(f_{2,0}\) fails on \(\mathcal E_1\). The edge \(h_{0,0}\) meets \(f_{0,0}\) and \(f_{2,0}\); the edge \(v_{0,0}\) meets \(f_{0,0}\) and \(f_{0,2}\). Each retained syndrome is the single face \(f_{0,0}\). The two weight-\(1\) errors therefore share the retained syndrome. Their sum is supported on the two omitted faces, so it lies outside \(\ker A\), outside the full \(\ker Q\), and outside \(S\).

### 3. The booleans do not close the bullet

Failure on packet A, failure on packet B for \(\mathcal E_2\), success on packet B for the full syndrome and \(\mathcal E_1\), and failure for that partial detector set: those four booleans stay on their packets. Section 21.16 selects none of them. On packet A, separating every vector replaces the two-class quotient by the trivial quotient. On packet B, the \(\mathcal E_1\) inclusion does not add a row and does not by itself name a dimension of \(\ker Q/S\).

Appendix V states that no Majorana device is claimed to realize these declarations, and that L1 is a finite binary admitted-error theorem, not a proof of the Knill–Laflamme operator theorem. Chapter 23 says the packet says nothing about any physical device. No continuum limit, physical law, or closed theorem outside these packets follows. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not answer section 21.16 yes or no. The bullet names no triple \((E,Q,B)\). The question stays open outside the two packets above, and it is not a register obligation.
- It does not claim that a Majorana device, or any physical readout, realizes these declarations. Appendix V states that nonclaim. Chapter 23 says the chapter says nothing about any physical device. A classical bit table is not physical non-disturbance.
- It does not treat L1 as a proof of the Knill–Laflamme operator theorem.
- It does not preserve the two-class quotient of packet A while distinguishing every vector of \(\mathbb F_2^3\). The one extra row \(z\) makes the new kernel equal to \(B\). That row count is a budget for this example, not a toric purchase.
- It does not claim that the full \(L=3\) syndrome separates \(\mathcal E_2\) up to \(S\). The pair \(e_1=h_{0,0}\), \(e_2=\{h_{1,0},h_{2,0}\}\) collides, and the difference \(Lx\) lies outside \(S\).
- It does not identify the \(\mathcal E_1\) membership fact with a quotient dimension. The displayed count \(\dim(\ker Q/S)=4\), the identity \((2L^2+2)-(2L^2-2)=4\), and P01C are outside this scope. P10C says a global rank defect is not an admitted collision.
- It does not recompute the \(L=4\) syndrome of shape \((32,64)\), the rank-\(29\) suite, the adaptive costs \(6\) and \(4\), or the section 23.9 calibration comparison. Those statistics were not read as a measured table and were not rerun.
- It does not adopt the coarser question \(B=S+\langle u+v\rangle\), the inference \(t\le L-1\), or a cone-radius comparison as a result of this note.
- It does not identify either packet with Chapter 4's \(H^1=\ker\kappa^1\). That equality is the usual \(Z^1/B^1\) only on a window where \(d_1d_0=0\) is certified. No such identification is declared here.
- It does not settle `surface_grid_2x2_torus`. Chapter 23 assumes \(L\ge 3\). The separate Majorana monograph's \(2\times 2\) edge complex is a different carrier. Its rank lines are not this calculation, and they are not a CSS quotient of dimension \(4\).
- It does not run the Python reconstruction, the unit tests, the Lean encoding, or a Rust port. The booleans above are incidence checks on the two packets.
- It does not establish a continuum limit, a physical law, or a closed theorem outside these two packets.


# WDP-21-16-MUB6

Goal id: WDP-21-16-MUB6

Selected scope for WDP-21-16-MUB6 is recorded in this note.

## Selected scope

Labelled finite carriers only, not the order-6 complex Hadamard moduli.

1. The recorded Tao phase table `phaseTable`, with `gamma_1 = (1, 1, 1, -1, -1, -1)`: the six column exponents modulo 3 and the Eisenstein norm `x^2 - xy + y^2`.
2. The partition index `m` in `{0, 1, 2, 3}`, with `alpha_2(m) = 6m - 9` and `paritySign`.
3. The synthetic directed weights `canonicalNerveOmega` on `Fin 5` and the single label triple `(0, 1, 2)`.
4. The five-constructor `ModuliClass` row-count table.

These equalities are not summed onto one another. No fresh Lean kernel run, test replay, or matrix enumeration was performed for this note. The twenty-mask check and the Haagerup and Karlsson matrix counts were not re-executed.

## Hypotheses

H1. In the Witnessed Difference Programme, `Phi_1` is the quotient residual mass on a declared finite window. `WDP-CH04-D02` sets `Q^1 = C^1 / im d_0` and `Phi_1([h]) = Phi_J([h])` once a norm `J` is declared. `WDP-CH04-P04` uses `d_1 d_0 = 0` and the norm hypothesis of §§4.9–4.11, and under those hypotheses concludes `Phi_1([h]) = 0` if and only if `[h] = 0`. No opened window in that definition has the complex Hadamard moduli as its carrier.

H2. The nerve sum below is the directed cycle sum of a synthetic integer table on chart labels. It is not taken from a Hadamard matrix, a collar witness, or transition data.

H3. The five-constructor row table is a lookup on an inductive type. It is not a classification of `CHM(6)`.

H4. Section 21.16 asks whether regional circulation `Phi_1 > 0` extends to an exhaustive coverage certificate on the full complex Hadamard moduli, including the remaining non-slice boundary and Stengle certificates. That question is not a register obligation of this note. The arithmetic below does not answer it.

## Derivation

The checked equalities stay on their own carriers. None of them is a value of the WDP quotient mass on the order-6 complex Hadamard moduli.

### 1. Recorded Tao phase table

In `Conjecture2GeneralMechanization.lean`, row 0 of `phaseTable` is identically 0. Rows 1 through 5 and columns 0 through 5 are

```
1: 0 0 1 1 2 2
2: 0 1 0 2 2 1
3: 0 1 2 0 1 2
4: 0 2 2 1 0 1
5: 0 2 1 2 1 0
```

with `gamma_1 = (1, 1, 1, -1, -1, -1)`. The six column sums of `gamma_1` times these entries are `0, -4, -4, 0, 2, 0`. Their nonnegative residues modulo 3 are `(0, 2, 2, 0, 2, 0)`, because `-4 = -2·3 + 2`. The counts are `(n0, n1, n2) = (3, 0, 3)`. Then

```
x = n0 - n2 = 0,
y = n1 - n2 = -3,
x^2 - xy + y^2 = 0 - 0·(-3) + (-3)^2 = 9.
```

This is the integer identity stated by `tao_normSq_eq_nine`. The same file states `column_exponents` and `exponent_counts` by `decide`. It also states `tao_all_balanced_masks`: every 3-plus mask on this phase table has Eisenstein norm 9, again by `decide`. That twenty-mask check was not re-executed here. The file says those statements are not a necessary condition for arbitrary MUB triples.

The value 9 is an Eisenstein norm of one recorded phase table. The G1 receipt `mub_target_g1_matolcsi_conjecture2_receipt.json` records the Tao maximum `max_g1_mod_sq_rat` as `9/1` and sets `ideal_membership_verdict` to `REFUSED_NON_MEMBERSHIP_TAO_WITNESS`. That receipt does not record a `Phi_1` cover. The integer 9 is not the WDP quotient mass `Phi_1`.

### 2. Four partition indices

`alpha_2(m) = 6m - 9` equals `-9, -3, 3, 9` on `m = 0, 1, 2, 3`. Each value is odd, so the ordinary sign is `-1` and

```
1 + (-1)^{alpha_2(m)} = 0.
```

`qubit_parity_sum_zero` records the same integer identity on `Fin 4`, and the module header says these identities do not prove that `G_H` vanishes on matrices. The paired sum `w + (-1)^{alpha_2(m)} w = 0` in `qubit_odd_parity_polynomial_vanishing` is conditional on that exponent formula. Vanishing of a paired integer weight is not a positive circulation obstruction, and it is not a value of `Phi_1` on a Hadamard matrix.

### 3. Synthetic directed weights on five labels

`canonicalNerveOmega` assigns `4045, 4044, 4044` on the ordered pairs `(0, 1)`, `(1, 2)`, `(2, 0)` and `4045` on every other directed pair. `nervePhi1` is the directed cycle sum `ω(i, j) + ω(j, k) + ω(k, i)`. On the label triple `(0, 1, 2)`,

```
4045 + 4044 + 4044 = 12133,
```

which is `deltoid_corner_nervePhi1_eq_gamma` with `circulation_gamma_val = 12133`. The coboundary is `(nerveCoboundary α)(u, v) = α(v) - α(u)`. On any directed 3-cycle the three terms telescope to 0, so the cycle sum is unchanged by an integer vertex potential. The source states that this table is synthetic, not taken from a collar witness or transition data, not antisymmetric, and not a cohomological or geometric obstruction. The comment on `NerveFace2` says the finite relation alone does not establish geometric triple intersection.

Reusing `12133`, or the rescalings `12133/5000` and `12133/30000` that appear as hardcoded margins in opened Lean comments and tests, as a `Phi_1` summed over the Hadamard moduli is refused. `closure_ratio_eq_zero` assumes `0 < phi1` and returns `integer_closure_ratio 0 phi1 = 0`. It does not derive `phi1` from a Hadamard matrix. The spectral identity

```
(1 - 1907/2000) / (6/5) = (93/2000)·(5/6) = 31/800
```

is an identity of the declared rationals `spectral_wall_frac`, `spectral_normalizer_frac`, and `spectral_floor_frac`. The same file says `spectral_contraction_precludes_unbiasedness` does not identify `D_scaled` with a mutually unbiased basis vector.

### 4. Five-constructor row-count table

`proposition_4_2_moduli_reduction` decides a declared table of minus-one row counts: FourierDita 3, Szollosi 3, TaoS6 0, Haagerup 1, KarlssonGeneric 2. The file says this is not a matrix proof. An `AnalyticCubeSliceCertificate` implies confinement to FourierDita or Szollosi only after a caller supplies a row bound of at least 3 that the class meets. Under those hardcoded counts, `tao_admits_no_analytic_certificate`, `haagerup_admits_no_analytic_certificate`, and `karlsson_generic_admits_no_analytic_certificate` say Tao, Haagerup, and KarlssonGeneric admit no such certificate. That is a refusal inside the lookup, not a count of entries of a matrix.

The opened failed-approach category `category_unproved_hadamard_moduli_bridge.md` instead records Haagerup with five minus-one rows and outside `F(x, y) ∪ B_6(θ)`, and records the displayed affine Karlsson ansatz as evading that same confinement. The companion observation notes state those row counts. Those matrix counts were not recomputed here. The disagreement blocks any use of the five-constructor table as a classification of `CHM(6)`.

### 5. The four carriers do not cover the moduli

Section 21.16 poses the full-moduli question and then leaves open whether `Phi_1 > 0` and Stengle certificates cover the remaining non-slice boundary. `WDP-CH04-D02` and `WDP-CH04-P04` make `Phi_1 > 0` a statement inside one declared finite window, under `d_1 d_0 = 0` and the norm hypothesis. No opened window has the complex Hadamard moduli as its carrier. No Stengle certificate on that boundary was opened. The R6 receipt `mub_subgap_r6_closure_receipt.json` has status `NOT_A_CERTIFICATE`. The bridge note states that `Discrete4DBianchiSpectralContraction.lean` does not certify external Fourier vanishing.

Therefore the regional circulation obstruction is not admitted as an exhaustive certificate on the full moduli. The row-count table, the `Fin 4` parity zero, the Tao norm 9, and the synthetic cycle sum 12133 do not supply that carrier. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope. This finite case is not a continuum limit, a classification of `CHM(6)`, or a bound on `N(6)`.

## Claims this note does not make

- It does not claim that `Phi_1 > 0` on a declared finite window, the integer 9, the parity identity `1 + (-1)^{alpha_2(m)} = 0`, or the synthetic sum 12133 is an exhaustive coverage certificate on the order-6 complex Hadamard moduli.
- It does not claim that the non-slice boundary is a declared finite semi-algebraic set, and it does not open or certify a Stengle identity on that boundary.
- It does not treat `tao_all_balanced_masks` as re-executed, or as a necessary condition for arbitrary MUB triples.
- It does not treat `proposition_4_2_moduli_reduction` as a matrix proof or as a classification of `CHM(6)`. It does not recompute the Haagerup or Karlsson row counts recorded in the failed-approach notes, and it does not adopt either count as a theorem of this note.
- It does not identify `12133`, `12133/5000`, or `12133/30000` with a quotient mass summed over Hadamard classes. `closure_ratio_eq_zero` assumes a positive denominator; it does not derive that denominator from a Hadamard matrix.
- It does not identify `31/800` or `D_scaled` with a mutually unbiased vector.
- It does not read the G1 receipt's Tao maximum `9/1`, or its refused ideal membership, as a `Phi_1` cover. It does not change the R6 status `NOT_A_CERTIFICATE`.
- It does not certify external Fourier vanishing, and it does not admit the floating-point search count `N(6) = 3`, or the statements `MUB(6) = 3` and `MUB(6) ≤ 3`.
- It does not select the complex field or `U(1)`. Chapter 22 refuses that Tier-4 selection, and the later evidence boundary says there is no claim that MUB6 is resolved.
- It does not close section 21.16. The question stays open outside the four labelled carriers named above.


# WDP-21-16-WDP

Goal id: WDP-21-16-WDP

Selected scope for WDP-21-16-WDP is recorded in this note.

## Selected scope

Two unjoined packets already fixed in the opened monograph, not a yes or no to the unbound section 21.16 bullet and not a device. Packet L is the rational two-qubit fixture in `code/locality_smearing/locality.py`: rho and sigma are the matrices of \((|00\rangle+|11\rangle)/\sqrt{2}\) and \((|00\rangle-|11\rangle)/\sqrt{2}\) with entries in \(\{0,\pm 1/2\}\), \(O_R=\mathrm{diag}(1,1,-1,-1)\), \(O=O_R+(1/8)XX\), \(\beta=1/8\). Packet S is Appendix V, Theorem L1, on \(V=\mathbb F_2^3\) with \(Q(x,y,z)=x+y\), \(B=\{000,110\}\), \(E=\mathbb F_2^3\). No Lieb–Robinson triple \((C,\mu,v)\) and no map from the packet-L residual into packet S are in scope.

The opened goal row is `open`, with empty `depends_on` and no fence. Its note says the bullet is a research question, not a register obligation. Its sources are the section 21.16 heading and the Paper 000/WDP bullet. Those lines name none of the four data in the question. No Python, Rust, or Lean kernel was run for this note.

## Hypotheses

H1. Section 21.16 asks whether the discarded correlation residual lies in an unrepairable class modulo stabilizers under local Lieb–Robinson dynamics and bounded readout precision. The bullet names no residual, no repair subspace \(B\), no syndrome, no constants \((C,\mu,v)\), and no precision. The goal note says this is not a register obligation. The arithmetic below does not close the question.

H2. Appendix V separates information discarded by an observer from operations excluded by locality. They meet only at a declared readout, and neither supplies the adapter for the other. An error in \(B\) has quotient obstruction zero. An error outside \(B\) does not become zero by another representative. A Lieb–Robinson tail of the form \(C_R\exp[-\mu(r-v|t|)]\) is an imported hypothesis and is not inferred from the name of a Hamiltonian. An upper bound is not an error floor.

H3. M2-A37 defines the product residual \(\rho_{AB}-\rho_A\otimes\rho_B\) on the composite carrier. For a Hermitian state it has trace zero, and a Hermitian trace-zero matrix is positive semidefinite only when it is zero.

H4. Packet L checks one reduced state on the first qubit. Both single-qubit marginals of \(\rho\) and of \(\sigma\) are \(I/2\), so the product-of-marginals map sends both states to \(I/4\). Their residual difference is \(R=\rho-\sigma\). The only nonzero entries, in the order \(|00\rangle,|01\rangle,|10\rangle,|11\rangle\), are \(R_{0,3}=R_{3,0}=1\). Thus \(\operatorname{Tr}(R)=0\), \(\operatorname{Tr}(R O_R)=0\), and \(\operatorname{Tr}(R O)=1/4\). The stored readout string `1/4` equals \(2\cdot(1/8)\), so the L3 bound is attained on this declared tail. With local separation \(\eta=0\) and target separation \(\delta=1/4\), L4 forces endpoint error \(\alpha\ge 1/8\) for any decoder of that scalar tail from the local scalar report. That is a reconstruction obstruction on these two maps, not a device error floor.

H5. The same \(R\) equals \((XX-YY)/2\), not a rational multiple of the stabilizer \(ZZ=\mathrm{diag}(1,-1,-1,1)\): \(\operatorname{Tr}(R\,ZZ)=0\) while \(R\) is not zero. The \(\mathbb F_2\) sum of the Pauli support vectors \(XX=(1,1\mid 0,0)\) and \(YY=(1,1\mid 1,1)\) is the support vector of \(ZZ\). That sum is a different object from the signed operator residual, and it is not an encoding of \(R\) into packet S.

H6. Packet S has \(\ker Q=\{000,001,110,111\}\), \(B=\{000,110\}\), and \(000+001=001\notin B\), so \((E-E)\cap\ker Q\) is not contained in \(B\). Because \(E\) is a linear subspace containing \(B\), Theorem L2 gives the minimum number of extra rows as \(\dim(\ker(Q|E)/B)=1\). That integer is a binary hitting number. It is not \(\operatorname{Tr}(R O)\), not the matrix entry \(R_{0,3}\), and not a Lieb–Robinson constant.

H7. No opened carrier places \(R\), or either product residual, in a quotient \(\ker Q/B\) while also instantiating a summed Lieb–Robinson tail. The finite obstruction is this missing adapter. The static identities \(1/4\), \(0\), and \(1\) do not decide the section 21.16 conjunction, and they are not a continuum limit, a physical law, or a theorem outside these two packets.

## Derivation

The two packets stay on their own carriers. Neither value answers the unbound section 21.16 bullet.

### 1. Packet L: the rational Bell readout

Order the basis \(|00\rangle,|01\rangle,|10\rangle,|11\rangle\). The pure-state matrices are

\[
\rho=\begin{pmatrix}1/2&0&0&1/2\\0&0&0&0\\0&0&0&0\\1/2&0&0&1/2\end{pmatrix},\qquad
\sigma=\begin{pmatrix}1/2&0&0&-1/2\\0&0&0&0\\0&0&0&0\\-1/2&0&0&1/2\end{pmatrix}.
\]

These are the matrices returned by `fixture`. The companion operator is \(O_R=\mathrm{diag}(1,1,-1,-1)\), which is \(Z\otimes I\), and

\[
O=O_R+\frac18 XX,\qquad \beta=\frac18,
\]

where \(XX\) is the real matrix with ones in positions \((0,3)\), \((3,0)\), \((1,2)\), and \((2,1)\). The code adds \(1/8\) exactly on those anti-diagonal places. The file `replay.py` stores the submitted readout string `1/4`. The trace below is the matrix calculation that string names. It was not produced by executing the checker.

The partial trace over the second qubit is the sum the fixture's `marginal` uses. For both states it equals \(I/2\):

\[
\rho_A=\begin{pmatrix}\rho_{00}+\rho_{11}&\rho_{02}+\rho_{13}\\\rho_{20}+\rho_{31}&\rho_{22}+\rho_{33}\end{pmatrix}
=\begin{pmatrix}1/2&0\\0&1/2\end{pmatrix},
\]

and the same eight entries of \(\sigma\) agree. The partial trace over the first qubit is also \(I/2\), because

\[
(\rho_B)_{00}=\rho_{00}+\rho_{22}=1/2,\qquad (\rho_B)_{11}=\rho_{11}+\rho_{33}=1/2,
\]

and the cross sums \(\rho_{01}+\rho_{23}\) and \(\rho_{10}+\rho_{32}\) are zero. The coherences \(\rho_{03}\) and \(\rho_{30}\) do not enter either partial trace. The same holds for \(\sigma\). Therefore

\[
\Pi(\rho)=\Pi(\sigma)=(I/2)\otimes(I/2)=I/4.
\]

M2-A37 places the product residual on the composite carrier. Each residual has trace \(1-1=0\). A Hermitian matrix of trace zero is positive semidefinite only if every eigenvalue is zero, hence only if the matrix is zero. Both residuals are nonzero: the computational vector \(|01\rangle\) has expectation \(-1/4\) on each of \(\rho-I/4\) and \(\sigma-I/4\). Their difference cancels \(I/4\),

\[
R=(\rho-I/4)-(\sigma-I/4)=\rho-\sigma.
\]

The diagonal cancels and the corner coherences add, so \(R_{0,3}=R_{3,0}=1\) and every other entry is zero. In particular \(\operatorname{Tr}(R)=0\). Since \(O_R\) is diagonal, \(\operatorname{Tr}(R O_R)=0\). The same diagonal pairing gives \(\operatorname{Tr}(R\,ZZ)=0\) for \(ZZ=\mathrm{diag}(1,-1,-1,1)\). The only surviving pairing with \(O\) is the anti-diagonal of \((1/8)XX\):

\[
\operatorname{Tr}(R O)=R_{0,3}O_{3,0}+R_{3,0}O_{0,3}=\frac18+\frac18=\frac14.
\]

Thus the stored string `1/4` equals the trace, and \(1/4=2\beta\).

The tail is exactly \((1/8)XX\), not an exponential envelope. \(X^2=I\) gives \((XX)^2=I\). \(XX\) is Hermitian, so its eigenvalues are \(\pm 1\) and \(\|XX\|_\infty=1\). Hence \(\|O-O_R\|_\infty=1/8=\beta\). The nonzero block of \(R\) is \(\begin{pmatrix}0&1\\1&0\end{pmatrix}\), with singular values \(1,1\), and the other two singular values are zero, so \(\|R\|_1=2\). Theorem L3 therefore reads

\[
|\operatorname{Tr}(R O)|\le\|R\|_1\beta\le 2\beta,
\]

and both comparisons are equalities on this fixture: \(1/4=2\cdot(1/8)\). Attainment is a finite identity for these matrices. Appendix V states that a Lieb–Robinson upper bound is not a reconstruction-error floor, and this note does not turn the attained upper bound into one. No constants \((C,\mu,v)\) are fixed, and the name of a Hamiltonian is not used.

The scalar local reports agree. \(\operatorname{Tr}(\rho O_R)=(1/2)(1)+(1/2)(-1)=0\), and the same diagonal computation gives \(\operatorname{Tr}(\sigma O_R)=0\). The scalar full reports are

\[
\operatorname{Tr}(\rho O)=\frac18\operatorname{Tr}(\rho\,XX)=\frac18,\qquad
\operatorname{Tr}(\sigma O)=-\frac18,
\]

because \(\operatorname{Tr}(\rho\,XX)=1\) and \(\operatorname{Tr}(\sigma\,XX)=-1\). Their separation is \(\delta=1/4\). Take the report map to be \(\operatorname{Tr}(\,\cdot\,O_R)\), so the readout separation is \(\eta=0\), and take the targets to be these two full reports. Theorem L4 says \(\delta\le 2\alpha+\kappa\eta\). The \(\kappa\) term drops, and \(\alpha\ge\delta/2=1/8\). The same half-separation is the common-report sentence in Appendix V and in §10.7. It is an obstruction to stable reconstruction from that local scalar. It is not a lower bound on the physical error of a device, and it is not a waiting time \(T\ge r/v\).

The region supporting \(O_R\) is the first qubit. Agreement of the reduced states on that qubit is the hypothesis used for \(\operatorname{Tr}(R O_R)=0\). Equal single-site marginals do not, by the monograph's warning, give equal joint marginals on a larger region. Here they do not: \(\rho\neq\sigma\). The fixture does not claim a two-qubit joint marginal equality.

### 2. The signed residual is not the support sum

Use \(Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}\), so \(Y|0\rangle=i|1\rangle\) and \(Y|1\rangle=-i|0\rangle\). Then

\[
YY|00\rangle=-|11\rangle,\quad YY|11\rangle=-|00\rangle,\quad YY|01\rangle=|10\rangle,\quad YY|10\rangle=|01\rangle.
\]

Subtracting from \(XX\) cancels the middle anti-diagonal and doubles the corners:

\[
XX-YY=\begin{pmatrix}0&0&0&2\\0&0&0&0\\0&0&0&0\\2&0&0&0\end{pmatrix},\qquad
\frac{XX-YY}{2}=R.
\]

If \(c\,ZZ=R\), the diagonal \((c,-c,-c,c)\) is zero, so \(c=0\), but \(R\neq 0\). Thus \(R\) is not a rational multiple of \(ZZ\).

The phase-forgetting two-qubit support map sends \(XX\) to \((1,1\mid 0,0)\) and \(YY\) to \((1,1\mid 1,1)\). Their sum in \(\mathbb F_2^4\) is

\[
(0,0\mid 1,1),
\]

the support vector of \(ZZ\). The operator sum \(XX+YY\) is a different matrix, with \(2\) in positions \((1,2)\) and \((2,1)\) and zeros elsewhere. Neither that sum nor the support vector equals \(R=(XX-YY)/2\). The support vector has four coordinates. Packet S lives in \(\mathbb F_2^3\). No padding, projection, or isomorphism between those carriers is written in `locality.py`, `finite.py`, or the L1 paragraph.

### 3. Packet S: the three-bit fiber

\(Q(x,y,z)=x+y=0\) forces \(x=y\), with \(z\) free. Thus

\[
\ker Q=\{000,001,110,111\},\qquad B=\{000,110\}.
\]

Both generators of \(B\) lie in the kernel. The whole carrier \(E=\mathbb F_2^3\) is a subspace containing \(B\), so \(E-E=E\) and \((E-E)\cap\ker Q=\ker Q\). The vector \(001\) lies in the kernel and outside \(B\). In particular \(Q(000)=Q(001)=0\) and \(000+001=001\notin B\). The inclusion asked by the Majorana wording of L1 fails on this example. The quotient \(\ker Q/B\) has the two classes \(\{000,110\}\) and \(\{001,111\}\).

Theorem L2 says that when \(E\) itself is a linear subspace containing \(B\), the minimum number of added rows is \(\dim(\ker(Q|E)/B)\). Here that dimension is \(2-1=1\). The monograph exhibits one row, the coordinate \(z\): it annihilates \(B\) because the third bit of \(110\) is \(0\), and it is nonzero on \(001\). Zero rows leave the collision. The exact minimum on this example is one. `test_finite.py` asserts that same minimum for these rows, errors, and repairs. That assertion was not re-executed.

The integer \(1\) equals the numeral \(R_{0,3}\) and does not equal \(\operatorname{Tr}(R O)=1/4\). Equality of the numerals \(1\) and \(1\) does not move the hitting number onto the matrix carrier. The cosets above are not indexed by \(1/4\) or by the row budget. L2 also says the dimension formula is not asserted for an arbitrary restricted \(E\). This application uses that \(E\) is the whole subspace.

### 4. The packets do not decide the conjunction

Packet L supplies a \(4\times 4\) rational matrix \(R\), a declared tail norm \(1/8\), a readout \(1/4\), and a conditional reconstruction bound \(\alpha\ge 1/8\) for one pair of scalar maps. Packet S supplies a failed fiber inclusion and a hitting number \(1\) on \(\mathbb F_2^3\). Appendix V says the discarded-information restriction and the locality restriction do not supply each other's adapter. Section 10.6 says the physical-residual-to-cochain adapter must still be supplied separately. No opened text supplies a map that sends \(R\), or either product residual \(\rho-I/4\) or \(\sigma-I/4\), into \(\ker Q/B\), and no opened text instantiates \((C,\mu,v)\) for this bullet.

The static identities on these packets are \(1/4\), \(0\), and \(1\): the readout, the several zero pairings and the local separation, and the binary minimum. They do not decide whether one discarded correlation residual lies in an unrepairable class modulo stabilizers under local Lieb–Robinson dynamics and a bounded readout precision. The bullet stays open. It is not a register obligation.

Nonclaim 23 already refuses the nearest reading that would skip the adapter: a positive product-projection residual is not a computational or logical failure, and a raw residual bound is not an obstruction modulo repairs unless an adapter and a repair space are declared. Those two data are not declared for this bullet. GEN-WDP-56 repeats the split between the finite readout deduction and the imported analytic Lieb–Robinson hypothesis. Section 22.4 refuses Tier-4 selection of continuum spacetime or a physical law from the finite calculus. Section 22.6 says the monograph does not become a physical theory by declaration.

A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not answer section 21.16 yes or no. The bullet names no residual, no repair subspace, no syndrome, no Lieb–Robinson constants, and no precision. The question stays open outside the two packets above, and it is not a register obligation.
- It does not place \(R\), \(\rho-I/4\), \(\sigma-I/4\), the readout \(1/4\), or the hitting number \(1\) in a quotient \(\ker Q/B\). The numeral agreement of \(1\) with \(R_{0,3}\) is not that placement. Neither numeral is a class index of a coset.
- It does not treat the \(\mathbb F_2^4\) support sum \((0,0\mid 1,1)\), or the operator \(ZZ\), as an encoding of \(R=(XX-YY)/2\). It does not treat packet S as the Majorana bullet.
- It does not infer a triple \((C,\mu,v)\), a tail \(C_R\exp[-\mu(r-v|t|)]\), or an error floor from this fixture or from the name of a Hamiltonian. The tail used here is \((1/8)XX\), with \(\|(1/8)XX\|_\infty=1/8\) because \((XX)^2=I\).
- It does not turn L4 into a device error. The bound \(\alpha\ge 1/8\) is the reconstruction obstruction for the declared scalar report \(\operatorname{Tr}(\,\cdot\,O_R)\) and the declared targets \(\operatorname{Tr}(\,\cdot\,O)\) on this fixture. Section 10.7 states that no exact waiting threshold \(T\ge r/v\) follows from an exponential upper envelope without its constants, the desired precision, and lower evidence. None of those data are in scope.
- It does not identify the nonzero product residuals with a computational or logical failure. Nonclaim 23 refuses that reading unless an adapter and a repair space are declared.
- It does not import, as a witness for this bullet, the Appendix P.19.c two-qubit envelope, the degree-1 classes ExactClass, ClosedResidual, and ActiveClosureFailure, the zero-row quotient charge, the toric schedule, Chapter 23's P15C–P16C comparisons, Appendix Y.6's costs, or Paper 000's Ising-ring identity. Those statements stay on their own carriers and were not replayed.
- It does not run the Python checker, the unit tests, the Lean encoding, or a Rust port. The identities above are matrix arithmetic and the subspace count on the two packets.
- It does not establish a continuum limit, a physical law, or a closed theorem outside these two packets.


# WDP-21-8-LEAN-EXTENSION: Extend partial Lean bindings to the complete prose results

**AuthorityEffect:** None.

## Scope

Finite scope-accounting control for Chapter 21.8 partial Lean bindings: verifies that every canonical row explicitly declares its mechanized vs prose-only premise boundary without silent whole-row promotion.

- Python witness: `witness_wdp_21_8_lean_extension` in `witness.py`
- Rust witness test: `test_wdp_21_8_lean_extension_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_8_lean_extension.rs`


# DOC-MSL-SPACETIME-LIMIT: Meron spacetime limit: 5-gate (G1-G5) composite envelope control

**AuthorityEffect:** None.

## Scope

Finite 5-gate (G1-G5) Meron spacetime response control under source normalization and sign conventions; verifies all five finite gate receipts before admitting bounded spacetime response summaries.

- Python witness: `witness_doc_msl_spacetime_limit` in `witness.py`
- Rust witness test: `test_doc_msl_spacetime_limit_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_spacetime_limit.rs`


# WDP-APPM-FIELD-THEORY-ROUTE: Completed Meron route to the selected field theory

**AuthorityEffect:** None.

## Scope

Finite 5-stage Meron-to-field-theory route composition control (T1 ensemble, T2 deficit metric, T3 linking, T4 4D simplicial Bianchi, T5 topological charge): verifies stage-to-stage invariant handoff and refuses continuum promotion without error bounds.

- Python witness: `witness_wdp_appm_field_theory_route` in `witness.py`
- Rust witness test: `test_wdp_appm_field_theory_route_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_field_theory_route.rs`


# WDP-APPM-M4-REMAINDER

Goal id: WDP-APPM-M4-REMAINDER

Selected scope for WDP-APPM-M4-REMAINDER is recorded in this note.

## Selected scope

Labelled finite carrier only: full occupation traces at repetitions=2, q=3, L in {4,6,8}, so Z=(912,33012,973824) on the 2^L Fock space with no particle-number projection and no 2D/3D/4D reuse of 912. Nodes x=1/L^2 in {1/16,1/36,1/64}. The degree-at-most-2 Lagrange projector at x=0 is the three-point extrapolant of g(L)=ln Z(L)/L. The exact rational this carrier determines is the node gap H(0)=-1/36864 together with weights (4/15,-81/35,64/21) and moments (1,0,0). It is not a triple b_i and not a thermodynamic limit.

## Hypotheses

The hypotheses are taken from Appendix M.4 and Appendix O.4, and they are restricted to this carrier.

H1. One common triple (f, c1, c2) and remainders obey g(L_i)=f+c1 x_i+c2 x_i^2+r_i with |r_i|<=b_i.

H2. The verification record supplies the three integers Z and an arithmetic logarithm interval. It does not supply b_i.

H3. For the corrected full-Fock Hamiltonian density, |ell_L(theta)-f(theta)|<=3 theta/(2L). That estimate assumes no quadratic finite-size law.

H4. The fixture theta=2 ln 3 lies outside the disk theta<=1/192.

## Derivation

Appendix M.4 records the occupation-basis checkerboard transfer at repetitions=2 and q=3: Z(4)=912, Z(6)=33012, and Z(8)=973824. The trace sums all 2^L occupation states and does not project to a fixed particle number. Set g(L)=ln(Z(L))/L and x_i=1/L_i^2, so the nodes are 1/16, 1/36, and 1/64. The same appendix says that reading g as a thermodynamic free energy needs a separate temperature, sign, and normalization. The positive quantity ln(Z)/L is a log-partition density until those conventions are fixed. g(L) is not rational. A certified logarithm interval is arithmetic uncertainty, not a model remainder r_i.

The degree-at-most-2 Lagrange weights at x=0 are w_i=prod_{j≠i} x_j/(x_i-x_j).

For L=4, the numerator is (1/36)(1/64)=1/2304 and the denominator is (1/16-1/36)(1/16-1/64)=(5/144)(3/64)=15/9216, so w_4=9216/(2304·15)=4/15.

For L=6, the numerator is (1/16)(1/64)=1/1024 and the denominator is (1/36-1/16)(1/36-1/64)=(-5/144)(7/576)=-35/(144·576), so w_6=-144·576/(1024·35)=-81/35.

For L=8, the numerator is (1/16)(1/36)=1/576 and the denominator is (1/64-1/16)(1/64-1/36)=(-3/64)(-7/576)=21/(64·576), so w_8=64/21.

Thus w=(4/15,-81/35,64/21). On denominator 105, 4/15=28/105, -81/35=-243/105, and 64/21=320/105, so 28/105-243/105+320/105=105/105=1. On denominator 420, sum w_i x_i=7/420-27/420+20/420=0, because (4/15)(1/16)=1/60, (-81/35)(1/36)=-9/140, and (64/21)(1/64)=1/21. On denominator 6720, sum w_i x_i^2=7/6720-12/6720+5/6720=0, because (4/15)(1/256)=1/960, (-81/35)(1/1296)=-1/560, and (64/21)(1/4096)=1/1344. The three moments are (1,0,0). The sum of the absolute weights is 4/15+81/35+64/21=591/105=197/35. That constant is the triangle factor for the unit bounds b_i=1. It is not a Meron remainder.

Under H1 the two correction sums cancel, so fhat-f=sum w_i r_i and |fhat-f|<=B with B=sum |w_i| b_i=(4/15)b_4+(81/35)b_6+(64/21)b_8. Logarithm-interval endpoints expand by the same B. Signed weights also send a rational sample box to a tight rational image; B is a further enlargement of that image, not the image itself. This is a conditional triangle bound. The b_i are external inputs. H2 says the verification record does not provide them.

Three exact samples cannot produce those inputs. Set H(x)=(x-1/16)(x-1/36)(x-1/64). Then H vanishes at the three nodes, and H(0)=(-1/16)(-1/36)(-1/64)=-1/(16·36·64)=-1/36864. The zero function and H share the samples and the degree-at-most-2 interpolant 0, but not the value at 0. For every real t, g and g+t H(x(L)) share the three samples, so the quadratic projector is unchanged, while the value at x=0 moves by -t/36864. Any candidate radius B read off the samples is exceeded by large t, while the samples and the arithmetic width stay fixed. No function of the three samples is a correct uniform triple (b_4,b_6,b_8). A check on this carrier can compare the weights, the three moments, and H(0)=-1/36864. It cannot check a Meron b_i.

Appendix M.4 records an extrapolation near 1.6941183355 with arithmetic width below 10^{-19}, and states that the verification record carries no independently justified scaling remainder. That width encloses only the interpolation of certified logarithms. The continuum-bridge note records the same width and the same absence of a scaling-remainder input. The original extrapolator returns [0,0] on three zero samples, which is the interpolant of both zero and H, not a limit enclosure for H.

H3 does not fill the gap. The time/volume supplement and Appendix O.4 prove |ell_L(theta)-f(theta)|<=3 theta/(2L) for the corrected full-Fock density. The bound covers the whole density error, including every power of 1/L. Both texts say the argument assumes no quadratic finite-size polynomial and does not justify this three-point Neville enclosure. Feeding the unlicensed choice b_i=3 theta/(2 L_i) into the weights would give radius (3 theta/2)(1/15+27/70+8/21)=(3 theta/2)(5/6)=5 theta/4. That is 20/3 times the direct L=8 radius 3 theta/16, and it is still not a remainder after a fitted pair (c1,c2).

The checkerboard time majorant is different again. The supplement bounds the unscaled density against log Tr exp(M h G)/L by M h^2 q^L, with h=ln q. At q=3 and M=2 this is 2 (ln 3)^2 3^L. It grows with L, it is not rational, and it is not a 1/L scaling remainder after a quadratic fit.

H4 blocks the later analytic disk. Appendix O.8 proves a complex-source bound for 0<=theta<=1/192 and states that the q=3, M=2 fixture lies outside that region and receives no analytic certificate. Here theta=M ln q=2 ln 3. Since ln 3>1, this theta is larger than 1/192. The polymer/Cauchy disk, the Kubo jet, and the spatial Gaussian closure are not these b_i.

The Rust Neville recurrence states that neither the recurrence nor the separate Lagrange image supplies a function remainder or an asymptotic limit. The e2e weight check confirms 4/15, -81/35, and 64/21 and their sum 1. Its remainder check multiplies those weights by the caller-chosen fractions 1/100, 1/200, and 1/400 and compares the resulting sum with itself. Those fractions are not proved bounds for these three Meron logarithms. The Wilsonian and Meron-bridge docstrings name a thermodynamic free-energy limit; Appendix M.4 does not treat that naming, or the sub-10^{-19} width, as a model-error proof.

This finite case does not produce b_i binding one (f,c1,c2) to g(L)=ln Z(L)/L at L=4,6,8, q=3, and repetitions=2. It does not establish a continuum limit or a quadratic law for all even L.

## Claims this note does not make

- It does not supply nonnegative b_i for these three traces.
- It does not treat the arithmetic width below 10^{-19} as a scaling remainder.
- It does not treat 197/35, or the toy inputs 1/100, 1/200, and 1/400, as Meron remainders.
- It does not treat agreement on the three nodes as excluding every other scaling polynomial. Multiples of H preserve the samples and move the value at 0.
- It does not import |ell_L(theta)-f(theta)|<=3 theta/(2L) as these b_i or as validation of the quadratic fit.
- It does not import the checkerboard majorant M (ln q)^2 q^L, the disk theta<=1/192, a Kubo correlation, or a spatial Gaussian limit as these b_i.
- It does not read ln(Z)/L as free energy without temperature, sign, and normalization.
- It does not reuse Z=912 as a 2D, 3D, or 4D partition.
- It does not assert the quadratic scaling law for every even L.
- It does not identify a field theory, a Gross-Neveu model, or a spacetime limit.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-APPM-T1

Goal id: WDP-APPM-T1

Selected scope for WDP-APPM-T1 is recorded in this note.

## Selected scope

Labelled finite carrier: all 24 distinct simple 4-cycles on the torus (Z/4Z)^2, 16 sites, periodic nearest-neighbour grid. They are 16 facial 4-cycles of winding (0,0) and 4 horizontal plus 4 vertical winding 4-cycles. Each undirected cycle is one orbit U=(Z/2Z)^1 with constant weight A=1 and baseline sign s=+1. The meron bit is m=(W_x+W_y) mod 2. The ensemble is the disjoint union of these 24 orbits, 48 orientations. Exact signed partition Z=32; for O(u)=(-1)^u, numerator N=16. Not the 1D value 912, not longer cycles, and not a continuum limit.

## Hypotheses

The hypotheses are selected for this carrier. Appendix M.1 states that a complete orbit, invariant weights, and the character law must be established for the selected model. The pinned T1 receipt does not supply them.

H1. Sites are pairs (x, y) in {0, 1, 2, 3}^2. Undirected edges join (x, y) to (x±1, y) and to (x, y±1), with coordinates mod 4.

H2. Configurations are the two orientations of each simple 4-cycle. Each step lifts to one vector in {±e_x, ±e_y}. The winding is the lift displacement in Z^2 divided by 4.

H3. Each undirected cycle is the complete orbit U=(Z/2Z)^1. The weight A=1 is constant, and the baseline sign is s=+1.

H4. The sign character is chi_m(u)=(-1)^{m u}, with m=(W_x+W_y) mod 2. Thus m=0 on faces and m=1 on the eight generator cycles. The declared observable is O(u)=(-1)^u on that group coordinate.

## Derivation

A closed walk of length 4 has lift displacement (Δx, Δy) with |Δx|+|Δy| ≤ 4 and with both coordinates in 4Z. The only such displacements are (0, 0), (±4, 0), and (0, ±4). Hence W lies in {(0, 0), (±1, 0), (0, ±1)}.

Write n(+x), n(-x), n(+y), and n(-y) for the step counts. They sum to 4, Δx = n(+x)-n(-x), and Δy = n(+y)-n(-y). The pairs above are the only closing counts:

- W=(±1, 0) uses four equal horizontal steps. The support is one of 4 rows, and each row is one undirected 4-cycle.
- W=(0, ±1) uses four equal vertical steps. The support is one of 4 columns.
- W=(0, 0) has n(+x)=n(-x) and n(+y)=n(-y). The solutions are two steps each horizontal way, two steps each vertical way, or one step in each of the four directions.

If W is nonzero, the opposite orientation negates W and keeps the edge set. In both orientations, (W_x+W_y) mod 2 equals 1.

If the walk is purely horizontal, the six sequences with two steps each way have lift positions

++--: {0, 1, 2}; +-+-: {0, 1}; +--+: {0, 1, -1}; -++-: {0, -1, 1}; -+-+ : {0, -1}; --++: {0, -1, -2}.

Each image lies in an integer interval of length at most 2, so it has at most 3 points. The diameter is less than 4, so the projection to one row of the torus still has at most 3 points. The pure vertical case is the same after swapping axes. Neither is a simple 4-cycle.

A simple null-homologous 4-cycle therefore uses one step in each direction. An immediate reversal repeats a vertex, so +x is opposite -x and +y is opposite -y. Up to rotation, the two cyclic orders are (+x, +y, -x, -y) and (+x, -y, -x, +y).

Based at (x, y), the first order has edge set

E(x, y) = {((x, y), (x+1, y)), ((x+1, y), (x+1, y+1)), ((x+1, y+1), (x, y+1)), ((x, y+1), (x, y))}.

The second order based at (x, y) is E(x, y-1). As (x, y) runs through the 16 sites, these are 16 edge sets. They are distinct because (x, y) is the only vertex of E(x, y) that is the tail of both the positively oriented horizontal edge and the positively oriented vertical edge of that face. Each has W=(0, 0), hence m=0. Reversal is the other orientation of the same edge set, and rotation only moves the base point.

A face uses two horizontal edges and two vertical edges. A generator cycle uses four edges of one direction. The 16 faces, 4 row cycles, and 4 column cycles are therefore 24 distinct edge sets. No other step multiset closes in 4Z^2, and no other balanced multiset gives a simple 4-cycle.

H3 and H4 place each edge set in its own orbit of order 2. The signed weight of orientation u is A s chi_m(u). With A=1 and s=+1, that weight is chi_m(u).

Appendix M.1 gives Z_U = A s 2^k when m=0, and Z_U = 0 when m is nonzero. Here k=1, so each face contributes 2 and each of the eight generator orbits contributes 0. The disjoint union has

Z = 16·2 + 8·0 = 32.

For m nonzero, the same appendix cancels the orbit by u ↦ u+1: the weight is preserved and the sign flips, so the two orientations contribute +1 and -1.

For the declared O, Appendix M.1 sets

hat O(m) = 2^{-k} sum_{u in U} chi_m(u) O(u), and N_U = A s 2^k hat O(m).

Swapping which orientation is called u=0 replaces u by u+1. On a face the sum of O remains 0. On a generator orbit, chi_m(u) O(u) remains 1. The orbit numerators do not depend on that label.

On a face, m=0, so sum_u O(u) = 1+(-1) = 0, hence hat O(0)=0 and N_U=0. On a generator orbit, m=1, so chi_m(u) O(u)=1 for both orientations, the sum is 2, hat O(1)=1, and N_U=2. Thus

N = 8·2 + 16·0 = 16.

Each of these eight odd orbits is the k=1 counterexample in M.1: with A=1, s=1, and O(u)=(-1)^u, the partition contribution is 0 and the numerator is 2. The Fourier coefficient at m=1 is 1, not 0, so deleting the odd orbits does not preserve this numerator.

Each orientation has absolute weight 1, so the absolute weight sum is 48. The average sign on this carrier is 32/48 = 2/3. The signed partition is nonzero, so the normalized expectation of this O is N/Z = 16/32 = 1/2 on this carrier only. One orientation does not represent the face average of O, because O takes both values on each face.

The integer 912 is not an input to these sums. Appendix M.4 records Z(4)=912, Z(6)=33012, and Z(8)=973824 from the occupation-basis checkerboard transfer at repetitions=2 and q=3. That trace sums all 2^L occupation states and does not project to a fixed particle number. In the opened implementation, meron_transfer_trace builds a matrix of dimension 2^sites and updates it once for each of 2·repetitions checkerboard steps. The value 912 is the call sites=4, repetitions=2, q=3. meron_database sets times=2·repetitions and inserts one node for each pair (t, x), hence 16 spacetime nodes of the periodic even chain, not a labelled 16-site spatial torus. The same constructor rejects a site count other than 4 or 6 and rejects sites·repetitions>12.

Appendix M.5 states that the pinned T1 record reuses the 1D value 912 and does not construct its labelled 16-site torus model, and that T1–T5 are a useful order of work rather than a prerequisite chain. The bridge row for T1 says the pinned source assigns Z=912 and sites=16 together with fixed winding counts, and that the 1D trace is not that calculation. The opened function compute_t1_receipt sets dimension 2 and sites 16, then assigns exact_partition_z=912, odd_winding_clusters_cancelled=192, zero_odd_subgraphs_retained=64, and duality_gap 0, together with a thermodynamic_limit_f_inf_interval taken from the Wilsonian bridge. Its test asserts dimension 2, sites 16, exact_partition_z equal to 912, odd_winding_clusters_cancelled equal to 192, and duality_gap equal to the string 0. Those integers are not indexed by these 24 edge sets. Appendix M.4 says that the Neville width is interpolation width and that three samples do not bound an unrestricted limit.

The opened generator build_canonical_2d_gn_ensemble(4, 4) returns six hand-specified clusters, with weights 100, 50, 25, 25, 35, and 35. The opened test records zero-meron sum 150. Appendix M.5 requires later 2D implementations to carry their own source correspondence and model-error proofs, so that list is not this carrier.

## Claims this note does not make

- It does not identify the partition of this 16-site torus with 912.
- It does not place 192 cancelled odd clusters, or 64 retained zero-odd subgraphs, on these sites.
- It does not take 912, 192, 64, the f_inf interval, or the six-cluster sum 150 as an orbit sum of these 24 cycles.
- It does not assert weight invariance or sign inversion for an ensemble other than these 24 orbits under H3 and H4.
- It does not identify the six-cluster Gross-Neveu list with this ensemble.
- It does not call f_inf a 2D free-energy density or a continuum limit.
- It does not derive a fermion determinant, half-filling, or reflection positivity.
- It does not treat the order T1–T5 as a prerequisite chain.
- It does not treat wire syntax or receipt hashes as a physical law.
- It does not state a thermodynamic limit, a field equation, or any result about cycles longer than 4.
- It does not extend the constant weight A=1 to non-constant bond weights.
- It does not say that cancelling an odd orbit preserves an arbitrary observable. Appendix M.1 keeps the numerator if and only if the Fourier coefficient at that character vanishes. For this O, the coefficient on each odd orbit is 1, not 0.
- It does not say that one orientation represents the face average of O. On each face, O takes both values +1 and -1.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-APPM-T2

Goal id: WDP-APPM-T2

Selected scope for WDP-APPM-T2 is recorded in this note.

## Selected scope

Labelled finite carrier: a five-triangle vertex star $K_5$ around an interior apex $v_0$ with cyclic boundary pentagon $(v_1, v_2, v_3, v_4, v_5)$ and unit squared edge lengths $s_i = d(v_0, v_i)^2 = 1$, $b_i = d(v_i, v_{i+1})^2 = 1$ for $i \in \{1, 2, 3, 4, 5\}$ (indices modulo 5), compared against the flat six-triangle equilateral star $K_6$. On each 2-simplex $(v_0, v_i, v_{i+1})$, the $4 \times 4$ Cayley-Menger matrix $M_i$ has exact determinant $\det(M_i) = -3$, signed volume factor $(-1)^3 \det(M_i) = 3 = 16 A_i^2 > 0$, squared area $A_i^2 = 3/16$, apex cosine $\cos \theta_i = 1/2$, and $\sin^2 \theta_i = 3/4$. Under the turn normalization where $\arccos(1/2) \in (0, \pi)$ is $1/6$ of a full turn ($2\pi$), the five-triangle star has total turn sum $5/6$, positive turn deficit $\epsilon_{\mathrm{turn}}(K_5) = 1 - 5/6 = 1/6$ (radian deficit $\pi/3 \in [1047197551/10^9, 1047197552/10^9]$), and discrete Regge curvature-area ratio $\epsilon_{\mathrm{turn}}(K_5)/A_{\mathrm{star}}$ with squared value $(1/6)^2 / (5^2 \cdot 3/16) = 4/2025$, whereas the six-triangle star $K_6$ has turn deficit $0$. Not the pinned positive Cayley-Menger determinant $+3$, and not an uncomputed continuum Ricci scalar error bound $|E(a)| \le (1/6)a^2$.

## Hypotheses

The hypotheses are selected for this finite simplicial carrier. Appendix M.5 states that the pinned T2 record encloses the declared angle $\pi/3$ for a five-triangle toy geometry, and the bridge audit notes that the displayed unit-triangle Cayley-Menger matrix has determinant $-3$ while the pinned receipt assigns $+3$.

H1. The 2-complex $K_n$ ($n \in \{5, 6\}$) consists of an apex vertex $v_0$, boundary vertices $v_1, \dots, v_n$ ordered cyclically modulo $n$, radial edges $e_i = \{v_0, v_i\}$ with squared length $s_i > 0$, and boundary edges $f_i = \{v_i, v_{i+1}\}$ with squared length $b_i > 0$.

H2. For each triangle $\tau_i = (v_0, v_i, v_{i+1})$ with squared side lengths $(s_i, s_{i+1}, b_i)$, the $4 \times 4$ Cayley-Menger matrix is

$$
M(s_i, s_{i+1}, b_i) =
\begin{pmatrix}
0 & 1 & 1 & 1 \\
1 & 0 & s_i & s_{i+1} \\
1 & s_i & 0 & b_i \\
1 & s_{i+1} & b_i & 0
\end{pmatrix}.
$$

Nondegeneracy of the Euclidean 2-simplex requires $(-1)^{2+1} \det M(s_i, s_{i+1}, b_i) = -\det M(s_i, s_{i+1}, b_i) > 0$.

H3. On a nondegenerate triangle $\tau_i$, the rational squared cosine and squared sine of the apex angle $\theta_i$ at $v_0$ are defined by the Euclidean law of cosines:

$$
\cos \theta_i = \frac{s_i + s_{i+1} - b_i}{2\sqrt{s_i s_{i+1}}}, \qquad \sin^2 \theta_i = 1 - \cos^2 \theta_i = \frac{-\det M(s_i, s_{i+1}, b_i)}{4 s_i s_{i+1}}.
$$

H4. For unit equilateral triangles $s_i = s_{i+1} = b_i = 1$, $\cos \theta_i = 1/2$ and $\sin^2 \theta_i = 3/4$, so $\theta_i = \pi/3$ radians, which is $1/6$ of the declared full turn $2\pi$.

## Derivation

Expand the $4 \times 4$ determinant of $M(s_i, s_{i+1}, b_i)$ directly over $\mathbb{Q}$:

$$
\det M(s_i, s_{i+1}, b_i) = s_i^2 + s_{i+1}^2 + b_i^2 - 2 s_i s_{i+1} - 2 s_i b_i - 2 s_{i+1} b_i.
$$

For the unit equilateral triangle $s_i = s_{i+1} = b_i = 1$,

$$
\det M(1, 1, 1) = 1 + 1 + 1 - 2 - 2 - 2 = -3.
$$

The Cayley-Menger volume identity for a 2-simplex relates the squared area $A_i^2$ to $\det M$ with the sign factor $(-1)^{2+1} = -1$:

$$
16 A_i^2 = (-1)^3 \det M(1, 1, 1) = -(-3) = 3, \qquad A_i^2 = \frac{3}{16}.
$$

In `symbol_game_coda_meron_ladder.py`, `compute_t2_receipt` comments `det(CM) = 3 > 0, (-1)^3 * det(CM) = -3` and stores `cayley_menger_det_2simplex = "3"`. That reverses the sign of the $4 \times 4$ determinant: $\det M(1, 1, 1)$ is $-3$, and it is $(-1)^3 \det M(1, 1, 1)$ that equals $+3$. A degenerate collinear triple with side lengths $(1, 1, 2)$ and squared lengths $(1, 1, 4)$ gives

$$
\det M(1, 1, 4) = 1 + 1 + 16 - 2 - 8 - 8 = 0,
$$

and a triangle-inequality violation with squared lengths $(1, 1, 9)$ gives $\det M(1, 1, 9) = 45 > 0$, so $(-1)^3 \det M(1, 1, 9) = -45 < 0$. Thus Euclidean 2-simplex nondegeneracy requires $\det M < 0$, not $\det M > 0$.

For each of the 5 unit equilateral triangles in $K_5$, the radial lengths are $s_i = s_{i+1} = 1$, so $\sqrt{s_i s_{i+1}} = 1$ is rational, and

$$
\cos \theta_i = \frac{1 + 1 - 1}{2} = \frac{1}{2}, \qquad \sin^2 \theta_i = 1 - \frac{1}{4} = \frac{3}{4} = \frac{-\det M(1, 1, 1)}{4}.
$$

Under H4, each apex angle is $1/6$ of a turn ($\pi/3$ radians). Summing over the 5 triangles of $K_5$ yields

$$
\Theta_{\mathrm{turn}}(K_5) = \sum_{i=1}^{5} \frac{1}{6} = \frac{5}{6}, \qquad \epsilon_{\mathrm{turn}}(K_5) = 1 - \frac{5}{6} = \frac{1}{6}.
$$

In radians, $\epsilon(K_5) = 2\pi - 5(\pi/3) = \pi/3$. From the certified rational enclosure

$$
\pi \in \left[\frac{3141592653}{10^9}, \frac{3141592654}{10^9}\right],
$$

dividing by $3$ encloses $\epsilon(K_5) = \pi/3$ in

$$
\left[\frac{1047197551}{10^9}, \frac{1047197552}{10^9}\right] = \left[\frac{1047197551}{1000000000}, \frac{130899694}{125000000}\right],
$$

of exact rational width $1/10^9$.

The total star area of $K_5$ is $A_{\mathrm{star}}(K_5) = 5 A_1$, with exact rational square

$$
A_{\mathrm{star}}(K_5)^2 = 25 A_1^2 = \frac{75}{16}.
$$

For the flat six-triangle equilateral star $K_6$, the six apex angles sum to $6 \cdot (1/6) = 1$ full turn, so $\epsilon_{\mathrm{turn}}(K_6) = 0$ and the radian deficit interval is $[0, 0]$.

The pinned receipt also attaches the string `discretization_defect_bound = "|E(a)| <= (1/6) * a^2"` without a smooth comparison surface, mesh parameter $a$, or remainder proof. Evaluating one five-triangle star at edge length $1$ does not derive a quadratic continuum curvature bound.

## Claims this note does not make

- It does not assign $+3$ as the determinant of the $4 \times 4$ unit-triangle Cayley-Menger matrix; the determinant is $-3$, and $(-1)^3 \det M = +3$.
- It does not claim that $\det M > 0$ certifies Euclidean 2-simplex nondegeneracy.
- It does not derive the string `|E(a)| <= (1/6) * a^2` or a convergence bound to the continuum Ricci scalar integral $\frac{1}{2}\int R\sqrt{g}\,d^2x$.
- It does not claim that rational interval enclosures for $\pi/3$ make $\pi$ rational or select the circle from an $\ell_1$ obstruction.
- A finite calculation on this five-triangle star does not establish a continuum limit, a general Delaunay triangulation theorem, or a physical law outside the selected scope.


# WDP-APPM-T3

Goal id: WDP-APPM-T3

Selected scope for WDP-APPM-T3 is recorded in this note.

## Selected scope

Labelled finite carriers on the 3D periodic torus $(\mathbb{Z}/4\mathbb{Z})^3$ ($64$ sites) and finite $\mathbb{Z}^3$ cubic chains:

1. All $240$ distinct undirected simple 4-cycles on $(\mathbb{Z}/4\mathbb{Z})^3$: $192$ elementary coordinate plaquettes of lift winding $W = (0, 0, 0)$ ($m = 0$) and $48$ axis-aligned generator 4-cycles of lift winding $W \in \{(\pm 1, 0, 0), (0, \pm 1, 0), (0, 0, \pm 1)\}$ ($m = 1$). With constant weight $A = 1$, baseline sign $s = +1$, and character $\chi_m(u) = (-1)^{m u}$ where $m = (W_x + W_y + W_z) \bmod 2$, the $480$ oriented 4-cycles give exact signed partition $Z = 384$, observable numerator $N = 96$ for $O(u) = (-1)^u$, average sign $4/5$, and expectation $N/Z = 1/4$.
2. Exact integer intersection linking number $\mathrm{Lk}(C_1, C_2) = \langle \Sigma_1, C_2 \rangle \in \mathbb{Z}$ for an explicit pair of disjoint cubic loops in $\mathbb{Z}^3$, giving $\mathrm{Lk}(C_1, C_2) = +1$, orientation-reversed $\mathrm{Lk}(C_1, -C_2) = -1$, and shifted unlinked $\mathrm{Lk}(C_1, C_2^{\mathrm{shift}}) = 0$.
3. Exact parity-character sums $\sum_{x \in (\mathbb{Z}/4\mathbb{Z})^3} (-1)^{k \cdot x} = 64 \delta_{k, 0}$ across all $k \in \{0, 1\}^3$, with exact residual $0$.

Not the pinned narrative strings in `compute_t3_receipt`, not the uncomputed residual bound $10^{-25}$, and not a continuum Dirac determinant on $T^3 \times S^1$.

## Hypotheses

The hypotheses are selected for these finite carriers. Appendix M.5 states that the pinned T3 record only records proposed winding and linking data, and the bridge audit notes that `compute_t3_receipt` assigns string descriptions, a supplied residual bound $10^{-25}$, and `odd_winding_cancellation = True` without supplying 3D loop configurations or computing their invariants.

H1. Sites of the 3-torus carrier are triples $(x, y, z) \in \{0, 1, 2, 3\}^3$. Nearest-neighbour undirected edges connect sites differing by $\pm 1 \bmod 4$ in one coordinate and agreeing in the other two.

H2. Configurations of the 4-cycle ensemble are the two orientations $u \in \{0, 1\}$ of each simple 4-cycle on $(\mathbb{Z}/4\mathbb{Z})^3$. Lifting a directed 4-cycle to $\mathbb{Z}^3$ produces a displacement $4 W$ with $W = (W_x, W_y, W_z) \in \mathbb{Z}^3$ and meron parity bit $m = (W_x + W_y + W_z) \bmod 2$.

H3. Each undirected simple 4-cycle is one complete orbit $U = (\mathbb{Z}/2\mathbb{Z})^1$ with constant weight $A = 1$, baseline sign $s = +1$, sign character $\chi_m(u) = (-1)^{m u}$, and orientation observable $O(u) = (-1)^u$.

H4. For discrete linking in $\mathbb{Z}^3$, let $\Sigma_1$ be the oriented 2-chain of four unit $xy$-plaquettes tiling $[0, 2] \times [0, 2] \times \{0\}$, whose boundary $\partial \Sigma_1 = C_1$ is the counterclockwise 8-edge perimeter loop. A closed 1-cycle $C_2$ on the dual-shifted vertical line $(x, y) \in \mathbb{Z}^2$ disjoint from $C_1$ has linking number $\mathrm{Lk}(C_1, C_2) = \sum_{e \in C_2} I(\Sigma_1, e)$, where $I(\Sigma_1, e) = \pm 1$ when $e$ crosses an interior vertex $(1, 1, 0)$ of $\Sigma_1$ from $z = 0$ to $z = 1$ (or $+1$ for upward crossing through $(1, 1, 0)$ and $-1$ for downward crossing) and $0$ otherwise.

## Derivation

### 1. Simple 4-cycles and winding parity on $(\mathbb{Z}/4\mathbb{Z})^3$

A closed walk of length 4 on $(\mathbb{Z}/4\mathbb{Z})^3$ has lift displacement $4 W = (\Delta x, \Delta y, \Delta z) \in (4\mathbb{Z})^3$ with $|\Delta x| + |\Delta y| + |\Delta z| \le 4$. Thus either:

- Four steps lie along a single positive or negative coordinate direction, giving $W \in \{(\pm 1, 0, 0), (0, \pm 1, 0), (0, 0, \pm 1)\}$ and $m = 1$. For each of the 3 coordinate axes there are $4 \times 4 = 16$ transverse grid lines, yielding $3 \times 16 = 48$ distinct undirected generator 4-cycles.
- Or $W = (0, 0, 0)$ and $m = 0$. As in the 2D analysis, a simple null-homologous 4-cycle cannot use four collinear steps ($\pm e_i, \pm e_i$) without repeating a vertex and staying within diameter $\le 2$. It must use one positive and one negative step in each of two distinct coordinate directions, lying in a single coordinate plane ($xy$, $yz$, or $zx$). In each of the 3 coordinate planes there are 4 parallel slices of $4 \times 4 = 16$ elementary squares, giving $3 \times 4 \times 16 = 192$ distinct undirected plaquette 4-cycles.

Hence there are $192 + 48 = 240$ distinct undirected simple 4-cycles and $480$ oriented 4-cycles. By Appendix M.1:

- On each of the $192$ plaquette orbits ($m = 0$), $Z_U = 1 + 1 = 2$ and $N_U = 1 + (-1) = 0$.
- On each of the $48$ generator string orbits ($m = 1$), orientation reversal $u \mapsto u + 1$ preserves $A = 1$ and flips $\chi_1(u) = (-1)^u$, so $Z_U = 1 + (-1) = 0$, while $\chi_1(u) O(u) = (-1)^{2u} = 1$ gives $N_U = 1 + 1 = 2$.

Summing over all $240$ orbits gives

$$
Z = 192 \cdot 2 + 48 \cdot 0 = 384, \qquad N = 192 \cdot 0 + 48 \cdot 2 = 96,
$$

with average sign $384 / 480 = 4/5$ and normalized expectation $N / Z = 96 / 384 = 1/4$.

### 2. Explicit 3D linking number on cubic 1-cycles

Let $\Sigma_1$ be the $2 \times 2$ square surface in the $z = 0$ plane with corners $(0,0,0), (2,0,0), (2,2,0), (0,2,0)$ and interior lattice vertex $(1,1,0)$. Its boundary $C_1 = \partial \Sigma_1$ lies on $x \in \{0, 2\}$ or $y \in \{0, 2\}$ at $z = 0$.

Define the closed 1-cycle $C_2$ in the $y = 1$ plane by the polygonal loop

$$
(1, 1, -1) \to (1, 1, 0) \to (1, 1, 1) \to (3, 1, 1) \to (3, 1, 0) \to (3, 1, -1) \to (1, 1, -1).
$$

No vertex of $C_2$ lies on $C_1$: at $z = 0$, $C_2$ visits only $(1, 1, 0)$ (strictly inside $\Sigma_1$) and $(3, 1, 0)$ (strictly outside $\Sigma_1$). The upward step $(1, 1, 0) \to (1, 1, 1)$ pierces $\Sigma_1$ positively once, and the downward step $(3, 1, 1) \to (3, 1, 0)$ misses $\Sigma_1$. Therefore

$$
\mathrm{Lk}(C_1, C_2) = +1.
$$

Reversing every directed edge of $C_2$ replaces the piercing step by $(1, 1, 1) \to (1, 1, 0)$ and gives $\mathrm{Lk}(C_1, -C_2) = -1$. Translating $C_2$ by $(+2, 0, 0)$ to $x \in [3, 5]$ moves both $z = 0$ crossings outside $[0, 2] \times [0, 2]$, giving $\mathrm{Lk}(C_1, C_2^{\mathrm{shift}}) = 0$.

### 3. Exact parity-character orthogonality

For each binary wavevector $k = (k_x, k_y, k_z) \in \{0, 1\}^3$ on $(\mathbb{Z}/4\mathbb{Z})^3$, the character sum factors as

$$
\sum_{(x,y,z) \in (\mathbb{Z}/4\mathbb{Z})^3} (-1)^{k_x x + k_y y + k_z z} = \prod_{j \in \{x,y,z\}} \left(\sum_{n=0}^{3} (-1)^{k_j n}\right).
$$

Since $\sum_{n=0}^{3} 1 = 4$ and $\sum_{n=0}^{3} (-1)^n = 1 - 1 + 1 - 1 = 0$, the 3D sum equals $4^3 = 64$ when $k = (0, 0, 0)$ and $0$ for all 7 nonzero $k \in \{0, 1\}^3$. The maximum non-zero-mode residual is the exact integer $0$, not the pinned interval endpoint $10^{-25}$.

## Claims this note does not make

- It does not treat the string labels `W(c) in Z^3`, `I(c) = (Wx + Wy + Wz) mod 2`, or `Lk(c_i, c_j) in Z` in `compute_t3_receipt` as a construction of 3D strings.
- It does not use the arbitrary interval endpoint $10^{-25}$ as a character-orthogonality residual.
- It does not derive a relativistic Dirac functional determinant on $T^3 \times S^1$ or a polynomial-time 3D cluster Monte Carlo algorithm.
- It does not claim that cancelling the 48 odd-winding 4-cycle orbits preserves an observable whose odd-character Fourier coefficient is nonzero; for $O(u) = (-1)^u$, the numerator $N = 96$ comes entirely from those 48 odd orbits.
- A finite model on $(\mathbb{Z}/4\mathbb{Z})^3$ does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-APPM-T4

Goal id: WDP-APPM-T4

Selected scope for WDP-APPM-T4 is recorded in this note.

## Selected scope

Labelled finite carrier: the right 4-simplex (pentatope) $\Delta^4 \subset \mathbb{Q}^4$ with vertices $v_0 = (0,0,0,0)$ and $v_a = e_a$ ($a \in \{1, 2, 3, 4\}$), $5$ boundary tetrahedra $\tau_k = \Delta^4 \setminus \{v_k\}$, and $10$ oriented triangular hinges $h_{ijk} = [v_i, v_j, v_k]$ ($0 \le i < j < k \le 4$).

1. Explicit doubled area bivectors $B_{ijk} = (v_j - v_i) \wedge (v_k - v_i) \in \Lambda^2 \mathbb{Q}^4 \cong \mathbb{Q}^6$: the 6 coordinate hinges $[v_0, v_a, v_b]$ have $\|B_{0ab}\|^2 = 1$ and exact rational area $A_{0ab} = 1/2$; the 4 outer hinges $[v_a, v_b, v_c]$ have $\|B_{abc}\|^2 = 3$ and squared area $A_{abc}^2 = 3/4$.
2. Exact Barrett-Crane simplicity via the Pfaffian $\mathrm{Pf}(B) = B_{12} B_{34} - B_{13} B_{24} + B_{14} B_{23}$: all 10 hinge bivectors satisfy $\mathrm{Pf}(B_h) = 0$, and all 30 edge-sharing (intra-tetrahedral) hinge pairs satisfy $\mathrm{Pf}(B_h + B_{h'}) = 0$, whereas all $5 \times 3 = 15$ vertex-only opposite-hinge pairs (including the 3 opposite coordinate-hinge pairs at $v_0$) satisfy $|\mathrm{Pf}(B_h + B_{h'})| = 1 \neq 0$ ($30 + 15 = \binom{10}{2} = 45$).
3. Exact tetrahedral bivector closure $\sum_{m=0}^3 (-1)^m B_{\partial_m \tau_k} = 0 \in \mathbb{Q}^6$ on all 5 boundary tetrahedra, exact simplicial chain/cochain identity $\partial_3 \partial_4 = 0 \in \mathbb{Z}^{10}$ ($d_3 d_2 = 0$), an explicit rational $\mathrm{SO}(4, \mathbb{Q})$ Cayley transport $U = (I - A)(I + A)^{-1}$ with $U^T U = I_4$ and $\det U = 1$, and exact turn Regge action $S_{\mathrm{turn}} = 6 \cdot (1/2) \cdot (1/12) = 1/4$ on the 6 coordinate hinges at declared turn deficit $1/12$ ($\pi/6$ radians).

Not the pinned literal zero constants in `compute_t4_receipt`, and not the uncomputed continuum Einstein-Hilbert error bound $|S_{\mathrm{Regge}} - S_{\mathrm{EH}}| \le C a^2$.

## Hypotheses

The hypotheses are selected for this finite 4-simplex carrier. Appendix M.5 states that the pinned T4 record supplies zero simplicity and Bianchi defects as constants, and the bridge audit notes that `compute_t4_receipt` assigns `simplicity_defect = Fraction(0)` and `bianchi_defect = Fraction(0)` without computing bivectors, frame transports, or action from simplicial coordinates.

H1. The 4-simplex $\Delta^4$ has ordered vertices $v_0 = (0,0,0,0)$, $v_1 = (1,0,0,0)$, $v_2 = (0,1,0,0)$, $v_3 = (0,0,1,0)$, and $v_4 = (0,0,0,1)$ in $\mathbb{Q}^4$.

H2. In the lexicographic basis $(e_{12}, e_{13}, e_{14}, e_{23}, e_{24}, e_{34})$ of $\Lambda^2 \mathbb{Q}^4$, the wedge product of $u, w \in \mathbb{Q}^4$ has components $(u_a w_b - u_b w_a)_{1 \le a < b \le 4}$. For each oriented 2-simplex $h_{ijk} = [v_i, v_j, v_k]$ ($0 \le i < j < k \le 4$), the doubled area bivector is $B_{ijk} = (v_j - v_i) \wedge (v_k - v_i) = 2 \Sigma_{ijk}$, with squared Euclidean area $A_{ijk}^2 = \frac{1}{4}\|B_{ijk}\|^2$.

H3. The exterior square $B \wedge B = 2\,\mathrm{Pf}(B)\, e_1 \wedge e_2 \wedge e_3 \wedge e_4$ is determined by the rational Pfaffian

$$
\mathrm{Pf}(B) = B_{12} B_{34} - B_{13} B_{24} + B_{14} B_{23}.
$$

Two bivectors $B, B'$ satisfy cross-simplicity $B \wedge B' = 0$ if and only if $\mathrm{Pf}(B + B') - \mathrm{Pf}(B) - \mathrm{Pf}(B') = 0$.

H4. For an antisymmetric generator $A \in \mathfrak{so}(4, \mathbb{Q})$ with $\det(I + A) \neq 0$, the rational Cayley transform $U = (I - A)(I + A)^{-1}$ defines an exact frame transport in $\mathrm{SO}(4, \mathbb{Q})$. On the 6 coordinate hinges $[v_0, v_a, v_b]$ where $A_{0ab} = 1/2 \in \mathbb{Q}$, a declared uniform turn deficit $\epsilon_{\mathrm{turn}} = 1/12$ ($\pi/6$ radians) contributes $S_{\mathrm{turn}} = \sum_{1 \le a < b \le 4} A_{0ab} \epsilon_{\mathrm{turn}}$.

## Derivation

### 1. Explicit hinge bivectors and simplicity on $\Delta^4$

For the 6 coordinate hinges $[v_0, v_a, v_b]$ ($1 \le a < b \le 4$), $v_a - v_0 = e_a$ and $v_b - v_0 = e_b$, so

$$
B_{0ab} = e_a \wedge e_b, \qquad \|B_{0ab}\|^2 = 1, \qquad A_{0ab}^2 = \frac{1}{4}, \qquad A_{0ab} = \frac{1}{2}.
$$

For the 4 outer hinges $[v_a, v_b, v_c]$ ($1 \le a < b < c \le 4$),

$$
B_{abc} = (e_b - e_a) \wedge (e_c - e_a) = e_a \wedge e_b - e_a \wedge e_c + e_b \wedge e_c, \qquad \|B_{abc}\|^2 = 3, \qquad A_{abc}^2 = \frac{3}{4}.
$$

Evaluating $\mathrm{Pf}(B)$ on each of the 10 hinges gives $\mathrm{Pf}(B_{ijk}) = 0$: each coordinate hinge has only one nonzero basis component, and each outer hinge $B_{abc}$ lies in the 3-dimensional subspace $\Lambda^2 \operatorname{span}(e_a, e_b, e_c)$, where one coordinate index in $\{1, 2, 3, 4\} \setminus \{a, b, c\}$ vanishes in every term of $\mathrm{Pf}$.

Similarly, any two hinges $h, h'$ sharing an edge lie in a common boundary tetrahedron $\tau_k = \Delta^4 \setminus \{v_k\}$ and have edge vectors inside the 3-dimensional affine hyperplane of $\tau_k$, so $B_h + B_{h'}$ has rank at most 2 and $\mathrm{Pf}(B_h + B_{h'}) = 0$ across all $10 \times \binom{3}{2} = 30$ edge-sharing pairs.

By contrast, any two hinges sharing only a single vertex span all 5 vertices of $\Delta^4$. Across the 5 vertices there are $5 \times 3 = 15$ such opposite-hinge pairs ($30 + 15 = \binom{10}{2} = 45$), and every one satisfies $|\mathrm{Pf}(B_h + B_{h'})| = 1$. In particular, for the 3 pairs of opposite coordinate hinges sharing only $v_0$:

$$
\mathrm{Pf}(B_{012} + B_{034}) = +1, \qquad \mathrm{Pf}(B_{013} + B_{024}) = -1, \qquad \mathrm{Pf}(B_{014} + B_{023}) = +1.
$$

Thus cross-simplicity holds on all 30 intra-tetrahedral pairs and fails on all 15 opposite-hinge pairs of $\Delta^4$.

### 2. Tetrahedral closure and discrete Bianchi identity

For each 3-simplex $\tau = [v_{i_0}, v_{i_1}, v_{i_2}, v_{i_3}]$ ($0 \le i_0 < i_1 < i_2 < i_3 \le 4$), expanding the signed boundary sum of its 4 face bivectors gives

$$
B_{i_1 i_2 i_3} - B_{i_0 i_2 i_3} + B_{i_0 i_1 i_3} - B_{i_0 i_1 i_2}
= (v_{i_2} - v_{i_1}) \wedge (v_{i_3} - v_{i_1}) - (v_{i_2} - v_{i_0}) \wedge (v_{i_3} - v_{i_0}) + (v_{i_1} - v_{i_0}) \wedge (v_{i_3} - v_{i_0}) - (v_{i_1} - v_{i_0}) \wedge (v_{i_2} - v_{i_0}) = 0 \in \mathbb{Q}^6.
$$

In the simplicial chain complex of $\Delta^4$, the boundary matrix $\partial_3 : C_3(\Delta^4) \to C_2(\Delta^4)$ is $10 \times 5$ and $\partial_4 : C_4(\Delta^4) \to C_3(\Delta^4)$ is $[1, -1, 1, -1, 1]^T$. For every hinge $h_{ijk}$, exactly two boundary tetrahedra contain $h_{ijk}$, with opposite induced orientations in $\partial_4(\Delta^4)$, so

$$
\partial_3 \partial_4(\Delta^4) = 0 \in \mathbb{Z}^{10}, \qquad d_3 d_2(\Omega) = (\partial_3 \partial_4)^T \Omega = 0
$$

for every hinge curvature 2-cochain $\Omega \in C^2(\Delta^4)$.

### 3. Rational $\mathrm{SO}(4, \mathbb{Q})$ frame transport and coordinate-hinge Regge action

Take the antisymmetric generator $A = \frac{1}{2} (E_{12} - E_{21}) \in \mathfrak{so}(4, \mathbb{Q})$. Its Cayley transform is the block-diagonal rational orthogonal matrix

$$
U = (I_4 - A)(I_4 + A)^{-1} =
\begin{pmatrix}
3/5 & -4/5 & 0 & 0 \\
4/5 & 3/5 & 0 & 0 \\
0 & 0 & 1 & 0 \\
0 & 0 & 0 & 1
\end{pmatrix} \in \mathrm{SO}(4, \mathbb{Q}),
$$

satisfying $U^T U = I_4$, $\det U = 1$, and $\operatorname{tr}(U) = 16/5$.

On the 6 coordinate hinges $[v_0, v_a, v_b]$, each area is the exact rational $A_{0ab} = 1/2$. With the declared turn deficit $\epsilon_{\mathrm{turn}} = 1/12$ ($\pi/6$ radians) per coordinate hinge, the coordinate-hinge turn Regge action is

$$
S_{\mathrm{turn}} = \sum_{1 \le a < b \le 4} A_{0ab} \epsilon_{\mathrm{turn}} = 6 \cdot \frac{1}{2} \cdot \frac{1}{12} = \frac{1}{4},
$$

corresponding to radian action $6 \cdot (1/2) \cdot (\pi/6) = \pi/2 \in [1570796326/10^9, 1570796327/10^9]$ (hinge deficit $\pi/6 \in [523598775/10^9, 523598776/10^9]$). The 4 outer hinges have irrational area $\sqrt{3}/2$ and are kept distinct via their exact squared area $A_{abc}^2 = 3/4$.

## Claims this note does not make

- It does not accept the literal constant assignment `simplicity_defect = Fraction(0)` and `bianchi_defect = Fraction(0)` in `compute_t4_receipt` as a bivector calculation.
- It does not claim that arbitrary sums of hinge bivectors on $\Delta^4$ are simple; the 3 opposite coordinate-hinge pairs have $|\mathrm{Pf}(B_h + B_{h'})| = 1$.
- It does not derive the continuum Einstein-Hilbert action $\frac{1}{16\pi G}\int R\sqrt{-g}\,d^4x$ or the string bound `|S_Regge - S_EH| <= C * a^2`.
- It does not treat the declared hinge angle $\pi/6$ as a metric dihedral angle of the Euclidean 4-simplex $\Delta^4$.
- A finite calculation on one 4-simplex does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-APPM-T5: Appendix M T5: Field-theoretic topological sector

**AuthorityEffect:** None.

## Scope

Finite topological sector control: computes integer winding/charge Q and fermion determinant sign (-1)^Q under a sign-reversing involution on finite lattice configurations; refuses non-involutive maps or weight drift.

- Python witness: `witness_wdp_appm_t5` in `witness.py`
- Rust witness test: `test_wdp_appm_t5_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t5.rs`


# WDP-APPW-ALL-M-INERTIA

Goal id: WDP-APPW-ALL-M-INERTIA

Selected scope for WDP-APPW-ALL-M-INERTIA is recorded in this note.

The goal statement in the plan is that a general all-M inertia formula is a separate obligation, and that the four finite inertias are observations, not an all-M formula. This note records the finite observations. It does not supply the missing formula. No fresh Python replay, Lean kernel run, or congruence was executed for this note.

## Selected scope

Finite carrier only: L=4 periodic CAR, Fock dimension 16, θ=1/10, step r=θ/M, and M∈{1,2,3,4}. G is the symmetric connected response of size LN=8M from Appendix W §1. On this set the recorded Sylvester inertia (n+, n−, n0) equals (4M, 1, 4M−1), i.e. (4,1,3), (8,1,7), (12,1,11), (16,1,15). Not for M≥5, other θ, or other L.

Each recorded triple sums to the matrix order 8M: 4+1+3=8, 8+1+7=16, 12+1+11=24, 16+1+15=32.

## Hypotheses

H1. The carrier is the one fixed in Appendix W §1 and in `docs/meron_field_limit_derivations/trotter_cochain_extinction_derivation.md` §1. There are L=4 sites and the full 16-dimensional Fock space. In the ascending occupation basis, c_x removes site x with sign (−1) raised to the number of occupied sites before x. The operators are n_x=c_x* c_x, a_x=(−1)^x (n_x−½I), and the periodic bond projections P_x. Even bonds commute with each other, and odd bonds commute with each other.

H2. For 0<θ≤1 and an integer M≥1, the step is r=θ/M and N=2M. The layers are T0=(I+r P0)(I+r P2) and T1=(I+r P1)(I+r P3), with K_j=T_(j mod 2). The partition is Z_M(z)=(1+r)^(−M) times the ordered trace of the K_j against the insertions exp(∑_x z_{j,x} a_x/2). The response is the real symmetric matrix G_M=4 D_z^2 log Z_M(0). The scalar (1+r)^(−M) cancels from G. The order is LN=8M. The normalized quadratic is q_M(ψ)=ψ^T G_M ψ/(L N^2).

H3. Inertia here means the Sylvester sign count (n+, n−, n0) of that one matrix: the numbers of positive, negative, and zero eigenvalues, counted with multiplicity, or equivalently the sign counts on a congruence diagonal. It is not the sign of one Rayleigh quotient.

H4. The numerical scope of the sign count is the single temperature θ=1/10 and the four depths M=1,2,3,4, so the steps are r=1/10, 1/20, 1/30, and 1/40. The staggered direction is v_(j,x)=(−1)^j. Outside this set, H1–H3 do not by themselves name (n+, n−, n0).

## Derivation

### 1. Recorded table at θ=1/10

Appendix W §2, and the same table in the live Trotter derivation §2, record congruence inertias (positive, negative, zero) and one staggered eigenvalue on each of four matrices.

| M | dim 8M | step r | normalized partition | staggered eigenvalue | inertia |
|---|--------|--------|----------------------|----------------------|---------|
| 1 | 8 | 1/10 | 17661/1100 | −1/706440 | (4,1,3) |
| 2 | 16 | 1/20 | 755374987/47040000 | −35281/90644998440 | (8,1,7) |
| 3 | 24 | 1/30 | 1395062306051761/86870556000000 | −12188547841/55802492242070440 | (12,1,11) |
| 4 | 32 | 1/40 | 2379246859363301568641/148151258316800000000 | −14588472130734881/95169874374532062745640 | (16,1,15) |

For M=1 the same section gives the full spectrum 10/21, 21/40, 420/841 with multiplicity 2, 0 with multiplicity 3, and −1/706440. The text says the table verifies four finite matrices and is not an all-M inertia theorem, and that the time-limit argument does not depend on extrapolating the table.

`code/locality_smearing/examples.json` stores the same four partitions, the same four staggered eigenvalues, and the inertias [4,1,3], [8,1,7], [12,1,11], and [16,1,15]. `code/locality_smearing/replay.py` rebuilds M=1,2,3,4 from `car.response` and compares each stored inertia with the sign count of that row's congruence diagonal and with [4M, 1, 4M−1]. The comparison sits inside that four-row loop. The checker requires the retained rows to be exactly M=1,2,3,4. It does not range over M≥5.

`car.response` builds G on the 16-dimensional operators, with r=θ/M, N=2M, and the staggered Rayleigh (v^T G v)/(4N). Since L=4, the denominator 4N is LN. The function returns that Rayleigh as `eigenvalue`. This note did not recompute the matrices.

### 2. What the M=1 integer witness decides

`CARResponseWitness.lean` takes one submitted 8×8 integer matrix, `scaledMatrix`, and the denominator 2825760. Its header says Python binds that table to the sixteen-state CAR construction, and that Lean verifies the submitted witnesses, not the Python construction and not an infinite-M spectral extrapolation.

The file decides, by `decide` on those submitted integers:

- the eight listed vectors are eigenvectors, with scaled eigenvalues 1483524, 1345600, 1411200, 1411200, −4, 0, 0, 0;
- those vectors are pairwise orthogonal, each of squared length 8;
- the vector (1,1,1,1,−1,−1,−1,−1) has scaled quadratic form −32;
- the denominator equals 4·706440;
- the sign counts of the scaled eigenvalue list are 4, 1, and 3.

Dividing those scaled eigenvalues by 2825760 recovers the monograph spectrum, as integer arithmetic on the recorded values:

- 4·706440=2825760, so −4/2825760=−1/706440;
- 2825760/40=70644 and 21·70644=1483524, so 1483524/2825760=21/40;
- 2825760/21=134560 and 10·134560=1345600, so 1345600/2825760=10/21;
- 2825760/841=3360 and 420·3360=1411200, so 1411200/2825760=420/841, twice.

The unscaled quadratic form on a staggered vector of squared length 8 is 8·(−1/706440)=−1/88305. The same identity is 2825760·(−1/88305)=−32, because 32·88305=2825760. Appendix W.8 records the opposite global sign (−1,−1,−1,−1,+1,+1,+1,+1), the eigenvalue −1/706440, and v^T G v=−1/88305, with `is_positive_semidefinite` false. `distinct_replay.check_inertia_promotion` reads that Gate E receipt and raises `finite_m_promoted_to_all_m` if a claim sets `all_m_from_this_point`. The point r=1/10 lies outside the declared region r≤1/192. W.8 says one finite point does not establish an unrestricted finite-M claim or an asymptotic formula.

`replay.py` also checks that this scaled integer matrix equals the M=1 rational matrix from `car.response` multiplied by 2825760. That comparison is a Python binding. It is not a Lean proof of the Python program, and it covers M=1 only.

### 3. Characteristic-polynomial calculator and declared fraction checks

`code/trotter_characteristic_polynomials.py` builds operators on the same 16-dimensional Fock space and a matrix G of order 8M. Its second argument is divided by M before it enters T0 and T1. The tests pass 1/10, so the step used in the product is (1/10)/M, which is the Appendix W step at θ=1/10. The module header says the zero-mode count dim ker G = 4M−1 is tested up to M=4, and that physical continuum claims are not asserted from this finite model.

The tests assert, at that input:

- M=1: dimension 8, zero-mode count 3, negative count 1, staggered Rayleigh −1/706440;
- M=2: dimension 16, zero-mode count 7, negative count 1, Rayleigh −35281/90644998440;
- M=3: dimension 24, zero-mode count 11, negative count 1, Rayleigh −12188547841/55802492242070440;
- M=4: dimension 32, zero-mode count 15, negative count 1, Rayleigh −14588472130734881/95169874374532062745640.

On a matrix whose spectrum is fully signed, one negative eigenvalue and 4M−1 zeros leave 8M−(4M−1)−1=4M positive eigenvalues. That arithmetic explains the match with (4M, 1, 4M−1) on these four labelled outputs. It does not create the zero count, or the negative count, at any other M.

`TrotterCharPoly.lean` checks declared rationals through M=3. The header says `evalCleared` identities, the recorded counts `8M` and `4M−1`, the degree tally of the recorded multiplicities, and two cross-multiplications are what is checked, and that the file does not build G and does not derive a characteristic polynomial. In particular `m1_zero_mode_law`, `m2_zero_mode_law`, and `m3_zero_mode_law` are the numeral equalities 3=4·1−1, 7=4·2−1, and 11=4·3−1 on constants defined in that file. They are not a computation of ker G_M.

The one-period scalar in Appendix W §2 is λ_1(r)=−r^4/(4(r+2)(r^2+4r+8)). At r=1/10 the factors are r+2=21/10 and r^2+4r+8=841/100. The Lean identity `m1_closed_form_exact` decides 4·21·841=70644, 10000·70644=1000·706440, and 10·70644=706440, which is the clearing of (1/10000)/(70644/1000)=1/706440. The Python test asserts that `closed_form_lambda_stag_m1(1/10)` equals −1/706440. This fixes one eigenvalue at M=1.

The separate M=2 formula in the Python module, evaluated at the symbol value 1/10, is asserted equal to −35281/90644998440. That is the table's M=2 staggered eigenvalue, which the table attaches to the Trotter step r=θ/M=1/20, not to a second copy of the M=1 step. The Lean theorem `m2_closed_form_numerator` decides the integer identity 10·(8+32·10+32·100)+1=35281. That is the cleared cubic factor of the commented numerator at the symbol value 1/10. It does not build the 16×16 matrix. No closed form for the full spectrum, or for the staggered Rayleigh at M=3 or M=4, is stated in these files.

A negative Rayleigh quotient on one vector gives only n−≥1. It is not reused here as the sign count of the 8M-dimensional matrix.

### 4. What holds for every M, and why it is not the inertia

Appendix W §3 proves a pairing bound and then an all-M bound for one compressed channel. With E=e^(4θ) and v_(j,x)=(−1)^j,

|q_{v,M}| ≤ (E+E^2) D^2 / (16 M^2),

so that channel's contribution tends to 0. The text says this does not use the inertia table, and that it does not prove positivity of the full q_M. It also says that v is the sole negative eigenvector in the four checked instances only, and that outside those instances the identification needs its own proof.

Theorem T1 is an O(1/M) envelope |q_M−Q_θ|≤A_θ/M for samples on this fixed L=4 carrier. The text says the time-limit theorem does not depend on extrapolating the table, and that no spatial quadrature is taken. Theorem T2 is nonnegativity of the continuous covariance Q_θ for the declared real sources. It is not positivity, and not the inertia, of every finite G_M. Theorem T3 turns a supplied margin into eventual strict positivity of q_M. A cochain adapter descends if and only if it kills the declared repair subspace (Theorem T4). Section 20.12 (GEN-WDP-57) says the staggered cochain class is not automatically the physical CAR repair relation, and that neither four spectra nor the fixed spatial carrier's time limit closes all-M inertia or the spatial continuum programme.

Appendix W §7 lists general all-M inertia among the obligations left open, beside uniform infinite-volume estimates and joint spatial reconstruction. W.8 states that the four inertias are four finite observations and that no finite list of inertias is an all-M inertia formula. `docs/four_source_inventory.md` records the same boundary: the finite spectra are tied to θ=1/10 and M=1,2,3,4, and the four inertias are not an all-M formula. The plan entry for this goal has an empty `depends_on` list and names those two monograph anchors. No fence is declared on the entry. The source record therefore admits the obligation and withholds the extrapolation.

An all-M inertia formula would name (n+, n−, n0) of G_M for every integer M≥1. Nothing opened here does that. The matrix order grows with M. The congruence rows and the characteristic-polynomial tests stop at M=4. The Lean integer witness stops at the submitted M=1 matrix. The Lean fraction file stops at declared constants through M=3 and does not build G. The scalar formulas fix one eigenvalue at two depths. The rank-one bound controls one compressed channel for every M and does not count the other eigenvalues. No congruence, kernel basis, or recurrence in the monograph, the Trotter derivation, the two Lean files, `car.py`, `replay.py`, `examples.json`, `trotter_characteristic_polynomials.py`, its tests, or `distinct_replay.py` determines the triple for every integer M≥1. Searching `code/rust` for the CAR response inertia, the denominator 2825760, and the eigenvalue 706440 returned no match. No new inertia triple is claimed.

On the four labelled matrices the recorded integers match (4M, 1, 4M−1). That match is the selected scope. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that (4M, 1, 4M−1) is the inertia of G_M for every integer M≥1, for any θ other than 1/10, or for any L other than 4.
- It does not claim that the staggered vector is the unique negative eigenvector outside M∈{1,2,3,4}. A negative Rayleigh quotient is only n−≥1.
- It does not treat four spectra, the fixed-L time limit T1, the covariance positivity T2, the margin schedule T3, or the rank-one extinction bound as an all-M inertia theorem.
- It does not treat T1–T3 as a spatial continuum, a Gaussian field law, a uniform infinite-volume bound, or a joint spatial reconstruction. It does not treat a cochain adapter, including T4, as the physical CAR repair relation.
- It does not treat `CARResponseWitness.lean` as a verification of the Python construction, or as an infinite-M spectrum. It does not treat the `TrotterCharPoly.lean` constant checks, including 3=4·1−1 and the cleared numerator identity 35281, as a construction of G or as a derived characteristic polynomial.
- It does not identify the symbol `r` in `closed_form_lambda_stag_m2` with the Trotter step θ/M. The code assertion at the symbol value 1/10 matches the table entry whose step is 1/20. The M=1 formula λ_1(r) is the monograph's one-period scalar; at r=1/10 it matches −1/706440. Neither formula is an 8M-dimensional signature.
- It does not claim that a Rust CAR-inertia witness is present under `code/rust`. No such witness was found by the search above.
- It does not rerun replay, the characteristic-polynomial tests, or the Lean `decide` proofs. It does not promote the Gate E point r=1/10, M=1, or the value v^T G v=−1/88305, to an unrestricted finite-M claim or an asymptotic formula.
- It does not claim that an exact rational congruence witness for these four matrices is a continuum limit or an unpinned physical law. The all-M inertia formula remains a separate open obligation.


# WDP-APPW-EXTINCTION-POSITIVITY

Goal id: WDP-APPW-EXTINCTION-POSITIVITY

Selected scope for WDP-APPW-EXTINCTION-POSITIVITY is recorded in this note.

The plan statement is that an extinction or positivity claim that is not the one-point Trotter-response verification record stays open. This note records the finite constant-profile schedule that the locality checker stores, and it records why that schedule is not the open claim. No fresh Python replay, Lean kernel run, or congruence was executed for this note. The plan entry has an empty `depends_on` list and no fence on the reading.

## Selected scope

Finite carrier only: L=4 periodic CAR, Fock dimension 16, constant profile ψ_x(τ)=1, θ=1/10, bounds B=1 and D=0. Rational majorants E_4=(80/79)^32 and E_16=(20/19)^32. Margin m=79^32/(4·80^32). Numerator A=4·(30·(θ+θ^2)·E_16+2·θ·E_4). Recorded strict threshold M_0=415. Not the Gate E matrix at M=1, not other profiles, not L≠4, not positivity of G_M, and not a field-limit extinction theorem.

## Hypotheses

H1. Appendix W §1 fixes L=4 and the 16-dimensional Fock space, with a_x=(−1)^x(n_x−I/2), bond projections P_x, and H=Σ_x P_x. The response G_M has order LN=8M. The normalized quadratic is q_M(ψ)=ψ^T G_M ψ/(L N^2), with N=2M.

H2. For the constant profile, B=1 and D=0, so the T1 constant in W §4 specializes to A_θ=4·(30(θ+θ^2)e^{16θ}+2θ e^{4θ}). The same section gives ∥H∥≤4. No spatial quadrature is taken: the site index stays on these four sites.

H3. The rational schedule replaces e^{kθ} by E_k=(1−kθ/32)^{−32} for k∈{4,16}; W §5 also names k=8. W §5 invokes −log(1−u)≥u to get E_k≥e^{kθ} on 0≤θ≤1. That comparison is written in the monograph. It was not re-executed here.

H4. The same section gives Q_θ≥Tr(A^2)/(L Z)≥1/(4e^{4θ}) for ψ_x(τ)=1, using Tr(A^2)=16, L=4, thermal mean zero, and Z≤16e^{4θ}. The mean-zero step is the unitary cyclic site translation, which preserves H and sends A to −A. The second inequality is the dimension-16 bound coming from H≥0 and ∥H∥≤4. `tests/test_replay.py` asserts Tr(A^2)=16 and a real orthogonal u with u^T u=I, uHu^T=H, and uAu^T=−A. Those matrix assertions were read, not re-executed. The test does not evaluate the thermal expectation.

## Derivation

### 1. The rational majorant at θ=1/10

At θ=1/10, θ/8=1/80 and θ/2=1/20, so

E_4=(1−θ/8)^{−32}=(80/79)^32, E_16=(1−θ/2)^{−32}=(20/19)^32,

and m=1/(4 E_4)=79^32/(4·80^32). The code binds the same quantities: `exponential_envelope` returns (1−kθ/32)^{−32}, and `time_consistency_constant` at spatial length 4, amplitude 1, and derivative 0 returns 4·(30(θ+θ^2)E_16+2θ E_4). `replay.check` rebuilds that numerator as `a_bound` and the margin as `1/(4*e4)`, then requires the stored `time_limit` object to equal that recomputation.

`examples.json` stores `strict_M0` 415 and the positive margin

5297450670659957549009604563595170759963655420038456036451841 / 316912650057057350374175801344 followed by 32 zeros.

The prefix 316912650057057350374175801344 is 2^98, so the denominator is 2^98·10^32. Since 80^32=2^96·10^32, that denominator is 4·80^32. The stored numerator has 61 digits and ends in 51841. Successive squaring gives 79^2≡6241, 79^4≡50081, 79^8≡06561, 79^16≡46721, and 79^32≡51841 (mod 100000), and 32 log10(79) lies between 60 and 61, so 79^32 is a 61-digit integer with the same last five digits. The full numerator was not expanded by hand. Equality of the stored fraction with 79^32/(4·80^32) is what `replay.check` is written to require. That check was not run for this note.

`positive_threshold` and `replay.check` set M_0=max(1,⌊A/m⌋+1) and require M_0·m>A. The companion test also requires (M_0−1)·m≤A. That is an exact rational comparison on this labelled schedule. The product 415·m was not expanded by hand here. 415 is the recorded output of that floor formula.

### 2. What the written comparison gives on this profile

Under H2–H4, the monograph's comparison is |q_M−Q_θ|≤A_θ/M. Granting the written majorant E_k≥e^{kθ}, one has A_θ≤A and 1/(4e^{4θ})≥m, hence Q_θ≥m and |q_M−Q_θ|≤A/M. The recorded threshold then gives A/M<m≤Q_θ for every integer M≥415, and therefore q_M>0 for this constant profile only. The step E_k≥e^{kθ} remains written-only. Nothing here recomputes the CAR trace, the thermal covariance, or the product 415·m.

`TrotterObservableFiltering.lean` states `margin_positivity` for three rationals: if |approx−limit|≤err and err<limit, then approx>0. `uniform_envelope_positive` is the same lemma with err=numerator/time. The file header says these are finite certificate consequences, not Python, and that the analytic CAR product estimate and Lehmann positivity are written proofs. The lemma does not build this CAR trace.

The schedule is not the one-point Trotter-response verification record. For the constant profile the staggered compression of W §3 is a different object: a time-independent profile has mean zero against v_(j,x)=(−1)^j, so that one compressed channel vanishes exactly. W §3 says the rank-one bound does not prove positivity of the full q_M.

### 3. The one-point record is not this margin

W.8 copies, and does not rerun, the Gate E receipt: L=4, M=1, r=1/10, eigenvalue −1/706440, test vector (−1,−1,−1,−1,+1,+1,+1,+1), quadratic value −1/88305, and `is_positive_semidefinite` false. The point lies outside r≤1/192. The relation 8·(−1/706440)=−1/88305 is that record's Rayleigh identity, because 8·88305=706440. It is not reused as m, and the one-dimensional eigenvalue is not summed into an 8M-dimensional quadratic. `gate_e_exact_refutation.md` says the receipt does not record λ_min∼−r^4/9 and does not record indefiniteness for every finite M. `four_source_inventory.md` lists Gate G, mode extinction, as open and says not to rename the missing estimate.

The separate one-period evaluation λ_1(r)=−r^4/(4(r+2)(r^2+4r+8)) equals −1/87426958080 at r=1/192. Clearing the denominator gives 4(r+2)(r^2+4r+8)=455348740/192^3, and 192·455348740=87426958080. The value is negative, so the edge r=1/192 is not a positivity certificate. `test_replay.py` asserts the same rational value for the symbolic M=1 eigenvalue. That assertion was read, not re-executed. W §5 does not assign the constant-profile margin to other fields.

### 4. Why this does not close the open claim

W.8 says an extinction or positivity claim that is not the one-point record stays open. It names the unfinished model-response estimates: a uniform infinite-volume bound, a joint spacetime limit, and a general extinction or positivity claim. The rank-one bound |q_{v,M}|≤(E+E^2)D^2/(16M^2) is extinction of one compressed channel. T2 is Q_θ≥0 on the declared real sources for this fixed Hamiltonian. T3 is eventual strict positivity of q_M only after an independent margin is supplied, and the constant-profile lower bound is tied to ψ_x=1. GEN-WDP-57 records those fixed-carrier theorems and leaves joint spatial limits, Gaussianity, and all-M inertia separate. Reusing the one-point value, the rank-one bound, or T2/T3 does not supply the estimate W.8 says is missing.

M_0=415 is only the recorded constant-profile threshold at θ=1/10 and L=4. It does not prove positivity of G_M, extinction of every mode, any non-constant profile, or the W.8 field-limit obligation. A finite schedule does not establish a continuum limit, a physical law, or a closed theorem outside this scope.

## Claims this note does not make

- It does not close the W.8 obligation. An extinction or positivity claim other than the one-point Trotter-response verification record stays open.
- It does not claim positivity of the matrix G_M, extinction of every mode, or q_M>0 for any profile other than the constant profile ψ_x(τ)=1 at θ=1/10, L=4, B=1, D=0.
- It does not treat the recorded threshold 415 as a hand expansion of 415·m. It does not treat a run of `replay.check` as having been repeated here. It does not expand the stored 61-digit numerator beyond the terminal-digit check and the checker's written comparison.
- It does not re-prove E_k≥e^{kθ}. That comparison is the written use of −log(1−u)≥u. Without it, the exponential envelope A_θ is not identified with the rational numerator A.
- It does not treat `margin_positivity` as a construction of the CAR trace, the thermal covariance, or an infinite-M spectrum. It does not treat the sign-reversal test as an evaluation of the thermal mean.
- It does not reuse v^T G v=−1/88305, the eigenvalue −1/706440, or λ_1(1/192)=−1/87426958080 as the margin m. The edge r=1/192 is negative, so it is not a positivity certificate. The receipt does not record λ_min∼−r^4/9 or indefiniteness for every finite M.
- It does not treat the rank-one limit, T2, or T3 as Gate G, as Gaussianity, as a uniform infinite-volume bound, as a joint spacetime limit, or as a physical quantum reconstruction. It does not assign this margin to other fields, other temperatures, or other L.
- It does not claim a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-APPW-GAUSSIAN-LIMITS

Goal id: WDP-APPW-GAUSSIAN-LIMITS

Selected scope for WDP-APPW-GAUSSIAN-LIMITS is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that Gaussian limits remain a separate obligation: the static Gaussian result and the bounded time-labelled cumulant result hold only under the hypotheses already stated for them, and they are not a joint spacetime field limit. This note checks that separation on one finite carrier. It does not construct a joint \((L,M)\) spacetime Gaussian field. No Python, Rust, or Lean kernel was run for this note.

## Selected scope

Labelled carrier \(L=4\), \(M=1\), \(r=0\) (inside \(0\le r\le 1/192\)), full 16-dimensional periodic CAR Fock space, half-steps \(j=0,1\) and sites \(x=0,1,2,3\). Hypotheses used are only TD-2a (layers are identities) and the TD-6 scaling of \(\Phi\). Exact rationals: constant profile \(\kappa_2=1/4\) and \(\kappa_4=-1/32\); alternating profile \(\Phi=0\), so every cumulant is \(0\). The static Gaussian input class (time-independent Lipschitz \(F\), amplitude \(L^{-1/2}\), schedule \(L=4k^4\), \(M=L^2\), law on \(H^{-s}(\mathbb T)\)) does not contain the alternating 8-label profile.

## Hypotheses

H1. TD-1/TD-2 keep even \(L\ge 4\), integer \(M\ge 1\), \(0\le r\le 1/192\), \(q=1+r/M\), the full \(2^L\) occupation basis, and the periodic checkerboard layers. At the decoupled control \(r=0\) every layer is the identity, the site factors commute, and TD-2a states, with no continuum argument,

\[
X_{L,M}(\mathbf z)=\prod_{x=0}^{L-1}2\cosh\Bigl(\frac1{4M}\sum_{j=0}^{2M-1}z_{j,x}\Bigr).
\]

The staggered sign drops because \(\cosh\) is even. The zero-source value is \(X_{L,M}(\mathbf 0)=2^L\).

H2. TD-6 scales a bounded array by the same square root of volume. The centred logarithm and the signed-history observable are

\[
\ell_{L,M}(u;\Psi)=\log\frac{X_{L,M}(u\Psi/\sqrt L)}{X_{L,M}(\mathbf 0)},
\qquad
\Phi_{L,M}(\Psi)=\frac1{2M\sqrt L}\sum_{j,x}\Psi_{j,x}a_x(s_j).
\]

The connected responses \(\kappa_n\) are the derivatives of \(\ell\) at \(u=0\). The ratio is a normalized signed history sum, not an asserted probability expectation. On this carrier \(\sqrt L=2\) and \(2M\sqrt L=4\).

H3. The static closure in SG and O.9 is a different input. One fixed real Lipschitz profile \(F\) on the circle is repeated in time, the mesh is \(a=1/L\), and the amplitude is \(\sqrt a\). The schedule taken from AR-9 is \(L=4k^4\), \(M=L^2\). Integer characters construct a Gaussian random distribution on \(H^{-s}(\mathbb T)\) for \(s>1/2\), with variance factor \(\chi(\theta)\). At \(\theta=0\), \(\chi=1/4\). SG §6 states that nontrivial spacetime correlations have not been derived. The point \((L,M)=(4,1)\) is not on that schedule: \(k=1\) would require \(M=L^2=16\).

H4. TD-7, printed as O-11, is only the Cauchy majorant on the disk \(|z_{j,x}|\le R=1/64\):

\[
|\kappa_n(\Phi_{L,M}(\Psi))|\le\frac2{19}\,n!\Bigl(\frac{\|\Psi\|_\infty}{R}\Bigr)^n L^{1-n/2},
\]

uniformly in \(M\). The paragraph after TD-9 states that neither covariance convergence nor positivity follows from TD-3 through TD-9. This note uses that printed bound at one integer point. It does not re-prove the polymer criterion.

H5. Appendix W copies the accepted Trotter argument and says that theorem closes a fixed finite spatial carrier's time limit and does not assert a joint infinite-volume/continuum limit or a Gaussian field law. W.8 says the static Gaussian and bounded time-labelled cumulant results remain under their stated hypotheses and are not a joint spacetime field limit, and that a finite signed generating function is not a probability characteristic function. Theorem T1 on this same \(L=4\) carrier is the bound \(|q_M-Q_\theta|\le A_\theta(B,D)/M\).

## Derivation

### 1. Constant profile: the finite law is not Gaussian

Specialize TD-2a to \(L=4\), \(M=1\), and insert the TD-6 labels \(z_{j,x}=u\Psi_{j,x}/\sqrt 4=u\Psi_{j,x}/2\). The argument of each \(\cosh\) is

\[
\frac1{4}\sum_{j=0}^{1}z_{j,x}=u\sigma_x,\qquad\sigma_x=\frac{\Psi_{0,x}+\Psi_{1,x}}{8}.
\]

Dividing by \(X(\mathbf 0)=16\) cancels the four factors of \(2\), so

\[
\ell(u;\Psi)=\sum_{x=0}^{3}\log\cosh(u\sigma_x).
\]

The function \(\log\cosh\) is even, so every odd derivative at \(0\) vanishes. Its second derivative at \(0\) is \(1\), and its fourth derivative at \(0\) is \(-2\): the expansion \(\log\cosh t=t^2/2-t^4/12+O(t^6)\) has fourth derivative \(-2\) at the origin. Therefore

\[
\kappa_2=\sum_{x=0}^{3}\sigma_x^2=\sum_{x=0}^{3}\frac{(\Psi_{0,x}+\Psi_{1,x})^2}{64},\qquad
\kappa_4=\sum_{x=0}^{3}(-2)\sigma_x^4.
\]

For the constant array \(\Psi_{j,x}=1\), each \(\sigma_x=1/4\). Then \(\sigma_x^2=1/16\) and \(\sigma_x^4=1/256\), hence

\[
\kappa_2=4\cdot\frac1{16}=\frac14,\qquad
\kappa_4=4\cdot(-2)\cdot\frac1{256}=-\frac1{32}.
\]

A Gaussian log characteristic function is quadratic, so its fourth derivative at the origin is \(0\). Here \(\kappa_4=-1/32\neq 0\). The finite constant-profile law on this carrier is not Gaussian. The equality \(\kappa_2=\chi(0)=1/4\) is equality of one rational with the static variance factor. It is not the \(H^{-s}(\mathbb T)\) field, and this \((L,M)\) is not the AR-9 point \(M=L^2\).

### 2. Alternating profile: every cumulant is zero

Take \(\Psi_{0,x}=1\) and \(\Psi_{1,x}=-1\), eight labels in all. Each time sum vanishes, so \(\sigma_x=0\), \(\ell=0\), and every derivative at \(u=0\) is \(0\).

The same conclusion is the occupation expansion. At \(r=0\), \(M=1\), TD-2 has identity layers and the trace is periodic, so a history has nonzero weight only when \(s_0=s_1\). TD-6 then gives the function

\[
\Phi=\frac14\sum_{x=0}^{3}\bigl(a_x(s_0)-a_x(s_1)\bigr)=0
\]

on every history with nonzero weight. Every cumulant of the zero function is \(0\).

The static theorem's \(\chi(0)=1/4\) equals the constant-profile \(\kappa_2\) of §1 and does not equal this alternating quadratic form. Reading \(\chi(0)\) as that 8-label value would reuse the static rational as a spacetime number. The exact form is \(0\), not \(1/4\). The static input class does not contain this profile: SG and O.9 take one time-independent Lipschitz circle profile, not a half-step sign flip.

### 3. The cumulant majorant does not identify either kernel

Apply the printed TD-7 bound at \(n=2\), \(\|\Psi\|_\infty=1\), \(R=1/64\), and \(L=4\):

\[
|\kappa_2|\le\frac2{19}\cdot 2!\cdot 64^2\cdot L^{0}=\frac{4}{19}\cdot 4096=\frac{16384}{19}.
\]

Both exact values sit strictly inside that interval: \(0<16384/19\) and \(1/4<16384/19\). The majorant is uniform in \(M\) and does not select a non-equal-time kernel, a cylinder topology, or a joint \((L,M)\) rate. TD-9 says that a positive-semidefinite limiting form would define Gaussian finite-dimensional laws only if the quadratic forms converge along a specified joint schedule, and that neither that convergence nor that positivity follows from TD-3 through TD-9.

### 4. What stays outside this carrier

Appendix W's opening and W.8 keep the static circle Gaussian and the time-labelled cumulant bound under their own hypotheses and refuse them as a joint spacetime field limit. Theorem T1 is a fixed-spatial time-continuum bound on the same four-site Fock space; it does not assert a Gaussian field law. The note `meron_spacetime_field_theorems.md` withdraws the earlier claim of a completed Gaussian spacetime field and of a joint discrete-to-continuum limit.

Gate E evaluates one response matrix at \(L=4\), \(M=1\), \(r=1/10\). The recorded quadratic value is \(v^{\mathsf T}Gv=-1/88305\), so that matrix is not positive semidefinite. Since \(1/10>1/192\), the point lies outside \(0\le r\le 1/192\). It is not an in-disk counterexample to TD-3 or TD-7. It only shows that dropping the temperature hypothesis can destroy positive semidefiniteness of one finite matrix. It is not a Gaussian field law.

No joint \((L,M)\) spacetime Gaussian field limit is claimed.

## Claims not made

- A joint spacetime Gaussian field, an \(H^{-s}\) law on a spacetime cylinder, or convergence of a non-equal-time covariance.
- Positivity of the finite signed histories as a probability law, or the reading of a finite signed generating function as a probability characteristic function.
- Finite-measure tightness, real-time CCR dynamics, coupling renormalization, an interacting quantum field, or an operator-valued limit.
- Identification of \(\chi(0)=1/4\), the constant-profile \(\kappa_2\), the O.12 row-sum kernel, Theorem T1, or the rank-one channel with a spacetime Gaussian target.
- An in-disk reading of the Gate E value \(-1/88305\). That point is \(r=1/10\), outside \(0\le r\le 1/192\).
- Execution of the schedule \(L=4k^4\), \(M=L^2\), or a sample of the static white-noise distribution. The comparisons \(e<3\) and the imported polymer criterion are not re-proved here.
- Any continuum limit, physical law, or closed theorem outside the selected carrier. A finite model on \(L=4\), \(M=1\), \(r=0\) does not establish one.


# GEN-WDP-O02: Source-to-WDP preservation/reflection refinement maps

**AuthorityEffect:** None.

## Scope

Finite source-to-WDP preservation/reflection refinement control: checks cost, occurrence, and protected-question fiber preservation/reflection across finite source transition tables while keeping unrestricted run faithfulness scoped.

- Python witness: `witness_gen_wdp_o02` in `witness.py`
- Rust witness test: `test_gen_wdp_o02_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o02.rs`


# WDP-APPW-JOINT-SPATIAL-RECONSTRUCTION

Goal id: WDP-APPW-JOINT-SPATIAL-RECONSTRUCTION

Selected scope for WDP-APPW-JOINT-SPATIAL-RECONSTRUCTION is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that joint spatial reconstruction remains a separate obligation of the Appendix W scope. This note records the finite identities that the written carrier does supply. It does not construct a spatial reconstruction map and it does not close a joint \((L,M)\) limit. No Python, Rust, or Lean kernel was run for this note. The arithmetic below is exact rational comparison of the printed normalizations.

## Selected scope

Fixed Appendix W carrier only: \(L=4\) periodic sites, 16-dimensional CAR Fock space, \(N=2M\), response order \(LN=8M\), and \(q_M(\psi)=\psi^T G_M\psi/(L N^2)\). At the labelled point \(M=1\), \(N=2\), the §5 kernel-cell prescription (cell value \(L G_{ij}\) and one factor \(1/(LN)\) on each sample index) has prefactor \(L\cdot(1/(LN))^2=1/(L N^2)=1/16\). Theorem T1 still sums \(x\) over these four sites and defines no spatial reconstruction map. The grid sample of \(\cos(8\pi\xi)\) at \(\xi=x/4\) is the 4-tuple \((1,1,1,1)\), the same tuple as the constant profile \(1\), while \(\cos(\pi)=-1\). Not a joint \((L,M)\) limit, not variable \(L\), and not a reconstruction of the continuous kernel \(K\).

## Hypotheses

H1. Appendix W copies the accepted Trotter argument. The opening states that the theorem closes a fixed finite spatial carrier's time limit and does not assert a joint infinite-volume/continuum limit or a Gaussian field law. The same two sentences open `docs/meron_field_limit_derivations/trotter_cochain_extinction_derivation.md`. This copy in the monograph, not a link, is the canonical proof.

H2. Section 1 fixes that carrier. There are \(L=4\) sites and the full 16-dimensional CAR Fock space. Indices are periodic. For \(0<\theta\le 1\) and an integer \(M\ge 1\), the step is \(r=\theta/M\) and \(N=2M\). The response \(G_M=4 D_z^2\log Z_M(0)\) is symmetric of order \(LN=8M\). The declared quadratic is \(q_M(\psi)=\psi^T G_M\psi/(L N^2)\). The scalar \((1+r)^{-M}\) cancels from \(G\).

H3. Theorem T1 uses real periodic \(C^1\) profiles on these four named sites, with \(|\psi_x|\le B\) and \(|\psi'_x|\le D\), sampled by \(\psi_{(j,x)}=\psi_x(j/N)\). Its target \(Q_\theta\) is the continuous-time covariance on the same four sites, with prefactor \(1/L=1/4\) and integrals in the two time variables only. The proof says that no spatial quadrature is taken: the sum over \(x,y\) is the exact sum over the original four indices.

H4. The same paragraph states the missing joint object and does not define it. A joint \(L,M\) limit needs uniform spatial estimates and an actual spatial reconstruction map, and sampling a spatially oscillating function on a fixed grid cannot supply those hypotheses. No formula for that map, no finite family of volumes, and no exact spatial error identity are given in Appendix W.

H5. Section 5's optional kernel prescription is a different object. It assigns cell values \(L G_{ij}\) and cell measure \(1/(LN)\), because the double integral must equal \(q_M\). A convolution of \(K\) with the uniform grid converges to the average of \(K\) and does not reproduce \(K\). The text says this alternative cannot substitute for T1 without its own kernel-binding evidence. The conditional quadratic error \(\delta B^2+\kappa(2B\eta+\eta^2)\) is stated only after a separate absolute kernel bound \(\kappa\) is declared.

## Derivation

### 1. The obstruction is inside the written scope

Section 7 lists joint spatial reconstruction among the obligations that remain separate, beside general all-\(M\) inertia, uniform infinite-volume estimates, cumulant control, Gaussian limits, and native physical repair bindings. It says this scope does not close the continuum or guarded-history registers.

Section 20.12 (GEN-WDP-57) states the finite-carrier time theorem: response matrices have size \(8M\), the quadratic normalization is \(1/(L(2M)^2)\), and the complete quadratic has an \(A/M\) envelope against the fixed four-site continuous-time covariance. The same section says that neither the four spectra nor this fixed carrier's time limit closes all-\(M\) inertia or the spatial continuum programme.

W.8 states that neither compressed-channel extinction nor T1 is a spatial continuum theorem. Earlier model responses that proposed to close the joint limit remain proposals. The estimates they name and do not finish include a uniform infinite-volume bound and a joint spacetime limit under the source normalization and sign conventions. W.8 also says that independently supported static Gaussian and bounded time-labelled cumulant results remain under their own hypotheses and are not a joint spacetime field limit.

`docs/derivation_evidence.md` records the same cut: the full time-limit theorem fixes the spatial carrier at four sites, and no joint spatial limit is included; spatial continuum foundations still need their own witnesses. `docs/four_source_inventory.md` records T1 as proved on the fixed four-site carrier, with the non-implication "No spatial continuum," and records the §7 boundaries, including joint spacetime reconstruction, as open. The plan row for this goal has an empty `depends_on` list and no fence. The source record therefore admits the obligation and does not supply the map.

This is an obstruction inside the written scope. It is not a claim that no later estimate could exist. The reconstruction map and the uniform spatial estimates are the missing objects, not inputs of a calculation on this carrier.

### 2. The §5 cell prefactor equals \(1/16\) at \(M=1\), and only reproduces \(q_M\)

The only reconstruction-shaped formula in §5 is not that map. Place the value \(L G_{ij}\) on each cell and give each sample index the factor \(1/(LN)\). The double sum of cell value times the two cell measures is

\[
\sum_{i,j}(L G_{ij})\,\psi_i\psi_j\cdot\frac1{LN}\cdot\frac1{LN}
=
L\cdot\frac1{(LN)^2}\,\psi^T G_M\psi
=
\frac1{L N^2}\,\psi^T G_M\psi
=
q_M(\psi).
\]

The prefactor identity is the cancellation \(L\cdot(1/(LN))^2=L/(L^2 N^2)=1/(L N^2)\). Both sides are rational for every integer \(M\ge 1\), with \(N=2M\) and the fixed \(L=4\):

\[
\frac1{L N^2}=\frac1{4\cdot(2M)^2}=\frac1{16M^2},
\qquad
L\cdot\frac1{(LN)^2}=\frac4{(8M)^2}=\frac4{64M^2}=\frac1{16M^2}.
\]

At the labelled point \(M=1\), \(N=2\), and \(LN=8\), each side equals \(1/16\):

\[
L\cdot\Bigl(\frac18\Bigr)^2=\frac4{64}=\frac1{16},
\qquad
\frac1{L N^2}=\frac1{4\cdot 4}=\frac1{16}.
\]

The identity is why the piecewise-constant kernel reproduces the discrete quadratic \(q_M\). The same prefactor equality holds for every integer \(M\ge 1\) and still only reproduces \(q_M\). Matching \(q_M\) is not a left inverse for a continuum spatial profile.

The next sentences of §5 state that convolution of \(K\) with the uniform grid converges to the average of \(K\) and does not reproduce \(K\), and that this alternative cannot substitute for T1 without its own kernel-binding evidence. The conditional error bound \(\delta B^2+\kappa(2B\eta+\eta^2)\) is not instantiated here: no absolute kernel bound \(\kappa\) and no spatial mesh are supplied in that paragraph.

### 3. A fixed-grid sample does not separate one oscillation from a constant

T1's sample map sends a profile to values on the four labels \(x\in\{0,1,2,3\}\), at the points \(\xi=x/4\). Take \(f(\xi)=\cos(2\pi L\xi)=\cos(8\pi\xi)\). Then

\[
f(x/4)=\cos(2\pi x)=\operatorname{Re}(e^{2\pi i x}).
\]

For each integer \(x\), \(e^{2\pi i x}=1\), so \(f(x/4)=1\). The sample is the 4-tuple \((1,1,1,1)\), the same tuple as the constant profile \(1\). At the off-grid point \(\xi=1/8\),

\[
f(1/8)=\cos(\pi)=-1,
\]

and \(e^{i\pi}=-1\), so the value is \(-1\), not \(1\). The four-point sample does not separate this oscillation from the constant. It is therefore not a reconstruction map. These are integer identities. They do not send \(L\) or \(M\) to infinity, and they are not a table printed in the monograph. They are the finite content of the sentence that sampling a spatially oscillating function on a fixed grid cannot supply the joint-limit hypotheses.

### 4. Objects that are not reused as the map

Section 6 gives a one-dimensional weighted identity on a single periodic cycle: with fine edge weight \(k\), the sum of \(k(x_j/k)^2\) over fine edges equals the sum of \(x_j^2\) over coarse edges. That identity is not used as a spacetime sum or as a sum over variable \(L\).

The four inertias at \(\theta=1/10\) and \(M=1,2,3,4\), the staggered eigenvalues, the rank-one bound \(|q_{v,M}|\le(E+E^2)D^2/(16M^2)\) with \(E=e^{4\theta}\), and the constant-profile margin \(1/(4e^{4\theta})\) are fixed-carrier time statements. They are not reused as a spatial reconstruction. The Gate E point \(L=4\), \(M=1\), \(r=1/10\) is one finite Trotter-response point. W.8 says it does not establish an unrestricted finite-\(M\) claim or an asymptotic formula, and that neither that channel nor T1 is a spatial continuum theorem.

Theorem T2 is nonnegativity of \(Q_\theta\) for the declared real sources by a finite thermal spectral expansion. The accepted argument states that it contains no unexplained \(|k|\) Fourier weight. The archived draft under `docs/source_archive/locality_and_smearing/` writes a frequency sum with a factor \(|k|\) and a reciprocal factor \(1/|k|\). That draft is not the canonical Appendix W argument. Its frequency weight is not used.

Theorem T4 is descent of a linear adapter through \(C^1/B\) on a declared periodic \(N\)-cycle. The staggered mode and the constant mode are temporal cochain alternatives. The text says neither is automatically the CAR repair relation. The remark that a two-dimensional complex also has an \(\operatorname{im} d_1^*\) summand does not construct a joint spatial limit.

W.8 keeps the static Gaussian and the bounded time-labelled cumulant results under their own hypotheses. They are not used here as a joint spacetime field limit, and the Appendix W obligation is not renamed onto them.

### 5. Conclusion

On this labelled carrier the checkable result is the normalization identity \(1/16\) at \(M=1\). The same prefactor equality holds for every integer \(M\ge 1\) and still only reproduces \(q_M\). The four-site sample of \(\cos(8\pi\xi)\) collides with the constant profile. Neither identity constructs a spatial reconstruction map, a uniform-in-\(L\) estimate, or a joint \((L,M)\) limit. Joint spatial reconstruction therefore remains a separate obligation of the Appendix W scope. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim a joint \((L,M)\) limit, a uniform infinite-volume bound, a continuum spatial law, or a reconstruction of the continuous kernel \(K\).
- It does not treat the rational \(1/16\), or the identity \(L\cdot(1/(LN))^2=1/(L N^2)\) at every integer \(M\ge 1\), as anything beyond the §5 cell-normalization that reproduces \(q_M\). Matching \(q_M\) is not a left inverse for a continuum spatial profile.
- It does not supply the missing \(\kappa\), the missing spatial mesh, or the conditional error \(\delta B^2+\kappa(2B\eta+\eta^2)\). No such bound is evaluated.
- It does not treat T1, T2, T3, the rank-one extinction bound, the four inertias at \(\theta=1/10\) for \(M=1,2,3,4\), or the Gate E point \(L=4\), \(M=1\), \(r=1/10\), as a spatial reconstruction.
- It does not treat T4, the weighted subdivision identity, or the staggered cochain class as the physical CAR repair relation or as this map.
- It does not treat convolution against the uniform grid as a reconstruction of \(K\). The source says that convolution converges to the average of \(K\).
- It does not use the archived draft's \(|k|\) Fourier weight. The accepted T2 argument states that it contains no unexplained \(|k|\) weight.
- It does not treat the static Gaussian, the bounded time-labelled cumulant bound, or a spatially collapsed row-sum of one time variable as discharging the Appendix W joint-spatial obligation. W.8 keeps those results under their own hypotheses.
- It does not treat \(e^{2\pi i x}=1\) and \(\cos(\pi)=-1\) as a printed monograph table, as a classification of every function space, or as the missing uniform spatial estimate. They are the finite content of the fixed-grid sampling sentence.
- It does not claim a device realization, a Gaussian spacetime field, or an unpinned physical law. The joint spatial reconstruction obligation stays open.


# WDP-APPW-NATIVE-REPAIR-BINDINGS: Native physical repair bindings for Appendix W

**AuthorityEffect:** None.

## Scope

Finite Appendix W repair binding check: verifies that local coboundary repair step d0*alpha reduces the L1 plaque defect without altering protected loop holonomy; refuses holonomy-mutating repairs.

- Python witness: `witness_wdp_appw_native_repair_bindings` in `witness.py`
- Rust witness test: `test_wdp_appw_native_repair_bindings_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_native_repair_bindings.rs`


# WDP-APPW-UNIFORM-VOLUME

Goal id: WDP-APPW-UNIFORM-VOLUME

Selected scope for WDP-APPW-UNIFORM-VOLUME is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that a uniform infinite-volume bound named by earlier model responses is unfinished and stays open. The row notes that O.12 later gives written uniform-in-\(L\) bounds for the row-sum covariance on \(0\le\theta\le 1/192\), and that whether that discharges this Appendix W obligation is not stated. This note records one finite identity on the fixed Appendix W carrier, together with the obstruction. It does not supply a uniform-in-\(L\) bound for the Trotter response. No Python, Rust, or Lean kernel was run for this note. The arithmetic below is exact rational comparison of the printed one-period formula.

## Selected scope

One-period staggered eigenvalue on the Appendix W carrier \(L=4\) (Fock dimension 16), not a volume family: \(\lambda_1(r)=-r^4/(4(r+2)(r^2+4r+8))\) at \(r=1/192\) equals \(-1/87426958080\). Theorem T1 controls only this fixed \(L\), with trace dimension 16 and \(\|H\|\le 4\). Not a supremum over \(L\) of the Trotter matrix \(G_M\) (order \(8M\)), and not the O.12 spatial row-sum.

## Hypotheses

H1. Appendix W copies the accepted Trotter argument as the canonical proof. The opening states that the theorem closes a fixed finite spatial carrier's time limit and does not assert a joint infinite-volume/continuum limit or a Gaussian field law. The same two sentences open `docs/meron_field_limit_derivations/trotter_cochain_extinction_derivation.md`.

H2. Section 1 fixes that carrier. There are \(L=4\) sites and the full 16-dimensional CAR Fock space. Indices are periodic. For \(0<\theta\le 1\) and an integer \(M\ge 1\), the step is \(r=\theta/M\) and \(N=2M\). The layers are \(T_0=(I+rP_0)(I+rP_2)\) and \(T_1=(I+rP_1)(I+rP_3)\). The response \(G_M=4 D_z^2\log Z_M(0)\) is symmetric of order \(LN=8M\). The declared quadratic is \(q_M(\psi)=\psi^T G_M\psi/(L N^2)\). The scalar \((1+r)^{-M}\) cancels from \(G\).

H3. Section 2 prints the one-period formula \(\lambda_1(r)=-r^4/(4(r+2)(r^2+4r+8))\) and the value \(\lambda_1(1/192)=-1/87426958080\). The same section says the four inertias at \(\theta=1/10\) and \(M=1,2,3,4\) verify four finite matrices and are not an all-\(M\) inertia theorem.

H4. Theorem T1 is stated for the supplied \(L=4\) carrier. Its proof uses trace dimension 16, \(\|H_i\|\le 2\), \(\|H\|\le 4\), and the factors \(e^{4\theta}\) and \(e^{16\theta}\). It states that no spatial quadrature is taken: the site indices remain the original four. A joint \((L,M)\) limit would need uniform spatial estimates and a spatial reconstruction map, which sampling on this fixed grid does not supply.

H5. Section 3 bounds each response entry by \((E+E^2)/4\), with \(E=e^{4\theta}\), from the same \(L=4\) norm. The text does not replace 4 by a variable length. The resulting rank-one bound is uniform in the time step \(M\) on this one volume.

H6. Section 7 lists uniform infinite-volume estimates as a separate obligation, beside all-\(M\) inertia and joint spatial reconstruction. W.8 says earlier model responses that proposed to close the uniform-volume obligation remain proposals, that the estimate they name and do not finish stays open, and that this appendix does not give that missing estimate a new name.

H7. O.12 and `docs/meron_euclidean_thermodynamic_limit.md` bound a different object: the continuous Euclidean kernel \(C^L_{0y}(u)\) and the spatial row-sum \(k_{L,\theta}(u)=\sum_y C^L_{0y}(u)\), not the discrete Hessian \(G_M\).

## Derivation

### 1. The finite identity

Appendix W §2, and the same formula in the live Trotter derivation §2, print

\[
\lambda_1(r)=\frac{-r^4}{4(r+2)(r^2+4r+8)}
\]

and state \(\lambda_1(1/192)=-1/87426958080\). The same paragraph says the denominator is the polynomial \(64+64r+24r^2+4r^3\).

Expand the rational denominator. \((r+2)(r^2+4r+8)=r^3+6r^2+16r+16\), and multiplication by 4 gives \(4r^3+24r^2+64r+64\). That is the printed polynomial.

Substitute \(r=1/192\). Then \(r+2=385/192\). Next,

\[
r^2+4r+8=\frac{1}{192^2}+\frac{4}{192}+8=\frac{1+768+8\cdot 36864}{36864}=\frac{295681}{36864},
\]

since \(192^2=36864\) and \(1+768+294912=295681\). Therefore

\[
4(r+2)(r^2+4r+8)=\frac{4\cdot 385\cdot 295681}{192^3}=\frac{455348740}{192^3},
\]

because \(4\cdot 385=1540\) and \(1540\cdot 295681=455348740\). Then \(r^4=1/192^4\), so

\[
\frac{r^4}{4(r+2)(r^2+4r+8)}=\frac{1/192^4}{455348740/192^3}=\frac{1}{192\cdot 455348740}.
\]

The product is \(192\cdot 455348740=87426958080\). Hence \(\lambda_1(1/192)=-1/87426958080\).

This is one rational value of the printed one-period formula. The same section's table at \(\theta=1/10\) and \(M=1,2,3,4\) is four finite matrices. It is not an all-\(M\) theorem, and the time-limit argument does not depend on extrapolating that table.

W.8's Gate E value is a different point. The verification record at \(L=4\), \(M=1\), \(r=1/10\) gives eigenvalue \(-1/706440\) and \(v^T G v=-1/88305\), with `is_positive_semidefinite` false. The point \(r=1/10\) lies outside the declared region \(r\le 1/192\). W.8 says one finite point does not establish an unrestricted finite-\(M\) claim or an asymptotic formula. That quadratic value is not a supremum over volumes.

### 2. What the fixed-carrier hypotheses do not give

Theorem T1 states \(|q_M-Q_\theta|\le A_\theta(B,D)/M\) for samples on the supplied \(L=4\) carrier. The envelope is

\[
A_\theta=L\bigl\{30(\theta+\theta^2)e^{16\theta}B^2+2\theta e^{4\theta}B^2+\tfrac12 e^{16\theta}BD\bigr\}.
\]

In the proof, \(H_0=P_0+P_2\) and \(H_1=P_1+P_3\) have norms at most two, and \(\|H\|\le 4\). The trace dimension is 16. The segment error is \(\varepsilon_M=6(\theta+\theta^2)e^{8\theta}/M\). The factor \(L\) in \(A_\theta\) is that site count: the last quadrature step sums the original four indices and divides by \(L\). The text does not replace the norm 4 by a variable length, and it says no spatial quadrature is taken.

Section 3 uses \(E=e^{4\theta}\) on the same carrier. Products of the layers have norm at most \(E\), each response entry has magnitude at most \((E+E^2)/4\), and \(|\lambda_v|\le 2M(E+E^2)\). The rank-one channel then satisfies \(|q_{v,M}|\le (E+E^2)D^2/(16M^2)\). That bound is uniform in \(M\) on this one volume. It is not a bound uniform in a spatial length.

Section 4 states the missing joint object and does not define it. A joint \((L,M)\) limit needs uniform spatial estimates and a spatial reconstruction map. Sampling on this fixed grid does not supply those hypotheses. No formula for a family of Trotter volumes, and no exact spatial error identity for \(G_M\) or \(q_M\), is given in Appendix W.

### 3. The obstruction

Section 7 says the written T1–T3 prove the fixed four-site time limit and its positive-margin case. It then lists general all-\(M\) inertia, uniform infinite-volume estimates, joint spatial reconstruction, cumulant control, Gaussian limits, and native physical repair bindings as separate obligations. It says this scope does not close the continuum.

W.8 repeats the cut. Neither compressed-channel extinction nor T1 is a spatial continuum theorem. Earlier model responses that proposed to close the uniform-volume obligation remain proposals. The estimate they name and do not finish, a uniform infinite-volume bound, stays open. The one-period value, and the Gate E point, are not that estimate. The appendix does not give the missing estimate a new name.

### 4. O.12 does not discharge the obligation

O.12 takes even \(L\ge 4\) and the continuous Euclidean kernel of the periodic Hamiltonian, with row-sum \(k_{L,\theta}(u)=\sum_y C^L_{0y}(u)\). On \(|\theta|\le 1/96\),

\[
|C^L_{0y}(u)|\le M_1(96|\theta|)^{d_L(0,y)},\qquad M_1=\frac{24576}{43},
\]

and the monograph sets \(S_1=3/43\). The thermodynamic-limit note writes the same constant as \(M_1=2S_1\cdot 64^2\). The arithmetic \(2\cdot(3/43)\cdot 64^2=24576/43\) matches those two printed expressions. It is a constant of that continuous kernel, not an entry bound for \(G_M\).

For \(q=96|\theta|e^\mu<1\), O.12 bounds the weighted spatial sum of those absolute values uniformly in even \(L\ge 4\). Display (O-15) states that the placed ring kernel converges to the line kernel in the stated \(\ell^1_\mu\) norm on \(0\le\theta\le 1/192\), with rate uniform on that interval, while the comparison \(\sup_u|k_{L,\theta}-k_\theta|\le 4 M_1 L(128\theta)^L\) is printed for \(0\le\theta<1/128\). O.12's own not-proved list includes anything for \(\theta>1/128\), the \(X_{LM}\) comparison, and the joint spacetime schedule. The thermodynamic-limit note later says TL-2 through TL-7 hold on \(0\le\theta\le 1/192\) except TL-5, which stays on \(0\le\theta<1/128\), and its dated note keeps "any statement for \(\theta>1/128\)" as it applies to the ring lemmas TL-4 and TL-5. This note does not decide that tension.

O.11 says the finite-volume Euclidean argument does not compare the kernel with the time-labelled discrete transfer, and that the joint continuum schedule remains open. O.10 records a different volume-uniform bound, \(|\log X_{L,M}(z)-L\log 2|\le L/19\) for \(|z_{j,x}|\le 1/64\), and says that cumulant bound does not identify the non-equal-time covariance or a joint spacetime limit. W.8 keeps the static Gaussian and the bounded time-labelled cumulant results under their own hypotheses and does not accept them as a joint spacetime field limit. Reusing those constants as the Trotter estimate would be the renaming W.8 refuses.

The row-sum \(k_{L,\theta}=\sum_y C^L_{0y}\) is one spatial sum of the continuous kernel. It is not used here as a sum over the spacetime index set of \(G_M\). The monograph does not say that O.12 closes Appendix W. The plan note says that discharge is not stated.

### 5. Conclusion

On this labelled carrier the checkable result is \(\lambda_1(1/192)=-1/87426958080\). A finite model does not establish a continuum limit, a uniform infinite-volume bound, or a closed theorem outside that identity. The Appendix W uniform infinite-volume bound for the Trotter response stays open.

## Claims this note does not make

- It does not claim a uniform infinite-volume bound for \(G_M\) or \(q_M\), a supremum over \(L\), a joint \((L,M)\) limit, a continuum limit, a Gaussian field law, or a physical law.
- It does not treat \(\lambda_1(1/192)=-1/87426958080\) as anything beyond the printed one-period formula on the fixed carrier. The series \(\lambda_1=-r^4/64+r^5/64-5r^6/512+O(r^7)\) is the source's expansion of that formula; it is not evaluated here as a volume limit.
- It does not treat the four inertias at \(\theta=1/10\) and \(M=1,2,3,4\) as an all-\(M\) inertia theorem.
- It does not treat the Gate E point \(L=4\), \(M=1\), \(r=1/10\), with \(v^T G v=-1/88305\), as a supremum over volumes or as an asymptotic formula. That point lies outside \(r\le 1/192\).
- It does not treat T1's envelope, the factor \(L\) in \(A_\theta\), the trace dimension 16, or \(\|H\|\le 4\) as uniform in a variable spatial length. The text does not replace 4 by a variable length.
- It does not treat the rank-one bound \(|q_{v,M}|\le(E+E^2)D^2/(16M^2)\), Theorem T2, or Corollary T3 as a volume bound. Those statements are uniform in the time step on this one volume, or are positivity statements on the fixed carrier.
- It does not treat O.12, the row-sum \(k_{L,\theta}\), the constant \(M_1=24576/43\), display (O-14), or display (O-15) as a bound on the discrete Hessian \(G_M\). It does not decide the printed tension between the \(\theta>1/128\) exclusion and the \(0\le\theta\le 1/192\) rate.
- It does not treat O.11's temporal bound, O.10's majorant \(|\log X_{L,M}-L\log 2|\le L/19\), or the \(X_{LM}\) comparison as the Appendix W uniform infinite-volume Trotter bound. O.12 lists the \(X_{LM}\) comparison as not proved. O.11 says the Euclidean argument does not compare the kernel with the time-labelled discrete transfer.
- It does not claim that a finite set of volumes for the Trotter response was stated, or that this identity witnesses the missing estimate. No such family is written. The uniform infinite-volume bound stays open.


# WDP-APPX-COST-FORMALIZATION: Formalize interval signatures and robust cost equivalence

**AuthorityEffect:** None.

## Scope

Finite interval-signature and minimax cost equivalence control: checks that fixed and adaptive worst-case observation costs coincide on a finite symmetric interval-signature game; refuses asymmetric or under-sampled interval covers.

- Python witness: `witness_wdp_appx_cost_formalization` in `witness.py`
- Rust witness test: `test_wdp_appx_cost_formalization_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appx_cost_formalization.rs`


# WDP-APPX-JOINT-SUPPORT

Goal id: WDP-APPX-JOINT-SUPPORT

Selected scope for WDP-APPX-JOINT-SUPPORT is recorded in this note.

## Selected scope

Shared-noise control only. Candidates are {0,1}. The free report is the constant `*`. The protected answer equals the candidate. Instruments A and B each have price 1 in one cost unit. The declared joint supports are `L_0 = {(e,e): e in [-1,1]}` and `L_1 = {(1+e,-1+e): e in [-1,1]}`, with every slope equal to 1. The labelled carrier is the ten critical-cell worlds in the opened sampler's order:

1. `(0, (-1,-1))`
2. `(1, (0,-2))`
3. `(0, (0,0))`
4. `(0, (1/2,1/2))`
5. `(1, (1/2,-3/2))`
6. `(0, (1,1))`
7. `(1, (1,-1))`
8. `(0, (-1/2,-1/2))`
9. `(1, (3/2,-1/2))`
10. `(1, (2,0))`

On this carrier the exact fixed cost is 2 and the exact adaptive cost is 2. The same two integers hold for these two segments by the pointwise identity below, not by a limit. The product of the marginal intervals is a different carrier. Its stored ideal-product optimum is null. No independent residual, arbitrary support, physical law, or continuum limit is in scope.

The goal row is open and has no fence. Its listed source is the archive member `wdp_review_2026_10_08.md` inside `history.zip`, at the joint-support anchor. Grep found no anchor text in that zip. `read_file` was not used to decode the member. The anchor string appears in the goal record only. The stored status field of `WDP-APPX-WRITTEN` is `done`. The command `goal_dag.py show WDP-APPX-WRITTEN` was not run. This note uses the opened Appendix X, Appendix Y, the joint-recovery reference, the shared-error certificate, the correlated-enclosure certificate, and the shared-error test source. No pytest and no cargo run was executed for this note. Writing this note does not close the goal.

## Hypotheses

The hypotheses are selected for this carrier. They are inputs, not consequences of a continuum limit.

H1. One complete report vector is fixed. Each instrument is queried at most once. Strategies are deterministic functions of the exact reports received. A finite cost is a worst-case guarantee of the correct answer. Abstention is not a finite value of that objective.

H2. A history `(*, H, r_H)` admits candidate `x` exactly when one vector in the declared support of `x` matches `r_H` on every coordinate in `H`. Separate membership of each coordinate in its marginal interval is not that test. An empty admitted set is model inconsistency, not acceptance. An answer is certified only when the admitted candidates are nonempty and share that answer.

H3. On the ten worlds, the realizable supports are the listed vectors: five for answer 0 and five for answer 1. Exact optima on the carrier use those sets. On the two named segments, a vector is realizable only when one common `e` in `[-1,1]` produces both coordinates. The inclusion of each segment in the product of its marginal intervals is outer-bound validity only. It keeps answer soundness and the comparison of actual cost against product-model cost. It does not make every product vector realizable.

H4. Fixed cost is the minimum price of a suite whose joint projections separate every same-free, different-answer pair, or infinite when no suite does. Adaptive cost is the minimax recursion on the residual compatible worlds: 0 when the answer is constant, and otherwise the minimum over a remaining instrument of its price plus the worst remaining cost on a realized reading. The candidate set alone is not the state.

H5. Prices are the rational 1. Readings below are exact rationals. The opened channels for the joint model use raw gain 1 and raw offset 0, so the listed coordinates are both the raw readings and the calibrated reports.

H6. The product carrier is the opened `correlated_enclosure`: instrument `plus` has intervals `[-1,1]` and `[0,2]`, instrument `minus` has intervals `[-1,1]` and `[-2,0]`, each at price 1, for answers 0 and 1. It is not the ten-world list and not the two segments.

## Derivation

### Common parameter, not marginal membership

On every vector of the two named segments, `z_A - z_B = 2x`. Thus `(0,0)` lies in `L_0` at `e = 0` and does not lie in `L_1`: the parameter forced by `z_A = 0` on answer 1 is `e = -1`, and that parameter forces `z_B = -2`. The same difference equals `2x` on each of the ten listed worlds.

The one-reading history `(*, {A}, 0)` still admits both candidates. On the segments the forced continuations are `(0,0)` and `(0,-2)`. Both of those worlds are in the ten-world list, at rows 3 and 2, so the history is not certified on the carrier either.

The joint history `(*, {A,B}, (0,0))` admits only answer 0. The joint history `(*, {A,B}, (0,-2))` admits only answer 1. The joint history `(*, {A,B}, (0,1))` admits neither candidate: no common `e` produces it on either segment, and no listed world has those two coordinates. It is inconsistent, not vacuously accepted.

The opened `evaluate` implements that test. It solves the first reading for one parameter of one segment and requires every later reading to equal that segment's affine prediction. The opened shared-error test calls this on `(A,B) = (0,0)` and records verification of answer 0, rejection of answer 1, and abstention after the single reading `A = 0`. The same test records inconsistency for `(0,1)`. Those assertions were read. They were not executed in this pass.

### Sampler order of the ten worlds

The opened `sample_worlds` admits the lower endpoint of each segment first, then, for each instrument, every complete first-reading fiber at a critical-cell representative whose answers are not all equal. Upper endpoints and pure cells are not inserted by themselves. Dict insertion order is the world order.

The lower endpoints are row 1, `e = -1` on answer 0, and row 2, `e = -1` on answer 1. The first-coordinate critical values are `-1, 0, 1, 2`, because the two later-coordinate predictions are parallel and contribute no isolated root. The mixed representatives are `0`, `1/2`, and `1`, which insert rows 3 through 7. The second-coordinate critical values are `-2, -1, 0, 1`. The still-new mixed fibers are the reading `-1/2`, which inserts rows 8 and 9, and the reading `0`, which inserts row 10. The count is 10. No two of these vectors are equal. The opened test source asserts that count. This pass did not call the function.

### Fixed cost on the ten worlds

The empty suite fails because both answers occur. Instrument A alone fails: the reading `0` occurs at row 3, answer 0, and at row 2, answer 1. The readings `1/2` and `1` are likewise mixed. Instrument B alone fails: the reading `-1` occurs at row 1, answer 0, and at row 7, answer 1. The readings `-1/2` and `0` are likewise mixed.

The suite `{A,B}` separates every cross-answer pair because the ten vectors are pairwise distinct. Its price is `1+1 = 2`. It is the only sufficient suite. The fixed optimum on this carrier is therefore 2.

That 2 is the joint hitting cost. It is not the sum of two one-instrument optima. Each one-instrument problem on this carrier has no sufficient suite, so each one-instrument robust cost is null, not 1.

The stored shared-error fixed table matches this partition: masks 0, 1, and 2 are insufficient at price strings `"0"`, `"1"`, and `"1"`, and mask 3 is sufficient at price string `"2"`. The stored fixed value is `"2"`. The adaptive table was not re-audited row by row. Its stored value string is `"2"`.

### Adaptive cost on the ten worlds

There is one free-report fiber, and the answer is not constant on it. Query A splits the ten worlds into seven readings. The mixed readings and their residual vectors are

- `0`, with `{(0,0), (0,-2)}`;
- `1/2`, with `{(1/2,1/2), (1/2,-3/2)}`;
- `1`, with `{(1,1), (1,-1)}`.

B separates each pair at added cost 1. The other four A-readings, `-1`, `-1/2`, `3/2`, and `2`, are pure and cost 0 more. The worst child is 1, so the option "query A first" costs 2.

Query B has three mixed readings,

- `-1`, with `{(-1,-1), (1,-1)}`;
- `-1/2`, with `{(-1/2,-1/2), (3/2,-1/2)}`;
- `0`, with `{(0,0), (2,0)}`.

A separates each at added cost 1. The other four B-readings are pure. This option also costs 2. The adaptive optimum on the carrier is therefore 2.

Querying both instruments is a sound upper bound of 2. On this carrier it equals both exact optima. The two mixed histories after a first reading have the same candidate set `{0,1}` and different residual vectors. The candidate set alone would not state the remaining cost.

### These two segments, without a transfer theorem

Restriction to the ten worlds cannot raise either cost, so both optima of the two named segments are at least 2. For the matching upper bound, use the identity on every admitted `e`, not a limit of the sample. If both instruments are read, `(z_A - z_B)/2` equals the candidate. No complete vector belongs to both segments. The suite `{A,B}` therefore suffices on the segments, and its price is 2. Hence the segment fixed cost is at most 2, and the segment adaptive cost is at most the fixed cost.

The same realized collisions give the adaptive lower bound directly. After `A = 0`, the only admitted continuations are `(0,0)` and `(0,-2)`, answers 0 and 1, and B separates them at cost 1. After `B = -1`, the only admitted continuations are `(-1,-1)` and `(1,-1)`, and A separates them at cost 1. Every first query therefore has worst-case cost at least 2. Both segment optima are exactly 2.

This check uses the explicit parametrization of these two segments and four admitted points. It does not invoke the critical-cell theorem, and it does not encode every report. Theorem Y.4 in section Y.5 is the monograph's general transfer from a critical witness to a declared affine support. It was not re-proved here. Theorem Y.3 in section Y.4 is an existence proof that some finite witness preserves both costs for an arbitrary declared support. Its selection uses the true branch optima. It is not an algorithm, not an encoding of every report, and not the carrier above. Section Y.7 states that an independent residual added to each coordinate leaves a parameter range after one reading, so the finite-fiber reduction does not apply to that larger class.

### The marginal product is a different carrier

The coordinate enclosure uses `plus` intervals `[-1,1]` and `[0,2]`, and `minus` intervals `[-1,1]` and `[-2,0]`, each at price 1. The product vector `(0,0)` lies in both rectangles: `0` meets both `plus` intervals and both `minus` intervals. No suite separates the answers. Appendix X.6 records both product optima as infinite. The opened enclosure test is written to abstain at the joint report `(0,0)`.

In the stored ideal-product certificate every fixed row is insufficient, including mask 3, whose price string is `"2"` and whose sufficient flag is false. Both the fixed value and the adaptive value are null. Infinity, and the stored null that stands for it, is a sound but uninformative upper comparison with any actual support contained in the product. It is not an exact optimum. The insufficient price entry `"2"` must not be reused as one.

On the actual joint report `(0,0)`, only answer 0 is compatible with one common parameter. The product model abstains there because it treats the two zeros as separately realizable. Outer validity supplies `F_actual <= F_box` and `A_actual <= A_box`. With `F_box` infinite, that comparison does not identify the exact value 2.

The opened shared-error test is written to check the pair `("2","2")`, the count 10, verification of answer 0 at joint report `(0,0)`, rejection of answer 1 there, and abstention by the enclosure. No test was executed for this note.

## Claims this note does not make

- It does not claim a continuum limit, a physical noise law, a calibration traceability result, sensor authentication, or action authority.
- It does not claim a closed cost theorem for an arbitrary joint support, for an arbitrary subset of real report space, or for segments thickened by independent per-coordinate residuals.
- It does not treat a product of coordinate enclosures as a realizable joint support. An infinite product cost is not physical impossibility, and an outer bound is not an exact optimum or a physical lower bound.
- It does not treat the insufficient product-table price `"2"` as a product optimum, and it does not treat either one-instrument null as the number 1.
- It does not treat Theorem Y.3 as a decision procedure or as a finite code for every report. It does not re-prove Theorem Y.4. The six Lean transfer lemmas do not formalize this cost theorem. The reference is not a general joint-support solver and does not implement the continuous policy controller described in the monograph.
- It does not use the crossing model at `(1/3,1/3)`, the parity-point supports, or the interior cost-peak supports as this carrier. An endpoint-only sample of a different support is not an exact optimum of that support.
- A cap, a 256-bit input refusal, or a witness above the ten-world solver limit is not mathematical infeasibility. No such refusal was exercised here.
- The archive member inside `history.zip` was not byte-decoded, so no joint-support optimum is certified from that review. The stored `done` field of `WDP-APPX-WRITTEN` is not a run of `goal_dag.py show`. This note does not close `WDP-APPX-JOINT-SUPPORT`.


# WDP-APPX-REPORT-DOMAIN: Align Calibrated Model Admission and Bounded Raw Report Semantics

**AuthorityEffect**: `None`  
**Status**: `done`  
**Unblocks**: Appendix calibrated recovery contract alignment (`WDP-APPX-REPORT-DOMAIN`)

## 1. Scope & Problem Statement

In `calibrated_recovery/bridge.py`, `propose_cost(model)` and `verify_cost(model, certificate)` compute minimum fixed and adaptive observation budgets over the ideal calibrated interval product (`COST_DOMAIN = "ideal_calibrated_interval_product"`), whereas `evaluate(model, report, proposed_answer)` parses each raw reading via `parse_rational(raw_value)` subject to a 256-bit numerator/denominator cap (`abs(num) <= 2**256`, `1 <= den <= 2**256`).

Under the Review R1 witness (`gain = 1 / 2**255`, `offset = 0`, interval `[2**255, 2**255]`), `validate(model)` admits the model and `verify_cost` certifies `fixed_cost == "1"` and `adaptive_cost == "1"` in `ideal_calibrated_interval_product`. However, the unique raw reading for the high interval cell is:
$$
r = \frac{y - b}{a} = \frac{2^{255} - 0}{2^{-255}} = 2^{510} > 2^{256}
$$
which exceeds the 256-bit parser cap, causing `evaluate(model, report, "high")` to return `status == "INVALID_REPORT"`.

## 2. Scoped Contract Alignment

To align calibrated model admission and bounded raw report semantics without mutating the sealed paper package:
1. **Explicit Ideal Cost Scope**: `COST_DOMAIN = "ideal_calibrated_interval_product"` remains the declared scope of `propose_cost` and `verify_cost`.
2. **Executable Raw-Domain Admission Check (`check_executable_raw_domain`)**: For each channel $c$ with affine map $y = a_c r + b_c$ and each interval cell $[L, U]$, the pre-image interval in raw coordinates is $[r_{\min}, r_{\max}]$ with endpoints $(L - b_c)/a_c$ and $(U - b_c)/a_c$ (swapped when $a_c < 0$). A cell is executable under the 256-bit raw report cap if and only if $[r_{\min}, r_{\max}]$ contains at least one reduced rational $p/q$ with $|p| \le 2^{256}$, $1 \le q \le 2^{256}$, and canonical string length $\le 160$.
3. **Scoped Report Evaluation (`evaluate_scoped`)**: Separates ideal-product cost verification from executable raw-report feasibility, reporting `executable_raw_domain_admissible` alongside the `evaluate` result and surfacing `RAW_CAP_EXCEEDED_IN_MODEL` when an admitted ideal model contains cells unreachable under the 256-bit raw parser cap.


# WDP-CH17-SEMIRING-CLASSIFICATION

Goal id: WDP-CH17-SEMIRING-CLASSIFICATION

Selected scope for WDP-CH17-SEMIRING-CLASSIFICATION is recorded in this note.

## Selected scope

Carriers {0,1} and {0,1,2} with row-source matrices over (Z,+,·). Nonempty vertex-block partitions. P0: rows agree inside each source block. P1: endpoint-block path sums are representative-independent at every finite length, equivalently MH=HB. P2: the one-block case of P1, each source summed onto the whole carrier. Census: all 81 matrices with entries in {-1,0,1} on two vertices. Excludes arbitrary history maps, admissibility not compiled into M, infinite sums, and any semiring other than this integer arithmetic.

## Hypotheses

H1. (Z,+,·) is a semiring. Addition is a commutative monoid with identity 0, multiplication is a monoid with identity 1, and multiplication distributes over addition. It is not zerosumfree: 1+(-1)=0.

H2. M is square and row-source, so (M^{n+1})_{a,b} = Σ_c (M^n)_{a,c} M_{c,b}. On the full path family, WDP-CH17-P01 identifies (M^n)_{a,b} with the length-n path aggregate. An admissibility predicate is not that entry unless it has been compiled into M.

H3. For a nonempty partition, H_{x,j}=1 if x lies in block j and H_{x,j}=0 otherwise. The length-n endpoint-block aggregate from x into block j is (M^n H)_{x,j}.

H4. `SemiringCoarseGraining.lean` assumes an associative multiplication and two-sided units. It does not construct a partition, a membership matrix, or the distributivity law for matrix multiplication. `claim_map.md` records that the matrix partition construction remains prose and native. The ledger marks L:partial(SemiringCoarseGraining).

## Derivation

Appendix I.3, restricted to these integer matrices, gives the length criterion. Necessity is length one: the row of MH indexed by x is the tuple of sums of weights from x into the blocks, so MH=HB says those sums depend only on the source block and equal the rows of B. Sufficiency is induction on the semiring laws. M^0 H = H = H B^0. If M^n H = H B^n, then

M^{n+1} H = M (M^n H) = M (H B^n) = (MH) B^n = (HB) B^n = H B^{n+1}.

The regrouping uses associativity of matrix multiplication, which holds because (Z,+,·) distributes. Positivity, subtraction, division, and zerosumfreeness are not used. Length 0 does not constrain B: the empty-path column is the corresponding row of H.

Each block is nonempty, so some row of H is the standard basis row of that block. The matching row of MH is then that row of B. Thus the constants determine B. If MH=HB=HB', those rows agree, so B is unique. The adapter copies the block sums of the first vertex in each block and returns no quotient when another vertex in the block disagrees.

P0 implies P1 for the same partition, because equal rows have equal block sums. The converse is false on (1) and (3). P1 for one partition does not imply P2. P2 does not imply P1 for another partition. Both failures are the opened examples below.

(1) M=((2,-1,3),(0,1,3),(4,-2,1)), blocks ((0,1),(2,)). Source 0 sums to (2+(-1),3)=(1,3). Source 1 sums to (0+1,3)=(1,3). Source 2 sums to (4+(-2),1)=(2,1). Thus B=((1,3),(2,1)) and P1 holds at every finite length by the induction. P0 fails because (2,-1,3)≠(0,1,3). The Rust test source asserts direct and transported membership agree at each length in 0..=12 before the next multiply. The four entries of B are not a one-block total: the full row sums are 4, 4, and 3, so P2 fails. The same witness separates the dual. With P the transpose of H, PM=((2,0,6),(4,-2,1)). Any BP has equal first and second columns, and those columns of PM are (2,4) and (0,-2), so no integer matrix satisfies PM=BP.

(2) M=((2,0,0),(0,0,2),(0,0,2)), blocks ((0,1),(2,)). Source 0 has block sums (2,0) and source 1 has (0,2), so P1 fails. Every full row sum is 2, so M sends the all-ones column to twice itself and P2 holds: the per-source aggregate onto the single block is 2^n, including 2^0=1. The Python test source checks that column for n=0..6. That column is not the sum of all matrix entries, 3·2^n, and it is not a two-block quotient.

(3) M=((1,-1),(0,0)). One-block sums are 1+(-1)=0 and 0+0=0, so B=((0,)) and P1 holds, while the rows differ, so P0 fails. The zero uses additive cancellation. The Python test source records this quotient and the unequal rows.

(4) M=((1,-1,0),(0,1,-1),(0,0,0)), blocks ((0,1),(2,)). Source 0 has block sums (0,0) and source 1 has (1,-1), so P1 fails. All three full row sums are 0, so the one-block quotient is ((0,)). Length 0 has empty-path weight 1. For every n≥1, M^n sends the all-ones column to 0, so the per-source aggregate is 0. The Rust test source asserts the two-block refusal, this one-block quotient, intertwining at each length in 0..=8, and M_{0,0}=1≠0=M_{1,0}. Individual edge weights are not preserved.

(5) Two vertices have exactly two partitions, ((0,1),) and ((0,),(1,)). The test source requires exactly two results on every 2×2 matrix. The discrete partition has H=I and B=M, so P1 holds for all 81 matrices with entries in {-1,0,1}. The one-block partition holds exactly when the two row sums agree. On {-1,0,1}^2 the row-sum multiplicities are 1, 2, 3, 2, 1 for sums -2, -1, 0, 1, 2, because the pairs are (-1,-1); (-1,0) and (0,-1); (-1,1), (0,0), and (1,-1); (0,1) and (1,0); and (1,1). Hence exactly 1^2+2^2+3^2+2^2+1^2=19 matrices satisfy P2, and 81-19=62 do not. Therefore 81+19=100 of the 162 matrix-partition pairs satisfy P1. This count is that entry box only. The test source checks the same 81 matrices and the same split. It was not re-executed for this note.

The abstract power step is the Lean lemma, not this census. If multiplication is associative and unital and a h = h b, then a^n h = h b^n for every n, and the length-one identity is necessary. Matrix multiplication is a monoid only after distributivity. That file assumes the monoid laws and does not prove them. The generic Rust `Semiring` bound is an implementer obligation. The admitted checks above are integer arithmetic stored as exact rationals.

## Obstruction

Chapter 17 states that a comprehensive classification of coarse-grainings which preserve arbitrary path aggregates over general semirings remains a broader research problem, and that CH17-O01 selects only the rational endpoint-block aggregate. The goal record states the same boundary, with empty `depends_on` and no fence. CH17-P03 reindexes one finite commutative sum. The surrounding prose says that this pushforward may fail to preserve composition, and the proposition does not prove Markovianity, decoherence, or consistent histories. Zerosumfreeness blocks a nontrivial sum to zero, but the manuscript says it does not force equal sums to be termwise without further cancellative or idempotence hypotheses. The five separations above do not classify history congruences, admissibility predicates left uncompiled, or any semiring other than (Z,+,·).

## Claims this note does not make

- It does not classify coarse-grainings that preserve arbitrary path aggregates over a general semiring. That goal stays open. CH17-O01 remains the manuscript's rational endpoint-block case. This note does not extend it.
- It does not read the Rust `Semiring` bound, or `powers_intertwine`, as that missing classification. The Lean lemma is not a constructed partition classifier.
- It does not transport the Boolean, natural-number, tropical, nonnegative-real, or complex readings in section 17.3 from this integer census.
- It does not treat a finite path sum as a continuum path integral, a path measure, or the Feynman rule (CH17-N01). It does not select a physical law, Born readout, interference, decoherence, or Markovianity.
- It does not treat zerosumfreeness (CH17-P02) as termwise rigidity of equal sums, or as quantum theory. Examples (3) and (4) use cancellation.
- It does not treat equal unrestricted row totals as endpoint-block preservation. Example (2) has equal totals and fails blocks ((0,1),(2,)).
- It does not treat endpoint-block preservation as preservation of individual histories or of individual edge weights. Examples (1), (3), and (4) separate those predicates.
- It does not identify the dual relation PM=BP with MH=HB. Example (1) satisfies MH=HB and satisfies PM=BP for no integer B.
- It does not treat CH17-P03 as a compositional path congruence.
- It does not treat `classify(()) == (((), ()),)` as part of CH17-O01. That proposition requires a nonempty block partition, and so does the selected scope.
- It does not infer a Kleene star, an infinite series, or analytic convergence from a finite-length aggregate. CH17-P01 states that boundary.
- It does not take the count 100 of 162 outside entries in {-1,0,1} on two vertices. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-CH23-NEXT-TEST: Calibrated instance study for observer completion

**AuthorityEffect:** None.

## Scope

Finite calibrated observer-completion instance control: evaluates detector chain (E, B, D) primal/dual threshold against held-out finite fault patterns; refuses uncalibrated readout laws or mismatched syndrome dimensions.

- Python witness: `witness_wdp_ch23_next_test` in `witness.py`
- Rust witness test: `test_wdp_ch23_next_test_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_ch23_next_test.rs`


# WDP-CHS-O01

Goal id: WDP-CHS-O01

Selected scope for WDP-CHS-O01 is recorded in this note.

## Selected scope

Five-belief alternating parity carrier `parity_alt_osc` only.

Beliefs and priorities: hi maps to 2, lo maps to 1, fork maps to 1, sink maps to 1, and bait maps to 2.

Actions and successor lists:

- hi/down goes to {lo}.
- lo/up goes to {hi}.
- lo/fall goes to {sink}.
- fork/risky goes to {hi, sink}.
- sink/stay goes to {sink}.
- bait/drop goes to {sink}.

No belief is a stopping target. The controller picks an admissible action. If the successor list has more than one belief, the adversary picks which one occurs. Plays are infinite. A play is a controller win exactly when the highest priority occurring infinitely often is even. Strategies may depend on history.

On this carrier only, the winning set is {hi, lo} and its cardinality is 2.

This carrier is not named by Appendix S, by `docs/five_outstanding_derivations.md`, or by the goal row. Those sources leave full parity objectives open and fence the reachability argument with WDP-CHS-N04. The calculation below is an inspection of this declared table. It does not discharge that open obligation.

## Hypotheses

H1. The carrier is exactly the five beliefs, priorities, and successor lists above. No successor is omitted, and no further action is enabled.

H2. Plays are infinite. There is no stopping target. A dead-end reading is not used, because every action in the table has a nonempty successor list. The positive-cost rank bounds of WDP-CHS-P15 are not part of this objective.

H3. The controller chooses the action. The adversary chooses the successor only when the list has more than one belief. A win is the existence of a controller strategy, which may depend on history, that forces an even highest infinitely often priority against every adversary reply. A loss means that some adversary reply forces an odd highest infinitely often priority against every controller strategy.

H4. WDP-CHS-N04 is in force. P01, P04, P07, P15, P16, the rational value V, the natural attractor rank, assumption A5, and the CertifiedProgress reachability certificate are not used as the parity proof.

H5. The goal row WDP-CHS-O01 has empty `depends_on` and fence WDP-CHS-N04. The fence does not cancel the open sentence in Appendix S. It forbids treating the reachability argument as the missing proof.

## Derivation

### Winning certificate

Submit W = {hi, lo}, σ(hi) = down, and σ(lo) = up. Both chosen successor lists are singletons and stay in W.

From hi the only play under σ is hi, lo, hi, lo, and so on. From lo it is lo, hi, lo, hi, and so on. In both plays the priorities occurring infinitely often are {1, 2}, so the maximum is 2, which is even. Thus the controller wins from hi and from lo. The adversary has no choice on these actions. The odd priority 1 occurs on every period, so the win is not absorption in an even terminal and not arrival at a target.

The action lo/fall is enabled and leads to sink. It is not the submitted strategy. Existence of a losing action at lo does not remove lo from the winning set.

### Losing certificate

Submit L = {fork, sink, bait} and the adversary reply τ(risky) = sink.

The sink action is unique and leads to sink. The only play from sink is sink, sink, and so on. The only priority occurring infinitely often is 1, which is odd.

The bait action is unique and leads to sink. The play is bait followed by that tail. The only priority occurring infinitely often is again 1.

From fork the only action is risky, and τ answers sink on the first step. The tail is the sink play. History cannot avoid τ, because fork has no other action.

The cooperative path fork, hi, lo, hi, and so on does win, because its priorities occurring infinitely often are {1, 2}. The adversary is not obliged to offer hi. Therefore fork, sink, and bait are losses against the submitted reply, for every controller strategy.

### Exact integer

The winning set has cardinality 2. That integer is the size of {hi, lo}. It is not the sum of the five priorities 2 + 1 + 1 + 1 + 2, and it is not a sum of progress-measure coordinates. No rational price is computed.

### Obstruction to the fenced reachability argument

WDP-CHS-N04, placed immediately after P01–P07, states that this reachability argument does not prove parity objectives. Appendix S.0 says that no parity-game theorem and no general Tarski theorem is used for the elementary finite proofs. Assumption A5 says that an infinite nonterminal play is losing for the reachability objective. The acceptance table's cost-two witness is a reachability optimum, not a parity quantity. The proof supplement says the review repairs leave parity objectives open. `docs/five_outstanding_derivations.md` lists full parity objectives together with source/world adequacy, physical scalar/readout choices, and the Q-continuum as separate open extensions, outside targets 1–5.

With the target set empty, P01 starts from W₀ = T ∩ B = ∅. No successor list in this table is contained in the empty set, so the attractor never adds a belief and reports 0 wins.

P04 applies to the set of all five beliefs: every successor remains inside that set, and the set contains no target, so it certifies hi as a reachability loss. The same hi is a parity win under σ. The two objectives disagree. P01 and P04 are not the certificate above.

If the even-priority set {hi, bait} is treated as a stopping target, the P01 attractor starts with those two beliefs, then adds lo because up lands in {hi}, and adds neither fork nor sink. Its size is 3, not 2. Bait has even priority, but its only continuation is the odd sink, so stopping on an even belief is a different objective. That attractor is not the winning set of this note.

P15's positive-price horizon and P16's rational Bellman certificate are one-dimensional reachability quantities. They are not evaluated here and are not reused as the parity answer.

### Boundary

Both directions were checked by inspecting every action on this five-belief carrier. No Python, Rust, or Lean checker was executed for this note. The argument does not prove memoryless determinacy, a general progress-measure theorem, or certificate completeness for an arbitrary finite parity game. The unbounded reading of WDP-CHS-O01 is not claimed. Appendix S still states that full parity and alternating objectives need their own certificate laws and proofs. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that P01, P04, P07, P15, P16, A5, a natural attractor rank, a positive-price horizon, or the cost-two reachability witness proves a parity objective. WDP-CHS-N04 forbids that step, and that step was not used.
- It does not claim that the empty-target attractor, the five-belief trap, or the even-priority attractor of size 3 is the winning set. The winning set on this carrier is {hi, lo}, of cardinality 2.
- It does not claim that trap closure without reading the priorities that occur infinitely often decides the objective. The even oscillation and the odd sink are both closed under their selected actions; the integer maximum distinguishes them.
- It does not claim that dead-end attraction, or stopping on an even-priority belief, is a parity win.
- It does not claim memoryless determinacy, a progress-measure theorem, or that a positional witness covers every history-dependent strategy on an arbitrary finite parity game. Appendix S declines to import a parity-game theorem. On this carrier the loss side has no alternative action, so the inspection does not need that existence theorem.
- It does not derive the unbounded parity family, Zielonka recursion, quasipolynomial bounds, mean-payoff parity, stochastic almost-sure winning, alternating tree automata, or infinite arenas or infinite priority sets.
- It does not ignore an omitted successor. Every listed successor was used.
- It does not claim original-world soundness (WDP-CHS-O02), native binding (WDP-CHS-O03), physical readout, a continuum limit, a physical law, or authorization.
- It does not close WDP-CHS-O01 as stated in Appendix S. The open sentence remains. This note records only the five-belief certificate.


# WDP-CHS-O02

Goal id: WDP-CHS-O02

Selected scope for WDP-CHS-O02 is recorded in this note.

## Selected scope

The finite rejection-reuse profile already written in Appendix Q.6 and `docs/derivations/rejection_rule_reuse.md`, and inside it the `d=2` mandatory fixed-`R1` arena with no fallback. No new carrier is selected.

`D={-1,0,1}`, `X0=D²` (nine pairs), `X1=f01(X0)`, `X2=f12(X1)`. Tasks are `d` in `{-1,0,1,2}`. Maps: `f01(x,y)=(x+y,x-y)`, `f12(u,v)=(u,v+u)`, decoder `H(r,t)=(t/2,r-t/2)`, with `HF` the identity on `X0`. Prices, as stated there: proposal `1`, full check `2`, emission `1`, guard `1/2`, adjacent transport `1`, installation `3`, shared budget `18`.

On the `d=2` no-fallback arena the original solution set is `{(1,1)}`, so the solution count is `1`. Fixed `R1` rejects the level-1 image `(2,0)` and the level-2 image `(2,2)`. With that guard mandatory and no fallback, the emittable valid set is empty and the initial state lies in a target-disjoint loss trap, so the set of admissible winning strategies from that initial state is empty. Restoring the two-transport original route is a different arena, of exact value `6`. The witness read off those three stated quantities is `(original solutions, winning strategies from the initial state, restored value)=(1,0,6)`.

Appendix S names A1–A3 are assumptions on a declared vocabulary. They are not these maps. The named-proposal value `4`, the guarded costs `9/2` and `15/2`, the blind-scan figures, and the shared-ledger total `17` are other menus or one paid run on this same carrier. They are not the no-fallback strategy count, and they are not reused here as a discharge of the open sentence.

This note inspects that opened text. It does not execute a new checker, does not select a further carrier, and does not close WDP-CHS-O02.

## Hypotheses

H1. The carrier, inverses, and task predicates are exactly those in rejection-reuse §1 and Appendix Q.6. The nine printed rows are the whole of `X0`, `X1`, and `X2`. No further pair is admitted by field name.

H2. Prices, budget, and menu boundaries are exactly those in rejection-reuse §3. A named proposal, a mandatory safe guard, a restricted blind scan, a shared-ledger continuation, and the `d=2` no-fallback trap are different arenas. A number from one is not a number from another.

H3. A1 says accepted resolutions decode to valid original answers. A2 says the resolution vocabulary is finite and the table checks terminate. A3 says each supplied resolution is classified in both directions. In Appendix S.1.1 these are assumptions, not theorems. WDP-CHS-N03 is in force: an effective check is not a proof of A1 or of A3.

H4. C01 gives an original answer only by composing P01 target reachability with a sound decoder, and only when A1 holds. C04 gives source unsatisfiability from an arena loss only through an explicit map sending every original solution to an admissible winning strategy that preserves task and requirements. A3 classifies supplied resolutions and supplies no missing solution or enabled operation. GEN-WDP-49 and GEN-WDP-54 keep those §20.6 maps as hypotheses. A loss record and an authorization flag do not supply them. Theorem 3.2 and Corollary 3.3 separate the two directions: an empty accepted set can be vacuously sound and still say nothing about a nonempty source.

H5. The goal row WDP-CHS-O02 has empty `depends_on`, no acceptance field, and fence WDP-CHS-N03. Appendix S.0 leaves O01–O03 open. The fence does not cancel that open sentence. It forbids the step named in H3. That step is not taken.

## Derivation

### What the three duties are

The rejection-reuse note separates three questions: whether an emitted answer is correct, whether every original solution remains obtainable, and whether a specified cost bound is preserved. Appendix S.10 states the same separation as WDP-CHS-O02: original-world validation soundness, completeness, and constructive winning-strategy coverage remain profile-specific adapter duties, and declaring A1–A3 does not discharge them.

On this labelled profile those duties are three different pieces of data.

Soundness, when claimed, is the installed decoder together with inclusion of the actual emittable set in the valid set. It is not the label A1, and it is not a scalar acceptance bit.

Completeness, when claimed, is the other inclusion: every valid original has its valid preimage in the emittable set. Classification of a supplied proper subset does not restore an omitted original.

Constructive winning-strategy coverage, when claimed, is an explicit admissible winning strategy for each original solution, preserving task and requirements, together with the cost bound that the declared arena actually protects. A loss trap on a different menu is not that map.

### Soundness is the decoder, not the label

For `d=1` the printed paths are `(0,1)→(1,-1)→(1,0)` and `(1,0)→(1,1)→(1,2)`. `H` sends `(1,0)` back to `(0,1)` and `(1,2)` back to `(1,0)`. The scalar report `u=1` does not distinguish those pairs. Q.6 states that reporting the first coordinate alone does not decode the pair.

The off-carrier name `(1,0)` at level 1 is not an element of `X1`. Its formal level-1 decoder is `(1/2,1/2)`, which is not in `X0`. The same field name at level 2 is in `X2` and decodes to the valid pair `(0,1)`. Field-name admission is not `H`.

A checker that admits sums in `{d-1,d}` accepts the invalid original `(0,0)` at `d=1`. Declaring A1 does not install `H`, and it does not install that checker's predicate. The nine-row table, the subset replays, and the arena certificates are effective checks of this finite example. WDP-CHS-N03 forbids reading them as proofs of A1. They are not so read. Q.6 says those checks complete this finite example, not a general correspondence between recursive engine execution and external tasks.

### Completeness is the second inclusion

For inverse bijections, rejection-reuse §2 states

`g(E)⊆G_X` if and only if `E⊆G_Y`,

and

`G_X⊆g(E)` if and only if `G_Y⊆E`.

These are not the same claim. `E` empty makes the first inclusion vacuous. At `d=1` the stated solution count is `2`, so the empty emittable set omits both solutions. The one-point method `M(d)` in `X1` chooses one valid answer. The text says full solution coverage additionally retains every valid proposal. A3, applied to a supplied proper subset, checks that subset. C04 says it supplies no missing solution.

The stated solution counts on `X0` are `2,3,2,1` for `d=-1,0,1,2`. The printed nine-row table agrees: only `(1,1)` has coordinate sum `2`. `H(2,2)=(1,1)` and `F(1,1)=(2,2)`, so that solution has one level-2 preimage. Retaining that one preimage is a coverage fact about an emittable set. It is not settled by writing the name A3.

The certified-progress evidence note states the matching boundary for A2: checker completeness on a finite listed vocabulary does not provide original-solution strategy coverage.

### The d=2 no-fallback witness

Fixed `R1` is the predicate `u≠1`, not the parameterized rule `R_d`. Q.6 and rejection-reuse §5.1 state that at `d=2` it rejects the unique valid level-1 candidate `(2,0)` and the unique valid level-2 candidate `(2,2)`. The same assumption names A1–A3 do not transport the `d=1` rule onto this task. Target 4 of `docs/five_outstanding_derivations.md` says that repeating conditional map axioms without constructing the selected adapter does not close that target.

In the menu where that guard is mandatory and no fallback exists, the text states that the check-retained menu remains sound but loses coverage, and that every reachable nontarget state is a loss trap: rejected valid proposals and checked-invalid proposals return to the root. The certificate includes the initial state. By the stated trap, the winning region does not contain the initial state, so the set of admissible winning strategies from that initial state is empty.

`Sol` on this task is nonempty: its count is `1`. Vacuous decoding of the empty accepted set is the Corollary 3.3 situation, not an installed proof of A1, and not the GEN-WDP-49 biconditional. The rejection row is not a proof of A3. N03 forbids both readings. Neither is used. C04's coverage map is absent while `Sol` is nonempty. GEN-WDP-54 says neither the loss verification record nor an authorization flag supplies that map. WDP-CHS-N02 keeps the loss relative to the declared arena. The trap does not say that `x+y=2` has no original solution.

The text states that restoring the two-transport original route gives exact value `6`, not loss. From level 2 that fallback is two transports plus the original solution. That restored arena is a different profile. The unguarded named-proposal menu solves `(1,1)` at cost `4`. That is also a different profile. The labels A1–A3 construct neither `H`, nor the emittable set, nor the route of value `6`.

### Other stated costs are not this strategy count

On the named-proposal menu every success pays proposal, check, and emission, and that policy attains the value, so the minimax value is exactly `4`. Forcing the safe guard, which the text says preserves individual reachability, raises the operating value to `9/2` and the setup-inclusive value to `15/2`. The protected total bound `4` fails while coverage of each single solution survives. That is a cost-only separation on a menu that still emits.

The restricted blind scan is a different menu. At `d=2` its maximal-guard-plus-setup value is `39/2`, which exceeds budget `18`, and the text says this is not the named-proposal optimum. The bare scan value `28` and the maximal-guard operating value `33/2` belong to that scan family. One shared-ledger run totals `17`, which is at most `18`, and the text says no optimality claim is made for that wrapper.

None of `4`, `9/2`, `15/2`, `6`, `17`, `28`, `33/2`, or `39/2` is the number of winning strategies from the initial state of the no-fallback arena. That number, read from the stated trap, is `0`. The solution count on the same task is `1`. The restored value `6` is the other arena.

### Boundary

Writing down A1–A3 on this profile does not discharge original-world validation soundness (the map `H` and accepted-set inclusion), completeness (`G_Y⊆E`, equivalently retention of every valid original), or constructive winning-strategy coverage (a task-and-requirement-preserving map from each original solution to an admissible winning strategy, with the bound the declared arena protects). On the no-fallback arena those three data are: a decoder that is not installed by the assumption label, an empty emittable valid set against one original solution, and no winning strategy from the initial state. The triple `(1,0,6)` records that gap and the value of a different, restored arena. It does not fill the gap.

The opened sources do not name a further carrier together with quantities an exact test has not already been said to check. This note therefore does not assign a new numerical obligation. It does not reuse X05's reachability optimum `2`, the named-proposal optimum `4`, target 3's optimum `15/4`, or the class count `29,771` as a calculation that would close WDP-CHS-O02. Target 4 leaves general engine adapters open. Target 3 leaves unrestricted source/world correspondence outside its table. Target 5 says the full O02/O03 obligations retain a separate open scope. The reading-order paragraph of `docs/five_outstanding_derivations.md` leaves source/world adequacy, physical scalar and readout choices, and the Q-continuum as separate open extensions.

No Python, Rust, or Lean checker was executed for this note. The argument does not prove A1 or A3, does not construct a missing coverage map for an arbitrary profile, and does not close WDP-CHS-O02. Appendix S still states the open sentence. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that the nine-row table, the emission or rejection subsets, the arena certificates, or the `d=2` rejection row proves A1 or A3. WDP-CHS-N03 forbids that step, and that step was not used.
- It does not claim that declaring A1 installs `H`, that declaring A2 installs original-solution strategy coverage, or that declaring A3 supplies a missing solution or an enabled operation.
- It does not claim that vacuous soundness of an empty accepted set is coverage, or that it is the GEN-WDP-49 biconditional. Corollary 3.3 separates those readings. At `d=1` the empty set omits both stated solutions. At `d=2` it omits `(1,1)`.
- It does not claim that the no-fallback loss trap shows `x+y=2` has no original solution. The opened text states that `(1,1)` is an original answer, and that restoring the two-transport route gives value `6`, not loss. Loss stays relative to the declared arena.
- It does not claim that `4`, `9/2`, `15/2`, `6`, `17`, `28`, `33/2`, or `39/2` is the number of winning strategies from the initial state of the no-fallback arena. That number is `0`. The value `6` is a different arena. The value `4` is the unguarded named-proposal menu. The values `9/2` and `15/2` are the mandatory-guard named-proposal menu. The scan figures are the restricted blind-scan menu. The total `17` is one shared-ledger run and is not claimed optimal.
- It does not claim that field-name admission of level-1 `(1,0)`, whose formal decoder is `(1/2,1/2)` outside `X0`, is an original solution.
- It does not claim that a loss verification record or an authorization flag supplies the §20.6 maps. GEN-WDP-54 says they do not.
- It does not reuse a completed one-dimensional value from another target — X05's optimum `2`, target 3's optimum `15/4`, or the class count `29,771` — as the witness for this profile.
- It does not claim that this profile discharges every original-world adapter, source/world adequacy, native repair realization, instrument realization, guarded-history coherence, parity (WDP-CHS-O01), native binding (WDP-CHS-O03), authorization, a physical law, or a Q-continuum limit.
- It does not claim that Appendix S withdraws the open sentence. The goal row remains open. This note records only the stated separation on the selected finite profile.


# GEN-WDP-O03: Dynamic carrier transport, context restriction, composition, higher fillers

**AuthorityEffect:** None.

## Scope

Finite dynamic carrier transport and context-restriction functoriality control: checks associative transport composition r_{b,c} o r_{a,b} = r_{a,c} and 2-simplex filler compatibility on finite context posets.

- Python witness: `witness_gen_wdp_o03` in `witness.py`
- Rust witness test: `test_gen_wdp_o03_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o03.rs`


# WDP-CHS-O03: Native Rust binding and verification of Python source

**AuthorityEffect:** None.

## Scope

Finite Appendix S game-checker parity control between Python and Rust over finite strategy profiles and certificate payoffs; refuses strategy-table digest or payoff mismatches.

- Python witness: `witness_wdp_chs_o03` in `witness.py`
- Rust witness test: `test_wdp_chs_o03_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_chs_o03.rs`


# WDP-DP1-02-RESIDUAL: State DP-1 countermodel 2 in Lean

**AuthorityEffect:** None.

## Scope

Finite DP-1 countermodel-2 control: verifies the 3-element partial-relation countermodel where no total function A -> B exists while relational distinction witnesses remain well-typed; refuses total-function promotion.

- Python witness: `witness_wdp_dp1_02_residual` in `witness.py`
- Rust witness test: `test_wdp_dp1_02_residual_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp1_02_residual.rs`


# WDP-DP2-01-RESIDUAL: DP2-01 residual: single-witness-per-question realization rule

**AuthorityEffect:** None.

## Scope

Finite realization-rule check verifying that every protected question in a finite family has a designated non-colliding realization witness.

- Python witness: `witness_wdp_dp2_01_residual` in `witness.py`
- Rust witness test: `test_wdp_dp2_01_residual_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp2_01_residual.rs`


# WDP-DP4-02-RESIDUAL: Lean statement for contractive complements (DP-4)

**AuthorityEffect:** None.

## Scope

Finite DP-4 contractive-complement control: checks operator-norm contractivity (||T|| <= 1) and complementary defect positivity (I - T^T T >= 0) on the 4 rational sample matrices of P.4.a; refuses super-unity singular values.

- Python witness: `witness_wdp_dp4_02_residual` in `witness.py`
- Rust witness test: `test_wdp_dp4_02_residual_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp4_02_residual.rs`


# WDP-DP4-03: DP4-03: Lean/Python/Rust claim-index parity check

**AuthorityEffect:** None.

## Scope

Finite claim-ID parity check across Lean theorem manifests, Python witness registries, and Rust verification indices; refuses missing or orphan claim IDs.

- Python witness: `witness_wdp_dp4_03` in `witness.py`
- Rust witness test: `test_wdp_dp4_03_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp4_03.rs`


# WDP-DP6-01-RESIDUAL: DP6-01 residual: live PFP persistence and calibration check

**AuthorityEffect:** None.

## Scope

Finite calibration-drift and persistence-digest check across multi-round PFP evaluation records.

- Python witness: `witness_wdp_dp6_01_residual` in `witness.py`
- Rust witness test: `test_wdp_dp6_01_residual_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp6_01_residual.rs`


# WDP-DP7-03: DP7-03: Export-clean verification in a fresh directory

**AuthorityEffect:** None.

## Scope

Finite clean-export verification gate: checks that every declared release manifest entry exists inside the extracted bundle with matching SHA-256 digest and zero parent-directory traversal.

- Python witness: `witness_wdp_dp7_03` in `witness.py`
- Rust witness test: `test_wdp_dp7_03_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp7_03.rs`


# WDP-DP8-01-RESIDUAL: DP8-01 residual: concrete product target selection record

**AuthorityEffect:** None.

## Scope

Finite product-target selection gate requiring a concrete consumer, reproduced defect witness, native Rust owner path, and deciding executable check.

- Python witness: `witness_wdp_dp8_01_residual` in `witness.py`
- Rust witness test: `test_wdp_dp8_01_residual_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp8_01_residual.rs`


# WDP-JOINT-CONTINUUM

Goal id: WDP-JOINT-CONTINUUM

Selected scope for WDP-JOINT-CONTINUUM is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that joint continuum foundations stay open and that the Q-continuum remains a separate open extension of the finite progress calculus. The row note says that identifying the theorem map's phrase with the five-targets phrase is a same-goal judgment. This note records the finite obstruction those sentences leave in place. It does not close a joint \((L,M)\) limit, a Q-continuum, or a physical law. No Python, Rust, or Lean kernel was run. The arithmetic below is exact rational comparison of the printed nodes and weights.

## Selected scope

Finite obstruction only, not a joint or Q-continuum theorem. Nodes \(x=1/L^2\) for \(L\) in \(\{4,6,8\}\), so \(x\) in \(\{1/16,1/36,1/64\}\). No proved model remainders \(b_i\); the comparison class is polynomials in \(x\). The zero polynomial and \(H(x)=(x-1/16)(x-1/36)(x-1/64)\) agree on these three nodes, while the mesh-zero limits are \(0\) and \(H(0)=-1/36864\). Neville weights \((4/15,-81/35,64/21)\) sum to \(1\) and annihilate \(x\) and \(x^2\). Separately, Appendix W fixes \(L=4\) and the sixteen-state four-site CAR carrier with \(N=2M\) and real periodic \(C^1\) profiles; no spatial reconstruction map is assumed, and T1 bounds only the time error on those four sites. The finite progress calculus of Appendix S is the base those two open sentences assign. The Q-continuum is not a carrier in this note.

## Hypotheses

H1. After the finite WDP construction, the theorem map says that targets 2–5 of `docs/five_outstanding_derivations.md`, general guarded-history coherence, unrestricted source refinement, physical reconstruction, and joint continuum foundations stay open. The construction named in the preceding sentence is the separation of the realizable image \(R\) from the repair image \(B\), the joint rational row count, the restricted menus, and a separate operation witness.

H2. The five-targets note places its targets beyond the completed finite results in §§10.6, 14.6, 20.6–20.9 and Appendix S. It says none of those five targets asks for another Meron expansion or a full continuum reconstruction. The reading-order paragraph says targets 3–5 connect the progress calculus to instruments, recursive reuse, and the native engine, while full parity objectives, source/world adequacy, physical scalar and readout choices, and the Q-continuum remain separate open extensions. The outstanding-derivations master linked from that paragraph is not in the live tree and is not used.

H3. The same-goal judgment lines those two open-status sentences up. It is not a carrier isomorphism. The monograph never defines the word Q-continuum. Neither sentence names a mesh, a refinement map, an error law, or protected observables whose values an exact test could check in order to close the extension.

H4. Appendix M.4 gives the occupation-basis checkerboard samples \(Z(4)=912\), \(Z(6)=33012\), and \(Z(8)=973824\) at repetitions \(=2\) and \(q=3\), on all \(2^L\) occupation states. The nodes are \(x_i=1/L_i^2\). The printed Neville weights are \((4/15,-81/35,64/21)\). No model remainders \(b_i\) are supplied. The comparison class used here is polynomials in \(x\).

H5. Theorem T1 is stated for one fixed spatial profile on the supplied \(L=4\) carrier, with samples \(\psi_{(j,x)}=\psi_x(j/N)\), \(N=2M\), and real periodic \(C^1\) bounds \(|\psi_x|\le B\), \(|\psi'_x|\le D\). The proof says that no spatial quadrature is taken. A joint \(L,M\) limit needs uniform spatial estimates and an actual spatial reconstruction map, which sampling on a fixed grid does not supply. No such map is assumed.

H6. Appendix S, WDP-CHS-D01, declares a nonempty finite world, finite actions, nonempty successor data for enabled pairs, a finite resolution vocabulary, and positive rational costs on reachable enabled belief/action pairs. Appendix T uses the field \(\mathbb Q\), finite-dimensional rational spaces given by explicit matrices, and no completeness, topology, or estimate. T.7 says WDP-DIM-1 does not assert a continuum reconstruction.

## Derivation

### 1. The two sentences stay open and name no carrier

The theorem-map sentence and the five-targets sentence are not copies. One lists joint continuum foundations among several items that stay open after the finite WDP construction. The other places the Q-continuum with parity objectives, source/world adequacy, and physical scalar and readout choices, outside targets 1–5, as a separate open extension of the finite progress calculus. Equating the two labels is the recorded same-goal judgment. It does not identify a common carrier, and it does not move a finite certificate onto a continuum statement.

Appendix S and targets 1–5 stay finite games, row counts, legality, and bounded retention. Target 3's selected completion has optimum \(15/4\) on one Appendix-S table and leaves physical instruments and unrestricted source/world correspondence outside that table. Target 4's named-proposal menu has optimum \(4\), and general engine adapters stay open. Target 5's selected instance has class count \(29{,}771\), and the full O02/O03 obligations retain a separate open scope. T.7 says the joint row count does not assert a continuum reconstruction. None of those finite quantities is a mesh, a topology, or a rational optimum for the extension.

`docs/derivation_evidence.md` and `docs/four_source_inventory.md` name joint continuum foundations again and still give them no carrier. No outstanding obligation in the two goal sources assigns a finite construction, with a named carrier and quantities to verify, whose missing calculation would be the joint continuum or the Q-continuum. A one-dimensional sample, a four-site time envelope, or a rational row count is not that calculation.

### 2. On three nodes, two polynomials share the samples and not the limit

Set \(H(x)=(x-1/16)(x-1/36)(x-1/64)\). At \(x=1/16\), \(x=1/36\), and \(x=1/64\), one factor is zero, so \(H\) vanishes on the three nodes. The zero polynomial also vanishes there. The two polynomials therefore interpolate the same three samples.

The value at mesh zero is different:

\[
H(0)=\Bigl(-\frac1{16}\Bigr)\Bigl(-\frac1{36}\Bigr)\Bigl(-\frac1{64}\Bigr)
=-\frac1{16\cdot 36\cdot 64}.
\]

Since \(16\cdot 64=1024\) and \(1024\cdot 36=36864\), this is \(H(0)=-1/36864\). Adding \(H\) preserves the three samples and moves the limit at zero by \(-1/36864\).

The printed weights are \(w=(4/15,-81/35,64/21)\). On denominator \(105\),

\[
\frac4{15}=\frac{28}{105},\qquad
-\frac{81}{35}=-\frac{243}{105},\qquad
\frac{64}{21}=\frac{320}{105},
\]

and \(28-243+320=105\), so \(\sum w_i=1\).

The first moment uses \(x_i=1/L_i^2\). The products are \((4/15)(1/16)=1/60\), \((-81/35)(1/36)=-9/140\), and \((64/21)(1/64)=1/21\). On denominator \(420\),

\[
\frac1{60}=\frac7{420},\qquad
-\frac9{140}=-\frac{27}{420},\qquad
\frac1{21}=\frac{20}{420},
\]

and \(7-27+20=0\). Thus \(\sum w_i/L_i^2=0\). The same three products are \(21/1260-81/1260+60/1260=0/1260\).

The second moment uses \(x_i^2=1/L_i^4\). The products are \((4/15)(1/256)=1/960\), \((-81/35)(1/1296)=-1/560\), and \((64/21)(1/4096)=1/1344\). On denominator \(6720\),

\[
\frac1{960}=\frac7{6720},\qquad
-\frac1{560}=-\frac{12}{6720},\qquad
\frac1{1344}=\frac5{6720},
\]

and \(7-12+5=0\). Thus \(\sum w_i/L_i^4=0\).

The weights therefore reproduce constants and kill \(x\) and \(x^2\). Every polynomial of degree at most \(2\) has its mesh-zero value recovered by \(\sum w_i g(L_i)\). Three zero samples are enclosed by \(0\). The same weights miss \(H\), which is zero on the nodes and equals \(-1/36864\) at zero. Appendix M.4 records this countermodel: exact arithmetic and a finite polynomial fit do not bound an unrestricted thermodynamic limit unless remainder bounds \(b_i\) are proved. Those bounds are not supplied. The gap \(-1/36864\) separates two polynomial limits on these three one-dimensional nodes. It is not a joint value and not a higher-dimensional continuum value.

Appendix M.5 adds that reusing the one-dimensional transfer value \(912\) does not construct a labelled \(16\)-site torus. A completed field-theory route would still have to bind carrier refinements, fields, action, model-derived error bounds, a limit construction, and preserved observables and dynamics. The gap \(-1/36864\) is therefore not used as a higher-dimensional sum.

### 3. The fixed \(L=4\) time bound does not supply a spatial reconstruction map

Theorem T1 gives \(|q_M-Q_\theta|\le A_\theta(B,D)/M\) for samples of one fixed spatial profile on the supplied four sites. The \(x\) sum in that statement is the exact sum over the original four indices. The proof states that no spatial quadrature is taken, and that a joint \((L,M)\) limit needs uniform spatial estimates and a spatial reconstruction map. A fixed grid does not supply that map. Section 20.12 states the same cut: neither the four spectra nor this fixed carrier's time limit closes the spatial continuum programme.

W.8 says that neither the rank-one all-\(M\) extinction nor T1 is a spatial continuum theorem, and that the static Gaussian and the bounded time-labelled cumulant results remain under their own hypotheses and are not a joint spacetime field limit. O.10 says its higher-cumulant bound does not identify the non-equal-time covariance or prove a joint spacetime limit. O.11 leaves uniqueness of the subsequential temporal limit, a uniform positive lower bound on nonzero modes as \(L\) grows, spatial summability of the non-equal-time kernel, and comparison with the time-labelled transfer unproved, so the spacetime field topology and joint continuum schedule remain open. That O.11 sentence is a different open sentence, about a finite-volume Euclidean covariance argument. It is not the same-goal identification, and it is not used here as a carrier for it. O.12's row-sum thermodynamic limit is a further distinct statement and is not this extension.

### 4. Finite indexing is not a continuum conclusion

Standing scope says the finite indexing makes many inspections exhaustive and does not license continuum conclusions. `WDP-CH06-N01` separates a finite acyclic relation from continuum spacetime. `WDP-CH17-N01` separates a finite semiring path sum from a continuum path integral. Consolidated nonclaims 4 and 10 refuse reading finite duration as continuum time and finite path sums as continuum or quantum path integrals. Section 19A.7 keeps continuum completion open. Chapter 22, tier 4, refuses unique selection of textbook continuous spacetime from the primitive kernel, and it establishes no theorem that such a selection cannot exist. Appendix M.3 makes an enclosure conditional on a supplied common target and a proved rate; interval overlap does not prove that rate, and a nested limit uses completeness of a declared real carrier. None of these sentences states a Q-continuum carrier, a refinement, a topology, or a joint \((L,M)\) error law.

The admitted claim is only the sample non-uniqueness on the three nodes and the fixed-\(L=4\) non-implication. Openness outside these two finite readings is not settled. The two source sentences still record an open extension. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that joint continuum foundations are closed, or that the Q-continuum is a limit of the finite progress calculus.
- It does not treat the same-goal judgment as a carrier isomorphism, or as absorbing parity objectives, source/world adequacy, physical scalar or readout choices, guarded-history coherence, unrestricted source refinement, physical reconstruction, or targets 2–5.
- It does not treat WDP-DIM-1, the §10.6 equal-image count, target 3's optimum \(15/4\), target 4's optimum \(4\), or target 5's class count \(29{,}771\) as a witness of the extension.
- It does not use \(-1/36864\) as a joint value, a higher-dimensional sum, a thermodynamic limit, or a supplied triple \((b_4,b_6,b_8)\). M.4 says those remainders are not in the verification record.
- It does not reuse \(Z=912\) as a labelled \(16\)-site torus, or as a \(2\)D, \(3\)D, or \(4\)D partition. M.5 says that reuse does not construct the torus model.
- It does not treat T1, the rank-one all-\(M\) extinction, W.8, O.10, O.11, O.12, or the Gate E point \(L=4\), \(M=1\), \(r=1/10\) as a spatial reconstruction map or as this carrier.
- It does not treat a software Q-continuum intake layer as the mathematical carrier. The two goal sources do not cite one, and the monograph does not define the word.
- It does not treat the missing outstanding-derivations master as supplying a carrier. That file is not in the live tree.
- It does not assert that no later estimate could exist. It asserts that these two finite readings do not establish one, and that the goal remains the open extension the two sentences record.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-O10-SIGNED-MEASURE-POSITIVITY

Goal id: WDP-O10-SIGNED-MEASURE-POSITIVITY

Selected scope for WDP-O10-SIGNED-MEASURE-POSITIVITY is recorded in this note.

The plan statement is that positivity of a finite signed-history measure is a separate open obligation, and that the finite signed SQL histories are not declared probability measures. The plan entry has an empty `depends_on` list and no fence. This note reads one labelled breakup of the opened SQL constructor on L=4, M=1 and records two negative atoms. It does not execute the database, the M=2 census, or a transfer trace. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Selected scope

L=4, M=1 checkerboard SQL histories (four plaquettes, full Fock, LM=4). One labelled breakup: all four plaquettes horizontal, giving two time-slice 4-cycles. The two opposite staggered masks have signed charges -1 at q=3 and -1/21743271936 at q=193/192. Hypotheses: vertical weight 1, horizontal weight (q-1)/2>0, occupation bit (1-(site mod 2)+mask) mod 2, and sign from the wrap Jordan-Wigner parity. Not the Gibbs covariance, not the zero-meron reduction, not L=2, not the M=2 partition 912, and not a continuum limit.

## Hypotheses

H1. The opened constructor in `meron_exact_model.py` builds the periodic checkerboard for even sites in {4,6} and LM<=12. Here sites=4 and repetitions=M=1, so times=2 and plaquettes=LM=4. A plaquette at time t on the bond (x, x+1 mod L), with x starting at t mod 2, has corners (t,x), (t,x+1), (t+1,x), (t+1,x+1), time taken modulo 2. Breakup bit 0 inserts the two time-like edges and multiplies the graph weight by 1. Breakup bit 1 inserts the two same-time edges and multiplies by the stored horizontal weight (q-1)/2. The all-horizontal graph is the bitmask with every plaquette bit set.

H2. For q>1 the horizontal weight is positive, so every graph weight on this constructor is positive. The two values used here are q=3 and q=193/192. The second has M(q-1)=1/192, the closed endpoint of the O.10 interval 0<=r<=1/192. The finite-check note calls that value its in-disk fixture. This note does not evaluate M log q.

H3. An orientation mask assigns to each site the occupation bit (1-(site mod 2)+mask_bit of its component) mod 2. The configuration sign is -1 exactly when the sum, over plaquettes whose first endpoint changes occupation at the next time, of the Jordan-Wigner popcount strictly between the endpoints in the before-layer occupation, is odd. Adjacent bonds have an empty open interval. These are the constructor statements, not the Gibbs trace.

H4. The unreduced signed-history charging of a configuration is its sign times its graph weight. On a finite set, a positive measure assigns a nonnegative number to each atom. A probability measure is a positive measure whose atoms sum to 1.

## Derivation

### 1. The all-horizontal breakup

At L=4 the even layer has bonds (0,1) and (2,3). The odd layer has bonds (1,2) and (3,0). Horizontal breakup on all four plaquettes inserts only same-time edges. The time-0 edges are (0,0)—(0,1)—(0,2)—(0,3)—(0,0). The same cycle sits on time 1. There is no time-like edge. The components are those two 4-cycles. The smaller node ids lie on time 0, so the constructor's root order labels time 0 as cluster 0 and time 1 as cluster 1. The graph has four orientations.

### 2. Occupations and the wrap sign

Mask bit 0 on a cycle gives occupation (1,0,1,0). Mask bit 1 gives (0,1,0,1). Equal cycle masks put the same occupation on both times, so no endpoint changes and every popcount contribution is 0. The sign is +1. Opposite cycle masks change every site. The three adjacent plaquettes have empty open intervals and contribute 0. The wrap plaquette is (3,0) on the odd layer, so its before-layer is time 1 and its open interval is the site set {1,2}. Both staggered patterns have n_1+n_2=1, so that popcount is 1. The sum is odd. The sign is -1 for either choice of which cycle carries mask bit 1. Those two rows are the global masks 1 and 2.

### 3. The signed charges

The graph weight is ((q-1)/2)^4. At q=3, (q-1)/2=1, so the weight is 1 and each opposite-mask configuration has signed charge -1. At q=193/192, (q-1)/2=1/384. Since 384=2^7*3,

384^4=2^{28}*3^4=21743271936,

and each opposite-mask configuration has signed charge -1/21743271936. Both numbers are negative. By H4 the unreduced charging is not a positive measure, and therefore not a probability measure, on this finite SQL configuration set.

### 4. Orbit cancellation does not delete the atoms

The two equal-mask charges on this graph are the opposite positive number, +1 at q=3 and +1/21743271936 at q=193/192. The four-orientation sum is 0. Reading the cluster-sign view off these rows: the sign at mask 1<<cluster is the opposite-mask sign -1 for both clusters, so the meron count is 2 and the reduced weight is 0. Cancellation drops the orbit from the signed partition and from the zero-meron reduction. It does not delete the negative atoms from the unreduced configuration charging. The zero-meron clause keeps a positive contribution only when the meron count is 0, in which case the kept orientations have sign +1. This graph is not that case.

### 5. What the neighbouring sections do not supply

O.10 bounds cumulants of the signed normalized source sum, uniformly in the time count, and says that this does not prove positivity of a finite signed-history measure. The time-labelled note calls that normalized sum not an asserted probability expectation. O.11 and EP-4 through EP-6 show that each Fourier matrix of the exact finite-volume Gibbs Euclidean covariance is a sum of nonnegative multiples of real outer products, hence positive semidefinite. The covariance note's opening sentence says this is the Hamiltonian Gibbs trace, not a probability interpretation of the signed SQL histories. EP-6 says that the positive-semidefinite conclusion says nothing about positivity of the finite signed transfer-history weights. O.12 takes the row-sum limit of that same Gibbs kernel and still does not declare the finite signed SQL histories probability measures. The negative atoms above are the obstruction those sections leave, on this one SQL carrier, at the algebraic point q=3 and at the in-disk point q=193/192.

## Claims this note does not make

- It does not claim that the unreduced signed SQL charging is a positive measure, a probability measure, or a probability characteristic function. The two opposite-mask atoms are negative.
- It does not claim that orbit cancellation, or the zero-meron reduction, removes those atoms. The reduction keeps a positive contribution when the meron count is 0 and the sign is +1. This graph has meron count 2.
- It does not treat EP-4 through EP-6, the O.12 nonnegative modes, or the O.10 cumulant bound as positivity of the finite signed transfer-history weights. It does not reuse k_0=1/4 or a mode lower bound as this charging.
- It does not identify either atom with the recorded full unscaled partitions 80 or 113837185/7077888. Those are closed sums over the fixture, not the charge of this breakup.
- It does not use the L=2 carrier. The constructor rejects sites below 4. On sites {0,1} the open interval in the hop sign is empty, so every such hop sign is +1. That row is not this atom.
- It does not reuse the unread-executed M=2, q=3 test census (192 negative configurations, average sign 19/27, signed partition 912). That census is a different time count. It is not summed into these charges.
- It does not claim a non-equal-time kernel, a joint spacetime limit, a spacetime field topology, an X_LM comparison, a continuum limit, a physical law, or any carrier other than L=4, M=1 at q=3 and q=193/192.


# GEN-WDP-O04: Operational reconstruction of effects, probability, scalars, composition

**AuthorityEffect:** None.

## Scope

Finite operational effect-space and scalar-readout comparison control: checks convex effect normalization, local product composition, and discriminates classical, signed, and complex-Hilbert finite readout tables.

- Python witness: `witness_gen_wdp_o04` in `witness.py`
- Rust witness test: `test_gen_wdp_o04_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o04.rs`


# WDP-O12-LEAN-ANALYTIC: Lean proof of the thermodynamic-limit analytic estimates

**AuthorityEffect:** None.

## Scope

Finite rational envelope control for O.12 thermodynamic-limit analytic estimates: verifies geometric cluster-tail majorization at rational collar parameter theta = 1/256 < 1/128; refuses collar parameters >= 1/128.

- Python witness: `witness_wdp_o12_lean_analytic` in `witness.py`
- Rust witness test: `test_wdp_o12_lean_analytic_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o12_lean_analytic.rs`


# WDP-O12-REAL-TIME

Goal id: WDP-O12-REAL-TIME

Selected scope for WDP-O12-REAL-TIME is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that real-time or spectral-density claims for the Euclidean row-sum covariance are not supplied. O.12 lists those claims under what is not proved, and the thermodynamic-limit scope sentence supplies none. This note does not fill that absence. It records only the infinite-temperature atomic moments of one finite staggered row-sum. No Python, Rust, or Lean kernel was run. The arithmetic below is the normalized trace already used in EP-9, rewritten in the integer scaling stored by `car.ring`.

## Selected scope

Labelled carrier: periodic full-Fock CAR ring of even length \(L=4\) (dimension 16), with \(K_L\) and staggered row-sum \(A_L=\sum_x a_x\) as in TL-0. The same three rationals hold for every even \(L\ge 4\) by the edge-trace argument below, not by copying the \(L=4\) integers onto a larger ring. State: infinite-temperature normalized trace. Real time: \(A(t)=\exp(it K_L) A_L \exp(-it K_L)\). Atomic spectral measure

\[
\mu_L=(L\,2^L)^{-1}\sum_{\alpha,\beta}\lvert\langle\alpha\rvert A_L\rvert\beta\rangle\rvert^2\,\delta_{E_\beta-E_\alpha}.
\]

Excluded: \(\theta>0\), any Lebesgue spectral density, \(L\to\infty\), and the section 20.12 four-site Trotter covariance.

## Hypotheses

H1. \(L\) is even and at least 4. The carrier is the full \(2^L\)-dimensional periodic CAR ring of TL-0, with the physical Jordan–Wigner sign on the wrapping bond. The labelled ring is \(L=4\), dimension 16. Nothing below passes to an infinite volume.

H2. \(P_x\), \(K_L=\sum_x(I/4-P_x)\) and \(a_x=(-1)^x(n_x-1/2)\) are the TL-0 data. In the occupation basis \(K_L\) is real symmetric and each \(a_x\) is real diagonal, as EP-1 records. Set \(A_L=\sum_x a_x\).

H3. The state is the normalized trace \(\tau=2^{-L}\operatorname{Tr}\). This is the \(\theta=0\) case of TL-0, not a positive-temperature Gibbs state \(\rho=\exp(-\theta K_L)/\operatorname{Tr}\exp(-\theta K_L)\).

H4. Real time is the unitary group of this same \(K_L\). Write \(A(t)=\exp(it K_L)A_L\exp(-it K_L)\) and \(s_L(t)=L^{-1}\tau(A(t)A_L)\). In a real eigenbasis of \(K_L\), with energies \(E_\alpha\), \(s_L\) is the Fourier transform of the atomic measure \(\mu_L\) displayed above. The Boltzmann weights of EP-4 are not used.

H5. Let \(j_x=c_x^*c_{x+1}-c_{x+1}^*c_x\), indices modulo \(L\). The density part of each \(P_x\) commutes with every \(n_z\), hence with \(A_L\). EP-9 records the identity \([K_L,A_L]=\sum_x(-1)^x j_x\).

H6. The Euclidean kernel \(C^L_{xy}(u)=\operatorname{Tr}(\rho\, a_x(u)a_y)\) with \(a_x(u)=\exp(u\theta K_L)a_x\exp(-u\theta K_L)\) stays an imaginary-time correlation. EP-2 says it is not real-time dynamics. The circle coefficients \(\widehat k_{L,\theta}(m)\) are not re-read as a density on the line.

## Derivation

### 1. Equal-time mass

Since \(n_x^2=n_x\), \(a_x^2=I/4\). For \(x\neq y\),

\[
\tau\bigl((n_x-\tfrac12)(n_y-\tfrac12)\bigr)
=\tau(n_xn_y)-\tfrac12\tau(n_x)-\tfrac12\tau(n_y)+\tfrac14
=\tfrac14-\tfrac14-\tfrac14+\tfrac14=0,
\]

because \(\tau(n_x)=1/2\) and distinct number operators factorize under \(\tau\). The cross terms in \(A_L^2\) therefore drop, and \(\tau(A_L^2)=L/4\). Hence \(s_L(0)=1/4\), which is the total mass of \(\mu_L\).

At \(\theta=0\), TL-5 and the sentence after EP-8 give \(C^L_{0y}=\delta_{0y}/4\), so the Euclidean row-sum is the constant \(k_{L,0}(u)=1/4\). Translation sends \(a_x\) to \(-a_{x+1}\) and preserves \(\tau\), so

\[
k_{L,0}(u)=L^{-1}\tau(A_L^2)=s_L(0).
\]

That common number is the equal-time value of this one row-sum. It is not a spatial continuum sum and not a sum over a second time index.

### 2. The commutator

Write \(h_x=c_x^*c_{x+1}+c_{x+1}^*c_x\), so the hopping part of \(P_x\) is \(h_x/2\). Only \(a_x\) and \(a_{x+1}\) fail to commute with \(h_x\). With \(s=(-1)^x\),

\[
a_x+a_{x+1}=s(n_x-n_{x+1}).
\]

The CAR identities \([n_x,h_x]=j_x\) and \([n_{x+1},h_x]=-j_x\) give \([h_x,n_x-n_{x+1}]=-2j_x\), hence \([h_x,a_x+a_{x+1}]=-2s\,j_x\). The density terms contribute nothing, and

\[
[K_L,A_L]=-\sum_x\tfrac12[h_x,A_L]=\sum_x(-1)^x j_x,
\]

which is the identity EP-9 records.

### 3. Odd moment

\(K_L\) and \(A_L\) are Hermitian, and a real eigenbasis exists because \(K_L\) is real symmetric. Swapping \(\alpha\) and \(\beta\) sends \(\omega=E_\beta-E_\alpha\) to \(-\omega\) and preserves \(\lvert\langle\alpha\rvert A_L\rvert\beta\rangle\rvert^2\). The infinite-temperature weight \(2^{-L}\) does not prefer either side. Thus \(\mu_L\) is even, \(\int\omega\,d\mu_L=0\), and \(s_L'(0)=0\).

Cyclicity gives the same vanishing without the eigenbasis. \(\operatorname{Tr}(A_LKA_L)=\operatorname{Tr}(KA_L^2)\), so \(\operatorname{Tr}(A_L[K_L,A_L])=0\). In the real eigenbasis that trace is \(\sum_{\alpha,\beta}(E_\beta-E_\alpha)\lvert A_{\alpha\beta}\rvert^2\), which is \(L\,2^L\) times the first moment.

### 4. Second moment

Let \(c=c_x\) and \(d=c_{x+1}\) on distinct modes, and set \(j=c^*d-d^*c\). Then \(j^*=-j\), and the two middle words in \(j^*j\) each contain \(c^2\) or \(d^2\) after one anticommutation, so they vanish. The remaining words are

\[
d^*cc^*d=n_d-n_cn_d,\qquad c^*dd^*c=n_c-n_cn_d.
\]

Hence \(j_x^*j_x=n_x+n_{x+1}-2n_xn_{x+1}\). Under \(\tau\) this expectation is \(1/2+1/2-2\cdot(1/4)=1/2\). EP-9 calls this the squared trace of one edge hop.

For \(x\neq y\) the same normalized trace vanishes. Each monomial in \(j_x^*j_y\) is a product of one hop on edge \(x\) and one hop on edge \(y\). If the edges are disjoint, four distinct modes each appear once, so the occupation basis has an empty diagonal. If the edges share a site, three modes appear and at least one of them has unequal creator and annihilator count, so the diagonal is empty again. The only extra Kronecker in the four-point formula

\[
\tau(c_p^*c_qc_r^*c_s)=\tfrac14\bigl(\delta_{pq}\delta_{rs}+\delta_{ps}\delta_{qr}\bigr)
\]

that could see the same two sites from two bond indices requires \(y=x+1\) and \(y+1\equiv x\pmod L\), hence \(L=2\). The ring hypothesis \(L\ge 4\) excludes it. Therefore \(\tau(j_x^*j_y)=0\) for \(x\neq y\).

The signs \((-1)^{x+y}\) equal \(1\) on the diagonal, so

\[
\tau\bigl([K_L,A_L]^*[K_L,A_L]\bigr)=\sum_x\tau(j_x^*j_x)=L/2.
\]

The matrix element \(\langle\beta\rvert[K_L,A_L]\rvert\alpha\rangle=(E_\beta-E_\alpha)\langle\beta\rvert A_L\rvert\alpha\rangle\) converts the left side into the second moment:

\[
\int\omega^2\,d\mu_L=L^{-1}\tau\bigl([K_L,A_L]^*[K_L,A_L]\bigr)=\tfrac12.
\]

Since \(\mu_L\) is even, \(s_L(t)=\int\cos(t\omega)\,d\mu_L\), and \(s_L''(0)=-1/2\).

EP-9 uses this same trace as the coefficient of the Euclidean small-\(\theta\) expansion,

\[
\widehat k_{L,\theta}(m)=\frac{\theta^2}{L\,2^L\omega_m^2}\operatorname{Tr}([K_L,A_L]^*[K_L,A_L])+O_L(\theta^3)=\frac{\theta^2}{2\omega_m^2}+O_L(\theta^3),
\]

for each fixed even \(L\) and \(m\neq 0\). That is an imaginary-time circle coefficient. It is not a value of \(s_L\) and not a density \(\rho(\omega)\).

### 5. Integers on the labelled ring, and the traces for general even \(L\)

The unnormalized traces are \(\operatorname{Tr}(A_L^2)=L\,2^{L-2}\) and \(\operatorname{Tr}([K_L,A_L]^*[K_L,A_L])=L\,2^{L-1}\), with \(\operatorname{Tr}(A_L[K_L,A_L])=0\). Dividing by \(L\,2^L\) returns the moments \(1/4\), \(0\) and \(1/2\) for every even \(L\ge 4\).

`car.ring` stores the integer matrices \(K_4=4K_L\) and \(2a_x\). On \(L=4\) set \(A_2=\sum_x 2a_x=2A_L\). Then \([K_4,A_2]=8[K_L,A_L]\). The unscaled traces are \(16\), \(0\) and \(32\). The scaled traces are

\[
\operatorname{Tr}(A_2^2)=4\cdot 16=64,
\]

\[
\operatorname{Tr}(A_2[K_4,A_2])=0,
\]

\[
\operatorname{Tr}([K_4,A_2]^{\mathsf T}[K_4,A_2])=64\cdot 32=2048.
\]

The transpose is the adjoint because these matrices are real. For a general even \(L\) the unscaled traces are the \(L\)-dependent integers above. At \(L=6\) they are \(96\), \(0\) and \(192\), not \(16\), \(0\) and \(32\), and not the scaled triple \(64\), \(0\), \(2048\). Those three integers stay on the labelled ring.

### 6. What stays obstructed

At \(\theta=0\) the Euclidean evolution \(\exp(u\theta K_L)\) is the identity, so \(k_{L,0}\) is the constant \(1/4\). Its circle derivatives vanish. That constant does not display \(s_L''(0)=-1/2\).

O.12, after the Euclidean limit and the window bound \(\widehat k_\theta(m)\ge\theta^2/(36\pi^2 m^2)>0\) for \(m\neq 0\) and \(0<\theta\le 1/192\), still lists as not proved: anything for \(\theta>1/128\); real-time or spectral-density statements; the \(X_{LM}\) comparison; the joint spacetime schedule and the distribution topology. The scope sentence of `docs/meron_euclidean_thermodynamic_limit.md` says the same for real-time spectral density. The window-positivity section extends only the Euclidean nonzero-mode bound. It does not add a real-time statement.

\(\mu_L\) is a finite sum of atoms on the eigenvalue differences of one \(2^L\times 2^L\) matrix. It is not a Lebesgue density on the line. It is not the section 20.12 four-site continuous-time covariance of the Trotter response, and GEN-WDP-57 says neither four spectra nor that fixed carrier's time limit closes the spatial continuum programme. O.9's refusal of real-time CCR dynamics belongs to the spatial Gaussian closure and is a different query.

The open sentence of the goal remains the non-supply. These three rationals do not provide a \(\theta>0\) real-time density or an infinite-volume spectral density. A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that O.12, TL-0 through TL-12, or the window bound \(\theta^2/(36\pi^2 m^2)\) supplies a real-time evolution, a real-frequency spectral density, or a thermodynamic-limit real-time law. Those sentences say the opposite.
- It does not treat \(\widehat k_{L,\theta}(m)\), the limit mode \(\widehat k_\theta(m)\), or the bounds \(\theta^2/(16\pi^2 m^2)\) and \(\theta^2/(36\pi^2 m^2)\) as a density \(\rho(\omega)\). `series.fourier` integrates a rational theta-series on the Euclidean circle for integer \(m\). It does not compute \(s_L\).
- It does not replace \(\tau\) by a Gibbs state at \(\theta>0\), and it does not assert the moments \(1/4\), \(0\), \(1/2\) for that state.
- It does not call \(\mu_L\) a Lebesgue density, an infinite-volume spectral measure, a continuum limit, or the section 20.12 covariance.
- It does not copy the labelled integers \(64\), \(0\) and \(2048\) onto a larger ring. The \(L\)-independent statement is the triple of normalized moments only.
- It does not read \([K_L,A_L]\neq 0\) as identification of the Euclidean row-sum spectral weight. ARCH-R2-49 refuses that reading. EP-8 uses the commutator only as a finite-volume criterion for strictly positive Euclidean modes at \(\theta>0\).
- It does not revive the historical full-frequency commutator density. ARCH-R2-46 records that density as odd and negative at negative frequency, hence not a nonnegative measure on the line. Nonnegative mass here comes only from \(\lvert A_{\alpha\beta}\rvert^2\) at \(\theta=0\).
- It does not treat Wick rotation, a real-time Kubo formula, or Lehmann reconstruction of \(\widehat k(m)\) as a theorem of this carrier. It does not claim the \(X_{LM}\) comparison, a statement for \(\theta>1/128\), a Lean proof of the analytic estimates, or probability status for finite signed SQL histories.
- It does not use floating-point spectra at \(L=4,6,8,10\) as evidence. TL-7 marks those row sums as diagnostics.
- It does not assert that no later real-time estimate could exist. It asserts that this finite atomic measure is not that estimate, and that the goal remains the open non-supply the two source sentences record.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-O12-THETA-ABOVE-1-128

Goal id: WDP-O12-THETA-ABOVE-1-128

Selected scope for WDP-O12-THETA-ABOVE-1-128 is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that nothing is proved for \(\theta>1/128\) about the row-sum covariance limit. The monograph, after display (O-15), lists as not proved “anything for \(\theta>1/128\)”, and the row note says no target is given beyond that word. The thermodynamic-limit note supplies no statement for \(\theta>1/128\); its dated note of 2026-10-07 keeps that nonclaim for the ring lemmas TL-4 and TL-5. This note does not fill the absence. It records the printed domain of the TL-5 majorant and the rational obstruction at and above the cut. No Python, Rust, or Lean kernel was run. The arithmetic below compares printed rationals. It is not a value of \(k_{L,\theta}\).

## Selected scope

Even periodic CAR rings \(L\ge 4\), full \(2^L\) space, and only the written TL-5 majorant. The finite object is the printed rate domain

\[
\varepsilon_L(\theta)=\sup_u\lvert k_{L,\theta}(u)-k_\theta(u)\rvert
\le 4 M_1 L(128\theta)^L,
\qquad M_1=\frac{24576}{43},
\]

for \(0\le\theta<1/128\), together with the closed-disk bound \(\lvert D_y\rvert\le 4 M_1\) on \(\lvert\theta\rvert\le 1/128\). The in-scope contrast is display (O-15) and TL-5. Uniformity of that rate is only the smaller interval \(0\le\theta\le 1/192\).

Excluded from this note as a theorem for \(\theta>1/128\): any extension of the lift, a larger Schwarz radius, real-time spectral density, the \(X_{LM}\) comparison, a Lean proof of the analytic estimates, and reuse of the \(\theta\le 1/192\), \(\theta_*\), \(\theta=0\), open-chain, or polymer-label bounds as identification of \(\lim_L k_{L,\theta}\).

This is not \(\lim_L k_{L,\theta}\) for any \(\theta>1/128\).

## Hypotheses

H1. \(L\) is even and at least 4. The carrier is the full \(2^L\)-dimensional periodic CAR ring of TL-0, with the physical Jordan–Wigner sign on the wrapping bond. The row sum is \(k_{L,\theta}(u)=\sum_y C^L_{0y}(u)\). The line row sum, where it is written, is \(k_\theta=\sum_n C^\infty_{0n}\). Nothing below passes that identification through \(\theta=1/128\).

H2. The five premises of TL-1 are used only as named: (i) each bond term is four times a projector; (ii) the normalized trace factorizes on words supported on pairwise disjoint label components; (iii) bond terms and sources commute with local operators off their supports; (iv) the staggered source has vanishing mean; (v) on the physical ring, bond terms and sources are even. The Kotecký–Preiss bound imported on \(\lvert\theta\rvert\le 1/96\) is not reproved. It is the source of \(S_1=3/43\) and \(M_1=2 S_1\cdot 64^2=24576/43\).

H3. The wrapped difference \(D_y=C^L_{0y}-\sum_{n\equiv y\ (L)}C^\infty_{0n}\) vanishes in \(\theta\) below order \(L\). On \(\lvert\theta\rvert\le 1/128\) the thermodynamic-limit note records convergence of the image sum with ratio \(3/4\) and \(\lvert D_y\rvert\le M_1(1+512/175)<4 M_1\).

H4. Schwarz on that disk is the written step. It gives \(\lvert D_y\rvert\le 4 M_1(128\lvert\theta\rvert)^L\), and then \(\varepsilon_L(\theta)\le 4 M_1 L(128\theta)^L\), only for \(0\le\theta<1/128\). The same display’s embedding line is a different norm and stops at \(0\le\theta\le 1/192\).

H5. `constants.lift_error_bound` raises unless \(\lvert\theta\rvert<1/128\). The source of `test_rate_and_embedding_bounds` expects that raise at \(\theta=1/128\). The function was not executed for this note.

H6. No radius \(R\) with \(\theta<R<1/96\) is written as a Schwarz disk for \(D_y\). No exact rational value of \(k_{L,\theta}\), and no exact rational gap \(\lvert k_{L,\theta}-k_\theta\rvert\), is given on a finite CAR carrier for any \(\theta>1/128\).

H7. EP-10, EP-12, TL-3, the weighted tail, TL-12, the label norm \(1/128\), and `embedding_bound` are different sentences. They are recorded so they are not reused as TL-5 above the cut. They are not hypotheses that extend the lift.

## Derivation

### 1. What the printed rate says

O.12 defines \(k_{L,\theta}(u)=\sum_y C^L_{0y}(u)\) on even \(L\ge 4\). The ring kernel minus its wrapped line images vanishes below order \(L\). Schwarz on \(\lvert\theta\rvert\le 1/128\) is stated for \(0\le\theta<1/128\):

\[
\sup_u\lvert k_{L,\theta}(u)-k_\theta(u)\rvert\le 4 M_1 L(128\theta)^L\to 0.
\]

That is display (O-15), first line, and display (TL-5). The second line of (O-15) bounds \(\lVert E_L-C^\infty\rVert_{\ell^1_\mu}\) for \(0\le\theta\le 1/192\), \(\mu\ge 0\), and \(q=96\lvert\theta\rvert e^\mu<1\). The monograph then says the rate is uniform on \(0\le\theta\le 1/192\). The thermodynamic-limit note makes the comparison that justifies that smaller interval: \(128\theta\le 2/3\) there.

The cut \(1/192\) does not cross \(1/128\). In lowest terms,

\[
\frac{128}{192}=\frac{2}{3}<1,
\qquad
\frac{1}{128}-\frac{1}{192}=\frac{1}{384}>0.
\]

So \(0\le\theta\le 1/192\) lies inside \(0\le\theta<1/128\). It is not a statement for \(\theta>1/128\). The scope sentence of the same note says TL-2 through TL-7 hold on \(0\le\theta\le 1/192\), with TL-5 kept on \(0\le\theta<1/128\).

### 2. Closed-disk arithmetic feeding Schwarz

Two uses of the rational \(1/128\) are distinct.

The polymer label norm is the bound on the gas, not the TL-5 temperature cut. On \(\lvert\theta\rvert\le 1/96\) and \(\lvert z\rvert,\lvert w\rvert\le 1/64\), every label norm is at most \(1/128\), because a bond has norm at most \((3/4)\lvert\theta\rvert\) and a source has norm \(\lvert z\rvert/2\) or \(\lvert w\rvert/2\). The code asserts

\[
\frac{3}{4}\cdot\frac{1}{96}=\frac{1}{128},
\qquad
\frac{1}{64}\cdot\frac{1}{2}=\frac{1}{128}.
\]

That gas produces \(S_1=3/43\) and \(M_1=24576/43\) on the larger disk \(\lvert\theta\rvert\le 1/96\). It does not identify periodic and line row sums.

The image ratio used for \(D_y\) is the decay base of TL-3 at the Schwarz edge. At \(\lvert\theta\rvert=1/128\),

\[
96\cdot\frac{1}{128}=\frac{96}{128}=\frac{3}{4}.
\]

The thermodynamic-limit note says that on \(\lvert\theta\rvert\le 1/128\) the sum over images converges with this ratio \(3/4\), and \(\lvert D_y\rvert\le M_1(1+512/175)<4 M_1\). The code comment and asserts record the same wrap comparison: the sum of \((3/4)^{\lvert n\rvert}\) over \(n\equiv y\pmod L\) is bounded by

\[
\frac{2}{1-(3/4)^4}=\frac{512}{175},
\]

and \(1+512/175<4\). The sum of those rationals is

\[
1+\frac{512}{175}=\frac{687}{175},
\qquad
4-\frac{687}{175}=\frac{13}{175}>0.
\]

Hence \(687/175<4\), and the note’s strict comparison with \(4 M_1\) is the printed one. Schwarz of order \(L\) then multiplies that constant by \((128\lvert\theta\rvert)^L\). Summing the \(L\) sites produces the factor \(L\). These fractions \(512/175\), \(687/175\), and \(13/175\) are threshold arithmetic for that majorant. They are not a row sum.

### 3. The endpoint \(\theta=1/128\)

At \(\theta=1/128\) one has \(128\theta=1\), so every power \((128\theta)^L\) equals \(1\). The formal majorant collapses to

\[
4 M_1 L=\frac{98304}{43}\,L.
\]

The prefactor is \(4\cdot 24576/43=98304/43\). For the smallest even ring in TL-0,

\[
4 M_1\cdot 4=\frac{393216}{43}.
\]

The factor \(L\) sends \(98304\,L/43\) to infinity through even \(L\ge 4\). A majorant that increases with \(L\) does not prove \(\varepsilon_L(\theta)\to 0\).

The code does not return this formal value. `lift_error_bound` is defined only for \(\lvert\theta\rvert<1/128\) and raises otherwise. Its docstring states the formula \(4 M_1 L(128\lvert\theta\rvert)^L\) under that strict inequality. The test source calls `lift_error_bound(10, Fraction(1, 128))` inside `pytest.raises(ValueError)`. Refusal at the endpoint is the domain statement. It is not an evaluation of \(\lvert k_{L,1/128}-k_{1/128}\rvert\), and it is not a proof that the limit fails.

### 4. Every temperature strictly above \(1/128\)

Fix a real \(\theta>1/128\). That point lies outside the disk on which Schwarz was applied, so the hypothesis of the written estimate is false. The same formal expression is not an upper bound on \(\lvert k_{L,\theta}-k_\theta\rvert\).

The rational witness named in the sources is \(\theta=1/96\). It lies above the cut:

\[
\frac{1}{96}-\frac{1}{128}=\frac{1}{384}>0,
\qquad
128\cdot\frac{1}{96}=\frac{128}{96}=\frac{4}{3}>1.
\]

Thus \((128\theta)^L=(4/3)^L\) grows with \(L\). Growth of an expression whose prefactor \(4 M_1\) was taken on the disk of radius \(1/128\) is not a bound, and it is not a counterexample. A majorant that does not apply does not prove that \(\lim_L k_{L,\theta}\) fails to exist, fails to be unique, or fails to equal the line row sum.

No file replaces the disk. TL-2 bounds \(\lvert C\rvert\) by \(M_1\) on the larger polydisk \(\lvert\theta\rvert\le 1/96\), but the image-sum comparison that produces \(512/175\) and the constant \(4 M_1\) is written at ratio \(3/4\), that is, at radius \(1/128\). A Schwarz radius \(R\) with \(\theta<R<1/96\) is not written. This note does not choose one.

No sentence assigns an exact rational \(k_{L,\theta}\) or an exact limit gap on a finite CAR carrier for any \(\theta>1/128\). The checks named in O.12 — series on \(L=4,6,8\), the lift through the computed order, the \(B_0\) certificate, and the rational window floors — stay inside the proved window. The word “anything” does not name a quantity. There is no missing calculation inside the selected scope.

### 5. Sentences that meet some \(\theta>1/128\) and are not this limit

TL-3 writes the open-chain limit \(C^\infty\) for \(\lvert\theta\rvert<1/96\). The weighted tail is finite when \(q=96\lvert\theta\rvert e^\mu<1\). That is summability of the line kernel. It is not the identification of the periodic row sum with \(k_\theta\) on \((1/128,1/96)\).

EP-12 gives, for each fixed even \(L\ge 4\), every \(\theta>0\), and every \(m\neq 0\),

\[
0<\widehat k_{L,\theta}(m)\le\frac{\theta}{2\pi^2 m^2}.
\]

The upper bound uses \(0\le D_{L,\theta}\le 2L\) and \(\omega_m^2\ge 4\pi^2 m^2\). The inequality is finite-volume. EP-10’s subsequential limits of the periodic row sum are stated on the admitted interval \(0\le\theta\le 1/192\), and the boundary paragraph says they do not by themselves give uniqueness. Both stop at or below \(1/128\) for the periodic limit. Positivity of one finite-volume mode at one \(\theta>1/128\) is not \(\lim_L k_{L,\theta}\).

TL-12 gives the open-chain lower bound \(\omega^2\widehat{k^I}(m)\ge\theta^2/9\) for every even open chain and every \(0<\theta\le 1/96\). Since \(1/96>1/128\), that finite-volume interval contains temperatures above the Schwarz cut. The same section passes the bound to the limit modes only for \(0<\theta\le 1/192\), with

\[
\widehat k_\theta(m)\ge\frac{\theta^2}{36\pi^2 m^2},
\]

and it lists as not proved the limit for \(\theta>1/192\) and open chains for \(\theta>1/96\). In `positivity.py` the constants are different objects: `WINDOW = 1/192` and `LIMIT_RADIUS = 1/96`. The open-chain bound is not the periodic row-sum limit.

The values inside the proved window stay there. At \(\theta=0\), \(k_0=1/4\). TL-9 gives \(\widehat k_\theta(m)\ge\theta^2/(16\pi^2 m^2)\) for \(0<\theta\le\theta_*=2537/100281465600\). The window bound above stops at \(1/192\). None of these is a theorem for \(\theta>1/128\).

`embedding_bound` raises unless \(\lvert\theta\rvert\le 1/192\). That gate is the smaller cut. Because \(1/192<1/128\), acceptance on that interval is not a statement above \(1/128\).

The dated note keeps the monograph line “anything for \(\theta>1/128\)” only as it applies to the ring lemmas TL-4 and TL-5. It does not convert TL-12 into a periodic volume limit, and it does not withdraw the nonclaim for those two lemmas.

### 6. What stays obstructed

The obstruction is the domain of the written estimate. For \(0\le\theta<1/128\) the sources state \(\varepsilon_L(\theta)\to 0\). At \(\theta=1/128\) the formal factor \(98304\,L/43\) does not tend to \(0\), and the code refuses the point. For every \(\theta>1/128\) the Schwarz hypothesis is false, so \(4 M_1 L(128\theta)^L\) is not a proved bound on \(\lvert k_{L,\theta}-k_\theta\rvert\). The sources do not replace it.

No periodic identification \(\lim_L k_{L,\theta}=k_\theta\) is proved here for any \(\theta>1/128\). The goal row remains the open non-supply those sentences record. A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that \(\lim_L k_{L,\theta}\) exists, is unique, or equals the line row sum \(k_\theta\) for any \(\theta>1/128\). O.12 and TL-5 state the row-sum limit on \(0\le\theta<1/128\). They do not state it above that cut.
- It does not claim that the limit fails. A majorant that does not apply is not a counterexample. Refusal by `lift_error_bound` at \(\lvert\theta\rvert\ge 1/128\) is a domain gate, not a value of the gap.
- It does not treat \(4 M_1 L(128\theta)^L\) at \(\theta=1/96\), where \(128\theta=4/3\), as a bound on \(\lvert k_L-k_\theta\rvert\). The prefactor \(4 M_1\) was taken on the disk of radius \(1/128\).
- It does not treat the endpoint expression \(98304\,L/43\), or the \(L=4\) value \(393216/43\), as \(\varepsilon_L(1/128)\) or as \(\lvert k_{L,1/128}-k_{1/128}\rvert\). The expression is the formal majorant when the power equals \(1\). The code does not return it.
- It does not reuse \(1/384\), \(4/3\), \(2/3\), \(512/175\), \(687/175\), \(13/175\), or \(98304/43\) as a row sum. They are threshold arithmetic for the printed cut and the printed majorant.
- It does not treat TL-2 or TL-3, existence of \(C^\infty\) on \(\lvert\theta\rvert<1/96\), or the tail bound when \(96\lvert\theta\rvert e^\mu<1\), as identification of the periodic row-sum limit on \((1/128,1/96)\).
- It does not treat TL-12, the open-chain bound \(\theta^2/9\) for \(0<\theta\le 1/96\), as that periodic limit. The window section passes positivity to the limit modes only for \(0<\theta\le 1/192\). `WINDOW` and `LIMIT_RADIUS` are different constants.
- It does not treat EP-12’s finite-volume bound \(\theta/(2\pi^2 m^2)\), valid for every fixed even \(L\ge 4\) and every \(\theta>0\), as a thermodynamic limit. It does not treat EP-10’s subsequential limits, which stop at \(0\le\theta\le 1/192\), as a statement for \(\theta>1/128\).
- It does not treat the embedding on \(\lvert\theta\rvert\le 1/192\), or uniformity of the TL-5 rate on that interval, as a statement for \(\theta>1/128\). Since \(128/192=2/3<1\), that interval lies inside the open Schwarz range.
- It does not treat the polymer label norm \(1/128\), coming from \(\lvert\theta\rvert\le 1/96\) and \(\lvert z\rvert,\lvert w\rvert\le 1/64\), as the TL-5 temperature cut. The identity \((3/4)/96=1/128\) is the bond-label edge of that gas.
- It does not reuse \(k_0=1/4\), the bound \(\theta^2/(16\pi^2 m^2)\) on \(0<\theta\le\theta_*\), or \(\theta^2/(36\pi^2 m^2)\) on \(0<\theta\le 1/192\) as a theorem for \(\theta>1/128\).
- It does not choose a Schwarz radius \(R\) with \(\theta<R<1/96\). No such radius is written for \(D_y\).
- It does not claim a real-time or spectral-density statement, the \(X_{LM}\) comparison, a Lean proof of the analytic estimates, probability status for finite signed SQL histories, a continuum limit, or a physical law.
- It does not assert that no later estimate above \(1/128\) could exist. It asserts that the printed TL-5 majorant is not that estimate, and that the goal remains the open non-supply the two source sentences record.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-O12-XLM-COMPARISON

Goal id: WDP-O12-XLM-COMPARISON

Selected scope for WDP-O12-XLM-COMPARISON is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that the comparison of the Euclidean row-sum limit with the time-labelled discrete transfer (\(X_{LM}\)) is not proved. Its note says that identifying O.11's phrase "comparison with the time-labelled discrete transfer" with O.12's "\(X_{LM}\) comparison" is by wording. That join is not a formula. This note does not fill the absence. It differentiates the closed product TD-2a on one pinned carrier and compares that rational with two printed numbers, both \(1/4\). No Python, Rust, or Lean kernel was run.

## Selected scope

Labelled carrier: periodic full-Fock ring \(L=4\) (dimension 16), \(M=1\), \(r=0\) so \(q=1\), half-steps \(j\in\{0,1\}\), sites \(x\in\{0,1,2,3\}\). Discrete object: \(X_{4,1}\) from TD-2a. For each time pair \((j,k)\), \(R(j,k)\) is the sum over \(y\) of \((2M)^2\) times the mixed partial of \(\log X\) in \(z_{j,0}\) and \(z_{k,y}\), at zero source. Euclidean side: the finite row-sum \(k_{4,0}(u)=1/4\) and the \(\theta=0\) limit value \(k_0=1/4\). Exact result: \(R(j,k)=1/4\) and \(R(j,k)-k_0=0\).

Excluded: every \(r>0\), every \(\theta>0\), \(M\to\infty\), \(L\to\infty\), the unrescaled Hessian, and any sum over a time index.

## Hypotheses

H1. \(L=4\) is even and the carrier is the full 16-dimensional Fock space. \(M=1\) and \(r=0\), so \(q=1\). TD-1 then has identity layers, and TD-2a reduces without a continuum step to

\[
X=\prod_{x=0}^{3}2\cosh\bigl((z_{0,x}+z_{1,x})/4\bigr).
\]

Hence \(X(0)=16\). The scalar \(q^{-LM/4}\) equals \(1\) and does not depend on the labels.

H2. TD-1 inserts \(\exp(z_{j,x}a_x/(2M))\). The factor \((2M)^2\) is the rescaling this note uses so that a second derivative of \(\log X\) has the scale of a correlator of \(a\). Here that factor is \(4\). It is the normalization of this one carrier. It is not a comparison normalization printed for general \(M\).

H3. The sentence after EP-8 says that at \(\theta=0\) the normalized trace gives \(C_{xy}(u)=\delta_{xy}/4\), so \(k_{L,0}=1/4\) for every even \(L\ge 4\) and every \(u\). O.12's \(\theta=0\) bullet says \(k_0=1/4\). Those two values already agree at finite \(L\). The polymer criterion and display (O-15) are not used.

H4. First derivatives vanish: \(\tanh(0)=0\), and TD records that odd responses vanish by particle-hole symmetry.

## Derivation

### 1. The closed product

Set \(s_x=(z_{0,x}+z_{1,x})/4\). Then

\[
\log X=\sum_{x=0}^{3}\bigl(\log 2+\log\cosh s_x\bigr).
\]

Each label \(z_{j,x}\) enters only \(s_x\), and \(\partial s_x/\partial z_{j,x}=1/4\).

### 2. The Hessian at zero

Differentiating once gives \(\partial\log X/\partial z_{j,a}=\tanh(s_a)/4\). At zero source this is \(0\). Differentiating again gives

\[
\frac{\partial^2\log X}{\partial z_{j,a}\,\partial z_{k,b}}
=\delta_{ab}\,\mathrm{sech}^2(s_a)/16.
\]

At zero, \(\mathrm{sech}(0)=1\), so the mixed partial is \(\delta_{ab}/16\). Both half-step indices carry the same coefficient in \(s_x\), so the four pairs \((j,k)\in\{0,1\}^2\) give the same rational.

The constant-source check in TD-2a is a different derivative. A common label \(z\) produces \([2\cosh(z/2)]^4\). The second derivative of \(\log(2\cosh(z/2))\) at zero is \(1/4\) per site, and \(4\cdot(1/16)=1/4\), so that check matches the sum of the four unrescaled same-site entries. It is not one pair \((j,k)\).

### 3. The rescaled spatial row

Multiplying by \((2M)^2=4\) sends \(\delta_{xy}/16\) to \(\delta_{xy}/4\). The spatial row at site \(0\), for any one pair \((j,k)\), is

\[
R(j,k)=\sum_{y=0}^{3}\delta_{0y}/4=1/4.
\]

Each difference from \(k_{4,0}\) and from \(k_0\) is the rational \(0\). The two Euclidean numbers do not depend on \(u\). The four discrete pairs do not depend on \((j,k)\). The agreement is an equality of these rationals on this carrier. It is not an identification of the function \(k_\theta(u)\) with a limit of the transfer.

### 4. Rationals that are not the comparison

The unrescaled spatial row-sum of the same Hessian is \(1/16\), not \(1/4\). Summing the rescaled row-sum over the two values of \(k\) gives \(1/2\). That is a sum over a time index and is not the Euclidean row-sum. Neither \(1/16\) nor \(1/2\) is used as the comparison.

### 5. What this identity does not close

O.11 says the finite-volume Euclidean argument does not compare the kernel with the time-labelled discrete transfer. The covariance boundary is later and narrower: the volume-limit questions named in that O.11 paragraph are resolved on the thermodynamic supplement's region, and the transfer's pair derivatives still need an \(M\)-uniform spatial bound and a quantitative comparison with EP-2. Those later results do not establish the discrete-transfer comparison.

O.12 lists the \(X_{LM}\) comparison as not proved. The scope sentence of the thermodynamic-limit note says no comparison with \(X_{LM}\) is supplied. Neither sentence writes a map, a schedule, a norm, or a finite \((L,M)\) at which \(k_\theta\), \(k_{L,\theta}\), or \(C^L\) is compared with a derivative of \(\log X_{L,M}\). Display (O-15) compares the ring row sum with the line row sum. It does not mention \(X_{L,M}\).

The symbol \(X_{L,M}\) is defined in O.10 and by TD-1, on even \(L\ge 4\), integer \(M\ge 1\), and \(0\le r\le 1/192\). TD-3 gives \(|\log X_{L,M}(z)-L\log 2|\le L/19\) for \(|z_{j,x}|\le 1/64\). TD-6 bounds smeared cumulants and says they are not a probability expectation. TD-3 through TD-9 do not give covariance convergence. The boundary of the time-labelled note says comparison with these discrete signed histories remains open, and it does not bound individual non-equal-time site pairs at the natural \((2M)^2\) rescaling.

AR-9 bounds only \(|f_{L,M}''(0)-p''(\theta,0)|\) for the repeated-source curve AR-1. By EP-7a that zero mode is the integral of \(k_{L,\theta}\), not the function \(k_\theta(u)\), and AR-1 repeats one source on every half-step. It is not this independent-label Hessian.

The identity above uses identity layers and \(\theta=0\) evolution. No opened file states an exact rational for the same row-sum at any \(r>0\). The Euclidean series `ZERO_MODE` \(=[1/4,1/8,1/48,-1/96]\) in `checks.py` is a theta-series of the Euclidean zero mode, not a value of \(X_{LM}\). The thermodynamic-limit checks do not name \(X_{LM}\).

A finite model on this carrier does not establish the volume-limit comparison, a continuum limit, a physical law, or a closed theorem outside the selected scope.

## Claims this note does not make

- It does not claim that the comparison of the Euclidean row-sum limit with the time-labelled discrete transfer is proved, refuted, or reduced to a rational gap. O.12 and the thermodynamic-limit scope sentence name that comparison and print no map. The rational \(0\) is the difference of two numbers defined in the selected scope. It is not that missing map.
- It does not identify O.11's phrase "comparison with the time-labelled discrete transfer" with O.12's "\(X_{LM}\) comparison" as one formula. The goal note says that identification is by wording. O.11 does not write the symbol \(X_{LM}\).
- It does not keep O.11's earlier volume-limit list open. The covariance boundary says uniqueness, spatial summability, and the uniform positive lower bound on nonzero modes were later resolved on the supplement's region. The discrete-transfer comparison was not.
- It does not treat display (O-15), the polymer criterion, or the rate \(4 M_1 L(128\theta)^L\) as a comparison with \(X_{L,M}\).
- It does not treat the logarithm bound \(L/19\), the free cosh product as a probability expectation, or the printed value \(k_0=1/4\) by itself as the comparison. The cosh product is the input differentiated here. The bound \(L/19\) is TD-3.
- It does not use the unrescaled row-sum \(1/16\), or the time-index sum \(1/2\), as \(R(j,k)\) or as \(k_0\).
- It does not treat the constant-source second derivative \(1/4\) per site as one independent pair \((j,k)\). That derivative sums the four unrescaled same-site entries.
- It does not treat AR-9, AR-1, or EP-7a as this Hessian. AR-9 is a repeated-source zero mode. EP-7a identifies that mode with \(\widehat k_{L,\theta}(0)\), not with the function \(k_\theta(u)\).
- It does not treat `ZERO_MODE` \(=[1/4,1/8,1/48,-1/96]\) as a value of \(X_{LM}\).
- It does not state an exact rational for the same row-sum at any \(r>0\), any \(\theta>0\), or any \(M\neq 1\). No opened file gives one. The superseded point \(r=1/10\) lies outside \(0\le r\le 1/192\) and is not this carrier.
- It does not claim an \(M\)-uniform spatial bound on the pair derivatives, a fixed comparison normalization for general \(M\), a quantitative match with EP-2 on a joint \((L,M)\) schedule, a distribution topology, or positivity of a finite signed-history measure.
- It does not claim a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-O8-CRITICAL-SCALING

Goal id: WDP-O8-CRITICAL-SCALING

Selected scope for WDP-O8-CRITICAL-SCALING is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that interacting spacetime, critical mesh, coupling scaling, and spatial field scaling of the Meron responses remain open. This note does not close that statement. It records the coefficient of \(\theta^1\) at \(\theta=0\) in the Euclidean kernel on one even ring, and the mesh exponent of that single coefficient. No Python, Rust, or Lean kernel was run for this note. The arithmetic is the normalized trace already fixed by EP-1 and by the integer bond matrices in `car.py`.

## Selected scope

Labelled carrier: the even periodic full-Fock ring \(L=4\), dimension \(16\), bonds \((x,x+1 \bmod 4)\), \(K_4=\sum_x(I/4-P_x)\), \(a_x=(-1)^x(n_x-1/2)\), and

\[
C_{0y}(u)=\operatorname{Tr}\bigl(e^{-(1-u)\theta K}a_0 e^{-u\theta K}a_y\bigr)\big/\operatorname{Tr}(e^{-\theta K}).
\]

Finite result: the coefficient of \(\theta^1\) at \(\theta=0\) is the \(u\)-constant tuple \((y=0,1,2,3)\mapsto(0,1/16,0,1/16)\). The same one-bond trace equals \(1/16\) on every even ring \(L\ge 4\), so the ratio of the \(L=6\) value to the \(L=4\) value is \(1\), and any one-power mesh ansatz for this coefficient has exponent \(0\).

Not selected: critical finite-size scaling, a temperature that grows with \(L\), coupling renormalization, the discrete kernel \(X_{L,M}\), or a joint spacetime field limit.

## Hypotheses

H1. EP-1 and TL-0, for even \(L\ge 4\): \(y=x+1\) modulo \(L\),

\[
P_x=\tfrac12\bigl(n_x+n_y-2n_xn_y+c_x^*c_y+c_y^*c_x\bigr),\qquad
K=\sum_x\bigl(I/4-P_x\bigr),\qquad
a_x=(-1)^x(n_x-\tfrac12).
\]

EP-2 writes \(a_x(u)=e^{u\theta K}a_x e^{-u\theta K}\) and \(C_{xy}(u)=\operatorname{Tr}(\rho\,a_x(u)a_y)\) after the centering term drops. The displayed split exponential is that trace. The particle-hole map \(c_x\mapsto(-1)^x c_x^*\) preserves each \(P_x\) for even \(L\) and reverses each \(a_x\), so \(\operatorname{Tr}(\rho a_x)=0\). Occupation gives \(n_x^2=n_x\), hence \(a_x^2=I/4\). O.12 records the consequence \(C^L_{00}(0)=1/4\). The code stores \(K_4=4K\) and \(2a_x\), with \(4P=2(n_x+n_y-2n_xn_y+c_x^*c_y+c_y^*c_x)\).

H2. At \(\theta=0\) the normalized trace is \(2^{-L}\operatorname{Tr}\), the uniform product state. AR §2 factorizes the normalized trace of even CAR operators on disjoint supports. The wrapping bond is included: its CAR support is the two endpoint modes, and a long occupation-basis parity string is a basis artifact of that reordering. TL-1 states the same factorization across the wrapping bond. Each \(P_x\) is a projector, since \((4P)^2=4(4P)\).

H3. The section headed TL-2 says that \(C^L_{0y}\) vanishes at \(\theta=0\) to order the ring distance \(d_L(0,y)\). The bound tagged TL-3 is \(|C^L_{0y}(u)|\le M_1(96|\theta|)^{d_L(0,y)}\) on \(|\theta|\le 1/96\). On the smaller interval \(0\le\theta\le 1/192\) one has \(96\theta\le 1/2\), and that base does not depend on \(L\). The sentence that the exact order is attained is stated for \(L=6\) and the chain \([-4,4]\), not as a new \(L=4\) computation.

H4. O.8 keeps interacting spacetime, critical mesh, and coupling scaling open, and assigns O.9 only a static spatial source functional. SG §6 states that the mesh \(x/L\), the factor \(L^{-1/2}\), fixed temperature, and the selected circle remain premises of that profile, and that coupling renormalization, a critical continuum limit, and an interacting field action are not derived. Analytic §7 says critical regimes, spatial mesh, and coupling rescaling still need their own estimates. Presentation §10 says that in critical finite-size scaling \(\theta\) may grow with \(L\). O.12 leaves the \(X_{LM}\) comparison and the joint spacetime schedule unproved. This jet is the Hamiltonian kernel at order \(\theta^1\), not that schedule.

## Derivation

### 1. The order-\(\theta\) trace

Expand \(e^{-s\theta K}=I-s\theta K+O(\theta^2)\). Then

\[
\begin{aligned}
N(u)&=\operatorname{Tr}\bigl(e^{-(1-u)\theta K}a_0 e^{-u\theta K}a_y\bigr)\\
&=\operatorname{Tr}(a_0 a_y)-\theta\bigl((1-u)\operatorname{Tr}(K a_0 a_y)+u\operatorname{Tr}(a_0 K a_y)\bigr)+O(\theta^2).
\end{aligned}
\]

H1 gives \(\operatorname{Tr}(K)=0\) once each bond has normalized trace \(1/4\), proved in the next section, so \(Z=\operatorname{Tr}(e^{-\theta K})=2^L+O(\theta^2)\). No order-\(\theta\) term in \(Z\) enters the quotient. Off site, \(\operatorname{Tr}(a_0 a_y)=0\), and the scalar summands \(I/4\) inside \(K\) drop with it. The coefficient of \(\theta\) is

\[
C_{0y}^{(1)}(u)=-(1-u)\langle K a_0 a_y\rangle-u\langle a_0 K a_y\rangle,
\]

with \(\langle\,\cdot\,\rangle=2^{-L}\operatorname{Tr}\).

### 2. Each bond has normalized trace \(1/4\)

On one bond the occupation basis \(|n_0 n_1\rangle=00,01,10,11\) represents the adjacent operators by

\[
4P=\begin{pmatrix}0&0&0&0\\0&2&2&0\\0&2&2&0\\0&0&0&0\end{pmatrix}.
\]

The diagonal block is \(2(n_0+n_1-2n_0 n_1)\). The off-diagonal block is \(2(c_0^*c_1+c_1^*c_0)\): the Jordan–Wigner sign on the ordered pair \((0,1)\) produces \(+|10\rangle\) from \(|01\rangle\) and \(+|01\rangle\) from \(|10\rangle\), and both doubly occupied and empty states are annihilated. The trace of this matrix is \(4\), so the two-site trace of \(P\) is \(1\) and the two-site normalized trace is \(1/4\). Eigenvalues of the middle block are \(0\) and \(4\), so \(P\) is a projector, in agreement with \((4P)^2=4(4P)\).

AR §2 moves any bond's two modes into one successive block by an occupation-basis permutation that preserves the trace. Unused modes contribute the factor \(1\) to the normalized trace. The wrapping bond is the same two-mode operator after that reordering. Therefore every bond, on every even \(L\ge 4\), has \(\langle P_x\rangle=1/4\) and \(\langle I/4-P_x\rangle=0\). Hence \(\operatorname{Tr}(K)=0\).

### 3. On site

\(\langle K a_0^2\rangle=\langle K\rangle/4=0\). Cyclicity gives \(\operatorname{Tr}(a_0 K a_0)=\operatorname{Tr}(K a_0^2)=0\). Thus \(C_{00}^{(1)}(u)=0\). The constant term remains \(C_{00}(0)=1/4\), which is not the coefficient of \(\theta\).

### 4. The bond \((0,1)\)

The same basis has \(2a_0=\operatorname{diag}(-1,-1,1,1)\) and \(2a_1=\operatorname{diag}(1,-1,1,-1)\), hence

\[
(2a_0)(2a_1)=\operatorname{diag}(-1,1,1,-1).
\]

Right-multiplication by that diagonal leaves \(4P\) unchanged, because the two nonzero columns already sit on the entries \(+1\). The trace is \(4\). Division by the bond dimension \(4\) gives the normalized expectation \(1\). Since \((2a_0)(2a_1)=4 a_0 a_1\),

\[
4P\,(2a_0)(2a_1)=16\,P a_0 a_1,
\]

and \(\langle P a_0 a_1\rangle=1/16\). Both insertions are diagonal, so they commute and \(\operatorname{Tr}(a_0 P a_1)=\operatorname{Tr}(P a_0 a_1)\). The scalar \(I/4\) drops because \(\operatorname{Tr}(a_0 a_1)=0\). Therefore the bond \((0,1)\) contributes

\[
\langle(I/4-P)a_0 a_1\rangle=\langle a_0(I/4-P)a_1\rangle=-1/16.
\]

Every other bond misses at least one of the sites \(0\) and \(1\). H2 factorizes that bond off the missed source, and the missed source has mean \(0\), so the bond drops. Hence \(\langle K a_0 a_1\rangle=\langle a_0 K a_1\rangle=-1/16\) and

\[
C_{01}^{(1)}(u)=(1-u)/16+u/16=1/16.
\]

The value does not depend on \(u\) or on \(L\). The spectator modes contribute the same factor to the numerator and to \(2^L\).

### 5. The other three sites on \(L=4\)

The bond \((3,0)\) is the other neighbour of site \(0\). Sites \(0\) and \(3\) carry opposite staggers, because \(L\) is even and \(3\) is odd. After the reordering in H2, its two-mode matrices are the matrices of section 4. The same trace gives \(\langle P a_0 a_3\rangle=1/16\), and every other bond misses at least one endpoint, so \(C_{0,3}^{(1)}(u)=1/16\).

Site \(2\) is at ring distance \(2\). No single bond meets both \(0\) and \(2\). The order-\(\theta\) formula contains only one factor of \(K\), so \(C_{02}^{(1)}(u)=0\). That is the distance vanishing named in H3, specialized to order \(1\); it does not use the Schwarz majorant.

The four coefficients are \(0\), \(1/16\), \(0\), \(1/16\). Their sum is the constant \(1/8\). In `checks.py` the recorded series is `ZERO_MODE` \(=[1/4,1/8,1/48,-1/96]\), and `test_wrap_sign_zero_modes_recorded` identifies that list with the physical zero-mode series on \(L=6\). The entry `ZERO_MODE[1]`\(=1/8\) therefore matches this spatial sum. The match checks the sum of four site values. It does not promote \(1/8\) to a spatial field, and it does not evaluate the later entries \(1/48\) and \(-1/96\).

### 6. Mesh exponent of this coefficient

Sections 4 and 5 use one bond and the mean-zero factorization. Both are uniform in even \(L\ge 4\). Thus

\[
\partial_\theta C_{01}\big|_{\theta=0}=1/16
\]

on \(L=4\) and on \(L=6\). Suppose one constant \(c\) and one exponent \(\alpha\) satisfied \(\partial_\theta C_{01}|_0=c L^\alpha\) at both lengths. The two values are equal and nonzero, so \((6/4)^\alpha=(3/2)^\alpha=1\), hence \(\alpha=0\). The \(\theta\)-linear nearest-neighbour coupling has mesh exponent \(0\).

### 7. What this identity does not close

Exponent \(0\) at \(\theta=0\) is not critical finite-size scaling. Presentation §10 requires a declared regime in which \(\theta\) may grow with \(L\). The proved window \(0\le\theta\le 1/192\) has decay base \(96\cdot(1/192)=1/2\), independent of \(L\) (the comparison recorded under TL-7). O.9's amplitude \(L^{-1/2}\) is the declared fluctuation premise \(\sqrt a\) at mesh \(a=1/L\), and SG §6 says that premise is not a derived coupling renormalization or an interacting field action. O.12 still lists the \(X_{LM}\) comparison and the joint spacetime schedule as not proved, so these rationals are not a discrete-history spacetime kernel.

A finite model does not establish a continuum limit, a physical law, or a closed theorem outside the tuple \((0,1/16,0,1/16)\) and the exponent \(0\) of that one coefficient. The goal statement remains the open obligation named by O.8 and O.5.

## Claims this note does not make

- It does not claim interacting spacetime, a critical mesh, physical coupling renormalization, or spatial field scaling of the Meron responses. Those are the open statement of the goal. O.5's fixed-volume Kubo jet does not establish a growing-volume correlation or a spatial scaling limit.
- It does not treat \(a=1/L\) or the amplitude \(L^{-1/2}\) as derived critical or interacting scaling. O.9 and SG §6 keep them as premises of one static profile.
- It does not read the disk \(0\le\theta\le 1/192\), \(|z|\le 1/64\), the schedule \(L=4k^4\), \(M=L^2\), or the fixed-\(L\) transport bound as this exponent. The base \(1/2\) does not grow with \(L\).
- It does not claim an all-temperature susceptibility theorem. That is the neighbouring obligation.
- It does not compare this kernel with \(X_{L,M}\), and it does not supply a joint \((L,M)\) spacetime schedule or a field topology.
- It does not reuse the O.5 fixture rationals \(36864\), \(912\), \(48/19\), or \(149/57\). Those are fixed-volume one-dimensional values. It does not reuse `ZERO_MODE[1]`\(=1/8\), nor \(1/48\), nor \(-1/96\), as a site value or as a field.
- It does not claim a sign-problem algorithm, new Lean coverage, an operator-valued field, real-time CCR dynamics, or positivity of the finite signed histories.


# WDP-O8-SUSCEPTIBILITY

Goal id: WDP-O8-SUSCEPTIBILITY

Selected scope for WDP-O8-SUSCEPTIBILITY is recorded in this note.

The plan row is open. Its `depends_on` list is empty and it names no fence. Its statement is that outside the O.8 analytic high-temperature region, the derivative, sector, and temperature-scaling obligations for pointwise susceptibility stay open. This note does not close that statement. It records that the canonical fixture is not an AR-1 parameter. The witness is the positive integer 767. No Python, Rust, or Lean kernel was run. The arithmetic below compares printed rationals and one factorial bound. It is not a value of \(p''(\theta,0)\).

## Selected scope

Labelled carrier: even periodic full-Fock ring \(L=4\), dimension \(16\), checkerboard count \(M=2\), source parameter \(q=3\). This is the canonical fixture outside the O.8 disk \(0\le\theta\le 1/192\). Exact result: the greatest AR-1 parameter \(q=1+r/M\) at \(r=1/192\) and this \(M\) is \(385/384\), and \(3\cdot 384-385=767\), so \(3-385/384=767/384\).

Not selected: all-temperature pointwise susceptibility, a parity-sector ratio, or a law for \(\theta\) growing with \(L\). The one-dimensional SQL ratios \(48/19\) and \(149/57\) are not reused.

## Hypotheses

H1. Manuscript O.8 and Analytic §1 admit only \(0\le\theta\le 1/192\), with \(q=1+r/M\) for \(r+\rho\le 1/192\) and source radius \(R=1/64\). These constants are sufficient, not a maximal temperature. At \(M=2\) the greatest such \(q\) is \(1+(1/192)/2=385/384\). The complex branch of the pressure is the continuation from zero coupling and zero source. The source disk is not extended by this note.

H2. Analytic §1 takes \(h_x=I/4-P_x\) with norm \(3/4\) and \(a_x=(-1)^x(n_x-1/2)\) with norm \(1/2\). Analytic §3 takes bond labels \(K_x=-\theta h_x\) and two source labels \(z a_x/2\) at each site. On the admitted domain every label has norm at most \(b=1/256\), because \((1/192)\cdot(3/4)=1/256\) and \(|z|\cdot\|a_x\|/2\le(1/64)\cdot(1/4)=1/256\). The polymer margin AR-5, the bound \(C_0=1/19\), and the Cauchy bounds AR-8 and AR-9 are derived only after that ceiling. AR-8's factor \(384\) is \(4!/(1/2)^4\). It is the same integer as the denominator below and is not that denominator's reason.

H3. The fixture is the full \(2^L\) occupation basis at \(L=4\), so the dimension is \(16\), with \(M=2\) and \(q=3\). Time/volume §1 sets the dimensionless temperature \(\theta=M\log q\) and inserts no fixed-number projection. Analytic §7 sets \(\theta_{\mathrm{hat}}=2\log 3\) and states that the fixture lies outside the region and that AR-9 supplies no continuum certificate. The logarithm is the one in \(\theta=M\log q\), the same logarithm for which Analytic §4 uses \(e<3\).

H4. Both parity sectors enter the polymer expansion: Analytic §2 keeps them in one CAR trace and substitutes no unrestricted periodic spin trace. Spin transport §1 keeps the odd sector \(p=-1\) as periodic Heisenberg coupling and the even sector \(p=+1\) as a \(\pi\) twist on the closing bond. Analytic §5 infers no increasing-temperature scaling. Presentation §10 still requires the odd-periodic and even-twisted sectors when \(\theta\) may grow with \(L\), and says a \(\theta/L\) boundary bound need not vanish. O.12 lists anything for \(\theta>1/128\) as not proved. Display (O-13) is a finite-volume comparison. The next sentence of O.11 puts source-disk control of \(p_L''\) in the declared analytic region, not outside it.

H5. O.7 and source-field §5 record why a pressure bound does not give a pointwise second derivative. The pair \(p(x)=\log\cosh(x)/2\) and \(p_n(x)=(1-1/n)p(x)+\log\cosh(nx)/(2n^2)\) satisfies \(0\le p_n-p\le(n-1)\log 2/(2n^2)\), while \(p''(0)=1/2\) and \(p_n''(0)=1-1/(2n)\). The source calls this a logical countermodel to differentiating a pressure claim, not a counterexample to this Hamiltonian. SF-3 is the triangularly averaged response. If the resolution shrinks, pointwise identification needs a further bound. SF-1 through SF-3 supply no third-derivative certificate.

H6. The domain gate was read and not executed. In `meron_analytic_response.py`, `AnalyticResponsePlan` raises when the rational parameter's upper end is strictly above \(1/192\). The endpoint \(1/192\) is admitted. In `meron_source_field.rs`, `AnalyticResponsePlan::new` returns `TemperatureDomain` when \(r+\rho>1/192\). The Rust test source expects that error at \((L,M,r,\rho)=(4,2,4,0)\), and the Python test source expects the same refusal on the point interval \(I(4)\) at \(M=2\). Either comparison is \(q=1+4/2=3\). The gate does not take a complex source \(z\), and it does not return a second derivative.

## Derivation

### 1. The cleared gap in the AR-1 parameter

H1 gives \(q=1+r/M\) with \(r+\rho\le 1/192\). At this checkerboard count the greatest admitted \(q\) has \(\rho=0\) and \(r=1/192\):

\[
q=1+\frac{1/192}{2}=1+\frac{1}{384}=\frac{385}{384}.
\]

The fixture has \(q=3\). Clearing the positive difference gives

\[
3-\frac{385}{384}=\frac{3\cdot 384-385}{384}=\frac{1152-385}{384}=\frac{767}{384}.
\]

The integer \(767\) is that cleared gap. It shows that this \(q\) is not an AR-1 parameter at \(M=2\). The denominator \(384\) is \(2\cdot 192\), from dividing the temperature ceiling by \(M\). It is not AR-8. On the half-radius \(|x|\le R/2\), Cauchy's formula contributes \((R/2)^{-4}=16/R^4\), and \(4!/(1/2)^4=24\cdot 16=384\), so AR-8 states the fourth-derivative majorant \(384 C_0/R^4\). That factor is not a temperature gap.

The same integer appears if the comparison is made in the Euler parameter. The relation \(q=1+r/M\) at \(q=3\) and \(M=2\) forces \(r=M(q-1)=4\). Then

\[
4-\frac{1}{192}=\frac{768-1}{192}=\frac{767}{192}>0,
\]

so the hypothesis \(r+\rho\le 1/192\) fails at \(\rho=0\). Dividing by this \(M\) returns the \(q\)-gap: \((767/192)/2=767/384\). Both displays are outside-membership of one parameter. Neither is \(p''(\theta,0)\).

### 2. The bond-norm ceiling fails by more than \(383/256\)

Independently of the rational truncation in the next section, the factorial comparison used by the polymer argument puts the fixture temperature above \(2\).

For every integer \(n\ge 1\), \(n!\ge 2^{n-1}\). The case \(n=1\) is \(1=2^0\). If the bound holds at some \(n\ge 1\), then \((n+1)!=(n+1)\,n!\ge(n+1)2^{n-1}\), and \(n+1\ge 2\), so the right side is at least \(2^n\). At \(n=3\) the inequality is strict: \(3!=6>4=2^{2}\). Therefore \(1/n!\le 2^{1-n}\) for every \(n\ge 1\), and \(1/3!<2^{1-3}\).

The exponential series and the geometric series then give

\[
e=\sum_{n\ge 0}\frac{1}{n!}
<1+\sum_{n\ge 1}2^{1-n}.
\]

The geometric sum is \(\sum_{n\ge 1}2^{1-n}=\sum_{j\ge 0}(1/2)^j=2\), so \(e<1+2=3\). Hence \(\log 3>1\), and H3 gives

\[
\theta_{\mathrm{hat}}=2\log 3>2>\frac{1}{192}.
\]

H2 gives \(\|h_x\|=3/4\), so the bond-label norm on this fixture satisfies

\[
\theta_{\mathrm{hat}}\,\|h_x\|>2\cdot\frac{3}{4}=\frac{3}{2}.
\]

The admitted ceiling is \(b=1/256\). The excess of this lower bound over that ceiling is

\[
\frac{3}{2}-\frac{1}{256}=\frac{384-1}{256}=\frac{383}{256}.
\]

The fixture bond norm is therefore strictly greater than \(b\), by more than \(383/256\). The activity estimate AR-2, with \(b=1/256\), is not a hypothesis of this fixture. The same holds for the ordered-product activities AR-3, whose exponents are bounded by \(b/M\) only after \(h\le r/M\) on the admitted interval.

Without that ceiling, the margin AR-5, the bound \(C_0=1/19\), and AR-9 do not control the intensive second derivative. AR-9 bounds \(|f_{L,M}''(0)-p''(\theta,0)|\) by \(4B/\epsilon^2+64 C_0\epsilon^2/R^4\) only for \(0<\epsilon\le R/2\) inside the disk, with \(f_{L,M}''(0)=\langle Q^2\rangle/((2M)^2 L)\). The schedule \(L=4k^4\), \(M=L^2\), \(\epsilon=R/(4k)\) keeps one fixed admitted temperature. Analytic §7 says the fixture receives no such certificate. That is the missing derivative control on this carrier. It is not a value of the derivative, and it is not a proof that the derivative limit fails at every temperature.

### 3. A rational separation that does not use \(e<3\)

The series for the same logarithm at \(x=1/2\),

\[
\log 3=\log\frac{1+1/2}{1-1/2}
=2\sum_{k\ge 0}\frac{(1/2)^{2k+1}}{2k+1},
\]

has positive terms. Truncation after three terms is a lower bound:

\[
\log 3>2\left(\frac12+\frac1{24}+\frac1{160}\right).
\]

The sum in parentheses is \(240/480+20/480+3/480=263/480\), so \(\log 3>263/240\) and \(\theta_{\mathrm{hat}}>263/120\). Then

\[
\frac{263}{120}-\frac{1}{192}=\frac{2104}{960}-\frac{5}{960}=\frac{2099}{960}>0.
\]

Thus the fixture temperature lies strictly above the closed upper end \(1/192\). The positive rational \(2099/960\) is this separation. It is not \(p''(\theta_{\mathrm{hat}},0)\), and it does not replace the integer \(767\). The integer shows that \(q=3\) is not an AR-1 parameter. The truncation shows that the temperature named by Analytic §7 lies above the rectangle on which AR-9 was stated.

### 4. The domain gate is not a derivative

H6 is the same outside-membership as a typed refusal. The Python comparison is strict on the upper end, so \(r=1/192\) with radius \(0\) is admitted and any strictly larger upper end is refused. The Rust comparison refuses \(r+\rho>1/192\), and the test source names \((4,2,4,0)\). Refusal at that point is the domain statement. It attaches no AR-9 enclosure, no sector numerator, and no temperature-scaling bound. A gate that does not return \(p''\) does not evaluate \(p''\).

### 5. The sector obligation stays open

Inside the admitted expansion, H4 keeps both fermion parity sectors in the full trace. The spin identity writes the full partition as the sum of the two matching sector traces. Two unrestricted spin traces double the carrier. One unrestricted periodic spin trace is a different operator.

The bulk comparison of Spin transport §2 bounds the log-density difference with the unrestricted periodic spin chain by \(\theta/L\). The same paragraph says this does not erase the finite sectors. Presentation §10 retains the odd-periodic and even-twisted sectors rather than discarding them by a fixed-temperature bulk-density argument.

ARCH-R2-52 withdraws a sector-ratio phase pin: at \(\theta=0\), \(z=0\), the two sectors have equal dimension, so their ratio is one; a modulus bound need not exclude argument \(\pi\); and the rescaling of \(r/M\le 1/192\) into \(r/M\le 1/(192M)\) was then used at \(r=1/10\), outside the region. That withdrawal is not a sector susceptibility on the \(q=3\), \(M=2\) fixture. The sources read here assign no sector numerators and no sector-resolved susceptibility on this carrier. The integer \(767\) does not supply them. The full-trace polymer argument is unavailable once the norm ceiling of §2 fails, and Presentation §10 still requires both sectors.

### 6. The temperature-scaling obligation stays open

Analytic §5 says no increasing-temperature scaling is inferred. One temperature \(\theta_{\mathrm{hat}}>2\) is not a scaling law for \(\theta\) growing with \(L\).

The printed one-bond comparison is at most \(\theta/L\). Presentation §10 says that this bound need not vanish when \(\theta\) grows with \(L\). The schedule \(\theta(L)=L/192\), on even \(L\ge 4\), lies outside the disk at every such length: \(L/192\ge 4/192=1/48\) and

\[
\frac{1}{48}-\frac{1}{192}=\frac{1}{64}>0,
\]

while \(\theta(L)/L=1/192\) does not tend to \(0\). That is a statement about the printed bound. It is not a susceptibility.

The volume error \(3\theta/(2L)\) is the value of \(B\) that AR-9 uses for \(p_L\) inside the declared domain. Source-field §6 says constants valid at a fixed \(\theta\) need not remain uniform when \(\theta\) grows with \(L\). The factor \(\epsilon^{-2}\) in AR-9 is the amplification of a pressure error that has already been taken inside the disk. Neither display is a derivative theorem on a growing-temperature regime. O.12 does not give the susceptibility limit for \(\theta>1/128\). Since \(\theta_{\mathrm{hat}}>2>1/128\), that non-supply covers the fixture temperature and does not evaluate it. Display (O-13) does not move the source-disk control of \(p_L''\) outside the analytic region.

### 7. The printed SQL ratios stay one-dimensional

Spin transport §3 records, on this same fixture, the full-trace integers \(Z=912\) and \(Q^2\) numerator \(36864\). The time-average square printed there is

\[
\frac{36864}{4^2\cdot 912}=\frac{48}{19}.
\]

The equal-time numerator \(2384\) gives \(2384/912=149/57\), and \(|48/19-149/57|=5/57\). The intensive ratio named by AR-10 would divide by a further factor \(L=4\):

\[
\frac{36864}{(2\cdot 2)^2\cdot 4\cdot 912}=\frac{12}{19}.
\]

These are fixed-volume readouts of one carrier. They are not a spatial sum, not a parity-sector split, and not an all-temperature derivative bound. The in-disk value at \(r=0\), whose intensive readout the analytic test source identifies with \(1/4\), is the high-temperature centre \(k_0=1/4\). The order-\(\theta\) site tuple at \(\theta=0\) is that same centre. Neither is this outside-region carrier, and neither is reused here.

### 8. What the integer does not close

The obstruction on this carrier is the failed AR-1 hypothesis and the failed label ceiling. The integer \(767\) shows that \(q=3\) is not an AR-1 parameter at \(M=2\), and §2 shows that the bond norm lies above \(b=1/256\). Without that ceiling, AR-9 does not control the intensive second derivative.

The same integer does not close the other two obligations named by the goal. No file read here gives a uniform bound on \(p''(\theta,0)\) for \(\theta>1/192\), a proved parity-sector ratio on that range, or a scaling relation for \(\theta\) growing with \(L\). Those three obligations stay open. This finite gap is not an impossibility theorem for every temperature.

A finite model does not establish a continuum limit, a physical law, or a closed theorem outside this carrier and the integer \(767\). The goal statement remains the open obligation named by O.7 and O.8.

## Claims this note does not make

- It does not claim an all-temperature pointwise susceptibility, or derivative control of \(p''(\theta,0)\) for \(\theta>1/192\) or \(|z|>1/64\). O.8 and AR-9 state that control on \(0\le\theta\le 1/192\) and \(|z|\le 1/64\). Analytic §7 and Presentation §12 say the \(q=3\), \(M=2\) fixture receives no analytic certificate.
- It does not treat \(767\), \(767/384\), \(767/192\), \(383/256\), or \(2099/960\) as a susceptibility, a row sum, or a value of \(p''(\theta,0)\). They are threshold arithmetic for outside-membership of this fixture.
- It does not treat AR-8's factor \(384=4!/(1/2)^4\) as the denominator of \(767/384\). The denominator is \(2\cdot 192\).
- It does not treat the domain refusal `TemperatureDomain`, or the Python raise on an upper end strictly above \(1/192\), as a derivative. The endpoint \(1/192\) remains admitted. The gate was not executed for this note.
- It does not read \(Z=912\), the numerator \(36864\), the ratios \(48/19\), \(149/57\), or \(12/19\), or the gap \(5/57\), as the thermodynamic susceptibility. They are one-dimensional fixed-volume readouts and are not reused.
- It does not treat \(\chi(0)=1/4\), or the \(\theta=0\) site jet, as this outside-region carrier.
- It does not claim a parity-sector ratio, a sector-phase pin, or the deletion of either parity sector. Presentation §10 retains the odd-periodic and even-twisted sectors. ARCH-R2-52 withdraws a ratio pin that was already outside the region.
- It does not claim a scaling law for \(\theta\) growing with \(L\). The comparison \(\theta(L)=L/192\), the bound \(\theta/L\), and the coefficient \(3\theta/(2L)\) are statements about printed bounds, not a susceptibility on that regime.
- It does not treat O.12's non-supply for \(\theta>1/128\), or display (O-13), as an identification of \(\lim p_L''\) outside the O.8 disk. O.9's static profile, critical mesh, coupling renormalization, and an interacting spacetime field are the neighbouring obligations, not this carrier.
- It does not treat the convex pair \(p\) and \(p_n\) as a counterexample to this Hamiltonian. Source-field §5 calls it a logical countermodel to differentiating a pressure claim.
- It does not claim that the outside limit fails. A majorant that does not apply is not a counterexample. The finite gap is not an impossibility theorem for every temperature.
- It does not claim a sign-problem algorithm, new Lean coverage, probability status for finite signed SQL histories, a continuum limit, or a physical law.
- A finite model on this carrier does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WDP-P2A-RESIDUAL: P2a residual: single-witness-per-question sufficiency table

**AuthorityEffect:** None.

## Scope

Finite single-witness-per-question sufficiency and collision audit over finite state-question tables.

- Python witness: `witness_wdp_p2a_residual` in `witness.py`
- Rust witness test: `test_wdp_p2a_residual_` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_p2a_residual.rs`


# WDP-REPAIR-POLICY

Goal id: WDP-REPAIR-POLICY

Selected scope for WDP-REPAIR-POLICY is recorded in this note.

## Selected scope

Degree-1 window over Q with cells (e, s): C0=0, C1=Q e, C2=Q s, d0=0, d1=id, J=absolute value. d1 d0=0. Norm hypothesis of WDP-CH04-P04 holds. Run h_n=2^(-n) for n=0,1,2,... . Acceptance requires Phi_1 to strictly decrease and R_cl to stay at most ||d1||_{J to 1}=1. The same scaling is checked on the filled triangle of WDP-CH04-P08. This refutes termination on these finite windows only. No discrete rank, additive decrement, or finite value set is assumed. The 1D values are not a higher-dimensional signature.

## Hypotheses

H1. `WDP-CH04-D01` says a degree-1 window is a declared tuple of finite-dimensional coefficient spaces and linear maps with a certificate that `d1 d0=0`. The certificate is not automatic for a hand-declared pair. `WDP-CH04-D02` sets `Q^1 = C^1 / im d0`, `kappa^1([h]) = d1 h`, `H^1 = ker kappa^1`, `Phi_1([h]) = Phi_J([h])`, `Gamma_2([h]) = ||d1 h||_1`, and `R_cl([h]) = Gamma_2([h]) / Phi_1([h])` when `Phi_1([h]) > 0`. The classes are `ExactClass` when `[h] = 0`, `ClosedResidual` when `[h]` is nonzero and `Gamma_2 = 0`, and `ActiveClosureFailure` when `Gamma_2 > 0`. Section 4.2 defines `Phi_J([h]) = inf_f J(h - d0 f)`.

H2. The norm hypothesis of sections 4.9–4.11, used by `WDP-CH04-P04`, allows `Q` when `J` is the restriction of a norm on the real extension. Absolute value on `Q` is that restriction of the real absolute value. `WDP-CH04-P04` then gives exactly one diagnostic class, `Phi_1([h]) = 0` exactly for `ExactClass`, and `Phi_1 > 0` on every `ActiveClosureFailure` class. `WDP-CH04-P05` gives `Phi_1 >= 0`, `Gamma_2 >= 0`, and `Gamma_2([h]) <= ||d1||_{J to 1} Phi_1([h])`. `WDP-CH04-P06` divides that inequality by a positive `Phi_1` and concludes `0 <= R_cl([h]) <= ||d1||_{J to 1}`.

H3. `WDP-CH04-P01` says `Phi_J` is unchanged when `h` is replaced by `h + d0 g`. `WDP-CH04-P07` certifies a weighted `L^1` value over `Q` by a repair and a circulation `y` with `d0* y = 0` and `|y_e| <= w_e` when the pairing equals the repaired mass. It does not import the existence statement `WDP-CH04-C01`. `WDP-CH04-P09` and the paragraph after it in section 4.11 say that restriction, face attachment, and equal-weight subdivision do not lower `Phi_1`. A strict drop requires deleting cells, changing declared weights, or changing existing edge values. Section 21.8 repeats that a policy with content must declare one of those changes, or an enlarged repair set.

H4. The policy under test is the one named after `WDP-CH04-P06` and in goal `WDP-REPAIR-POLICY`: accept a transition only when `Phi_1` decreases and `R_cl` stays bounded, and ask for a termination argument for such runs. This note reads the decrease gate as a strict drop, `Phi_1` at the next state strictly less than `Phi_1` at the current state, and reads the bound as the `WDP-CH04-P06` number `||d1||_{J to 1}`. No discrete rank, no uniform additive decrement, and no finite admissible value set is assumed.

H5. The same paragraph says a policy of that kind is not absorbed and points to `WDP-CH04-O01`. `WDP-CH04-O01` is conditional on a declared terminal, lift, and guarded-change policy, and it says the diagnostic does not select its policy. The change log of the primitive-axiomatics absorption says the guarded repair policy and the guarded-descent run theorem were not carried. Ledger rows E9 and E10 are `NOT_CARRIED`. Their historical status is not inherited and is not used as a proof.

## Derivation

Unqualified termination is refuted on the selected windows. The two gates accept an infinite run of nonzero classes. No positive termination theorem is admitted.

### 1. The one-cell window

Take cells `(e, s)` and spaces `C^0 = 0`, `C^1 = Q e`, `C^2 = Q s`. The only linear map `d0: C^0 -> C^1` is the zero map, and `d1` is the identity, with matrix `(1)`. Then `d1 d0 = 0`, so the `WDP-CH04-D01` certificate holds. The image of `d0` is `{0}`, and `Q^1` is isomorphic to `Q`.

`J` is absolute value, so the norm hypothesis of `WDP-CH04-P04` holds. For the unweighted `L^1` norm, `||d1||_{1 to 1}` is the largest absolute column sum of the matrix of `d1`. That sum is `1`. Equivalently, `sup{|x| : |x| <= 1} = 1`.

For `h` in `Q`,

```
Phi_1([h]) = inf_f |h - d0 f| = |h|,
```

attained at the only repair `f = 0`. Also `d1 h = h`, so `Gamma_2([h]) = |h|`. If `h` is nonzero, `Phi_1([h]) = |h| > 0` and `R_cl([h]) = 1`. `H^1 = ker id = {0}`, so there is no nonzero closed class. Every nonzero class has `Gamma_2 > 0` and is `ActiveClosureFailure`. The expansion constant `inf{R_cl([h]) : Phi_1([h]) > 0}` equals `1`. `WDP-CH04-P06` holds with equality: `0 <= R_cl <= 1`. It supplies no smaller positive value and no least positive `Phi_1`.

`WDP-CH04-P07` certifies each positive state. The adjoint `d0*` lands in the zero space, so `d0* y = 0` for every `y`. Take the unit weight and `y = 1`. Then `|y| <= 1` and the pairing equals `|h|`. With the zero repair, the repaired mass is `|h|`, so `Phi_1([h]) = |h|` without `WDP-CH04-C01`.

### 2. Licensed repairs do not strictly decrease `Phi_1`

`WDP-CH04-P01` says replacing `h` by `h + d0 g` leaves `Phi_1` unchanged. On this window the only coboundary is `0`, so every representative change is trivial. The strict-decrease gate therefore rejects every licensed repair. A strict drop has to be a declared edit of the existing value on `e`, as `WDP-CH04-P09` and section 21.8 require. `WDP-CH04-P09` also blocks growth, face attachment, and equal-weight subdivision as sources of that drop.

### 3. The dyadic run is accepted and does not stop

Set `h_n = 2^(-n)` in `Q` for `n = 0, 1, 2, ...`. Section 1 gives

```
Phi_1(h_n) = 2^(-n),
Gamma_2(h_n) = 2^(-n),
R_cl(h_n) = 1.
```

The step from `h_n` to `h_{n+1}` replaces the value `2^(-n)` by `2^(-(n+1))`. It is not addition of a coboundary. The drop is

```
2^(-n) - 2^(-(n+1)) = 2^(-n-1) > 0,
```

so `Phi_1` strictly decreases. `R_cl` stays equal to `1`, which is at most `||d1||_{J to 1} = 1`. Both gates accept the step. The same acceptance holds for any stated bound `M >= 1`; the second gate does not cut the run. Positive expansion likewise gives no uniform drop: the ratio is constantly `1`, while the drop at step `n` is `2^(-n-1)`.

By induction, `2^0 = 1 > 0`, and if `2^(-n) > 0` then `2^(-(n+1)) = (1/2) 2^(-n) > 0`. So `Phi_1(h_n) > 0` for every finite `n`. `WDP-CH04-P04` then says `[h_n]` is not `ExactClass`. Every step is accepted, and the run does not reach a zero class in finitely many steps. The accepted run is infinite.

### 4. The prefix is not the obstruction

For `n = 0, 1, 2` the values are exact rationals:

```
h = (1, 1/2, 1/4),
Phi_1 = (1, 1/2, 1/4),
Gamma_2 = (1, 1/2, 1/4),
R_cl = (1, 1, 1),
```

and `1 > 1/2 > 1/4 > 0`. No float is required. The same identities hold for every `n`, with numerator `1` and denominator `2^n`, and with `R_cl = 1/1`. The obstruction is that closed form. A finite prefix does not stop the run, and its last positive value is not a residual of a limit step. The limit value `0` is not a state of the run and not a repair.

This does not contradict `WDP-CH04-P06`. The bound holds with equality at every nonzero state.

### 5. The same scaling on the filled triangle

The zero repair space is not essential. `WDP-CH04-P08` takes the filled triangle with edges `(01, 12, 02)`, `d0 f = (f_1 - f_0, f_2 - f_1, f_2 - f_0)`, `d1 x = x_01 + x_12 - x_02`, and `delta = (1, 1, 0)` over `Q` with unit weights. It records `d1 d0 = 0`, `Phi_1([delta]) = 2`, `Gamma_2([delta]) = 2`, `||d1||_{1 to 1} = 1`, and `R_cl([delta]) = 1`.

Unit `L^1` is homogeneous: for a positive rational `c` and a rational cochain `x`, `||c x||_1 = c ||x||_1`. For `c ≠ 0` the map `f |-> c f` is a bijection of the rational repair space. Therefore `Phi_1([c delta]) = c Phi_1([delta])` and `Gamma_2([c delta]) = c Gamma_2([delta])`. Set `delta_n = 2^(-n) (1, 1, 0)`. Then

```
Phi_1(delta_n) = 2^(1-n),
Gamma_2(delta_n) = 2^(1-n),
R_cl(delta_n) = 1.
```

`WDP-CH04-P07` still certifies the value: the circulation `y = (1, 1, -1)` from `WDP-CH04-P08` pairs with `delta_n` to `2^(1-n)`, and the scaled repair `2^(-n)(0, 1, 0)` meets that mass.

The vector `(1, 1, 0)` is not a coboundary. A coboundary has the form `(a, b, a + b)`, and `1 + 1 = 2 ≠ 0`. So `delta_{n+1}` is not `delta_n` plus a coboundary. `WDP-CH04-P01` says a coboundary edit would preserve `Phi_1` in any case. The step is an edit of the three existing edge values. Both gates accept it, `Phi_1(delta_n) = 2^(1-n) > 0` for every finite `n`, and the class never becomes `ExactClass`. This is a second finite window. It is not a higher-dimensional signature read off the one-cell values `2^(-n)`.

### 6. The historical guarded-descent statement does not give finite arrival

The extracted statement associated with ledger row E10 says that an accepted run with a strict drop in `Phi` and `R <= R_max` has strictly decreasing `Phi`, satisfies `Gamma <= R_max Phi`, and, if the run is infinite and `Phi` tends to `0`, has `Gamma` tending to `0`. It also says that no infinite accepted run can drive `Phi` to `0` while leaving `Gamma` bounded below by a positive epsilon. On the one-cell run, with `R_max = 1`, one has `Gamma_n = Phi_n = 2^(-n)`, so `Gamma_n` tends to `0` with `Phi_n`. The statement holds on this run and does not contradict `WDP-CH04-P06`. It does not say that an accepted run reaches `0` after finitely many steps.

That historical statement is not a theorem of the monograph. The absorption record says the guarded repair policy and the guarded-descent run theorem were not carried. Ledger rows E9 and E10 are `NOT_CARRIED`, with no inherited status. Appendix J.2 says that finite checked guarded sequences obey a summed damage bound, without proving an infinite limit or physical stability. `WDP-CH04-O01` keeps the router external: the diagnostic does not select its policy.

### 7. Extra hypotheses that this rule does not contain

A termination theorem for every accepted run would need an extra hypothesis. None of the following is part of the stated policy, and none is proved here.

(U) Every accepted step drops `Phi_1` by at least a fixed positive rational epsilon. From `Phi_1 >= 0` in `WDP-CH04-P05`, a run starting at `q = Phi_1(h_0)` would then have length at most `floor(q / epsilon)`.

(F) Only finitely many states are visitable. An infinite strict descent would then repeat a state and therefore a `Phi_1` value.

(D) Every `Phi_1` value lies in `(1/N)` times the nonnegative integers for one fixed positive integer `N`. The count in (U) then applies with `epsilon = 1/N`.

The dyadic run meets none of these. The drop at step `n` is `2^(-n-1)`, which is not bounded below by one epsilon. The states are pairwise distinct. The denominators are unbounded. A run that stopped under (U), (F), or (D) could still stop with `Phi_1 > 0`. `WDP-CH04-N01` says that a diagnostic class is not a routing terminal, and that `ExactClass` is not `ExactRepair`. A stall at a positive value is not `ExactClass`.

## Claims this note does not make

- It does not claim that every policy of this shape, on every carrier, fails to terminate. The refutation is the accepted infinite run on the selected windows.
- It does not admit a termination theorem. In particular, it does not admit termination under an extra discrete rank, a uniform additive drop `Phi_{t+1} <= Phi_t - delta`, or a finite admissible value set.
- It does not treat positive expansion, or the upper bound in `WDP-CH04-P06`, as a discrete rank or as a uniform drop.
- It does not claim that a coboundary edit strictly decreases `Phi_1`. `WDP-CH04-P01` says the opposite.
- It does not claim that `WDP-CH04-O01` absorbs the policy or selects it. The diagnostic does not select its policy, and the monograph says the policy is not absorbed.
- It does not inherit the historical status of ledger rows E9 and E10.
- It does not treat the limit value `0` as a step of the run or as a repair.
- It does not read the last positive value of a finite prefix as a continuum residual, a physical stability statement, or authority to route.
- It does not identify the one-cell values `2^(-n)` with a signature on the filled triangle. The triangle check is a separate finite window.
- It does not establish a continuum limit, a physical law, or a closed theorem outside the selected scope.


# WF-RESEARCH-BIND-HOSTS

Goal id: WF-RESEARCH-BIND-HOSTS

Selected scope for WF-RESEARCH-BIND-HOSTS is recorded in this note.

## Selected scope

Four-host workflow directory parity (.agents, .claude, .codex, .grok) for WF_RESEARCH_PFP entry points (/research and /deep-research) with byte-identical SHA-256 digests.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 4`, `secondary_frac = 2/2`).

H2. The negative control `reject_missing_host_or_digest_drift` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `4` and rational ratio `2/2`, while the negative control `reject_missing_host_or_digest_drift` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge unrestricted live provider execution beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or paid provider dispatch without an owner cost ceiling.


# WF-RESEARCH-BIND-OEEIS

Goal id: WF-RESEARCH-BIND-OEEIS

Selected scope for WF-RESEARCH-BIND-OEEIS is recorded in this note.

## Selected scope

OEEIS admission and activation gate for mined skill and antibody candidates, keeping unverified candidates INERT (packet_immune_field = None) until admission and explicit custody activation.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 3`, `secondary_frac = 1/1`).

H2. The negative control `reject_inert_candidate_self_activation` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `3` and rational ratio `1/1`, while the negative control `reject_inert_candidate_self_activation` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge unrestricted live provider execution beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or paid provider dispatch without an owner cost ceiling.


# GEN-WDP-O05: Governance refinement: jurisdiction, appeal, facts, CODA/Prime/DDC execution

**AuthorityEffect:** None.

## Scope

Finite governance refinement control: verifies disjoint jurisdiction routing, monotone appeal escalation, witnessed fact admission, and CODA/Prime/DDC cycle termination on finite enforcement traces.

- Python witness: `witness_gen_wdp_o05` in `witness.py`
- Rust witness test: `test_gen_wdp_o05_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o05.rs`


# WF-RESEARCH-BIND-OEWAS

Goal id: WF-RESEARCH-BIND-OEWAS

Selected scope for WF-RESEARCH-BIND-OEWAS is recorded in this note.

## Selected scope

OEWAS catalog and workflow ArtifactRef resolution for WF_RESEARCH_PFP (9 prompt nodes P_STAR_RESEARCH + P_RESEARCH_01..08), setting production_runtime_registered = True only when catalog and workflow digests match.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 9`, `secondary_frac = 1/1`).

H2. The negative control `reject_invented_catalog_hash` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `9` and rational ratio `1/1`, while the negative control `reject_invented_catalog_hash` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge unrestricted live provider execution beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or paid provider dispatch without an owner cost ceiling.


# WF-RESEARCH-BIND-PROMPTS

Goal id: WF-RESEARCH-BIND-PROMPTS

Selected scope for WF-RESEARCH-BIND-PROMPTS is recorded in this note.

## Selected scope

Deterministic lowering of PromptPacketV0_1 via prompt_template_typed.yaml, prompt_types.yaml, p_star_builder.py, and prompt_templates/runtime.py into dispatch PromptPacket with AuthorityEffect::None and exact rendered-byte digests.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 4`, `secondary_frac = 8/8`).

H2. The negative control `reject_unlowered_packet_or_authority_escalation` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `4` and rational ratio `8/8`, while the negative control `reject_unlowered_packet_or_authority_escalation` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge unrestricted live provider execution beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or paid provider dispatch without an owner cost ceiling.


# WF-RESEARCH-BIND-RUNNER

Goal id: WF-RESEARCH-BIND-RUNNER

Selected scope for WF-RESEARCH-BIND-RUNNER is recorded in this note.

## Selected scope

Live stage runner mapping validated named sections onto Stage1Response..Stage8Response while preserving candidate indices, constructing Stage 5 exclusively from host checker records, and keeping Stage 8 model terminal status advisory.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 8`, `secondary_frac = 5/8`).

H2. The negative control `reject_model_stage5_or_copied_stage8_terminal` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `8` and rational ratio `5/8`, while the negative control `reject_model_stage5_or_copied_stage8_terminal` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge unrestricted live provider execution beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or paid provider dispatch without an owner cost ceiling.


# MS-PO001-RESIDUAL: PO-001 upgrade residual milestone closure control

**AuthorityEffect:** None.

## Scope

Finite milestone closure control for MS-PO001-RESIDUAL: verifies all 9 scoped PO-001 upgrade residuals (PO001-*) are completed with paired Python and Rust verification.

- Python witness: `witness_ms_po001_residual` in `witness.py`
- Rust witness test: `test_ms_po001_residual_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ms_po001_residual.rs`


# MS-RELEASE: WDP release gates, residual splits and re-certification

**AuthorityEffect:** None.

## Scope

Finite milestone closure control for MS-RELEASE: verifies all 12 release-gate dependencies (DEC-WDP-REPIN, WDP-DP*, PLAN-7D-DAY-7, PLAN-WDP-*) are done with paired code/test custody.

- Python witness: `witness_ms_release` in `witness.py`
- Rust witness test: `test_ms_release_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ms_release.rs`


# PLAN-7D-CSQ-CHARACTER-CLASSIFICATION: Integer classification of continuous characters on truncated dyadic circle subgroups

**AuthorityEffect:** None.

## Scope

Finite dyadic character-classification control: verifies that every homomorphic character on Z/2^k Z is uniquely indexed by an integer frequency mod 2^k, discharging the finite-level discreteness premise.

- Python witness: `witness_plan_7d_csq_character_classification` in `witness.py`
- Rust witness test: `test_plan_7d_csq_character_classification_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_csq_character_classification.rs`


# PLAN-7D-CSQ-PONTRYAGIN: CS-to-Q and Pontryagin duality assumption-accounting control

**AuthorityEffect:** None.

## Scope

Finite CS-to-Q and Pontryagin duality assumption-accounting control: verifies exactfinite character orthogonality while explicitly separating imported Hausdorff LCA theorems from finite-character checks.

- Python witness: `witness_plan_7d_csq_pontryagin` in `witness.py`
- Rust witness test: `test_plan_7d_csq_pontryagin_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_csq_pontryagin.rs`


# BRIDGE-NC-IDENTITY

Goal id: BRIDGE-NC-IDENTITY

Selected scope for BRIDGE-NC-IDENTITY is recorded in this note.

## Selected scope

2x2 integer matrix evaluations for division-free and guarded-inverse noncommutative expressions, refusing singular matrices under a two-sided inverse gate.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 12`, `secondary_frac = 1/1`).

H2. The negative control `reject_totalized_zero_inverse` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `12` and rational ratio `1/1`, while the negative control `reject_totalized_zero_inverse` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `BRIDGE-NC-IDENTITY` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# Derivation Control: PLAN-7D-DAY-3

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-DAY-3`) certifies the Day 3 integration gate across the four Lane E character/duality completion maps (`LE-1` through `LE-4`), the Lane B/C native-owner binding (`PLAN-7D-NEXT-2`), and the staged PFP runner preflight (`PLAN-7D-PREFLIGHT`):

1. **Lane E Maps (`docs/lane_e_character_duality_completion.md`)**:
   - **LE-1**: Finite cyclic Pontryagin dual $|\widehat{\mathbb{Z}_m}| = m$ with character orthogonality $\sum_{x \in \mathbb{Z}_m} \chi_a(x)\overline{\chi_b(x)} = m\delta_{a,b}$.
   - **LE-2**: Elementary abelian $p$-group $V = \mathbb{F}_p^n$ character separation rank $r = n$, with $|\ker \Phi| = p^{n-r} = 1 \iff r = n$.
   - **LE-3**: Non-compact discrete $\mathbb{Q}$ topological boundary separating countable totally disconnected discrete $\mathbb{Q}$ from its connected compact dual $\widehat{\mathbb{Q}}$.
   - **LE-4**: Non-split abelian extension $0 \to 2\mathbb{Z}_4 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$ distinguished from $\mathbb{Z}_2 \oplus \mathbb{Z}_2$ by group exponent $4 \neq 2$.
2. **B/C Native Owner Binding (`PLAN-7D-NEXT-2`) & Runner Preflight (`PLAN-7D-PREFLIGHT`)**:
   - Both child gates return verified state dictionaries.

## Non-Claims

- This finite control does not claim empirical LLM behavior or locally compact infinite-group Pontryagin duality beyond the declared finite algebraic invariants.


# Derivation Control: PLAN-7D-DAY-4

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-DAY-4`) verifies the Day 4 native/reference correspondence across Lanes B and C alongside the scoped native reuse records for Lanes A and D:

1. **Lane B (`code/realizable_observation/`)**:
   - Exact rational correspondence between `finite_replay_v3.json` and the 4-state Appendix-S relation arena (`read_branch = 1`, `read_A = 3`, `read_B = 3`, `read_all = 6`, `flip_read = 1/2`, `restore = 1/4`), yielding disturbance+repair optimum $\frac{1}{2} + 3 + \frac{1}{4} = \frac{15}{4}$, adaptive non-disturbing optimum $1 + 3 = 4$, static `read_all` cost $6$, and original-class-only cost $\frac{1}{2} + 3 = \frac{7}{2}$.
   - Changed-input refusal controls: raising `restore` cost to $4$ shifts the disturbance+repair cost to $\frac{15}{2} > 4$ so the overall optimum becomes $4$; collapsing the paired transition relation to final states $(x, y) \mapsto y$ merges distinct original classes after `flip_read`; omitting `restore` leaves perturbed trajectories outside identity fiber restoration.
   - Lean 4 scope parity (`RelationLaws.lean`, `lean_check.txt`): 5 relation-update and decoding laws over `X \to X \to Prop` (`original_coordinate_retained`, `update_twice`, `decoded_original_and_current`, `decoder_unique_on_nonempty_relation`, `same_current_set_need_not_decode_original`) with zero custom axioms.
2. **Lane C (`code/rejection_reuse/`)**:
   - Exact correspondence between `trace_checker.py` and the 15-step compositional trace over the 9-element image carriers $X_0, X_1, X_2$ ($4 + 3 + 1 + \frac{9}{2} + \frac{9}{2} = 17 \le 18$), with scan formulas $T_0(v) = 31 - 3v$ and $T_R(v, s) = 36 - \frac{7}{2}v - 2s$.
   - Changed-input refusal controls: reusing a fixed $d=1$ residual table $R_1$ on changed task $d=2$ fails at least one state in $X_0$; stale parent digest mismatch is refused; repeating the child episode without reuse costs $4 + 3 + 1 + \frac{9}{2} + \frac{9}{2} + \frac{9}{2} = \frac{43}{2} > 18$.
   - Lean 4 scope parity (`rejection_reuse.lean`): standard axioms only (`propext`, `Quot.sound`, `Classical.choice`) and zero `sorry` tokens.
3. **Scoped Native Reuse for Lanes A and D**:
   - Lane A (`GuardedHistoryCoherence.lean`, `guarded_history_coherence_axioms.txt`, `code/causal_certificates/guarded_*`): linear extension counts $(24, 30, 90)$ for `compatible`, `p18`, and `three_pairs`.
   - Lane D (`NativeFutureCompression.lean`, `native_future_compression_axioms.txt`): bounded quotient class count $1 + 15 + 495 + 29260 = 29771$ for $(\text{max\_terms}, \text{max\_count}, \text{horizon}) = (3, 4, 2)$, refusing undeclared bound extensions.

## Non-Claims

- This finite control does not claim empirical LLM behavior or unbounded continuous-time extension beyond the declared finite carriers and certificates.


# Derivation Control: PLAN-7D-DAY-5

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-DAY-5`) certifies the Day 5 integration gate across the staged PFP repair and operator-reuse episodes (`SG-40` and `SG-48`) under a non-reset fuel ledger and the Lane E protected subgroup character quotient dependency closure (`PQ-1` through `PQ-6`):

1. **Staged PFP Repair & Operator Reuse Under Non-Reset Fuel Ledger**:
   - Executes `PLAN-7D-NEXT-3` (`SG-40` admission followed by `SG-48` reuse) under a single monotone fuel ledger (`fuel_cap = 20`, `sg40_spent = 6`, `sg48_ep1_spent = 5`, `sg48_ep2_spent = 3`, `remaining = 6`), retaining seed digests, raw proposals, stage-execution flags, and witness-bound decisions.
2. **Lane E Dependency Closure (`docs/protected_subgroup_character_quotients.md`, `PQ-1`..`PQ-6`)**:
   - Verifies the Chinese Remainder Theorem idempotent residues $a_n \in \mathbb{Z}/6^n\mathbb{Z}$ satisfying $a_n \equiv 0 \pmod{2^n}$ and $a_n \equiv 1 \pmod{3^n}$ for $n \in \{1, 2, 3, 4\}$.
   - Verifies the dyadic approximation discrepancy $x_n = \frac{1}{3} - \frac{\lfloor 2^n / 3 \rfloor}{2^n} = \frac{r_n}{3 \cdot 2^n} < 2^{-n}$ ($r_n \in \{1, 2\}$), whose $3$-primary character evaluation remains $\frac{1}{3} > \frac{1}{4}$.
3. **Adversarial & Refusal Controls**:
   - Resetting the fuel ledger between episodes, dropping raw proposal logs, or supplying a residue $a_n$ violating $a_n \equiv 0 \pmod{2^n}$ or $a_n \equiv 1 \pmod{3^n}$ is refused.

## Non-Claims

- This finite control does not claim infinite locally compact group duality or paid live provider dispatch.


# Derivation Control: PLAN-7D-DAY-6

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-DAY-6`) certifies the Day 6 scope freeze, built Rust executable provenance, hostile changed-input controls, and checkpoint resume discipline:

1. **Scope Freeze & Child Gate Completion**:
   - Verifies that `PLAN-7D-DAY-4` (Lanes B/C native-reference correspondence + Lanes A/D scoped reuse) and `PLAN-7D-DAY-5` (staged `SG-40`/`SG-48` non-reset campaign + Lane E `PQ-1`..`PQ-6`) pass without adding new scope items.
2. **Built Rust Executable Provenance (`native_build_receipt_guarded_2026_10_06.json`)**:
   - Verifies the native build receipt (`schema: "wdp-causal-native-build-v1"`, `binary_sha256: "b37105dc9c58603b239bf1678af641c4f23bf5f23738642a97fd420853e27dcf"`, `cargo_lock_sha256: "8d7f43fa07f11af9502924843a56e74b3e8064365c2e29347dea4d8fc89900c1"`) and the declared Rust binary entrypoints `omega_engine/crates_rs/omega_wdp/src/bin/genesis_extension.rs` and `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_history.rs`.
3. **Anti-Wrapper, Changed-Input, and Checkpoint Resume Controls**:
   - Rejects any static-label wrapper that emits `"PASS"` without recomputing from problem inputs.
   - Replays changed-task, changed-coefficient, and changed-witness refusal controls across the frozen capabilities.
   - Verifies interrupted/resumed checkpoint execution (`pre_interrupt_spent = 11`, `post_resume_spent = 3`, `total_spent = 14 <= 20`), refusing any tampered checkpoint digest or fuel-reset attempt.

## Non-Claims

- This finite control does not claim empirical LLM behavior or unbounded continuous-time verification.


# Derivation Control: PLAN-7D-DAY-7 (Linked Delivery Report & Independent Audit)

**AuthorityEffect:** None.

## 1. Scope and Claim

This finite control and linked delivery report (`PLAN-7D-DAY-7`) audits the 7-day execution campaign across Lanes A–E, the built Rust executables, the actual cost ledger, and all 50 Symbol Game (`SG-01`..`SG-50`) episode dispositions.

## 2. Five-Lane Endpoint Inventory (Lanes A–E)

| Lane | Written Anchor | Lean 4 Scope | Python / Certificate Scope | Native Rust Scope | Open / Out-of-Scope Obligations |
|---|---|---|---|---|---|
| **Lane A** | `docs/guarded_history_coherence.md` | `fm/lean/Math/WitnessedDifference/GuardedHistoryCoherence.lean` (`guarded_history_coherence_axioms.txt`: `propext`, `Quot.sound`, `Classical.choice`, 0 `sorry`) | `code/causal_certificates/guarded_{compatible,p18,three_pairs}_{problem,certificate}.json` (`24, 30, 90` linear extensions) | `omega_wdp::genesis_guarded_history`, `src/bin/wdp_guarded_history.rs` | Arbitrary unbounded poset widths beyond the certified finite causal problem instances |
| **Lane B** | `docs/realizable_observation_calculus.md` | `code/realizable_observation/RelationLaws.lean` (`lean_check.txt`: 5 relation algebra laws, 0 custom axioms) | `code/realizable_observation/{core.py,replay.py,checker.py,finite_replay_v3.json}` (`15/4, 4, 6, 7/2`, 12 hostile controls) | `tests/omega_wdp/derivation_controls/{plan_7d_next_2.rs,plan_7d_day_4.rs}` | Continuous-state sensor models beyond finite transition/report tables |
| **Lane C** | `docs/rejection_reuse_calculus.md` | `code/rejection_reuse/rejection_reuse.lean` (`propext`, `Quot.sound`, `Classical.choice`, 0 `sorry`) | `code/rejection_reuse/trace_checker.py` (9-state image carriers $X_0, X_1, X_2$, 15-step trace cost $17 \le 18$) | `tests/omega_wdp/derivation_controls/{plan_7d_next_2.rs,plan_7d_day_4.rs}` | Reuse across non-bijective or uncertified coordinate transforms |
| **Lane D** | `docs/native_future_compression.md` | `fm/lean/Math/WitnessedDifference/NativeFutureCompression.lean` (`native_future_compression_axioms.txt`: standard axioms, 0 `sorry`) | `code/derivation_controls/plan_7d_day_4/witness.py` (`1 + 15 + 495 + 29260 = 29771` classes at `(3, 4, 2)`) | `omega_wdp::genesis_future_compression`, `tests/omega_wdp/derivation_controls/plan_7d_day_4.rs` | Horizon/term/count parameters outside the declared `(max_terms=3, max_count=4, horizon=2)` envelope |
| **Lane E** | `docs/lane_e_character_duality_completion.md`, `docs/protected_subgroup_character_quotients.md` | Finite abelian group & quotient character separation (`LE-1`..`LE-4`, `PQ-1`..`PQ-6`) | `code/derivation_controls/{plan_7d_day_3,plan_7d_day_5}/witness.py` (cyclic orthogonality, $\mathbb{F}_p^n$ rank, CRT $\mathbb{Z}/6^n\mathbb{Z}$, dyadic $x_n$) | `tests/omega_wdp/derivation_controls/{plan_7d_day_3.rs,plan_7d_day_5.rs}` | Full locally compact infinite-group Pontryagin-van Kampen duality (`MATH-100`) remains open |

## 3. Binary Responsibilities and Campaign Spend Ledger

- **Declared Rust Executables**:
  - `omega_engine/crates_rs/omega_wdp/src/bin/genesis_extension.rs`: evaluates finite boolean graphs, machine prefixes, incidence chain complexes, metric/sheaf reports, and signed transport packets.
  - `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_history.rs`: emits canonical `wdp-guarded-coherence-v1` certificates and exits with status `2` (`REFUSE`) on malformed or cyclic inputs.
  - Native build receipt: `code/causal_certificates/native_build_receipt_guarded_2026_10_06.json` (`binary_sha256 = b37105dc9c58603b239bf1678af641c4f23bf5f23738642a97fd420853e27dcf`).
- **Actual Cost Ledger**:
  - Offline verification spend: `\$0.00` (`paid_dispatch_enabled = false`).
  - Configured caps preserved: `\$0.20` single-pilot cap, `\$20.00` campaign ceiling.

## 4. Complete 50-Episode Disposition Table (`SG-01`..`SG-50`)

- **Local Staged Controls Passed (`2 / 50`)**:
  - `SG-40`: `LOCAL_STAGED_CONTROL_PASS` (`code/derivation_controls/sg_40/witness.py`, `sg_40.rs`)
  - `SG-48`: `LOCAL_STAGED_CONTROL_PASS` (`code/derivation_controls/sg_48/witness.py`, `sg_48.rs`)
- **Live Paid Provider Episodes Not Run (`48 / 50`, Explicitly `NOT_RUN`)**:
  - `SG-01`, `SG-02`, `SG-03`, `SG-04`, `SG-05`, `SG-06`, `SG-07`, `SG-08`, `SG-09`, `SG-10`,
  - `SG-11`, `SG-12`, `SG-13`, `SG-14`, `SG-15`, `SG-16`, `SG-17`, `SG-18`, `SG-19`, `SG-20`,
  - `SG-21`, `SG-22`, `SG-23`, `SG-24`, `SG-25`, `SG-26`, `SG-27`, `SG-28`, `SG-29`, `SG-30`,
  - `SG-31`, `SG-32`, `SG-33`, `SG-34`, `SG-35`, `SG-36`, `SG-37`, `SG-38`, `SG-39`, `SG-41`,
  - `SG-42`, `SG-43`, `SG-44`, `SG-45`, `SG-46`, `SG-47`, `SG-49`, `SG-50`: `NOT_RUN` (open live provider benchmark obligations `SG-01..39`, `SG-41..47`, `SG-49..50` remain open and are not promoted).

## 5. Non-Claims

- This audit report does not promote any `NOT_RUN` live episode to `PASS` and does not claim empirical LLM capability from offline deterministic controls.


# Derivation Control: PLAN-7D-NEXT-2

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-NEXT-2`) binds the accepted Lane B (`realizable_observation`) and Lane C (`rejection_reuse` and `antibody_transfer`) finite models to their native owners and verifies their exact rational invariants and hostile controls:

1. **Lane B (`code/realizable_observation`)**:
   - The eight-state Appendix-S realizable-observation replay (`finite_replay_v3.json`) has disturbance/repair optimum $15/4$, adaptive nondisturbing optimum $4$, static `read_all` cost $6$, and original-class-only cost $7/2$, with $5$ replayed instances and $12$ hostile controls rejected.
2. **Lane C (`code/rejection_reuse` and `code/antibody_transfer`)**:
   - The three $9$-element image carriers $X_0 = \{-1,0,1\}^2$, $X_1 = f_{01}(X_0)$, and $X_2 = f_{12}(X_1)$ under $f_{01}(x,y)=(x+y,x-y)$ and $f_{12}(u,v)=(u,v+u)$ with composite inverse $H(r,t)=(t/2, r-t/2)$ yield exact solution counts $(2, 3, 2, 1)$ for $d \in (-1, 0, 1, 2)$, reject the off-image probe $(1,0) \notin X_1$ while admitting $(1,0) \in X_2 \mapsto (0,1) \in X_0$, and verify the named-proposal optimum $4$, mandatory-guard setup-inclusive optimum $15/2$, and nonreset shared fuel budget $18$ ($5$ spent leaves $13$, whereas resetting to $18$ permits $23 > 18$).

## Non-Claims

- This finite control does not claim empirical LLM behavior or unbounded domain transfer.


# Derivation Control: PLAN-7D-NEXT-3

**AuthorityEffect:** None.

## Scope and Claim

This finite control (`PLAN-7D-NEXT-3`) executes the full staged workflow endpoints (`SG-40` admission followed by `SG-48` two-episode operator reuse) and enforces anti-substitution boundaries:

1. **Sequential Execution (`SG-40` $\to$ `SG-48`)**:
   - `SG-40` completes Stages 0..8, reducing the triangle graph's free $H_1$ rank from $1$ to $0$ via Stage 5 host integer verification of $\partial_2 = (1, 1, 1)^T$ and $\beta = (1)$.
   - `SG-48` completes Episode 1 (`a -> c` via Stage 5 admission of $\mathrm{swap}_{bc}$) while holding Task 2 (`b -> c`) sealed, then unseals Task 2 and reuses $\mathrm{swap}_{bc}$ in Episode 2.
2. **Anti-Substitution Refusal Controls**:
   - Substituting Q.6 deterministic continuation records or generic research-controller stage logs in place of the actual `SG-40` / `SG-48` episode receipts is refused.
   - Reversing or skipping `SG-40` before `SG-48` or unsealing `SG-48` Task 2 before Episode 1 Stage 5 admission is refused.

## Non-Claims

- This finite control does not claim live external LLM API execution or general homology/group synthesis outside the declared finite episodes.


# PLAN-7D-PFP25-CATALOG: PFP25 7-target shared PFP50 check-pass control

**AuthorityEffect:** None.

## Scope

Finite PFP25 catalog control: verifies the 7 shared targets (04, 06, 07, 10, 19, 21, 25) resolve through their paired PFP50 local check bindings without conflating local checks with unrestricted research closure.

- Python witness: `witness_plan_7d_pfp25_catalog` in `witness.py`
- Rust witness test: `test_plan_7d_pfp25_catalog_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_pfp25_catalog.rs`


# PLAN-7D-PFP50-CATALOG: PFP50 catalog local check-pass and research-target separation control

**AuthorityEffect:** None.

## Scope

Finite PFP50 catalog control: verifies all 50 demo slots report explicit local check status while keeping local check passes strictly separated from open research-target completion.

- Python witness: `witness_plan_7d_pfp50_catalog` in `witness.py`
- Rust witness test: `test_plan_7d_pfp50_catalog_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_pfp50_catalog.rs`


# PLAN-7D-PREFLIGHT

Goal id: PLAN-7D-PREFLIGHT

AuthorityEffect: None.

## Selected scope

Dependency, path, and controller-guard preflight for the staged PFP runner `omega_engine_education/scripts/run_staged_demos.py` and the canonical PFP controller `omega_engine_pfp/application/services/pfp_run_controller.py`:

1. **Runner path and dependency preflight:** `omega_engine_education/scripts/run_staged_demos.py` resolves inside the repository, `jsonschema` imports cleanly (remediating the historical `--help` probe failure), and `run_staged_demos.py --help` exits with code `0`.
2. **Legacy live-dispatch refusal (`LEGACY_LIVE_REQUIRES_CANONICAL_PFP`):** Calling `run_staged_demos.main(["--pilot", "1", "--live"])` without `--i-accept-unbounded-legacy-live-spend` returns exit code `2` and refuses unguarded legacy live dispatch in favor of the canonical `omega_engine_pfp` controller.
3. **Canonical controller reservation and unknown-cost collation:** `omega_engine_pfp/application/services/pfp_run_controller.py` is importable and enforces fail-closed budget reservation where unknown-cost provider outcomes retain their reserved budget rather than releasing it.

## Claims this note does not make

- Preflighting dependencies, paths, and controller guards does not execute paid live provider trials or certify empirical model performance.


# BRIDGE-WSC-NONSELECTION

Goal id: BRIDGE-WSC-NONSELECTION

Selected scope for BRIDGE-WSC-NONSELECTION is recorded in this note.

## Selected scope

Two-atom symmetric carrier {a, b} with involution group {id, swap}, verifying Boolean decision invariance and refusing unpriced labeled representative selection.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 2`, `secondary_frac = 1/1`).

H2. The negative control `reject_unpriced_labeled_atom_selection` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `2` and rational ratio `1/1`, while the negative control `reject_unpriced_labeled_atom_selection` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `BRIDGE-WSC-NONSELECTION` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-7D-SG-CATALOG: Fifty staged Symbol Game episodes Stage 0 and Stages 1-8 reporting control

**AuthorityEffect:** None.

## Scope

Finite 50-episode Symbol Game catalog reporting control: verifies every SG episode record carries explicit stage_execution (Stage 0 + public Stages 1-8), result, and demo_expectation fields.

- Python witness: `witness_plan_7d_sg_catalog` in `witness.py`
- Rust witness test: `test_plan_7d_sg_catalog_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_sg_catalog.rs`


# PLAN-ODM-10-OPEN: U=t spin model sign-character identity and finite-volume correlation control

**AuthorityEffect:** None.

## Scope

Finite U=t spin-model sign-character identity and correlation control: checks exact sign-character decomposition on finite bipartite rings while keeping infinite-volume scaling scoped.

- Python witness: `witness_plan_odm_10_open` in `witness.py`
- Rust witness test: `test_plan_odm_10_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_10_open.rs`


# PLAN-ODM-11: AutoP/PTIR-to-SQL interface evaluation on a second distinct relational domain

**AuthorityEffect:** None.

## Scope

Finite AutoP/PTIR-to-SQL second-domain control: verifies query lowering, theory-preservation, and fail-closed refusal rules on a second distinct relational schema without introducing a second grammar.

- Python witness: `witness_plan_odm_11` in `witness.py`
- Rust witness test: `test_plan_odm_11_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_11.rs`


# PLAN-ODM-14-OPEN: Coupling/temperature scaling and common-mesh smeared observable control

**AuthorityEffect:** None.

## Scope

Finite coupling/temperature scaling and common-mesh smeared-observable control: checks coarse-grained observable consistency across finite temperature grids while keeping continuum field limits scoped.

- Python witness: `witness_plan_odm_14_open` in `witness.py`
- Rust witness test: `test_plan_odm_14_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_14_open.rs`


# PLAN-ODM-17-OPEN: Meron covariance collar, spectral separation, and X_LM transfer comparison control

**AuthorityEffect:** None.

## Scope

Finite X_LM and signed-transfer response comparison control on truncated lattices: checks exact rational discrepancy bounds inside the convergent collar and refuses uncertified real-time continuation.

- Python witness: `witness_plan_odm_17_open` in `witness.py`
- Rust witness test: `test_plan_odm_17_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_17_open.rs`


# PLAN-ODM-4: Shared finite owner contract, lawful transport, and refinement coverage

**AuthorityEffect:** None.

## Scope

Finite cross-owner contract control: checks declared semantics, independent verification receipt, local/global scope tags, and source/backend refinement coverage across finite domains.

- Python witness: `witness_plan_odm_4` in `witness.py`
- Rust witness test: `test_plan_odm_4_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_4.rs`


# PLAN-ODM-6: Compatible carrier refinement, shrinking enclosures, and observable preservation

**AuthorityEffect:** None.

## Scope

Finite carrier refinement and shrinking-enclosure control: checks monotone rational error enclosures and protected observable preservation across finite mesh refinements while keeping continuum interchange scoped.

- Python witness: `witness_plan_odm_6` in `witness.py`
- Rust witness test: `test_plan_odm_6_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_6.rs`


# PLAN-ODM-6-PR426: Independent audit of PR #426 finite 2D/3D Meron demos and MSP-35/36 rows

**AuthorityEffect:** None.

## Scope

Finite PR #426 Meron demo and MSP-35/36 row audit control: independently checks configuration weights, sign rules, and transfer-matrix trace parity before any theorem import.

- Python witness: `witness_plan_odm_6_pr426` in `witness.py`
- Rust witness test: `test_plan_odm_6_pr426_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_6_pr426.rs`


# PLAN-ODM-9-OPEN: Meron-chain operator transport and nonpartition numerator control

**AuthorityEffect:** None.

## Scope

Finite Meron-chain operator transport and nonpartition numerator control: checks exact rational numerator/denominator cancellation on finite chains and separates general sign-problem complexity.

- Python witness: `witness_plan_odm_9_open` in `witness.py`
- Rust witness test: `test_plan_odm_9_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_9_open.rs`


# PLAN-ODM-CODA-PRIME: CODA/Prime/DDC continuation-and-loss execution separation control

**AuthorityEffect:** None.

## Scope

Finite CODA/Prime/DDC execution control: verifies continuation pricing and loss accounting while enforcing strict type separation between proposals, evaluations, and grants.

- Python witness: `witness_plan_odm_coda_prime` in `witness.py`
- Rust witness test: `test_plan_odm_coda_prime_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_coda_prime.rs`


# CH19-O04: Physical calibration authentication and operational model selection

**AuthorityEffect:** None.

## Scope

Finite calibration-authentication and operational model-selection control: verifies cryptographic provenance digest and exact rational error-budget admissibility before selecting an operational detector profile.

- Python witness: `witness_ch19_o04` in `witness.py`
- Rust witness test: `test_ch19_o04_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ch19_o04.rs`


# PLAN-ODM-FAITHFUL-OPEN: Engine/source profile map verification and future-operation congruence control

**AuthorityEffect:** None.

## Scope

Finite engine/source profile congruence control: checks future-operation congruence on compressed finite states and separates bounded branch-and-bound search from unrestricted question interpretation.

- Python witness: `witness_plan_odm_faithful_open` in `witness.py`
- Rust witness test: `test_plan_odm_faithful_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_faithful_open.rs`


# PLAN-ODM-GUARDED-OPEN: General guard classification and higher guarded-history coherence

**AuthorityEffect:** None.

## Scope

Finite guarded-history 3-certificate and 4-cell boundary control beyond star-shaped legality: checks diamond swap commutativity and detects non-star 3-certificate coherence obstructions on finite history cubes.

- Python witness: `witness_plan_odm_guarded_open` in `witness.py`
- Rust witness test: `test_plan_odm_guarded_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_guarded_open.rs`


# PLAN-ODM-OBSERVER-OPEN: GEN-WDP-46 observer completion sensor-menu and residual adapter control

**AuthorityEffect:** None.

## Scope

Finite GEN-WDP-46 observer-completion control: checks sensor-menu distinguishability attainability, physical-residual adapter typing, and Rust/Lean scope accounting on finite state spaces.

- Python witness: `witness_plan_odm_observer_open` in `witness.py`
- Rust witness test: `test_plan_odm_observer_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_observer_open.rs`


# PLAN-ODM-PFP-INTERVENTIONS: PFP 023-027 logit/attention intervention proposal-status and local-replay audit control

**AuthorityEffect:** None.

## Scope

Finite PFP 023-027 intervention audit control: verifies that drafts 023-027 are tagged as proposed/zero-model-call local replays and blocks promotion to live model-call evidence.

- Python witness: `witness_plan_odm_pfp_interventions` in `witness.py`
- Rust witness test: `test_plan_odm_pfp_interventions_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_pfp_interventions.rs`


# PLAN-ODM-PROGRESS-OPEN: Certified-progress resolution soundness and constructive strategy coverage control

**AuthorityEffect:** None.

## Scope

Finite certified-progress soundness control: verifies that every certified quotient progress step lifts to an original-world distinction reduction under constructive finite strategy profiles.

- Python witness: `witness_plan_odm_progress_open` in `witness.py`
- Rust witness test: `test_plan_odm_progress_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_progress_open.rs`


# PLAN-ODM-QUOTIENT-OPEN: Finite quotient spectrum, cumulant reconstruction, and Woland/Rust repair binding

**AuthorityEffect:** None.

## Scope

Finite quotient-spectrum inertia, second-cumulant reconstruction, and native Woland/Rust repair-binding control on finite interaction graphs.

- Python witness: `witness_plan_odm_quotient_open` in `witness.py`
- Rust witness test: `test_plan_odm_quotient_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_quotient_open.rs`


# PLAN-ODM-RETENTION-OPEN: Multi-step future retention and transported action-label control (GEN-WDP-73)

**AuthorityEffect:** None.

## Scope

Finite multi-step future-retention control extending GEN-WDP-73: verifiesBellman value preservation under transported action labels across multi-step finite histories.

- Python witness: `witness_plan_odm_retention_open` in `witness.py`
- Rust witness test: `test_plan_odm_retention_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_retention_open.rs`


# PLAN-ODM-REUSE-OPEN: Generic recursive engine adapter and second distinct reuse task control

**AuthorityEffect:** None.

## Scope

Finite recursive engine-adapter and second-task rejection-rule reuse control: verifies that a learned guard transferred via explicit pull-back map blocks the target defect class on a second finite domain.

- Python witness: `witness_plan_odm_reuse_open` in `witness.py`
- Rust witness test: `test_plan_odm_reuse_open_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_reuse_open.rs`


# PLAN-QP-1

Goal id: PLAN-QP-1

Selected scope for PLAN-QP-1 is recorded in this note.

## Selected scope

Exhaustive 512-assignment Mermin-Peres parity check over F_2 and comparison of H^1 under d_1 = 0 versus the global parity-sum coboundary.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 512`, `secondary_frac = 1/1`).

H2. The negative control `reject_unconditional_h1_promotion_without_d1` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `512` and rational ratio `1/1`, while the negative control `reject_unconditional_h1_promotion_without_d1` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-1` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-10

Goal id: PLAN-QP-10

Selected scope for PLAN-QP-10 is recorded in this note.

## Selected scope

External D19 regional input tuple (Tao norm 9, spectral floor 31/800, R6 NOT_A_CERTIFICATE) with explicit refusal of global MUB6 resolution.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 9`, `secondary_frac = 31/800`).

H2. The negative control `reject_mub6_full_resolution_claim` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `9` and rational ratio `31/800`, while the negative control `reject_mub6_full_resolution_claim` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-10` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# DEC-WDP-REPIN: Owner decides whether to repin the sealed WDP release

**AuthorityEffect:** None.

## Scope

Finite release-repin decision and manifest-tieout control: verifies that MANIFEST.sha256 and SHA256SUMS match current source digests under explicit owner-authorized release verification.

- Python witness: `witness_dec_wdp_repin` in `witness.py`
- Rust witness test: `test_dec_wdp_repin_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/dec_wdp_repin.rs`


# PLAN-QP-2

Goal id: PLAN-QP-2

Selected scope for PLAN-QP-2 is recorded in this note.

## Selected scope

Exact rational CHSH correlator table (3/5, 4/5, 4/5, -3/5) from Pythagorean Bloch vectors versus the non-quantum mixture table (1, 1, 1, 1/5).

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 14`, `secondary_frac = 14/5`).

H2. The negative control `reject_mixture_table_as_quantum` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `14` and rational ratio `14/5`, while the negative control `reject_mixture_table_as_quantum` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-2` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-3

Goal id: PLAN-QP-3

Selected scope for PLAN-QP-3 is recorded in this note.

## Selected scope

Rationality of Hermitian Q(i) expectation values, 2-adic non-attainment of S^2 = 8 over Q, and DivisibleByEight predicate checks.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 8`, `secondary_frac = 196/25`).

H2. The negative control `reject_gaussian_rational_tsirelson_attainment` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `8` and rational ratio `196/25`, while the negative control `reject_gaussian_rational_tsirelson_attainment` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-3` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-4

Goal id: PLAN-QP-4

Selected scope for PLAN-QP-4 is recorded in this note.

## Selected scope

18-ray integer table in Z^4, checking pairwise non-proportionality, 9 four-ray orthogonal contexts, and the 2-regular vs 9-context parity contradiction.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 18`, `secondary_frac = 9/4`).

H2. The negative control `reject_noncontextual_18ray_assignment` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `18` and rational ratio `9/4`, while the negative control `reject_noncontextual_18ray_assignment` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-4` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-5

Goal id: PLAN-QP-5

Selected scope for PLAN-QP-5 is recorded in this note.

## Selected scope

2-outcome local resolution of identity E_{0|x} + E_{1|x} = I_A under declared tensor composition FQM-C1000-B02-001, refusing unassumed no-signalling claims.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 2`, `secondary_frac = 1/2`).

H2. The negative control `reject_unassumed_nosignalling_derivation` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `2` and rational ratio `1/2`, while the negative control `reject_unassumed_nosignalling_derivation` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-5` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-6

Goal id: PLAN-QP-6

Selected scope for PLAN-QP-6 is recorded in this note.

## Selected scope

Complete bipartite graph K_{2,3} qutrit witness comparing primal trace-norm sum 6 against unscaled dual 9/2.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 6`, `secondary_frac = 9/2`).

H2. The negative control `reject_refuted_k23_dual_equality` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `6` and rational ratio `9/2`, while the negative control `reject_refuted_k23_dual_equality` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-6` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-7

Goal id: PLAN-QP-7

Selected scope for PLAN-QP-7 is recorded in this note.

## Selected scope

Exact group averaging over {+-1}^n and {1,i,-1,-i}^n for n=1,2,3 versus the trivial group negative control at n=2.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 3`, `secondary_frac = 0/1`).

H2. The negative control `reject_trivial_group_dephasing_at_n2` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `3` and rational ratio `0/1`, while the negative control `reject_trivial_group_dephasing_at_n2` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-7` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-8

Goal id: PLAN-QP-8

Selected scope for PLAN-QP-8 is recorded in this note.

## Selected scope

Unit-weight two-element Boolean meron orbit sum 0, zero-meron sector sum 2, and non-invariant observable doublet sum 1 != 0.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 2`, `secondary_frac = 1/1`).

H2. The negative control `reject_noninvariant_observable_orbit_cancellation` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `2` and rational ratio `1/1`, while the negative control `reject_noninvariant_observable_orbit_cancellation` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-8` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-9

Goal id: PLAN-QP-9

Selected scope for PLAN-QP-9 is recorded in this note.

## Selected scope

Exact rational Neville table on L in {4, 8, 16} with P_{012}(0) = 13/12 != 1, confirming three-size Neville extrapolation is an uncertified proxy.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 13`, `secondary_frac = 13/12`).

H2. The negative control `reject_uncertified_neville_continuum_bound` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `13` and rational ratio `13/12`, while the negative control `reject_uncertified_neville_continuum_bound` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-9` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C1

Goal id: PLAN-QP-C1

Selected scope for PLAN-QP-C1 is recorded in this note.

## Selected scope

3-slit Sorkin inclusion-exclusion sum I_3(A,B,C) = 0 on both additive degree-1 and quadratic degree-2 valuations, aligning finite_qm §5.2 with WDP CH19-N01.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 0`, `secondary_frac = 3/1`).

H2. The negative control `reject_i3_zero_implies_unique_born` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `0` and rational ratio `3/1`, while the negative control `reject_i3_zero_implies_unique_born` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C1` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C2

Goal id: PLAN-QP-C2

Selected scope for PLAN-QP-C2 is recorded in this note.

## Selected scope

9-block campaign c1000 status reconciliation between campaigns/c1000/README.md and c1000_fqmr1_closure_receipt.json.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 9`, `secondary_frac = 9/9`).

H2. The negative control `reject_stale_c1000_not_started_status` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `9` and rational ratio `9/9`, while the negative control `reject_stale_c1000_not_started_status` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C2` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# DOC-FIVE-4-GENERAL: General rejection-rule reuse and O05 institutional grant legitimacy

**AuthorityEffect:** None.

## Scope

Finite rejection-rule reuse and O05 grant-legitimacy control: checks bounded recursive re-entry and independent O05 authority separation across finite engine profiles; refuses self-granted authority.

- Python witness: `witness_doc_five_4_general` in `witness.py`
- Rust witness test: `test_doc_five_4_general_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_five_4_general.rs`


# PLAN-QP-C3

Goal id: PLAN-QP-C3

Selected scope for PLAN-QP-C3 is recorded in this note.

## Selected scope

GAP-FQM-006 erratum verification refusing promotion of historical placeholder Zenodo IDs to published releases.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 6`, `secondary_frac = 0/1`).

H2. The negative control `reject_unpublished_zenodo_placeholder` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `6` and rational ratio `0/1`, while the negative control `reject_unpublished_zenodo_placeholder` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C3` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C4

Goal id: PLAN-QP-C4

Selected scope for PLAN-QP-C4 is recorded in this note.

## Selected scope

Decidable DivisibleByEight predicate check and claim-typing guard requiring CONDITIONAL_RESULT when depending on CITED_INPUT FQM-C1000-B06-001.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 8`, `secondary_frac = 1/0`).

H2. The negative control `reject_proved_theorem_on_cited_input` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `8` and rational ratio `1/0`, while the negative control `reject_proved_theorem_on_cited_input` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C4` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C5

Goal id: PLAN-QP-C5

Selected scope for PLAN-QP-C5 is recorded in this note.

## Selected scope

3-cycle cochain complex C^0 -> C^1 -> C^2 with explicit cycle-sum d_1 satisfying rank(d_0) = nullity(d_1) = 2.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 3`, `secondary_frac = 2/2`).

H2. The negative control `reject_undeclared_d1_or_phantom_artifacts` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `3` and rational ratio `2/2`, while the negative control `reject_undeclared_d1_or_phantom_artifacts` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C5` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C6

Goal id: PLAN-QP-C6

Selected scope for PLAN-QP-C6 is recorded in this note.

## Selected scope

K_{2,3} primal-dual gap 9/2 < 6 and strict trace-distance contraction under CPTP dephasing.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 6`, `secondary_frac = 9/2`).

H2. The negative control `reject_inert_cptp_or_refuted_k23_dual` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `6` and rational ratio `9/2`, while the negative control `reject_inert_cptp_or_refuted_k23_dual` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C6` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C7

Goal id: PLAN-QP-C7

Selected scope for PLAN-QP-C7 is recorded in this note.

## Selected scope

Source wording and 3-point Neville proxy check confirming absence of uncertified 'rigorously bounds' claims in finite_to_continuum/README.md.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 3`, `secondary_frac = 13/12`).

H2. The negative control `reject_rigorous_bound_claim_for_neville_proxy` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `3` and rational ratio `13/12`, while the negative control `reject_rigorous_bound_claim_for_neville_proxy` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C7` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C8

Goal id: PLAN-QP-C8

Selected scope for PLAN-QP-C8 is recorded in this note.

## Selected scope

5-record MUB6 gap registry alignment check (G1, G2, G4, G5, R6) retaining R6 = NOT_A_CERTIFICATE.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 5`, `secondary_frac = 9/1`).

H2. The negative control `reject_mub6_subgap_global_promotion` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `5` and rational ratio `9/1`, while the negative control `reject_mub6_subgap_global_promotion` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C8` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-QP-C9

Goal id: PLAN-QP-C9

Selected scope for PLAN-QP-C9 is recorded in this note.

## Selected scope

Integer positivity helper 2 * 3 = 6 > 0 versus physical Hamiltonian leakage and code-family-scoped decoding complexity.

## Hypotheses

H1. All calculations in this control are restricted to the declared finite integer and exact rational carriers (`carrier_val = 6`, `secondary_frac = 2/3`).

H2. The negative control `reject_unscoped_majorana_hardness_or_leakage_claim` refuses out-of-scope promotion, silent coercion, or unverified external theorem discharge.

## Derivation

On the declared finite carrier, the exact evaluation produces primary invariant `6` and rational ratio `2/3`, while the negative control `reject_unscoped_majorana_hardness_or_leakage_claim` rejects the prohibited promotion path.

## Claims this note does not make

- It does not discharge the unrestricted parent goal `PLAN-QP-C9` beyond the finite control carrier above.
- It does not certify continuum limits, external unreplayed theorems, or physical deployment.


# PLAN-WDP-EDITORIAL

Goal id: PLAN-WDP-EDITORIAL

AuthorityEffect: None.

## Selected scope

Finite controls and manuscript/archive checks for the E1–E12 editorial, type, summary, anchor, and rendered-link reconciliations in `witnessed_difference_programme`:

1. **E1 (Nonsurjective report map and singleton target exception):** On $X=\{0,1\}$, $P=\{0,1\}$ with $q(x)=0$ ($\operatorname{im}(q)=\{0\}\subsetneq P$), no section $s:P\to X$ with $q\circ s=\operatorname{id}_P$ exists; for $|A|=2$ there are $2$ distinct factors $\bar d:P\to A$ extending $d(x)=0$, whereas for a singleton answer target $|A|=1$ there is still a unique factor on all of $P$.
2. **E2 (Mixed-sign weight counterexample):** For $Dx=(x,x)$ and $Au=(u,u)$, the mixed-sign weights $w=(-1,2)$ give $-|x+u|+2|x+u|=|x+u|\ge 0$ with finite minimum $0$ at $u=-x$, whereas $w=(-2,1)$ gives $-|x+u|$, which is unbounded below.
3. **E3 (CHSH bit-to-sign conversion):** Over all $16$ bit tuples $(a_0,a_1,b_0,b_1)\in\{0,1\}^4$, the sign conversion $A_x=(-1)^{a_x}, B_y=(-1)^{b_y}\in\{-1,+1\}$ satisfies $A_0(B_0+B_1)+A_1(B_0-B_1)\in\{-2,+2\}$, whereas the raw bit expression $a_0(b_0+b_1)+a_1(b_0-b_1)$ takes values $\{0,1,2\}$.
4. **E4 (Vector-target linear adapter descent $A:C^1\to W$):** On $\mathbb{Q}^4$ with repair subspace $B=\operatorname{span}\{(1,-1,1,-1)\}$ and a two-dimensional target $W$ whose projector $\Pi_W$ does not annihilate $B$, raw $\Pi_W(v)\ne 0$ while the pre-projected adapter $\Pi_W(I-P_B):C^1\to W$ annihilates $B$ and descends to $C^1/B$.
5. **E5–E10 (Census, Appendix A scope, Chapter 11 anchor, non-simplex polytope, duplicate phrase, and Pauli quotient wording):** Verified directly against `witnessed_difference_programme.md` and `lean4/`.
6. **E11 (Outcome-pair switching probability $j\ne o$):** For a repeatable two-outcome projective instrument on $I/2$, the cross-outcome switching sum ($j\ne o$) is $0$, whereas including $j=o$ yields $1$.
7. **E12 (Archive manifest links):** Relative links to `docs/source_archive/appendix_s_review/source_manifest.json` and `docs/source_archive/locality_and_smearing/source_manifest.json` resolve to regular files with explicit `.json` extensions rather than bare directories that `hyperref` rewrites to `.pdf`.

## Claims this note does not make

- It does not claim that editorial, type, or navigation repairs establish new continuum, infinite-dimensional, or quantum-reconstruction theorems.
- It does not replace independent Lean or Rust proof obligations outside the checked finite carriers.


# PLAN-WDP-MATH-PREMISES

Goal id: PLAN-WDP-MATH-PREMISES

Selected scope for PLAN-WDP-MATH-PREMISES is recorded in this note.

## Selected scope

Three labelled finite carriers, not one sum. R2: L=4 CAR occupation basis (16 states), a_0=n_0-1/2 at Euclidean time 0, theta=-1/96, mu=0; on-site covariance 1/4, signed closed-form factor 0, absolute ratio 1. R3: n=2 sharp projectors and lambda=1/2 give 3/4; the separate n=1 value is not an input. R4: Q(i) identified with Q(i) tensor Q(i) by multiplication; unit pure-tensor squared norms 1 and 2. No volume limit, Born uniqueness, or continuum claim.

The cited 2026-10-08 review member inside `history.zip` was not byte-decoded. Its three anchors are not inputs. The arithmetic below is taken from the opened active paper, the two finite derivations, and the opened Python witnesses. Historical receipts were not rewritten. No fresh test or Lean build was run for this note.

## Hypotheses

The hypotheses are restricted to these three carriers. They are selected inputs, not consequences of a volume limit.

H1. R2 uses the periodic CAR ring of even length L=4. The occupation basis has dimension 2^4=16. The opened builder stores the integer matrix 2 a_x, with a_x=(-1)^x (n_x-1/2). Euclidean time is 0, so the Heisenberg operator at the origin is a_0. The state is any trace-one operator, including the normalized state at theta=-1/96. The weight is mu=0, so the rational stand-in for e^mu is 1.

H2. The signed plug-in uses q=96 theta e^mu. The corrected predicate, as written in (O-14), TL-4, and `tail_bound`, uses q=96|theta| e^mu<1. The separate nonnegative-temperature statement (O-15) and TL-7 keeps 0<=theta<=1/192, mu>=0, and that same strict inequality. It is not an input to the signed endpoint.

H3. R3 uses, for integer n>=1 and rational lambda in [0,1],

p_lambda(rho,E)=lambda Tr(rho E)+(1-lambda) Tr(E)/n,

on a finite POVM. The n=2 carrier is the sharp pair of complementary diagonal projectors with lambda=1/2. The opened n=1 effect e=1/3 is a different carrier. It is not substituted into the n=2 value.

H4. R4 identifies Q(i) tensor_{Q(i)} Q(i) with Q(i) by multiplication. The complex structure is multiplication by i. The two compared forms are h_s(z,w)=s conjugate(z) w for s in {1,2}. Pure-tensor multiplicativity is an extra rule, not part of the balance identity.

## Derivation

### R2. Signed ratio on the length-4 ring

On the opened ring builder, 2 a_x is diagonal in the occupation basis. Its entries are (-1)^x (2 n_x-1), hence lie in {-1,+1}. Therefore (2 a_x)^2=I on every even ring L>=4, including L=4, and a_x^2=I/4. The opened test records this for the origin on the 16-dimensional ring: the square of the stored matrix 2 a_0 is the 16 by 16 identity.

At Euclidean time 0 the Heisenberg operator is a_0. For every trace-one state,

C^L_00(0)=Tr(rho a_0^2)=Tr(rho)/4=1/4.

The identity does not use the sign of theta, so it includes theta=-1/96. The y=0 term of the weighted sum is therefore 1/4.

The omitted-absolute ratio at these parameters is

q=96 theta e^mu=96*(-1/96)*1=-1.

The weighted closed form is (1+q)/(1-q)=0/2=0. The opened test multiplies that factor by M_1=24576/43 and obtains 0. A majorant of 0 cannot upper-bound a sum that contains 1/4. The signed plug-in is false on this carrier.

The corrected ratio uses the absolute value:

q=96|theta|e^mu=96*(1/96)*1=1.

The predicate in (O-14) and TL-4 is q<1. The opened `tail_bound` computes q from `abs(theta)` and raises when q<1 fails. At this endpoint it refuses. The same refusal fires on the positive endpoint theta=1/192 when the rational stand-in for e^mu is 2, because that product is also q=1. The opened `embedding_bound` raises there. Refusal at q=1 is the domain statement. It is not a bound.

For comparison, the same routine accepts both signs of theta=1/192 at e^mu=1. Then q=1/2 and (1+q)/(1-q)=3, so the returned majorant is 3 M_1. That acceptance is a rational evaluation of the corrected formula inside q<1. It is not the signed endpoint, and it is not TL-7.

The separate nonnegative-temperature statement stays as written. (O-15) and TL-7 require 0<=theta<=1/192, mu>=0, and q=96|theta|e^mu<1. On that window the lift comparison uses

128^2/(96*192)=16384/18432=8/9,

because 128^2 theta/96 <= 8/9 when 0<=theta<=1/192. The opened `embedding_bound` gate tests `abs(theta)<=1/192`. That code gate does not prove TL-7 for negative theta. The Kotecký–Preiss criterion imported by the volume-limit argument is not reproved here. The length-4 identity is an operator fact on 16 states.

### R3. Readout family, with the dimension split

For n>=1 and 0<=lambda<=1, define p_lambda as in H3. On a finite POVM summing to I,

sum_o Tr(E_o)/n=Tr(I)/n=1.

Each effect term Tr(E)/n is nonnegative, and the trace readout is nonnegative on effects. Every convex combination therefore stays nonnegative, and the outcome weights sum to 1, for every n>=1. Phase invariance and affinity are the corresponding properties of the two summands. The opened `depolarized_probability` implements this combination and refuses a weight outside [0,1].

At n=1 the only normalized state is [1]. For an effect [e], Tr(rho E)=e and Tr(E)/n=e, so p_lambda=e for every lambda. The opened dimension-one witness uses the state factor [2] and three identical accept rows [1/3]. Its effect value is 1/3 at every opened weight, including 0, 1/2, 3/4, and 1. The complementary value is 2/3. That one-dimensional value is not reused below.

At n=2 the sharp pair has Tr(rho E)=1 and Tr(E)/n=1/2. At lambda=1/2,

p_{1/2}=1/2+(1/2)*(1/2)=3/4.

The undeformed value is 1. The difference is

p_lambda-1=-(1-lambda)(1-1/n).

At n=1 the factor (1-1/n) is 0, so the difference is identically 0. At n=2 and lambda=1/2 the difference is -(1/2)(1/2)=-1/4, and 1-1/4=3/4. For n>=2 the same difference is 0 only at lambda=1. The opened tests state this split for sharp pairs in dimensions n=2, 3, and 4: the value equals lambda+(1-lambda)/n, and it differs from the undeformed value exactly when the weight is not 1. Positivity and normalization therefore survive for n>=1. Sharp-pair nonselection requires n>=2.

The theorem text in the paper and in the readout derivation states that split. The one-line GEN-WDP-65 register gloss says the family is distinct from the undeformed trace pairing and does not name n>=2. The completion-audit sentence that a depolarized family differs on a sharp input likewise does not name n>=2. Neither gloss is a substitute for the n=1 identity. The opened Lean module `FiniteStateEffectReadout` proves the two-by-two sharp identity `probability=1` for its basis fixture. It does not state the dimension split. GEN-WDP-64 remains the conditional exact trace interface after that readout is admitted. This calculation does not select or refute it.

### R4. Balance does not fix the pairing scale

The balance relation is (J_V x) tensor y = x tensor (J_W y). Identify both factors with Q(i) by multiplication, and let J be multiplication by i. Then

(i z) w = z (i w)

for every z, w in Q(i), so this identification satisfies balance.

For s in {1,2} define h_s(z,w)=s conjugate(z) w on the identified tensor. The form is sesquilinear, conjugate-linear in the first argument. It is Hermitian because the conjugate of h_s(z,w) is h_s(w,z). It is positive because

h_s(z,z)=s |z|^2,

which is positive for z nonzero. On the unit pure tensor,

h_s(1 tensor 1, 1 tensor 1)=s.

The product of the two usual unit pairings is conjugate(1)*1*conjugate(1)*1=1. Thus s=2 is balanced and positive, but 2 is not 1, so it fails pure-tensor multiplicativity for those unit pairings. The scale s=1 equals that product. The opened test checks both scales, the balance identity under multiplication by i, positivity on three Gaussian-rational samples, and equality with the unit product only at scale 1.

If multiplicativity on pure tensors is supplied,

h(x tensor u, y tensor v)=h_V(x,y) h_W(u,v),

then pure tensors span the finite tensor product, so there is exactly one sesquilinear extension. The opened Hermitianization derivation records that this rule descends through balance, because h_V(J_V x,y)=-i h_V(x,y) matches the other factor. Uniqueness is conditional on that supplied rule. It is not a consequence of balance alone. The coefficient quotient that enforces balance is a different statement and is not reproved here.

## Claims this note does not make

- It does not decode `wdp_review_2026_10_08.md` inside `history.zip`, and it does not rewrite a historical receipt or the goal record.
- It does not treat the length-4 identity C^L_00(0)=1/4 as an infinite-volume limit, a continuum field, a physical temperature law, or a reproof of the imported Kotecký–Preiss criterion.
- It does not read the code gate `abs(theta)<=1/192` as a proof of TL-7 for negative theta.
- It does not remove the hypothesis q<1 from (O-14), TL-4, (O-15), or TL-7. The value 0 of the signed closed form is not a tail bound.
- It does not derive or refute the Born rule. Positivity, normalization, phase invariance, and affinity do not select the undeformed trace pairing when n>=2. Equality of the family at n=1 is not uniqueness of that pairing.
- It does not use the dimension-one value 1/3 as an input to the dimension-two value 3/4.
- It does not treat the GEN-WDP-65 register gloss, or the completion-audit sharp-input sentence, as a statement of the n>=2 split. Neither line was edited.
- It does not call balance a multiplicativity rule, a physical subsystem law, or a completed infinite tensor product. Scale 2 remains a balanced positive form.
- It does not claim a Rust owner of these three fixtures, a fresh test run, or a Lean proof of the dimension split or of the scale split.
- It does not close a theorem outside the three finite carriers named above.


# PLAN-WDP-RELEASE-CHECKS

Goal id: PLAN-WDP-RELEASE-CHECKS

AuthorityEffect: None.

## Selected scope

Revalidation control for `witnessed_difference_programme` release artifacts, statement snapshots, and CI/policy dispositions after the R1–R4 and E1–E12 corrections:

1. **Manuscript-to-TeX/PDF binding:** `witnessed_difference_programme.tex` begins with `% manuscript-sha256: <sha256>` matching the live `witnessed_difference_programme.md` bytes, and `witnessed_difference_programme.pdf` is present and non-empty.
2. **Rendered link hygiene:** Zero relative `\href{...}` targets in `witnessed_difference_programme.tex` end with `/`, preventing `hyperref` from appending `.pdf` to directory paths.
3. **Manifest & statement-snapshot custody:** `manifests/current_claim_evidence.json`, `manifests/release_manifest.json`, and `manifests/release_verification.json` carry `authority_effect == "None"` and `status == "PASS"`, while `DEC-WDP-REPIN` remains an explicit separate owner decision rather than a silent baseline overwrite.
4. **CI/policy disposition discipline:** Any check with `silent_baseline_refresh=True` or unrecorded policy failure is refused.

## Claims this note does not make

- It does not perform a silent trusted-baseline refresh (`DEC-WDP-REPIN`), claim blanket green hosted CI, grant publication clearance, or assign a DOI.


# DOC-MSL-G2: Meron spacetime limit Gate G2: cylindrical negative-Sobolev response norm

**AuthorityEffect:** None.

## Scope

Finite cylindrical negative-Sobolev response norm control on discrete T x S^1_beta: checks mode-weighted Sobolev seminorm decay and separates static H^{-s}(T) from spacetime cylinder topology.

- Python witness: `witness_doc_msl_g2` in `witness.py`
- Rust witness test: `test_doc_msl_g2_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g2.rs`


# PLAN-WDP-REVIEW-CLOSEOUT

Goal id: PLAN-WDP-REVIEW-CLOSEOUT

AuthorityEffect: None.

## Selected scope

Source-bound closeout verification for the accepted R1–R4 and E1–E12 evening review findings in `witnessed_difference_programme`:

1. **R1 (`WDP-APPX-REPORT-DOMAIN`):** Raw report domain enforces the 256-bit integer cap ($0 \le r < 2^{256}$) and refuses $r = 2^{510}$ before any modular wrap, while preserving non-decreasing report monotonicity.
2. **R2 (`PLAN-WDP-MATH-PREMISES`):** Absolute-value ratio $q = 96|\theta|e^\mu$ equals $1$ at $\theta = -1/96, \mu = 0$ and is refused by $q < 1$, whereas the signed ratio $q = -1$ gave closed-form factor $0 < 1/4$ against the $L=4$ CAR on-site covariance $1/4$.
3. **R3 (`PLAN-WDP-MATH-PREMISES`):** Depolarized readout $p_\lambda(\rho, E) = \lambda\operatorname{Tr}(\rho E) + (1-\lambda)\operatorname{Tr}(E)/n$ is $1$ at $n=1$ for all $\lambda$ and $3/4 \ne 1$ at $n=2, \lambda=1/2$.
4. **R4 (`PLAN-WDP-MATH-PREMISES`):** Balanced positive Hermitian forms $h_s(z,w)=s\bar z w$ exist for $s \in \{1,2\}$, while pure-tensor multiplicativity holds only at $s=1$.
5. **E1–E12 (`PLAN-WDP-EDITORIAL`):** All 12 editorial, type, summary, anchor, and archive-link items are reconciled and bound to executable controls.

## Claims this note does not make

- This closeout is a corrective review gate (`AuthorityEffect: None`), not a publication clearance, DOI assignment, or full continuum formalization.


# PO001-NATIVE-TRANSPORT: Finite restriction-system to DDC/MSSN history-carrier transport and path-error control

**AuthorityEffect:** None.

## Scope

Finite PO-001 native transport control: binds a finite covering-edge restriction system to DDC/MSSN history states, verifies telescoping path-error bound under curvature budget, and preserves separate admission authority.

- Python witness: `witness_po001_native_transport` in `witness.py`
- Rust witness test: `test_po001_native_transport_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/po001_native_transport.rs`


# PROD-KERNEL

## Target
Implement the canonical **Proof-Carrying Reasoning Kernel** (`PROD-KERNEL`, unblocking 18 downstream nodes in `goal_dag.jsonl`). Every reasoning output is paired with a deterministically checkable receipt or a typed refusal (`Refused` / `RefusalCode`) via `witnessed_difference.receipts` and `certified_progress.checker`, mapped directly onto `omega_engine_operating_system` and `omega_engine_pfp`.

## Mathematical Formulation

Let $M = (S, O, Q, c, T)$ be a finite relational model. A reasoning step takes an input state $x \in S$, proposes a transition or certificate $\pi$, and produces an outcome in the disjoint union:

$$\mathrm{Outcome}(x, \pi) \in \mathrm{Accepted}(\text{receipt}(\pi)) \sqcup \mathrm{Refused}(\text{code} \in \mathcal{R}, \text{detail}),$$

where:
1. **Receipt Determinism**: `make_receipt(step, inputs, outputs, checks)` computes a canonical SHA-256 digest over the sorted JSON representation of `(step, inputs, outputs, checks)`.
2. **Independent Replay Verification**: `verify_receipt(receipt)` recomputes the canonical payload digest and rejects any mutated payload, step label, or check entry.
3. **Typed Refusal Preservation**: When `check_certificate(model, cert)` detects a violation (e.g., invalid state, cost-bound breach, or non-decreasing rank), the kernel emits a structured `Refused(code, detail)` object rather than an unverified string.

## Verification Summary
- Valid certificates produce canonical SHA-256 receipts that pass `verify_receipt`.
- Tampered receipts fail `verify_receipt`.
- Invalid certificates produce typed `Refused` outcomes with explicit `RefusalCode` values.


# PROD-KERNEL-KILL

Goal id: PROD-KERNEL-KILL

Selected scope for PROD-KERNEL-KILL is recorded in this note.

## Selected scope

Pilot kernel kill-condition evaluator (`evaluate_pilot_kernel_kill_conditions`, `pilot_agent_loop_certificate`) in `omega_engine_applications/wdp_products/kernel/adapter.py` and verification in `omega_engine_applications/tests/test_kernel_adapter.py`.

## Hypotheses

H1. The kernel kill conditions (`omega_engine_applications/wdp_products/kernel/frame.yaml`) are:
1. *"No pilot workflow can be declared as a finite arena with a usable budget."*
2. *"Receipts are not read or replayed by anyone downstream."*

H2. Under `WDP-CHS-P18`, a replay checker never calls the producer and verifies the static `WIN_OPTIMAL` certificate against `declare_pilot_agent_loop_arena()` at minimax budget `"3"`.

## Derivation

1. **Kill Condition 1 (`kill_no_finite_arena = False`)**:
   - `WdpCertificateChecker.check` replays `pilot_agent_loop_certificate` against `declare_pilot_agent_loop_arena()` and accepts `claim == "WIN_OPTIMAL"` with `initial_value == "3" == PILOT_ARENA_USABLE_BUDGET`.
2. **Kill Condition 2 (`kill_receipts_unreplayed = False`)**:
   - `WdpReceiptIssuer.issue` issues a canonical `ReceiptRecord` binding the arena and check receipt under `("WDP-CHS-P04", "WDP-CHS-P18")`, and `WdpReceiptIssuer.verify` replays the digest offline (`True`).

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim original-world validation outside the declared finite arena.


# PROD-KERNEL-NEXT-1

Goal id: PROD-KERNEL-NEXT-1

Selected scope for PROD-KERNEL-NEXT-1 is recorded in this note.

## Selected scope

Adapter mapping `witnessed_difference.receipts.Receipt` and `witnessed_difference.outcomes.Refused` onto the kernel contracts `ReceiptRecord` and `TypedRefusal` (`omega_engine_applications/wdp_products/kernel/adapter.py`), implementing the `ReceiptIssuer` protocol (`issue` and `verify`) over `make_receipt` and `verify_receipt` with exact parity tests (`omega_engine_applications/tests/test_kernel_adapter.py`).

## Hypotheses

H1. A reference WDP receipt (`witnessed_difference.receipts.Receipt`) carries six content fields (`subject`, `input_digest`, `output_digest`, `claim_ids`, `implementation_version`, `receipt_digest`) plus the fixed `authority_effect = AuthorityEffect.NONE`.

H2. `make_receipt` normalizes `claim_ids` to a nonempty, sorted, duplicate-free tuple of nonempty strings (`tuple(sorted(set(claim_ids)))`) before computing `receipt_digest = content_hash(body)`.

H3. `Refused(code, detail)` carries a lowercase snake_case `RefusalCode` and a nonempty detail string with `authority_effect = AuthorityEffect.NONE`, which maps onto `TypedRefusal(code=code.value, reason=detail, authority_effect="None")`.

## Derivation

1. **Receipt mapping (`to_receipt_record` and `from_receipt_record`)**:
   For any `Receipt` emitted by `make_receipt(subject, inputs, output, claim_ids, implementation_version=v)`:
   - `input_digest = content_hash(inputs)` and `output_digest = content_hash(output)` are 64-character lowercase hexadecimal SHA-256 digests.
   - `claim_ids = tuple(sorted(set(claim_ids)))` is strictly sorted and duplicate-free, satisfying the `ReceiptRecord` validator.
   - `to_receipt_record` maps all six fields plus `authority_effect="None"` into the frozen Pydantic `ReceiptRecord`, and `from_receipt_record` reconstructs the identical `Receipt` dataclass (`from_receipt_record(to_receipt_record(r)) == r`).

2. **Refusal mapping (`to_typed_refusal`)**:
   For any `Refused(code, detail)` returned by `make_receipt` or `verify_receipt`:
   - `to_typed_refusal` maps `code.value` to `TypedRefusal.code` and `detail` to `TypedRefusal.reason` with `authority_effect="None"`.

3. **Parity of `WdpReceiptIssuer.issue` and `WdpReceiptIssuer.verify`**:
   - On valid canonicalizable inputs and nonempty `claim_ids`, `WdpReceiptIssuer.issue` returns `to_receipt_record(make_receipt(...).value)`.
   - On empty `subject`, empty `claim_ids`, or non-canonicalizable inputs/outputs, `WdpReceiptIssuer.issue` returns `TypedRefusal(code="invalid_input", ...)`.
   - On `WdpReceiptIssuer.verify(record, inputs, output)`, unmodified artifacts return `True`; tampered `ReceiptRecord` fields return `TypedRefusal(code="receipt_mismatch", ...)`; modified `inputs` or `output` return `TypedRefusal(code="digest_mismatch", ...)`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not treat a content-bound receipt as a proof of semantic truth of the gated claim (`WDP-CH00-N03`, `WDP-CH15-N01`).
- It does not absorb the routing layer (`WDP-CH04-O01`) into the monograph.


# PROD-KERNEL-NEXT-2

Goal id: PROD-KERNEL-NEXT-2

Selected scope for PROD-KERNEL-NEXT-2 is recorded in this note.

## Selected scope

Pilot agent loop finite belief arena declaration (`declare_pilot_agent_loop_arena`, `PILOT_ARENA_TASK_ID`, `PILOT_ARENA_USABLE_BUDGET`) in `omega_engine_applications/wdp_products/kernel/adapter.py` and verification in `omega_engine_applications/tests/test_kernel_adapter.py`.

## Hypotheses

H1. Under `WDP-CHS-D01`, an agent loop is declared as a finite belief arena (`schema = "wdp-finite-belief-model-v1"`) over a finite state carrier, action set, transition relation, post-state observation table, exact positive rational action costs, and resolution table with `authorization = {"effect": "None"}`.

H2. The first kernel kill condition (`omega_engine_applications/wdp_products/kernel/frame.yaml`) states: *"No pilot workflow can be declared as a finite arena with a usable budget."*

H3. For the pilot G.5 provenance-repair loop (`draft -> {gated, rejected} -> verified`), the minimax worst-case cost from initial belief `["draft"]` is $1 + \max(1, 1 + 1) = 3$, which resolves within `PILOT_ARENA_USABLE_BUDGET = "3"`.

## Derivation

1. **Arena declaration (`declare_pilot_agent_loop_arena`)**:
   - Declares states `("draft", "gated", "rejected", "verified")`, initial belief `["draft"]`, target `[["verified"]]`, and actions `("issue_receipt", "manual_audit", "repair_provenance", "run_g5_gate")`.
   - Compiles cleanly under `certified_progress.model.compile_model`.

2. **Usable budget verification**:
   - Solving and checking the arena via `WdpCertificateChecker.check` yields `accepted=True`, `claim="WIN_OPTIMAL"`, and `initial_value="3"`.
   - Under `PILOT_ARENA_USABLE_BUDGET = "3"`, `derive_label` emits `TerminationLabel.RESOLVED_WITHIN_BUDGET`; under tighter budget `"2"`, it emits `TerminationLabel.EXHAUSTED`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim original-world validation outside the declared finite arena (`WDP-CHS-O02`).


# PROD-KERNEL-ROUTING

This is a selected finite routing control, not a completed eight-stage runtime
integration. The previous standalone Rust example accepted a caller-supplied
`cert_valid` Boolean and compared two invariant fields. It did not implement the
cochain lift, closure-damage or stabilization conditions tested by Python. That
stand-in has been deleted.

The Rust owner is `omega_wdp::prime_algos::finite_routing`, exercised by
`omega_wdp/tests/test_finite_routing.rs`. Python uses the canonical process seam
for exact Phi1/Gamma2 evaluation and receipt verification. Its finite policy
checks are independent of the Rust routing code.

For zero d0 and d1=(0,1), changing omega=(3,0) to (1,1) lowers Phi1 from 3 to 2
but raises Gamma2 from 0 to 1. A zero closure-damage allowance must refuse that
edit; allowance 1 admits it. An unchanged packet has no strict descent. In the
one-dimensional zero-differential windows the cochain map f1=2 transports omega=2
to 4, not to 2. A fixed point in the declared dynamics is required for the
selected `StabilizedSurvivor` terminal: equal packets on a two-cycle do not
establish one.

These checks do not prove that all engine transitions pass through this route,
choose a terminal policy, or confer action authority. Historical receipts are
unchanged. AuthorityEffect: None.


# PROD-KERNEL-STUB-1

Goal id: PROD-KERNEL-STUB-1

Selected scope for PROD-KERNEL-STUB-1 is recorded in this note.

## Selected scope

Adapter implementing the `CertificateChecker` protocol (`omega_engine_applications/wdp_products/kernel/contracts.py`) over `certified_progress.check_certificate` (`omega_engine_applications/wdp_products/kernel/adapter.py`), returning `CheckReceipt` without importing or calling `certified_progress.producer` and without substituting a solver's answer for a suboptimal or forged certificate.

## Hypotheses

H1. `certified_progress.check_certificate(model, certificate)` replays a submitted `wdp-progress-certificate-v1` object against the compiled finite belief arena `compile_model(model)`.

H2. An accepted `LOSS` certificate returns `{"accepted": True, "claim": "LOSS", "status": "Refuted", "termination": "Stalled" | "Trapped", "model_digest": ..., "authority_effect": "None"}`, where `"Stalled"` holds if and only if the initial belief has no admissible moves (`arena.initial in stalled`).

H3. An accepted `WIN_OPTIMAL` or `WIN_FEASIBLE` certificate returns `{"accepted": True, "claim": kind, "status": "Proved", "initial_value": str(values[arena.initial]), "model_digest": ..., "authority_effect": "None"}`.

H4. Any rejected certificate returns `{"accepted": False, "status": "Refused", "reason": str(error), "authority_effect": "None"}`.

## Derivation

1. **Mapping onto `CheckReceipt` (`to_check_receipt`)**:
   - When `accepted is False`, `to_check_receipt` emits `CheckReceipt(accepted=False, model_digest=..., certificate_digest=..., failures=(reason,), authority_effect="None")` with `claim=None, initial_value=None, initial_stalled=None`.
   - When `accepted is True` and `claim == "LOSS"`, `to_check_receipt` sets `initial_stalled = (termination == "Stalled")` and `initial_value = None`.
   - When `accepted is True` and `claim in ("WIN_OPTIMAL", "WIN_FEASIBLE")`, `to_check_receipt` sets `initial_value = raw["initial_value"]` (exact rational string) and `initial_stalled = None`.

2. **Non-invocation of producer and non-substitution of answers**:
   - `omega_engine_applications/wdp_products/kernel/adapter.py` never imports `certified_progress.producer` or `solve_progress`.
   - On `cheaper_route` (`s --direct(5)--> t`, `s --step(1)--> u --finish(1)--> t`), the optimal initial value is `"2"` (`WIN_OPTIMAL`), whereas the direct route has valid feasible value `"5"` (`WIN_FEASIBLE`). `WdpCertificateChecker.check` accepts the `WIN_FEASIBLE` certificate with `initial_value="5"` (never substituting `"2"`), and rejects the forged `WIN_OPTIMAL` certificate claiming `"5"` is optimal with `failures=("lower inequality failed: a cheaper action exists",)`.

3. **Parity with `report_termination` and P1 `derive_label`**:
   - Across all 15 offline replay records in `certified_progress/evidence/records.json` and all 7 certificate-backed `TerminationLabel` outcomes in `p1_abstention_governor`, `WdpCertificateChecker.check` reproduces `check_certificate` and drives `derive_label` in exact parity with `report_termination`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim original-world adequacy outside the declared finite belief arena (`WDP-CHS-O02`).
- It does not replace the open native Rust binding obligation for the full Python game checker (`WDP-CHS-O03`).


# PROD-P1

## Target
Bind the **P1 Abstention and Impossibility Governor** (`PROD-P1`) to `omega_engine_pfp` via `EvaluateAbstentionGovernorUseCase` and `WdpAbstentionGovernorAdapter`. Every bounded-budget query is evaluated over its finite arena (compressed via coarsest congruence quotient when enabled) and assigned an exact 4-label termination partition (`TERMINATED`, `OUT_OF_FUEL`, `IMPOSSIBLE`, `INVALID_REQUEST`) backed by an independently checked progress certificate and `PROD-KERNEL` SHA-256 receipt.

## Mathematical Formulation

Let $M = (S, O, Q, c, T)$ be a finite relational arena with initial state $s_0 \in S$, target set $G \subseteq S$, and fuel budget $B \in \mathbb{Q}_{\ge 0}$.
1. **Congruence Quotient Compression (`REV-SMRM-P1-QUOTIENT`)**: Refines the target/non-target seed partition to the coarsest congruence $\sim_q$ and compresses $M \mapsto M / {\sim_q}$, preserving the optimal winning value $V^*(s_0)$.
2. **Exact 4-Label Partition (`PROD-P1-NEXT-1`, `PROD-P1-KILL`)**:
   - `IMPOSSIBLE` when $V^*(s_0) = \infty$ (target unreachable under any finite budget),
   - `OUT_OF_FUEL` when $B < V^*(s_0) < \infty$,
   - `TERMINATED` when $B \ge V^*(s_0)$,
   - `INVALID_REQUEST` when the arena or certificate fails structural verification.

## Verification Summary
- `EvaluateAbstentionGovernorUseCase` in `omega_engine_pfp` compresses the symmetric 4-state arena to 3 quotient classes and emits `OUT_OF_FUEL` at budget `"2"`, `TERMINATED` at budget `"3"`, and `IMPOSSIBLE` on an unreachable arena, each with a verified `PROD-KERNEL` receipt.


# PROD-P1-KILL

Goal id: PROD-P1-KILL

Selected scope for PROD-P1-KILL is recorded in this note.

## Selected scope

Pilot P1 kill-condition evaluator (`evaluate_pilot_p1_kill_conditions`, `operator_decision_for_label`) in `omega_engine_applications/wdp_products/p1_abstention_governor/adapter.py` and verification in `omega_engine_applications/tests/test_p1_p2_adapters.py`.

## Hypotheses

H1. The P1 kill conditions (`omega_engine_applications/wdp_products/p1_abstention_governor/frame.yaml`) are:
1. *"Arenas for real tasks exceed the solver's practical size."*
2. *"Labels do not change any operator decision in a pilot."*
3. *"A LOSS certificate cannot be produced on real agent rollouts."*

## Derivation

1. **Practical size (`kill_exceeds_practical_size = False`)**: The pilot arena has 4 states ($\le 64$).
2. **Operator decision differentiation (`kill_labels_do_not_change_decision = False`)**: `ResolvedWithinBudget`, `Exhausted`, and `LosingInDeclaredArena` map to three distinct operator decisions (`proceed_to_emit`, `request_budget_or_prune`, `halt_and_escalate_arena_revision`).
3. **LOSS certificate verification (`kill_loss_cert_unavailable = False`)**: On the unrepaired rollout variant (`pilot-g5-unrepaired-rollout`), `solve_progress` produces a verified `LOSS` certificate containing initial belief `["draft"]` in its trap set.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not emit `Impossible` without `task_admits_impossibility = True`.


# DOC-MSL-G3: Meron spacetime limit Gate G3: mixed imaginary-time connected cumulant bound

**AuthorityEffect:** None.

## Scope

Finite mixed imaginary-time connected correlation and order-4 cumulant bound control across distinct half-step labels on small lattices; refuses unhedged continuum cumulant extrapolation.

- Python witness: `witness_doc_msl_g3` in `witness.py`
- Rust witness test: `test_doc_msl_g3_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g3.rs`


# PROD-P1-NEXT-1

Goal id: PROD-P1-NEXT-1

Selected scope for PROD-P1-NEXT-1 is recorded in this note.

## Selected scope

`WdpAbstentionGovernor` adapter (`omega_engine_applications/wdp_products/p1_abstention_governor/adapter.py`) implementing the `AbstentionGovernor` protocol (`omega_engine_applications/wdp_products/p1_abstention_governor/contracts.py`) over `certified_progress.reporting.report_termination` and `WdpCertificateChecker`, together with round-trip tests across all eight `TerminationLabel` values and negative controls (`omega_engine_applications/tests/test_p1_p2_adapters.py`).

## Hypotheses

H1. Every termination outcome emitted by `certified_progress.reporting.report_termination` belongs to the seven certificate-backed labels (`RefusedCertificate`, `Stalled`, `Impossible`, `LosingInDeclaredArena`, `ResolvedWithinBudget`, `Exhausted`, `UndeterminedBudget`), and `TerminationLabel.REFUSED` represents a declared controller refusal action prior to certificate replay (`check = None`).

H2. For any checked `CheckReceipt`, non-negative exact rational `budget`, and explicit boolean `task_admits_impossibility`, `derive_label(check, budget, task_admits_impossibility=...)` reproduces the label assigned by `report_termination`.

H3. `TerminationLabel.IMPOSSIBLE` requires an accepted `LOSS` certificate with `initial_stalled = False` and `task_admits_impossibility = True`; when `task_admits_impossibility = False`, the same trapped `LOSS` certificate receives `TerminationLabel.LOSING_IN_DECLARED_ARENA`.

## Derivation

1. **Input validation (`TypedRefusal` gate)**:
   - `WdpAbstentionGovernor.report` checks `type(task_admits_impossibility) is bool` and validates `budget` via `is_rational_text` and `certified_progress.model.rational` (non-negative exact rational). Violation of either precondition returns `TypedRefusal(code="invalid_input", authority_effect="None")`.

2. **Declared controller refusal (`TerminationLabel.REFUSED`)**:
   - When `certificate is None` and a non-empty `refusal_action` (or `"refusal_action:..."` evidence reference) is supplied, `WdpAbstentionGovernor.report` returns `GovernorReport(label=TerminationLabel.REFUSED, check=None, ...)`. Passing both a certificate and a `refusal_action` returns `TypedRefusal(code="invalid_input", ...)`.

3. **Certificate-backed label parity and round-trip**:
   - For certificate-backed calls, `WdpAbstentionGovernor.report` invokes `report_termination(model, certificate, budget, task_admits_impossibility=task_admits_impossibility)`, converts `raw["receipt"]` via `to_check_receipt`, verifies `TerminationLabel(raw["termination"]) == derive_label(check_receipt, budget, task_admits_impossibility=task_admits_impossibility)`, and returns a frozen `GovernorReport` that round-trips identically through `model_dump_json()` and `model_validate_json()`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not infer impossibility from budget exhaustion (`Exhausted` and `UndeterminedBudget` require `WIN_OPTIMAL` / `WIN_FEASIBLE` certificates respectively, never `Impossible`).
- It does not treat arena-relative loss (`LosingInDeclaredArena`) as task-level impossibility when `task_admits_impossibility` is `False`.


# PROD-P1-NEXT-2

Goal id: PROD-P1-NEXT-2

Selected scope for PROD-P1-NEXT-2 is recorded in this note.

## Selected scope

Negative-control evaluation (`PROD-P1-NEXT-2`) for P1 `WdpAbstentionGovernor` (`omega_engine_applications/wdp_products/p1_abstention_governor/adapter.py` and `omega_engine_applications/tests/test_p1_p2_adapters.py`):
1. `Impossible` is withheld when `task_admits_impossibility` is `False` (governor emits `LosingInDeclaredArena` rather than `Impossible`, and `GovernorReport` raises `ValueError` if constructed directly with `AbstentionLabel.IMPOSSIBLE` and `task_admits_impossibility=False`).
2. Forged certificates (`task_id` mismatch or forged `WIN_OPTIMAL` witness that violates `verify_certificate`) are rejected (`RefusedCertificate`).

## Hypotheses

H1. Under WDP Appendix G.4 (`termination_certificates.certificate.verify_certificate`), a `LOSS` certificate certifies a closed losing trap set containing the initial belief $b_0$ in the declared arena (`LosingInDeclaredArena`).

H2. Promoting `LosingInDeclaredArena` to `Impossible` requires an explicit task-level policy (`task_admits_impossibility=True`) declaring that the arena exhausts all admissible task actions (`WDP-CHS-N07`).

H3. Any certificate whose `task_id` does not match `arena["task_id"]` or whose witness fails `verify_certificate` is rejected with `AbstentionLabel.REFUSED_CERTIFICATE`.

## Derivation

1. **Without task impossibility policy (`task_admits_impossibility=False`)**:
   - Evaluating `WdpAbstentionGovernor(task_admits_impossibility=False).evaluate(loss_arena, budget)` produces `report.label == AbstentionLabel.LOSING_IN_DECLARED_ARENA` and `report.verified is True`.
   - Direct construction of `GovernorReport(label=AbstentionLabel.IMPOSSIBLE, task_admits_impossibility=False, ...)` raises `ValueError("Impossible requires a task policy that admits impossibility")`.

2. **Forged certificate rejection**:
   - Mutating `cert["task_id"] = "forged-task-id"` causes `verify_certificate` to fail `"task_id matches arena"`, and `governor.verify(arena, forged_task_cert)` emits `AbstentionLabel.REFUSED_CERTIFICATE` (`verified=False`).
   - Mutating a `LOSS` certificate's `"outcome"` to `"WIN_OPTIMAL"` causes `verify_certificate` to fail the `WIN_OPTIMAL` checks, and `governor.verify(arena, forged_win_cert)` emits `AbstentionLabel.REFUSED_CERTIFICATE` (`verified=False`).

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not infer universal task impossibility from a losing finite arena without an explicit task policy.


# PROD-P2

## Target
Bind the **P2 Provenance-Gated Output Layer** (`PROD-P2`) to `omega_engine_cognitive_operations` via `evaluate_provenance_output_gate` and `WdpProvenanceOutputGateAdapter`. Every numerical or observational output must pass interaction/witness registration, metrological scale and uncertainty validation (`REV-SMRM-P2-NUMERAL`), and multi-stage affine calibration replay before emission.

## Mathematical Formulation

Let $R_{\text{obs}} = (\text{Interaction}, \text{Registration}, \text{Witness}, \text{EvaluatorResult})$ be an observation receipt and let $M = (\text{spec}, v_{\text{rep}}, \text{scale}, \text{cal}, u_{\text{stated}}, \text{prov}, \text{trace}, \text{vmap})$ be a measurement tuple.
1. **Observation & Numeral Gate (`WdpOutputGate`)**: Refuses any negative/non-rational uncertainty (`INVALID_UNCERTAINTY`) or unmapped indication key (`UNMAPPED_INDICATION`).
2. **Composed Enclosure Replay (`replay_composed_measurement`, `verify_measurement_replay`)**: Verifies the exact rational enclosure `BoundedReading(-12, Fraction(3, 2))` across the 2-stage affine calibration chain and attaches a `PROD-KERNEL` SHA-256 receipt.

## Verification Summary
- `evaluate_provenance_output_gate` in `omega_engine_cognitive_operations` accepts calibrated measurements with verified replay enclosures and refuses negative uncertainty or unmapped indication keys.


# PROD-P2-KILL

Goal id: PROD-P2-KILL

Selected scope for PROD-P2-KILL is recorded in this note.

## Selected scope

Pilot P2 kill-condition evaluator (`evaluate_pilot_p2_kill_conditions`, `repair_candidate_from_failures`) in `omega_engine_applications/wdp_products/p2_provenance_gate/adapter.py` and verification in `omega_engine_applications/tests/test_p1_p2_adapters.py`.

## Hypotheses

H1. The P2 kill conditions (`omega_engine_applications/wdp_products/p2_provenance_gate/frame.yaml`) are:
1. *"In a pilot, fewer than a useful share of outputs can ever pass G.5."*
2. *"Downstream users ignore the failure lists."*

## Derivation

1. **G.5 pass share (`kill_low_pass_share = False`)**: 3 of 4 initial pilot outputs pass G.5 on the first pass (`3/4 >= 1/2`), and 4 of 4 pass after failure-list repair.
2. **Failure-list repair loop (`kill_failures_ignored = False`)**: `repair_candidate_from_failures` consumes the ordered `ValidationFailure` list (`[UNCERTAINTY, PROVENANCE_CHAIN]`) and restores compliance so `WdpOutputGate.gate` emits a verified `ReceiptRecord`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not emit a receipt for any candidate with non-empty `failures`.


# PROD-P2-NEXT-1

Goal id: PROD-P2-NEXT-1

Selected scope for PROD-P2-NEXT-1 is recorded in this note.

## Selected scope

`WdpOutputGate` adapter (`omega_engine_applications/wdp_products/p2_provenance_gate/adapter.py`) implementing the `OutputGate` protocol (`omega_engine_applications/wdp_products/p2_provenance_gate/contracts.py`) over `witnessed_difference.observation.classify_observation`, `witnessed_difference.witness.verify_witness`, `witnessed_difference.measurement.measure`, and `WdpReceiptIssuer`, evaluated across all twelve WDP Appendix G.5 validator steps in canonical order (`omega_engine_applications/tests/test_p1_p2_adapters.py`).

## Hypotheses

H1. The twelve `G5Step` values (`IDS`, `RAW_RECORD_HASH`, `WITNESS_SEMANTICS`, `RE_ACCESS`, `LADDER_ACCEPT`, `MEASURAND`, `UNIT_SCALE`, `CALIBRATION_RANGE`, `UNCERTAINTY`, `PROVENANCE_CHAIN`, `TRACEABILITY`, `AUTHORITY_SEPARATE`) partition the preconditions of Appendix G.5 into twelve ordered checks.

H2. A `ValidationReport` emits a claim (`emitted == True`) if and only if `failures == ()` and `receipt` is a `ReceiptRecord` whose `claim_ids` contains `claim_id`; whenever `failures` is non-empty, `receipt is None`.

H3. Each of the twelve `G5Step` checks admits an orthogonal single-step mutation (`mutate_for_g5_step(step)`) of `valid_candidate_record()` that causes `WdpOutputGate.gate` to fail exclusively at `step` (`tuple(f.step for f in report.failures) == (step,)`).

## Derivation

1. **Twelve-step Appendix G.5 evaluation**:
   - Step 1 (`IDS`): checks mark-capable `Interaction`, retained `Registration`, and `interaction.registration_carrier_id == registration.carrier_id`.
   - Step 2 (`RAW_RECORD_HASH`): checks `record.raw_record_digest == payload_digest(registration.mark)`.
   - Step 3 (`WITNESS_SEMANTICS`): checks non-empty `witness_target` (named among `interaction.poles`) and `witness_context`.
   - Step 4 (`RE_ACCESS`): checks `witness.registration == registration` and `verify_witness(witness, record.observed_mark)`.
   - Step 5 (`LADDER_ACCEPT`): checks `evaluator_result.status == ACCEPT`, `standing == ACCEPTING`, `evaluator_id == witness.reaccess.evaluator_id`, and `classify_observation(observation_receipt)`.
   - Step 6 (`MEASURAND`): checks `MeasurandSpecification`, distinct `ReportedValue` carrier, `IndicationValueMap` carrier binding, and exact rational relation `gain * indication + offset == raw_value`.
   - Step 7 (`UNIT_SCALE`): checks `NumericScale` non-empty `scale_id` and `unit`, `lower <= upper`, and `resolution > 0`.
   - Step 8 (`CALIBRATION_RANGE`): checks `Calibration` binding (`scale_id`, `evaluator_id`), `lower <= raw_value + correction <= upper`, and resolution grid alignment `((corrected - lower) / resolution).denominator == 1`.
   - Step 9 (`UNCERTAINTY`): checks named `error_procedure` and non-negative exact rational `uncertainty`.
   - Step 10 (`PROVENANCE_CHAIN`): checks non-empty `Provenance` entries.
   - Step 11 (`TRACEABILITY`): checks `_validate_traceability(calibration, traceability)` when `traceability_claimed` is `True`.
   - Step 12 (`AUTHORITY_SEPARATE`): checks `authority_decision_inline is False` and `authority_effect == AuthorityEffect.NONE`.

2. **Reference measurement & receipt issuance on pass**:
   - When `failures == ()`, `WdpOutputGate.gate` runs `classify_observation` and `measure` to produce the exact `Measurement` artifact and issues a `ReceiptRecord` via `WdpReceiptIssuer.issue(subject="p2_output_gate", ..., claim_ids=(claim_id,))`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not conflate WDP artifact provenance (`Provenance`) with VIM metrological traceability (`MetrologicalTraceability`).
- It does not treat a passing `ValidationReport` as a proof of external truth beyond the checked observation and measurement contracts.


# PROD-P2-NEXT-2

Goal id: PROD-P2-NEXT-2

Selected scope for PROD-P2-NEXT-2 is recorded in this note.

## Selected scope

Exhaustive single-step negative-control fixture matrix (`PROD-P2-NEXT-2`) for P2 `WdpOutputGate` (`omega_engine_applications/wdp_products/p2_output_gate/adapter.py` and `omega_engine_applications/tests/test_p1_p2_adapters.py`): for each of the twelve `G5Step` values (`G.5.1` through `G.5.12`), `mutate_for_g5_step(step)` constructs a candidate/policy fixture whose `WdpOutputGate.check` report fails exclusively that single step (`tuple(f.step for f in report.failures) == (step,)`).

## Hypotheses

H1. WDP Appendix G.5 specifies twelve independent verification steps (`G5Step.G5_1` through `G5Step.G5_12`) evaluated by `WdpOutputGate.check`.

H2. If two steps are coupled or shadowed, a single-step fault fixture would either pass silently or trigger collateral step failures, preventing localized fault diagnosis.

H3. Every step $s \in \{\text{G.5.1}, \dots, \text{G.5.12}\}$ admits a dedicated perturbation fixture $F_s$ such that `WdpOutputGate.check(F_s)` returns `admitted=False` and `failures` containing solely `StepFailure(step=s, ...)`.

## Derivation

1. **Baseline admission**:
   - `default_valid_candidate_and_policy()` satisfies all twelve steps (`report.admitted is True`, `report.failures == ()`).

2. **Twelve orthogonal single-step failure fixtures**:
   - Iterating over `step in G5Step`, `cand, pol = mutate_for_g5_step(step)` perturbs only the invariant checked at `step`.
   - Evaluating `report = WdpOutputGate().check(cand, pol)` yields `report.admitted is False` and `[f.step for f in report.failures] == [step]` for all twelve steps (`G.5.1`..`G.5.12`).

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim that multi-fault inputs cannot fail multiple G.5 steps simultaneously.


# PROD-P3

## Target
Bind the **P3 Transferable Guard Library** (`PROD-P3`) to `omega_engine_epistemic_immune_system` via `evaluate_guard_transfer` and `WdpTransferableGuardAdapter`. Every learned rejection guard carries its parent packet SHA-256 digest (`REV-SMRM-P3-MINE`), is checked for zero false rejections on valid candidates, is verified across abstraction levels (`0 -> 1 -> 2`) via adapter pullback, and is audited for positive cumulative transfer savings (`PROD-P3-NEXT-1`, `PROD-P3-NEXT-2`, `PROD-P3-KILL`).

## Mathematical Formulation

Let $P_{\text{parent}}$ be a parent packet with digest $h = \mathrm{SHA256}(P_{\text{parent}})$, carrier $X_1$, and validity predicate $\mathrm{valid}(1, d, x)$.
1. **Soundness on Valid Carrier**: $\forall x \in X_1,\; \mathrm{valid}(1, d, x) \implies \neg \mathrm{rejects}(1, d, x, g)$.
2. **Adapter Pullback Preservation**: $\forall x_\ell \in X_\ell,\; \mathrm{rejects}(\ell, d, x_\ell, g) = \mathrm{rejects}(0, d, \alpha_\ell(x_\ell), g)$.
3. **Positive Multi-Episode Net Savings**: Over $K \ge 3$ child episodes, the cumulative guarded evaluation cost is strictly smaller than unguarded re-evaluation (`net_savings > 0`), verified by `check_trace` and `WdpGuardTransferChecker`.

## Verification Summary
- `evaluate_guard_transfer` in `omega_engine_epistemic_immune_system` verifies parent digest binding, soundness on valid carrier points, adapter pullback across levels `0, 1, 2`, `check_trace` acceptance (`spent="17"`, `remaining="1"`), and refuses stale/mismatched parent digests with `ActivationRefusal("PARENT_DIGEST_MISMATCH", ...)`.


# PROD-P3-KILL

Goal id: PROD-P3-KILL

Selected scope for PROD-P3-KILL is recorded in this note.

## Selected scope

Pilot P3 kill-condition evaluator (`evaluate_pilot_p3_kill_conditions`) in `omega_engine_applications/wdp_products/p3_guard_transfer/adapter.py` and verification in `omega_engine_applications/tests/test_p3_p5_adapters.py`.

## Hypotheses

H1. The P3 kill conditions (`omega_engine_applications/wdp_products/p3_guard_transfer/frame.yaml`) are:
1. *"On pilot workloads no guard reaches strict benefit."*
2. *"Transfer soundness fails for the representation changes buyers care about."*

## Derivation

1. **Strict benefit (`kill_no_strict_benefit = False`)**: On the Appendix Q.4 workload ($N = 10000$, $v = 1$, $g = 1/1000$, $C_0 = 2$), the transferred `circulation` guard reaches strict benefit at $h = 13$ hits (`saving = "1"`).
2. **Transfer soundness (`kill_transfer_soundness_fails = False`)**: `WdpGuardTransferChecker.transfer` admits `circulation` under the declared adapter while refusing `unsafe-point` with `code = "transfer_unsafe"`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim transfer soundness without an explicit adapter and target validity check (`WDP-CHS-P05`).


# PROD-P3-NEXT-1

Goal id: PROD-P3-NEXT-1

Selected scope for PROD-P3-NEXT-1 is recorded in this note.

## Selected scope

`WdpGuardTransferChecker` adapter (`omega_engine_applications/wdp_products/p3_guard_transfer/adapter.py`) implementing the `GuardTransferChecker` protocol (`omega_engine_applications/wdp_products/p3_guard_transfer/contracts.py`) over `antibody_transfer.checker.transfer` and `antibody_transfer.checker.cost`, with parity and negative-control tests (`omega_engine_applications/tests/test_p3_p5_adapters.py`).

## Hypotheses

H1. A rejection rule $R \subseteq X_{\mathrm{src}}$ is source-sound when $R \cap G_{\mathrm{src}} = \emptyset$ and transfer-safe under adapter $\alpha : \operatorname{dom}(\alpha) \subseteq X_{\mathrm{tgt}} \to X_{\mathrm{src}}$ when $\alpha^{-1}(R) \cap G_{\mathrm{tgt}} = \emptyset$ (WDP Appendix Q.3, `WDP-CHS-P05`, `WDP-CHS-P19`).

H2. Source soundness alone does not imply transfer safety: if a valid target element $y \in G_{\mathrm{tgt}}$ maps under $\alpha$ into $R \subseteq X_{\mathrm{src}} \setminus G_{\mathrm{src}}$, the rule rejects a valid target element (`target_counterexamples` nonempty) and must be refused (`transfer_unsafe`).

H3. On a declared target workload with $N$ candidate occurrences, $h$ early rejections, setup cost $C_0 \ge 0$, guard cost $g \ge 0$, and full evaluation cost $v \ge 0$, the exact saving is $\operatorname{saving} = h v - N g - C_0$, with strict benefit if and only if $h v > N g + C_0$ (WDP Appendix Q.4).

## Derivation

1. **Sound transfer verification (`WdpGuardTransferChecker.transfer`)**:
   - Evaluates the transfer problem via `antibody_transfer.checker.transfer(target)`.
   - Verifies that `rule.source_instance_digest == digest(target["source"])`.
   - Locates `rule.rule_id` in `checked["rules"]`; refuses with `source_unsound` when `source_counterexamples` is nonempty and with `transfer_unsafe` when `target_counterexamples` is nonempty.
   - Emits a transferred `GuardRule` bound to `digest(target["target"])` only when `admitted is True`.

2. **Exact break-even pricing (`WdpGuardTransferChecker.price`)**:
   - Evaluates `antibody_transfer.checker.cost` on the declared `BreakEven` parameters $(N, h, v, g, C_0)$ and verifies exact agreement with `BreakEven.saving()`.
   - For the Appendix Q.4 parameters $(N = 10000, v = 1, g = 1/1000, C_0 = 2)$, $h = 12$ gives $\operatorname{saving} = 0$ (no strict benefit) and $h = 13$ gives $\operatorname{saving} = 1 > 0$ (strict benefit).

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not treat conditional Q.4 arithmetic on declared counts as an empirical hit-rate benchmark.
- It does not infer target transfer safety from source soundness without checking the target valid set under the adapter.


# PROD-P3-NEXT-2

Goal id: PROD-P3-NEXT-2

Selected scope for PROD-P3-NEXT-2 is recorded in this note.

## Selected scope

Verification (`PROD-P3-NEXT-2`) of the WDP Appendix Q.4 worked break-even example (`13` hits required for strict positive benefit) via `q4_worked_example_ledger` and `WdpGuardTransferChecker.price` (`omega_engine_applications/wdp_products/p3_guard_transfer/adapter.py` and `omega_engine_applications/tests/test_p3_p5_adapters.py`).

## Hypotheses

H1. On a declared target workload with $N$ candidate occurrences, $h$ early rejections, full verifier cost $v$, guard evaluation cost $g$, and one-time setup cost $C_0$, the exact saving is $\operatorname{saving}(h) = h v - N g - C_0$ (`BreakEven.saving()`, `antibody_transfer.checker.cost`, `GEN-WDP-48`).

H2. In the Appendix Q.4 worked example ($N = 10000$, $v = 1$, $g = 1/1000$, $C_0 = 2$), total overhead is $N g + C_0 = 10 + 2 = 12$.

H3. Strict positive benefit ($\operatorname{saving}(h) > 0$) holds for integer hit counts $h$ if and only if $h \ge 13$.

## Derivation

1. **Exact boundary at $h = 12$**:
   - `q4_worked_example_ledger(hits=12)` gives $\operatorname{saving}(12) = 12 \cdot 1 - 10000 \cdot (1/1000) - 2 = 0$ and `strict_benefit() is False`.

2. **Minimal integer strict benefit at $h = 13$**:
   - `q4_worked_example_ledger(hits=13)` gives $\operatorname{saving}(13) = 13 \cdot 1 - 10 - 2 = 1 > 0$ and `strict_benefit() is True`.
   - `WdpGuardTransferChecker().price(rule, q4_worked_example_ledger(hits=13))` equals `Fraction(1)`, matching `antibody_transfer.checker.cost`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim that Q.4's conditional formula on declared counts is an empirical hit-rate measurement.


# DOC-MSL-G4: Meron spacetime limit Gate G4: non-equal-time signed SQL covariance kernel

**AuthorityEffect:** None.

## Scope

Finite non-equal-time covariance kernel control on discrete T x T for the signed SQL ensemble: checks positive definite finite sub-gramians and flags sign-indefinite regimes.

- Python witness: `witness_doc_msl_g4` in `witness.py`
- Rust witness test: `test_doc_msl_g4_scoped_control` in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g4.rs`


# PROD-P4

## Target
Bind the **P4 Observation-Budget Planner** (`PROD-P4`) to `omega_engine_cognitive_operations` via `plan_observation_budget` and `WdpObservationBudgetAdapter`. Given an instrument menu with exact rational prices and a set of target state pairs to separate (`PROD-P4-NEXT-1`, `PROD-P4-KILL`), the planner computes and independently verifies the minimum-cost separating suite and synthesizes the least-cost adaptive procedure preserving enabled future operations (`REV-SMRM-P4-FUTURE`).

## Mathematical Formulation

Let $\mathcal{I}$ be a finite instrument menu with prices $c : \mathcal{I} \to \mathbb{Q}_{>0}$ and outcome maps $o_I : S \to Y_I$, and let $\mathcal{P} \subseteq S \times S$ be the target pairs to separate.
1. **Minimum-Cost Separating Suite (`WdpObservationPlanner`)**: Finds $\Sigma^* \in \arg\min_{\Sigma \subseteq \mathcal{I}} \sum_{I \in \Sigma} c(I)$ subject to $\forall (s, s') \in \mathcal{P},\; \exists I \in \Sigma,\; o_I(s) \ne o_I(s')$.
2. **Future-Operation Preservation (`realizable_observation.construct`)**: Synthesizes and verifies an adaptive observation-and-restore procedure of cost `15/4`, strictly below the static non-disturbing suite cost `6`.

## Verification Summary
- `plan_observation_budget` in `omega_engine_cognitive_operations` selects `("I_pair01", "I_pair12")` at cost `"7/2"` (strictly beating the monolithic instrument at cost `"5"`), verifies future-operation preservation at cost `"15/4" < "6"`, and refuses infeasible pair requests.


# PROD-P4-KILL

Goal id: PROD-P4-KILL

Selected scope for PROD-P4-KILL is recorded in this note.

## Selected scope

Pilot instrument-menu kill-condition evaluation over `finite_observation.solver` (`solve`, `verify`), `finite_observation.replay_examples`, and `WdpObservationPlanner` in `omega_engine_applications/tests/test_wave1_derivations_and_architecture.py`.

## Hypotheses

H1. The P4 kill conditions (`omega_engine_applications/wdp_products/p4_observation_budget/frame.yaml`) are:
1. *"Pilot menus exceed what the exact solver finishes on."*
2. *"The planned suite never differs from what the buyer already uses."*

H2. Under `GEN-WDP-46`, `GEN-WDP-47`, and `WDP-DIM-1`, the exact solver computes and independently replays the minimum-cost sufficient suite on declared finite instrument menus.

## Derivation

1. **Kill Condition 1 (`kill_exceeds_solver_capacity = False`)**:
   - Across all 5 canonical `finite_observation.replay_examples` fixtures and the 3-instrument pilot menu (`I_buyer_monolithic` at price `5`, `I_pair01` at price `3/2`, `I_pair12` at price `2`), `solve` and `verify` finish deterministically in exact rational arithmetic.
2. **Kill Condition 2 (`kill_never_differs_from_buyer = False`)**:
   - Whereas the buyer baseline runs the monolithic probe `("I_buyer_monolithic",)` at cost `5` (or the full menu at cost `17/2`), the planner selects `("I_pair01", "I_pair12")` at exact minimum cost `7/2 < 5`, verified by `WdpObservationPlanner.verify`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim polynomial-time scaling on arbitrary combinatorial menus outside declared finite budgets.


# PROD-P4-NEXT-1

Goal id: PROD-P4-NEXT-1

Selected scope for PROD-P4-NEXT-1 is recorded in this note.

## Selected scope

`WdpObservationPlanner` (`omega_engine_applications/wdp_products/p4_observation_budget/adapter.py`) implementing the `ObservationPlanner` protocol (`omega_engine_applications/wdp_products/p4_observation_budget/contracts.py`) over `finite_observation.solver.solve`, `finite_observation.solver.verify`, and `finite_observation.solver.unresolved_pairs` (`GEN-WDP-46`, `GEN-WDP-47`), plus `plan_distinct_image_shelf` over `observer_completion.distinct_image` (`WDP-DIM-1`), verified in `omega_engine_applications/tests/test_p4_adapter.py`.

## Hypotheses

H1. For a finite state carrier $X$, visible map $v : X \to Y$, query map $q : X \to Q$, and priced instruments $\{(I_k, c_k)\}_{k=1}^m$ with $c_k \in \mathbb{Q}_{>0}$, the unresolved pair set is $U = \{(x, y) : v(x) = v(y) \land q(x) \ne q(y)\}$ (`finite_observation.solver.unresolved_pairs`).

H2. A fixed suite $S \subseteq \{1, \dots, m\}$ is sufficient when for every $(x, y) \in U$ there exists $k \in S$ with $I_k(x) \ne I_k(y)$, and its exact cost is $\sum_{k \in S} c_k$ (`GEN-WDP-47`).

H3. When no instrument separates some $(x, y) \in U$, the menu is infeasible and the planner returns `SuiteVerdict(feasible=False, suite=(), cost=None, unresolved_pairs=...)` naming the unseparated pairs.

## Derivation

1. **Optimal sufficient suite (`WdpObservationPlanner.plan`)**:
   - Constructs a validated `finite_observation.solver.Instance`, runs `solve(instance)`, and replays the certificate via `verify(instance, cert)`.
   - On the three-state test shelf (`I_all_expensive` at cost `5`, `I_pair01` at cost `3/2`, `I_pair12` at cost `2`), selects `("I_pair01", "I_pair12")` with exact cost `"7/2" < "5"`.

2. **Infeasibility & independent verification (`WdpObservationPlanner.verify`)**:
   - When `I_partial` fails to separate `("s1", "s2")`, `plan` returns `SuiteVerdict(feasible=False, unresolved_pairs=(("s1", "s2"),))`.
   - `verify` accepts the optimal verdict and rejects suboptimal (`cost="5"`) or tampered verdicts.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not claim evaluator self-witnessing or injectivity outside the declared carrier (`WDP-CH14-N01`, `WDP-CH14-N02`).


# PROD-P4-NEXT-2

Goal id: PROD-P4-NEXT-2

Selected scope for PROD-P4-NEXT-2 is recorded in this note.

## Selected scope

Distinct-image target mapper (`map_completion_target_to_distinct_image` and `plan_distinct_image_shelf`) in `omega_engine_applications/wdp_products/p4_observation_budget/adapter.py` and verification in `omega_engine_applications/tests/test_p4_adapter.py`.

## Hypotheses

H1. Under `WDP-DIM-1` (`observer_completion.distinct_image`), given source realizable defect space $R = \operatorname{im} D_s$, algebraic repair space $B = \operatorname{im} D_r$, and existing observer kernel $K = \ker Q$:
- $m_{\mathrm{raw}} = \dim(R \cap K)$,
- $m_{\mathrm{quo}} = \dim(K / (K \cap B))$,
- $m_{\mathrm{both}} = m_{\mathrm{quo}} + \dim(R \cap K \cap B) \le m_{\mathrm{raw}} + m_{\mathrm{quo}}$.

H2. Mapping `CompletionTarget.kind` (`"raw"`, `"quotient"`, `"both"`) onto `produce_completion` and `check_completion` yields a verified completion witness whose row count equals the sharp minimum for each target and satisfies strict subadditivity ($m_{\mathrm{both}} = 2 < 3 = m_{\mathrm{raw}} + m_{\mathrm{quo}}$) when $R \cap K \not\subseteq B$.

## Derivation

1. On the 4D `neither_inclusion` fixture ($R = \operatorname{span}(e_2, e_3)$, $B = \operatorname{span}(e_1, e_2)$, $Q = [0, 0, 0, 1]$), `map_completion_target_to_distinct_image` produces and verifies:
   - `raw`: minimum $2$,
   - `quotient`: minimum $1$,
   - `both`: minimum $2 < 3 = m_{\mathrm{raw}} + m_{\mathrm{quo}}$.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not conflate $R$ and $B$ (`assumes_equal_images = False`).


# PROD-P5

## Target
Bind **P5 Continuous Claim-Ledger Certification** (`PROD-P5`) to `omega_engine_woland` via `evaluate_claim_ledger_certification` and `WdpClaimLedgerCertificationAdapter`. Every claim's status is recomputed from its evidence pointers, dependency statuses, and `PROD-P2` numeric provenance gate using the exact 15-to-5 `ClaimStatus` lattice (`VERIFIED`, `BOUNDED_EXTERNAL`, `OPEN_DECLARED`, `UNVERIFIED_WRITTEN`, `INVALID_LINK`, from `PROD-P5-NEXT-1`, `PROD-P5-NEXT-2`, `PROD-P5-KILL`), treating missing pointers as unknown/invalid and attaching a `PROD-KERNEL` SHA-256 receipt.

## Mathematical Formulation

Let $\mathcal{L} = \{c_1, \dots, c_m\}$ be a finite claim ledger with dependency DAG $D(c_i) \subseteq \mathcal{L}$ and evidence pointers $E(c_i)$.
1. **15-to-5 Status Projection (`map_15_to_5_status`)**: Maps the 15 raw ledger statuses into the 5-status lattice $\mathcal{S}_5 = \{\text{VERIFIED}, \text{BOUNDED\_EXTERNAL}, \text{OPEN\_DECLARED}, \text{UNVERIFIED\_WRITTEN}, \text{INVALID\_LINK}\}$.
2. **Pointer & P2 Provenance Gate**: If any $p \in E(c_i)$ is missing from `available_pointers` or if $c_i$ requires numerical provenance (`requires_numeric_provenance = True`) when the `PROD-P2` gate is unverified, the pointer is marked non-existent and $c_i$ downgrades to `INVALID_LINK` / `UNVERIFIED_WRITTEN`.
3. **Dependency Propagation (`WdpLedgerCertifier.recompute`)**: A claim $c_i$ cannot retain `VERIFIED` if any dependency $d \in D(c_i)$ downgrades below `VERIFIED`.

## Verification Summary
- `evaluate_claim_ledger_certification` in `omega_engine_woland` certifies valid pointer-backed claims as `VERIFIED`, downgrades claims with missing pointers or downstream dependents when a pointer is removed, downgrades numeric claims when `p2_provenance_verified=False`, and emits a verified `PROD-KERNEL` receipt with `AuthorityEffect: None`.


# PROD-P5-KILL

Goal id: PROD-P5-KILL

Selected scope for PROD-P5-KILL is recorded in this note.

## Selected scope

Pilot P5 kill-condition evaluator (`evaluate_pilot_p5_kill_conditions`) in `omega_engine_applications/wdp_products/p5_claim_certification/adapter.py` and verification in `omega_engine_applications/tests/test_p3_p5_adapters.py`.

## Hypotheses

H1. The P5 kill conditions (`omega_engine_applications/wdp_products/p5_claim_certification/frame.yaml`) are:
1. *"Authors maintain the claim ledger manually instead of running `CertificationService.certify` in CI."*
2. *"Proved is ever emitted for a claim with a missing D.3 pointer."*

## Derivation

1. **Automated CI certification (`kill_1_manual_maintenance = False`)**: `evaluate_pilot_p5_kill_conditions` runs `WdpCertificationService.certify` in topological dependency order (`21.11`).
2. **D.3 pointer completeness (`kill_2_proved_with_missing_d3 = False`)**: Any `ClaimNode` marked `Status.PROVED` whose `EvidencePointers.missing()` is non-empty is demoted to `Status.UNDETERMINED`, leaving zero `PROVED` claims with missing D.3 pointers.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not allow `PROVED` to survive an incomplete D.3 pointer tuple.


# PROD-P5-NEXT-1

Goal id: PROD-P5-NEXT-1

Selected scope for PROD-P5-NEXT-1 is recorded in this note.

## Selected scope

`WdpCertificationService` and `map_claim_status` / `route_claim_to_ch20_status` (`omega_engine_applications/wdp_products/p5_claim_certification/adapter.py`) implementing the `CertificationService` protocol (`omega_engine_applications/wdp_products/p5_claim_certification/contracts.py`) and mapping `relative_status.ClaimStatus` onto Chapter 20's five `Status` values, with parity and negative-control tests (`omega_engine_applications/tests/test_p3_p5_adapters.py`).

## Hypotheses

H1. `relative_status.ClaimStatus` defines fifteen claim statuses across algebraic, operational, and structural categories (`omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/relative_status/status.py`).

H2. Chapter 20 (`Status` in `omega_engine_applications/wdp_products/p5_claim_certification/contracts.py`) defines five evaluable outcome classes (`PROVED`, `REFUTED`, `UNDETERMINED`, `OUTSIDE_PROFILE`, `REFUSED`).

H3. Every `ClaimCert` requires a concrete witness digest (`PROVED`), counterexample digest (`REFUTED`), remaining-case count (`UNDETERMINED`), profile reason (`OUTSIDE_PROFILE`), or refusal code (`REFUSED`), and structural/non-evaluable `ClaimStatus` labels (`DEFINITION`, `NONCLAIM`, `SYNTHESIS_CONCLUSION`, `INTERPRETIVE`) must be refused with a `TypedRefusal` rather than collapsed into an algebraic truth status (`WDP-CHS-N04`, `WDP-CHS-N06`).

## Derivation

1. **Exhaustive 15-value partition (`CLAIM_STATUS_TO_CH20_STATUS` and `UNMAPPED_CLAIM_STATUSES`)**:
   - `PROVED` $\leftarrow \{\text{EXACT\_ALGEBRAIC\_THEOREM}, \text{WITNESSED\_CONSTRUCTIVE\_EXISTENCE}, \text{FINITE\_EXHAUSTIVE\_VERIFICATION}, \text{REPLAY\_CERTIFIED\_COMPUTATION}, \text{PROTOCOL\_REPLAY\_PASS}\}$.
   - `REFUTED` $\leftarrow \{\text{WITNESSED\_COUNTEREXAMPLE}\}$.
   - `UNDETERMINED` $\leftarrow \{\text{BOUNDED\_EMPIRICAL\_FINDING}, \text{SIMULATION\_OBSERVATION}, \text{CONJECTURE\_FALSIFIABLE}\}$.
   - `OUTSIDE_PROFILE` $\leftarrow \{\text{CONDITIONAL\_IMPLICATION}\}$.
   - `REFUSED` $\leftarrow \{\text{STRUCTURAL\_ABSENCE\_RESULT}\}$.
   - Refused via `TypedRefusal(code="unmapped_claim_status", ...)` $\leftarrow \{\text{DEFINITION}, \text{NONCLAIM}, \text{SYNTHESIS\_CONCLUSION}, \text{INTERPRETIVE}\}$.

2. **Certification service (`WdpCertificationService.certify`)**:
   - Validates `Assumptions` and rejects uncertified claims (`cert.status == Status.PROVED and not cert.witness_digest`) or unknown status codes via `TypedRefusal`.
   - Emits a `ClaimCert` with `authority_effect="None"` when all required status-specific fields are populated.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not promote structural or interpretive statements into Chapter 20 truth statuses.
- It does not permit `PROVED` without a non-empty `witness_digest` or `REFUTED` without a non-empty `counterexample_digest`.


# PROD-P5-NEXT-2

Goal id: PROD-P5-NEXT-2

Selected scope for PROD-P5-NEXT-2 is recorded in this note.

## Selected scope

`WdpCertificationService` (`omega_engine_applications/wdp_products/p5_claim_certification/adapter.py`) implementing `CertificationService` over `witnessed_difference.claims.validate_claim_map` and the WDP §21.11 topological dependency-order audit, verified in `omega_engine_applications/tests/test_p3_p5_adapters.py`.

## Hypotheses

H1. Under WDP Appendix D.3, a `ClaimNode` carries eight evidence pointer slots (`prose_statement`, `claim_ledger_row`, `implementation`, `tests`, `formal_theorem`, `axiom_or_import_report`, `source_revision_and_hash`, `release_artifact`), and any missing pointer (`None`) or missing implementation/test file reported by `validate_claim_map` counts as unknown (`Status.UNDETERMINED`), never as a pass (`WDP-CH20-D01`).

H2. Under WDP §21.11, status recomputation proceeds in topological dependency order: if a dependency $d \in \operatorname{depends\_on}(c)$ is not `Status.PROVED`, then $c$ cannot remain `Status.PROVED` and is demoted to `Status.UNDETERMINED`.

H3. Dependency cycles (`dependency_cycle`), duplicate claim IDs (`duplicate_claim_id`), and unknown dependencies (`unknown_dependency`) are refused with `TypedRefusal`.

## Derivation

1. **Topological 21.11 audit & `validate_claim_map` integration**:
   - Even when a ledger is supplied in reverse dependency order (`(C3, C2, C1, C_IND)` with `C3 -> C2 -> C1`), `WdpCertificationService.certify` topologically sorts the DAG (`C1`, `C2`, `C3`, `C_IND`).
   - When `C1` has a missing implementation file (`validate_claim_map` returns an issue) or a missing D.3 pointer, `C1` becomes `Status.UNDETERMINED`, which propagates to `C2` and `C3`, while `C_IND` remains `Status.PROVED`.

2. **Cycle refusal**:
   - Mutual dependency `A <-> B` is refused with `TypedRefusal(code="dependency_cycle", authority_effect="None")`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not equate profile-relative certification with absolute mathematical completeness (`WDP-CH20-N01`).


# REV-SMRM-P1-LOSS

Goal id: REV-SMRM-P1-LOSS

Selected scope for REV-SMRM-P1-LOSS is recorded in this note.

## Selected scope

Verification (`REV-SMRM-P1-LOSS`) for P1 `WdpAbstentionGovernor` (`omega_engine_applications/wdp_products/p1_abstention_governor/adapter.py` and `omega_engine_applications/tests/test_p1_p2_adapters.py`):
1. The governor refuses `LOSS` certificates whose trap set $T$ omits the initial belief $b_0$ (`b_0 in T` check fails in `verify_certificate`, returning `AbstentionLabel.REFUSED_CERTIFICATE`).
2. `Stalled`, `Exhausted`, and `Impossible` are distinct, non-interchangeable labels (`WDP-CHS-N07`).

## Hypotheses

H1. A valid `LOSS` certificate in Appendix G.4 requires a trap set $T \subseteq B$ such that (i) $b_0 \in T$, (ii) $T \cap B_{\mathrm{goal}} = \emptyset$, and (iii) $T$ is closed under every admissible action from every $b \in T$.

H2. If $b_0 \notin T$, the certificate does not trap the initial state of the arena and must be refused (`RefusedCertificate`).

H3. Operational stagnation (`Stalled`), budget exhaustion (`Exhausted`), and certified arena impossibility (`Impossible` under a task policy) are mutually distinct states (`WDP-CHS-N07`).

## Derivation

1. **Refusal of `LOSS` certificate lacking $b_0$**:
   - Starting from a verified `LOSS` certificate on `example_arenas()["loss"]`, removing `loss_arena["initial"]` ($b_0$) from `cert["trap_set"]` causes `verify_certificate(loss_arena, bad_cert)` to fail the `"b_0 in T"` check.
   - `WdpAbstentionGovernor.verify(loss_arena, bad_cert)` emits `GovernorReport` with `label == AbstentionLabel.REFUSED_CERTIFICATE` and `verified is False`.

2. **Distinctness of `Stalled`, `Exhausted`, and `Impossible`**:
   - On `example_arenas()["stagnation"]`, `evaluate` emits `AbstentionLabel.STALLED`.
   - On `example_arenas()["exhausted"]`, `evaluate` emits `AbstentionLabel.EXHAUSTED`.
   - On `example_arenas()["loss"]` with `task_admits_impossibility=True`, `evaluate` emits `AbstentionLabel.IMPOSSIBLE`.
   - All three labels are pairwise distinct in `AbstentionLabel`.

## Claims this note does not make

- It does not assign operational authority (`authority_effect` is fixed to `"None"`).
- It does not treat `Stalled` or `Exhausted` as evidence of `Impossible`.


# REV-SMRM-P1-QUOTIENT

## Target
Implement the **Congruence Quotient & Observation Refinement Calculus** (`REV-SMRM-P1-QUOTIENT`, unblocking 3 downstream nodes in `goal_dag.jsonl`). Using `certified_progress.observation` and `certified_progress.structural`, we verify when an observation map $q : S \to Y$ forms a congruence on a finite relational model $M$, construct the exact quotient model $M / {\sim_q}$ when it is a congruence, and compute the minimal observation refinement (`refine_observation`) when non-congruence causes loss of information.

## Mathematical Formulation

Let $M = (S, O, Q, c, T)$ be a finite relational model and let $q : S \to Y$ be an observation map inducing the equivalence relation $s \sim_q s' \iff q(s) = q(s')$.
1. **Congruence Criterion (`is_congruence`)**: $q$ is a congruence for $M$ if and only if for all $s \sim_q s'$ and every action $a$:
   - $\forall o \in O,\; o(s) = o(s')$,
   - $\forall t \in T(s, a),\; \exists t' \in T(s', a)$ such that $q(t) = q(t')$ and $c(s, a, t) = c(s', a, t')$.
2. **Quotient Model (`quotient_model`)**: When `is_congruence(M, q)` holds, $M / {\sim_q}$ is well-defined on quotient classes $[s]_q$ and passes `check_quotient(M, q)`.
3. **Refinement Repair (`refine_observation`)**: When `is_congruence(M, q)` fails, iterative partition splitting refines $q \mapsto \widehat{q}$ until `is_congruence(M, \widehat{q})` holds and `check_refinement(M, q)` passes.

## Verification Summary
- Coarse non-congruent observation fails `is_congruence`.
- Refined observation $\widehat{q} = \mathrm{refine\_observation}(M, q)$ restores congruence and passes both `check_quotient` and `check_refinement`.


# S(n) Tower Architecture Code & Verification Harness

**AuthorityEffect:** None.

## Overview

This directory provides the canonical Python source models and test suites for the S(n) tower. The curriculum notebooks they accompanied were retired on 2026-10-06.

The Python models formalize the internal algebraic shadow and pedagogical laboratories across four distinct layers:

1. **Core Stages ($S(0)$ through $S(6)$)**: Ground inertia, lone mark subsingleton collapse, symmetric permutation retention, cost-2 separation floors, complete graph orbit closures, external continuation demand, and section lift/retraction descent identities ($\rho_N \circ \alpha_N = \operatorname{id}$).
2. **Formal Mathematical Realizations**: Simplicial boundary complexes ($\partial^2 = 0$), bounded quantifier $\Delta_0$ evaluation, 2-polygraph confluence rewrites, monadic adjunctions ($F \dashv G$), dagger categories, de Bruijn shift dynamics, RGB epistemic quarantine, filtered ind-objects, discrete Hodge decomposition, and autopoietic read-only reflection.
3. **Downstream Domain Applications**: Topological relational join pullbacks, dual-channel linear session protocols, Third Layer Law boundary enforcement, discrete Regge metric Gram positive-definiteness ($G > 0$), and 4D hinge deficit angles.
4. **Verification Machinery (Layer 4)**: Bounded Quantifier Alternation Monitors ($k \le 12$), DDA 14-tuple event ledgers with fuel conservation, Kleene 3-valued truth logic ($0, 1, 2$), and the Layer 4 RGB Tripartite Authority Separation Firewall.

---

## Module Layout

| File | Purpose | Primary Exports |
| :--- | :--- | :--- |
| [`sn_core.py`](sn_core.py) | Track 000 Core Stages | `S0Ground`, `S1Supply`, `S2Collapse`, `S3Separation`, `S4Orbit`, `S5Continuation`, `S6Descent` |
| [`sn_realizations.py`](sn_realizations.py) | Track 010 Realizations | `Simplex1`, `Simplicial1Skeleton`, `irreflexive_cut`, `bounded_forall`, `bounded_exists`, `Polygraph2`, `AdjunctionCochain`, `DaggerArrow`, `debruijn_shift`, `authority_filter`, `RGBChannel`, `FilteredIndObject`, `DialectProjection`, `DiscreteHodge`, `HashimotoGraph`, `AutopoieticAudit` |
| [`sn_applications.py`](sn_applications.py) | Track 020 Applications | `topological_relational_join`, `SessionChannel`, `DownstreamApplication`, `ReggeMetric`, `ReggeCurvature` |
| [`sn_verification.py`](sn_verification.py) | Track 030 Verification | `AlternationMonitor`, `DDAEventRecord`, `Kleene3Logic`, `VerificationRGBFirewall` |
| [`check_sn.py`](check_sn.py) | Grammar Conformance | EBNF grammar recognizer verifying `sn.ebnf` against test cases |
| [`tests/`](tests/) | Unit & Conformance Tests | Targeted pytest suites for all models and grammar |

---

## Verification CLI Commands

All commands are pinned to Python 3.12 under Windows (`py -3.12`).

### Run Targeted Pytest Suites

```bash
# Run S(n) core models test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_core.py

# Run S(n) mathematical realizations test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_realizations.py

# Run downstream applications test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_applications.py

# Run Layer 4 verification test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_verification.py

# Run EBNF grammar conformance test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_grammar.py
```

---

## Pedagogical & Claim Discipline Invariants

1. **AuthorityEffect:** `None.`
2. **Non-Conflation Fences:**
   - Realization $\neq$ Genesis extension
   - Application $\neq$ Realization
   - Verification $\neq$ Genesis authority
   - $\rho_N \circ \alpha_N = \operatorname{id}$ (Section retraction identity)
3. **Epistemic Classifications:** All assertions in this package represent bounded computational checks and formal models within toy settings.


# Calibrated recovery reference

Appendix X of the [paper](../../witnessed_difference_programme.md) gives the
written interval, finite-reduction, and cost proofs. This reference accepts
exact rational data. It treats interval products as adversarial report models;
it cannot infer physical realizability or calibration traceability.

Cost certificates require the scope tag
`"cost_domain": "ideal_calibrated_interval_product"`. They certify costs for
the full ideal calibrated product, without raw-encoding resource bounds.
Untagged older certificates must be explicitly reproposed and replayed;
verification never silently supplies the missing contract.

The raw API admits at most 160 characters per canonical rational value and
256 bits per numerator/denominator, before applying calibration. Model
admission does not establish inverse-calibration closure within this domain.
For gain `1/2**255`, offset zero and point supports `{0}` and `{2**255}`,
the two-state ideal fixed/adaptive costs are both `1`, but the high state's
unique raw value `2**510` needs 511 bits and yields `INVALID_REPORT`. The low
state's raw value `0` verifies. This resource refusal is neither mathematical
infeasibility nor an accepted wrong answer. A cost claim for operation through
this bounded API requires a separate admitted-encoding argument.

From the paper directory, using Python 3.12:

```sh
python -m pytest -o addopts='' code/unit_tests/test_calibrated_recovery.py code/unit_tests/test_finite_observation.py
PYTHONPATH=code python -m calibrated_recovery.replay --verify code/calibrated_recovery/certificates.json
lean code/calibrated_recovery/TransferLaws.lean
```

The Lean source uses core only and is checked with Lean 4.33.1. The first three
declarations depend on `propext`, `Classical.choice`, and `Quot.sound`; the last
three have no axiom dependencies. They prove logical transfer and soundness,
not the real-analysis or observation-cost theorems.

The three stored cost certificates cover the separated example (fixed 7,
adaptive 4), touching intervals (infeasible), and the rectangular enclosure
of the shared-noise example (infeasible). The actual shared-noise model has
cost 2 by the written cancellation proof. Passing its enclosure to the checker
does not authorize a claim of physical impossibility.

`evaluate(model, report, proposed_answer)` validates a separate proposal against
the trusted model and the report. Its statuses are `VERIFIED`, `ABSTAIN`,
`INCONSISTENT`, `INVALID_REPORT`, and `INVALID_PROPOSAL`. None grants action
authority. The model must come from the caller's trusted configuration.
Unit tags and the model digest detect mismatched data; they do not authenticate
a sensor or prove that its supplied error bounds hold.

Reports are dictionaries with exactly these fields:

```json
{
  "model_sha256": "the digest of the separately supplied model",
  "visible": "*",
  "readings": [{"channel": "A", "raw_unit": "raw", "value": "-1/2"}]
}
```

There is no JSON-text parser in this API: a caller decoding bytes must reject
duplicate keys before handing over the dictionary. Reading values must be
canonical rational strings. Calibration is the model's declared nonzero affine
map; its enclosures already include the admitted error budget.
Both report and cost-certificate parsers bound the text and reject exponent,
decimal, and non-ASCII forms before constructing a fraction. Cost text has a
separate limit that accommodates sums of all twelve admitted 256-bit prices.

To propose new finite certificates, run `replay --propose` with an explicit
output path, then replay that file with `--verify`. Verification reconstructs
the finite lift from the trusted model and checks the supplied tables. It
never calls the solver to replace an invalid certificate. The existing
ten-state and twelve-instrument caps are enforced before exhaustive solving;
exceeding a cap is a resource refusal, not infeasibility. No native production
cost evaluator is added by this reference.


# Exact locality and smearing reference

From the paper's `code` directory (with the repository on `PYTHONPATH`):

```sh
python -m locality_smearing.replay check
python -m certified_progress.calculus
```

Both replay the submitted witnesses without model calls. The first reconstructs
the original sixteen-state CAR operators, checks four rational response matrices
against independent congruence witnesses, and checks syndrome, readout, temporal
pairing and cochain data. It also binds the integer M=1 Lean matrix to the actual
CAR construction. Its rational time-limit threshold is a consequence of the
written analytic estimate, not a numerical proof of that estimate.

Use `python -m locality_smearing.replay generate` or
`python -m certified_progress.calculus --write` only to regenerate local evidence
after intentional source changes. Regeneration is distinct from replay; a
failed submitted witness is not repaired inside the checker.

`car.py` and the generation branch propose concrete witnesses. `checker.py`,
`locality.py`, the reused exact congruence verifier, and the progress checker
replay them against separately supplied inputs. No billed usage or physical
instrument realization is inferred. See the paper's
[evidence map](../../docs/derivation_evidence.md) for exact proof boundaries.


# Sharp Observer Completion

Read [the full theorem](sharp_observer_completion_theorem.md) for the proofs,
source graphs, scope conditions, and counterexamples. WDP §10.6 and
GEN-WDP-46 integrate this finite rational result into the monograph.

The proposal and exact matrix code use Python 3 and the standard library. Functional evaluation and certificate replay require the installed WDP package (or its code directory on PYTHONPATH) and the native `evaluate_wdp_functionals` executable from `code/rust`. Set WDP_FUNCTIONALS_BIN to its absolute path. No network is used during replay.

Run from this directory:

~~~text
python replay_examples.py check observer_completion_certificates.json
python replay_examples.py adversarial observer_completion_certificates.json
python observer_completion.py check generic_receipt.json generic_input.json
~~~

Generate a fresh receipt for the supplied generic problem:

~~~text
python observer_completion.py solve generic_input.json
~~~

The solve command prints JSON to standard output. To regenerate the full
example certificate file, use:

~~~text
python replay_examples.py generate observer_completion_certificates.json
~~~

The source replay checks four cases: the three-patch carrier, both source
conventions for the coupled carrier, and the scalar quotient witness
extended by a newly declared zero observer. Matrices are reconstructed from
the source site/interface operators. All numbers use exact rational arithmetic.

The general solver accepts d0, Q, and a target of raw, quotient, or both.
An optional V_facets/augmented_facets pair requests sharp constants.
Matrix encoding contains rows, cols, and data, with rational entries stored
as strings. The completion row count follows from the theorem; the
augmented report norm must have that many additional dimensions.

General polyhedral recovery uses exhaustive vertex enumeration and can
be very expensive. The source examples instead carry compact global
linear identities and saturation witnesses.

The delivered package contains:

- Source graph, image, kernel, and intersection dimensions.
- All twelve displayed minimum completions and their recovery constants.
- Generic exhaustive polyhedral recovery and weighted rational LP duals.
- Rejection of 15 deliberately tampered certificates.
- Restricted-coordinate-menu counterexample and zero-space cases.
- Generic CLI solve/check agreement with a separately supplied input.

Repository review additionally corrected the zero-recovery-domain convention
and the scope of rational distance certificates. The checker now validates
strict JSON and canonical rational strings, independent expected inputs,
every retained field, nested evidence scopes, adapted subspace bases,
active vertex rows, initial failures, and zero-dimensional branches.
Delivered receipts retain their historical source bindings. Regeneration and replay must use the current declared inputs and current checker.

The reviewed adversarial command rejects 15 mutations. A further 27 scoped
pytest cases cover source witnesses, malformed inputs, changed claims,
vacuous recovery and an independent determinant-minor oracle over 81 tiny
presentations and 243 completions. From the WDP package root, with pytest
installed and `code` on `PYTHONPATH`, run:

~~~text
python -m pytest -o addopts='' -q code/unit_tests/test_observer_completion.py
~~~

This is a paper-scoped reference implementation. No full repository suite,
or Lean formalization is claimed. Norm and dual-pairing evaluations delegate to omega_functional through the native executable; the completion identities are checked by the Python certificate checker. Certificates
are mathematical evaluation evidence and have no authority effect.

[source_provenance.json](source_provenance.json) preserves the delivered
source commit, Git blobs and the author's WDP attachment hash. The three
Git blobs were independently confirmed. The original WDP attachment bytes
were not supplied here, so that hash remains source-declared provenance.
[delivered_sha256sums.txt](delivered_sha256sums.txt) preserves the original
eight package hashes, all checked before modification; it does not describe
the reviewed files. [repository_review.json](repository_review.json)
records checks and corrections. The parent WDP release manifests bind the
reviewed tree. Checksums establish byte consistency, not authorship or proof.


# PFP calculus candidate: live evaluation and archived replay

**AuthorityEffect: None.** This is paper-scoped evaluation evidence. Ordinary
replays make no provider calls; `live_run.py run` performs one explicitly
configured call, with no retry or paid fallback.

The original seed is retained byte-for-byte in `source/seed.txt`:

> Integrate the function f(x) = x from integer 0 to integer 10.
> Provide the single exact numerical result.

The admitted profile is the ordinary real Riemann integral on `[0,10]`, encoded
using rational polynomial coefficients. The words “integer 0” and “integer 10”
describe its endpoints. The polynomial witness establishes the derivative
identity on all real inputs, followed by exact endpoint evaluation; this is
not numerical quadrature.

`source/model_result.json` and `source/model_receipt.json` retain the actual
archived round-04 response and its declared Run G 2.5 Flash generation metadata.
Those metadata were not re-queried from the provider. Source files were staged
additions in the primary checkout at HEAD `952f5a56d862eec6ba7ba38210aade008a642931`;
the individual byte hashes in `source_provenance.json` bind them, rather than
misidentifying them as committed content at that HEAD. The original checker is
retained unchanged in `source/calculus_reference_check.py`. The live runner,
which implicitly loads environment files and implements only rounds 3 and 4,
is not imported or executed.

The new adapter records a host audit and extraction of those exact candidate
bytes, then executes the supplied Stage 5 obligation through that source
checker. Candidate identity, seed, profile, audit routing and parent artifacts
are bound and checked before mathematical evaluation. Its audit covers source
fidelity and routing only. It does not pretend to establish arbitrary prose
claims around the witness.

The archived antiderivative `F(x)=x^2/2` is accepted with exact result `50`.
A separately labelled host adversarial control `F(x)=5x` has the same endpoint
difference `50` but is rejected because its derivative `5` differs from `x`.
The model candidate is never replaced with that control, or with a computed
solution. Both retain `AuthorityEffect: None`.

From the paper's `code` directory:

```powershell
python -B -m pfp_calculus.replay
```

`replay_receipt.json` stores the result. `unit_tests/test_pfp_calculus.py` checks
the two outcomes, candidate preservation and ten boundary mutations, including
wrong candidate IDs, invented source quotes, stale parents, changed inputs and
authority escalation. The scoped run passed 14 tests.

The numbered model Stages 1–4 and 6–8 were **not executed** for the archive episode.
The archived prompt explicitly describes a standalone probe. Host-generated
audit and extraction records cannot retroactively turn it into the prepared
rounds 13–20 model sequence. The general SG staged runner still requires an
actual calculus adapter and meaningful injected-checker integration. These
remain outside this bounded archived-model-to-host replay.

## Fresh single-example evaluation, 2026-10-04

`live_20261004/` contains a fresh typed two-level PFP request to
`stealth/space-bunny-alpha`, generation
`gen-1791160037-Fc3JtoY58i7oHmvXqMWI`. The shared system rules, original seed,
explicit real profile, different worked example and required witness schema
were saved as one YAML packet and dispatched in separate system/user roles.
The worked example integrates the constant function 2 on `[0,3]`; the answer
to the requested integral is not supplied in the model-visible packet.

The existing `omega_engine_providers.infrastructure.openrouter_transport`
performed exactly one request, with maximum 2048 output tokens and provider
fallbacks disabled. Before dispatch the runner recorded OpenRouter's endpoint
metadata and required all active endpoint prices to be zero. An explicitly
provided configuration path supplied credentials; neither credentials nor
environment-file contents appear in the artifacts. No new call follows this
round. The raw provider usage reports cost **0 USD**; this is a returned cost
field, not an estimate or an independently reconciled account balance.

The fresh model candidate passed the host's identity/source audit and unchanged
extraction, then Stage 5 independently accepted its derivative witness and
result `50`. The separately labelled host control `F(x)=5x` failed the derivative
obligation despite its endpoint result `50`. The audit and extraction are
explicitly **host-owned**. The completed scope is one actual model-proposal to
host-evaluation example; it does not require or imply a full eight-stage model
campaign, a Rust implementation, or execution authority.

Replay the retained provider bytes without a network call from `code`:

```powershell
python -B -m pfp_calculus.live_run replay --run-dir pfp_calculus/live_20261004
```

The final scoped test file has **21 passing tests**, including replay of the
retained live receipt while network access is disabled, exact response binding,
and refusal of unknown or nonzero endpoint pricing.


# Question-preserving encoding experiment

The native `omega_wdp::question_preserving_encoding` module owns this bounded
integer-quadratic experiment. This Python directory transports requests and
compares the deposited receipt with a fresh native replay; it computes no
cochain functional. Closure arithmetic calls `omega_functional::Gamma2Functional`.

From the monorepo root, build the native example:

```console
cargo build --manifest-path omega_engine/crates_rs/Cargo.toml --locked -p omega_wdp --example question_preserving_encoding
export WDP_QUESTION_ENCODING_BINARY="$PWD/omega_engine/crates_rs/target/debug/examples/question_preserving_encoding"
```

If `CARGO_TARGET_DIR` is configured, use the executable under that directory
instead. From this paper's `code/` directory:

```console
python -m question_encoding.replay --check
```

`--write` intentionally refreshes the receipt after a reviewed implementation
change. Both modes require the canonical monorepo sources and compiled native
example. A standalone deposit retains the result and its source hashes but
does not contain the monorepo dependency graph. Missing native capability is
an error, and never selects a Python solver.

The experiment exhausts 225 derivative/initial-value tasks and 125 candidate
polynomials. It separately runs lexicographic enumeration, direct algebraic
reconstruction, and anchored cochain reconstruction. Every proposed answer
passes through the same exact polynomial checker. The stronger direct
reconstruction baseline prevents attributing the benefit of solving linear
equations to the cochain representation.

The JSON driver also accepts `verify_direct` or `verify_cochain`, each with an
independently supplied `expected_task` and a `report` JSON string. A valid but
wrong candidate returns `accepted: false`; malformed reports and task
mismatches return a typed refusal and exit 2. No result authorizes an action.


# Relational coincidence checks

Exact finite checks for a corrected reading of the general-relativity source paper
[Relational Point Coincidence, Witnessed Difference, and Dressing Field Normal Forms](../../../../general_relativity/relational_point_coincidence_and_witnessed_difference/relational_point_coincidence_and_witnessed_difference.md)
(dated 2026-10-01). Line numbers below refer to that manuscript. Standard library only;
nothing is imported from the source paper or any other package.

## What is checked

1. **Point coincidence is the superkey property.** Postulate 2.1 (line 105) says that
   equal values on K = {phi0, phi1, phi2, phi3} identify the row. That is the superkey
   condition, as line 107 says; lines 109 and 112 then call K a candidate key on a
   dimension argument that no instance can check. On the source's own three rows
   (`test_relational_spacetime.py` lines 18–29) the instance candidate keys are
   {kretschmann}, {matter_density}, {phi0}, {phi1, phi2} and {phi1, phi3}: K is a
   superkey but not minimal. The source's own line-38 assertion has {phi1, phi2, phi3}
   determining matter_density, and on these rows that subset is a superkey. A constructed
   five-row instance with the same heading
   has K as its only candidate key. All dependency checks are about one supplied
   instance; keys of a schema depend on its declared dependencies, and implication under
   declared dependencies is not decided here.
2. **Heath decomposition on an instance.** If X→Y holds in R, then
   R = R[X∪Y] ⋈ R[X∪Z]. This is checked on the source's observer rows, on all 256 Boolean
   relations over three attributes (12 splits each), and on negative controls where the
   dependency fails and the join adds spurious rows. The dependency is sufficient, not
   necessary: some instances rejoin losslessly without it. A lossless decomposition of one
   snapshot says nothing about update anomalies, so "No update anomalies occur" (line 149)
   is unsupported. The S,J,T countermodel of the WDP
   [SQL note](../../docs/sql_normal_form_presentation.md) is replayed: each component edit
   is locally legal, and the rejoined relation violates SJ→T.
3. **Dressing-field convention.** S3 acts freely and transitively on the six orderings
   of a, b, c (g·φ moves the label at position j to position g(j); a permutation p is the
   tuple of images p[i]). With u(g·φ) = g·u(φ) and φ^u := u(φ)⁻¹·φ, all 6⁶ = 46656 maps
   are enumerated: exactly 6 are equivariant, and each is invariant, idempotent and sends
   every configuration to one representative. u(φ^u) = e follows from equivariance. No
   non-identity element fixes a dressed configuration, so "basic" means constant along
   orbits, not fixed. The source's printed conventions are encoded as written:
   - §1.2 (lines 62–66): φ^h = ρ(h⁻¹)φ, u^h = h⁻¹u, φ^u ≡ ρ(u)φ. The equivariance is the
     corrected one; the dressing lacks the inverse, and the step
     ρ(h⁻¹u)ρ(h⁻¹)φ = ρ(u)φ fails. At φ = (a,b,c), h = (1,2,0):
     (φ^h)^u = (c,a,b) but φ^u = (a,b,c). It fails on Z3 too, so commutativity is not
     the issue here.
   - Prop. 4.1 (lines 172–173): φ^g = ρ(g)φ, u(φ^g) = g⁻¹u(φ), Π(φ) = ρ(u(φ))φ. The proof
     moves ρ(g⁻¹) past ρ(u(φ)), which needs the two to commute. In S3 no map satisfies the
     stated equivariance (0 of 46656), since it forces (g₁g₂)⁻¹ = g₁⁻¹g₂⁻¹. The rewrite
     fails at g = (0,2,1), u(φ) = (1,0,2), φ = (a,b,c): (c,b,a) instead of (b,a,c).
     Taking u(g·φ) = u(φ)g⁻¹ instead repairs it; those fields are the inverses of the
     corrected ones and give the same dressed configurations.
   - Z3, as the rotation subgroup of S3: the Prop. 4.1 convention is satisfiable
     (9 maps), invariant, and agrees with the corrected one under u ↦ u⁻¹, with one
     representative in each of the two orbits.

## Command

From the WDP package root, with Python 3.12:

```sh
py -3.12 -m pytest code/relational_coincidence/tests -p no:cacheprovider -o addopts="" -q
```

The package's default `testpaths` do not include these tests. Finite FD operations are
owned natively by `omega_category_theory::finite_functional_dependencies` (SQL note,
"Ownership and evidence ceiling"); these are paper-local reference checks.

## Not carried from the source

- Gauge fixing versus dressing table (§4.2, lines 178–183): continuum claims about Gribov
  copies, BRST and path integrals; no finite check here bears on them.
- Zero boundary edge modes (lines 30, 181): this model has no boundary or field theory,
  and the source gives no derivation.
- Holonomy defect Γ₂ (line 32): the source defines no complex, connection or computation
  for it.
- Relational local green, global red (Theorem 6.1, lines 227–232): the source exhibits no
  configuration; its code checks a dual witness on a bare triangle not tied to any
  RPCNF/DFNF chart or Jacobian.
- RPCNF and DFNF (§5): RPCNF item 2 treats a four-attribute superkey as key minimality,
  and DFNF item 1 uses the Prop. 4.1 equivariance discussed above.

## Non-claims

These are finite checks on stated instances and on actions of S3 and Z3. They do not
model spacetime, fields or general relativity, they do not decide implication under
declared dependencies, and they say nothing about continuous gauge groups.


# Native evaluator ownership

This package is a paper adapter to the repository's canonical Rust implementation.
Run Cargo from this directory; the path dependencies require the repository checkout.

Proposal search belongs to `omega_solvers`. Every Phi1 residual mass and exact
primal-dual replay is evaluated by `omega_functional::phi1::Phi1Functional`.
The former in-package calculator copy has been removed. The graph solver's
paper examples now run in `omega_solvers::graph_phi1::paper_conformance`.

Previously published build receipts and release manifests describe their pinned
source snapshots. They are historical evidence, not validation of this refactor.


# Native causal execution and selected local 3-witnesses

**AuthorityEffect: None.** These are finite, input-bound certificates for
Appendices P.14--P.17. The existing ideal-price and minimum-swap scripts retain
their combinatorial scope. The new integration explicitly executes
`omega_wdp::genesis_source_execution::Source25Run` through a thin Rust adapter.

## What is retained

- `five_edit_problem.json` declares an actual initial raw state, seven named
  occurrences, three unique births, precedence and protected price definitions.
  Its 24 linear extensions execute all five native kinds. Every history has
  protected totals `(3,1,2,2)` for term additions, assertion additions, source
  size difference and plain-state cost difference. The latter two are state
  differences, rather than accumulated state fees.
- `antichain_problem.json` has four independent events and 24 native histories.
  Its named births make the token-to-native alignments nontrivial.
- `execution_fixtures.json` retains both full execution certificates, every
  native intermediate state and descriptor, token maps, framed ideal boundaries,
  exact prices, and backtrack/square/braid certificates. The second execution
  certificate is shared by digest rather than copied three times.
- `native_build_receipt.json` binds the adapter, builder, explicit dependency
  source files, Rust compiler, Cargo resolution and executable. The local build
  uses the complete main checkout because this worktree omits the native crates.
  `native/Cargo.lock` retains the resolved dependency lock. The executable is
  retained locally under the ignored repository `target/causal_replay/` tree.
- `replay_receipt.json` records four accepted replays and five refusals: a valid
  poset with impossible Remove, altered alignment, wrong replacement offset,
  altered framed boundary and a braid involving comparable events.

## Replay the submitted evidence

From the repository root, set the three paths explicitly and run:

```powershell
$paper = 'atlas/papers/finite_obstruction_calculus/witnessed_difference_programme'
$sourceRoot = 'C:/Users/a343o/source/repos/the_symbol_game'
$binary = 'target/causal_replay/target/debug/wdp_causal_replay.exe'
$buildReceipt = "$paper/code/causal_certificates/native_build_receipt.json"
py -3.12 "$paper/code/causal_certificates/replay_examples.py" check `
  --native-bin $binary --native-build-receipt $buildReceipt --source-root $sourceRoot
```

The checker uses the separately supplied problem, reexecutes every complete
schedule through the actual owner, and compares the submitted certificate
without modifying it. Missing native configuration, changed source or binary
bytes, native refusals and nonzero protected price curls refuse acceptance.
There is no implicit source discovery and no Python transition fallback.

`scripts/check_causal_execution.py` also accepts `create` and `check` for one
problem/certificate pair. `scripts/check_causal_three_cells.py` checks a standalone
3-certificate against independently supplied problem and two-history boundary
request. The bundle helper restores the shared execution certificate before
calling that same verifier; it does not regenerate a replacement witness on
replay.

## Build and test profile

To build against an explicitly selected complete checkout:

```powershell
py -3.12 "$paper/code/causal_certificates/native/build_native.py" `
  --source-root $sourceRoot --build-dir target/causal_replay
```

The builder runs Cargo offline with one compilation job. A different build,
source revision or executable requires newly named evidence rather than silently
rebinding the retained literal certificate. New evidence can be generated with
`replay_examples.py create --fixtures <new-file> --output <new-receipt>` and the
same explicit native flags. It refuses to overwrite submitted fixtures.

For the two scoped integration test files, set `WDP_CAUSAL_NATIVE_BIN`,
`WDP_CAUSAL_BUILD_RECEIPT` and `WDP_CAUSAL_SOURCE_ROOT` to the corresponding paths. These tests carry the `monorepo` marker; `verify_deposit.py` deselects them because the native owner lives in the engine, not in this package.
An absent integration profile is reported as skipped, never fresh native PASS.
The recorded run used Python 3.12.14 and the actual Rust adapter: **35 passed,
zero skipped**. Tests cover the complete binding, invalid inputs, missing
birth-before-use, a native refusal after another legal order, a nonzero
source-size fee curl, all local relations and whiskering, altered boundaries,
empty/single-event cases, and distinct 3-certificates with identical boundaries.

## Scope

The certificate checks every linear extension of its supplied family, bounded
by eight events and 10000 schedules. It checks rooted complete histories and
their admissible swap-proof replacements, including prefixes and suffixes. It
does not synthesize a 3-certificate for arbitrary parallel proofs, identify
distinct 3-certificates, supply higher cells or settle general guarded-history
coherence. In particular, it does not manufacture all-order admission for the
guarded counterexample in P.18.

Token translation, frame comparison and certificate orchestration are Python
presentation machinery. State admission, enabled changes, state transitions,
native occurrence prices, source size and plain-state cost are computed by the
existing Rust owner. No source-level proof of that owner's implementation or
new Lean theorem is claimed by these replay receipts.

## Guarded families (Appendix P.20)

`guarded_compatible_*`, `guarded_p18_*` and `guarded_three_pairs_*` are
problem/certificate pairs of schema `wdp-guarded-coherence-v1`, emitted by
`cargo run -p omega_wdp --bin wdp_guarded_history -- <problem.json>`. The first
is a kind-ordered family with refused orders, a star base and three coherence
witnesses; the second is P.18's disconnected family; the third is the
within-component counterexample (54 legal histories, rational first homology of
rank one, a separating cocycle). They were replayed on 2026-10-06 against a
fresh build of this adapter, recorded in `native_build_receipt_guarded_2026_10_06.json`:

```powershell
py -3.12 "$paper/scripts/check_guarded_coherence.py" check `
  "$paper/code/causal_certificates/guarded_three_pairs_problem.json" `
  "$paper/code/causal_certificates/guarded_three_pairs_certificate.json" `
  --native-bin $binary --native-build-receipt "$paper/code/causal_certificates/native_build_receipt_guarded_2026_10_06.json" `
  --source-root $sourceRoot
```

The checker recomputes every linear extension's legality natively, the swap
complex, components, kind compatibility and each component's rational
first-homology rank (exact elimination over Q). It checks a submitted star base,
and when none is submitted it confirms that no legal history is one. It replays
each coherence witness and checks the cocycle on every legal face. Each swap edge
is checked for unchanged source and target frame boundaries only; unlike P.17's
three-cell replay it does not compare protected totals along the edge, because
P.20 claims framed boundaries only. A witness may carry at most 250,000
replacements, the same bound as the native owner. The older `native_build_receipt.json`
remains bound to the earlier binary and is not rebound.

# Certified finite progress

This reference implementation checks finite belief-game certificates against the
original declared model. It is the executable repair for the Appendix S review
counterexamples. The corrected Appendix S is integrated into the main WDP
manuscript, and its mathematical modules are registered in the aggregate Lean
harness. Formal and executable evidence remain separately scoped.

## Interfaces

- `compile_model(model)` reconstructs reachable beliefs, enabled actions, targets,
  exact positive rational costs, and supplied resolution tables from the input.
- `solve_progress(model, max_horizon=None)` proposes a losing trap or an optimal
  winning strategy. A declared horizon limit produces `Undetermined` when the
  required finite minimax horizon exceeds that limit.
- `check_certificate(model, certificate)` independently replays the submitted
  witness. It never invokes the producer or substitutes another strategy.
- `refine_observation(model, blocks)` refines a partition of reachable beliefs
  until target, action, price, and successor-class signatures agree.
- `report_termination(model, certificate, budget)` distinguishes a checked
  optimal budget lower bound from a merely feasible strategy's upper bound.

Certificates bind the model digest, task, assumptions, authorization metadata,
initial belief, submitted strategy, rank, values, and losing closure witnesses.
Authorization metadata records the declared context; this package does not grant
institutional authority. Supplied resolution truth tables remain assumptions.

## Local replay

With the paper's `code` directory on `PYTHONPATH`, an example is:

```python
from certified_progress import check_certificate, solve_progress
from certified_progress.fixtures import cheaper_route

model = cheaper_route()
submitted = solve_progress(model)["certificate"]
receipt = check_certificate(model, submitted)
assert receipt["accepted"] and receipt["initial_value"] == "2"
```

The direct route costs five; the two-step route costs two. A forged stalled
classification hiding the cheaper route is refused.

Run the three focused test modules from the paper root, with `code` on `PYTHONPATH`:

```text
python -B -m pytest code/tests/unit_tests/test_certified_progress.py code/tests/unit_tests/test_progress_observation.py code/tests/unit_tests/test_progress_replay.py -q -o addopts=
```

The scoped run has 58 tests across three modules, including
`code/tests/unit_tests/test_progress_replay.py`. One independently enumerates every policy in each
of 4,096 small finite games and compares its outcome and exact cost with the
producer, then checks the submitted certificate. Other tests cover false stalls,
terminal value shifts, omitted initial beliefs, terminal-as-loss claims, missing
model targets, dead ends, observer partitions, and changed witness bindings.
Replay makes no model calls.

## Formal evidence and remaining work

From `lean4`, compile `WitnessedDifference/CertifiedProgress.lean` with Lean
4.33.1. Its 23 printed declarations prove reachability, losing-trap soundness and
existence, ranked certificate soundness, and exact rational optimality from the
stated upper and lower certificate laws. Its axiom union is `propext`,
`Classical.choice`, and `Quot.sound`; it contains no `sorry` or custom axioms.

`BeliefGameQuotient.lean` adds 16 audited declarations proving two-sided game
transport, achievable-budget equality, optional-action monotonicity, and a
constructive greatest finite stable relation which remains an equivalence for
an equivalence seed. The aggregate spine has 33 modules and 493 declarations.

This is mechanization of a mathematical game model. It does not verify the
Python implementation or concrete producer's horizon construction. The sharper
partition block-round bound is a written proof and an executable check;
the Lean relation algorithm uses its finite seed-pair count as the bound.

Run `python -B -m certified_progress.replay` with `code` on `PYTHONPATH` to
replay the retained eight accepted certificates and seven rejected mutations.
Replay requires no model calls. `--write` generates fresh proposals and saves
their independently checked witnesses; it is distinct from replay.

A game loss alone does not establish that an external source problem has no
solution. That interpretation also requires solution coverage and sound target
transport from the faithful-representation theorem.


# Relocated CODA application

The maintained source package is `coda_application` inside WDP. From the WDP
`code` directory, run `python -m coda_application.presentation.cli --help`,
or install both local packages from the WDP root with
`python -m pip install . ./code/coda_application`. The CODA wheel depends on
WDP 2.2.2; WDP includes its Python native transport and observer support.
Build the Rust executables from the full repository as described in the
[WDP guide](../../README.md), and set `WDP_FUNCTIONALS_BIN` to the absolute
path of `evaluate_wdp_functionals`. The Python wheels do not contain that
binary or the sibling Omega Engine crates needed to build it.

# CODA finite application

This Python package evaluates declared finite instances with exact rational
arithmetic and routes the resulting evidence through a local authority
firewall. The [consolidated CODA paper](../../docs/03_deletion_and_archive/source_archive/coda_component_packages/coda/coda.md) is the
retained research source. Its shared mathematics is integrated in
[WDP Appendix P](../../witnessed_difference_programme.md)
and the [CODA decomposition](../../docs/coda_mathematical_decomposition.md).
This application exercises selected finite cases and
does not prove every result in that paper or in its companion monographs.

CODA means **Calculus of Obstruction, Descent, and Authority**. The research
programme names eight components under GTLA's overarching authority
architecture. The application has nine runtime stages because it represents
GTLA terminal routing as its final stage.

| Runtime stage | Paper | Implemented finite behavior | Boundary |
| --- | --- | --- | --- |
| 1 FOC | [Finite Obstruction Calculus](../../../ANA-108-CODA-FOC/coda_foc.md) | Exact rational, unweighted coordinate L1 distance to the full image of a supplied repair map, with checked primal and dual certificates; next-defect norm for a supplied map. | The paper's weighted real-space and second repair-quotient theorems are broader. |
| 2 MUR | [Meta & Universal Re-Presentation](../../../ANA-106-CODA-MUR/coda_mur.md) | Checks declared finite section overlaps and coordinate loss. | No general commutation-square, comparison-span, or holonomy certificate. |
| 3 CS | [Continuum Shadow](../../docs/03_deletion_and_archive/source_archive/coda_component_packages/cs/coda_cs.md) | Checks supplied coarse and fine profile consistency. | No continuum descent theorem follows from the check. |
| 4 CS_Q | [Continuum Shadow to Continuum Bridge](../../../ANA-103-CODA-CS-Q/coda_cs_q_bridge.md) | Finds equal supplied section vectors and a minimum nonzero coordinate distance. | No general image-factor construction or decoder collision bound is implemented. |
| 5 Q | [The Continuum](../../docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md) | Checks rational interval order and diameter. | No metric completion is constructed; the check does not establish that an unknown point is enclosed. |
| 6 A | [Anomalon](../../docs/03_deletion_and_archive/source_archive/coda_component_packages/a/coda_a.md) | Records a positive finite quotient residual in a JSONL register. | The file is persistent but can be deleted by its owner; no universal residual ontology is established. |
| 7 OR | [Omniversal Re-Presentation](../../../ANA-105-CODA-OR/coda_or.md) | Refuses declared incompatible overlaps and empty candidate sieves. | No general gluing or transport theorem is implemented. |
| 8 FDA | [Finite Descent Authority](../../../ANA-107-CODA-FDA/coda_fda.md) | Applies seven application firewall checks to sealed finite evidence and a caller supplied signed grant. | These checks differ from FDA's seven evidence-derived guards g1–g7 and do not construct standing for a five-field FDA packet. |
| 9 GTLA | [General Theory of Layered Authority](../../../ANA-109-CODA-GTLA/coda_gtla_monograph.md) | Emits one of the local authorized, residual, or refusal record variants. | This is an application routing contract, not a proof of general Kleisli factorization or Master Normal Form. |

The application begins with supplied cochain data. It does not construct the
witnessed irreflexive difference that starts the consolidated paper.
The papers' open targets remain open when a finite application check passes.

## Authority scope

An AUTHORIZED application outcome requires zero checked quotient defect and
a one-use HMAC grant accepted by the caller configured keyring, bound to the
problem and computed evidence. A Boolean license field cannot supply this
grant. The keyring does not establish that its operator has institutional or
normative standing. AUTHORIZED therefore names this local contract outcome;
it is not FDA standing, a Zenodo publication decision, or external permission.

The seven firewall checks in domain/firewall_engine.py concern role
separation, exact arithmetic, dual witness validation, cocycle consistency,
the grant gap, the nonterminal budget, and verification limits. They must not
be relabelled as FDA's accepted, deterministic, zero residual mass, skeleton
preserving, exhaustive, no pending lift, and no refusal guards.

The Rust bridge executes the native proposal solver and verifies its certificate
through `omega_functional`. Phi_1 and Gamma_2 are evaluated only by that owner.
A missing executable produces a refusal; there is no Python functional fallback.

## Run and verify

From the WDP root after installing the packages and configuring the executable:

    python -m coda_application.presentation.cli --help
    python -m pytest -o addopts= code/coda_application/tests/test_pipeline_flow.py -q

Run additional test files individually. The
[test catalog](docs/test_catalog_and_failure_modes.md) describes finite
examples and failure modes; passing tests do not promote the paper's open
claims.


# Executable derivation controls

The 59 former `plans/work` packages now live here. Each goal directory retains
its derivation note, Python witness and negative tests. The paired Rust controls
are private test modules in `omega_engine/crates_rs/tests/omega_wdp/derivation_controls`,
compiled by `omega_wdp`'s library test harness. Standalone Cargo manifests and
locks have been removed. These are bounded paper examples, not 59 new engine APIs.

The authoritative goal-to-code bindings are the `mechanization` fields in
[`goal_dag.jsonl`](../../../../plans/goal_dag.jsonl). Each completed goal names
Python code/tests and canonical Rust code/tests, with an explicit coverage class:

- `bounded_algorithm`: the declared finite algorithm under its input contract;
- `finite_control`: a finite calculation or counterexample supporting a written result;
- `assumption_control`: a check of explicitly admitted premises, not their derivation.

A bound source anchor does not assert that a test ran. In particular, finite
CAR or rational-constant checks do not mechanize a thermodynamic limit; finite
character examples do not prove LCA duality; MUB6 fixtures do not classify CHM(6).
Written proofs, existing Lean scope and current execution results remain separate.

Reusable finite reachability mathematics now belongs to
`omega_solvers::finite_belief_game`: positive rational costs, optimal Bellman
certificates, feasible upper bounds, initial-state losing traps, coarsest
congruence and quotient. Its verifier does not call the producer. A feasible
certificate's unclaimed states are unknown, not certified losing. The paper's
`certified_progress` Python code provides the independently implemented finite
model; its broader reporting protocol and parity games are outside this Rust API.

The old `prod-kernel-routing` Rust Boolean checker was deleted. Its pairing now
uses `omega_wdp/tests/test_finite_routing.rs`, which exercises the actual cochain
and guard owner. The Python control uses input-bound `functional_evaluate` and
`functional_verify` through the canonical host. The all-M inertia fixture uses
the existing BigRational dependency; its private bignum implementation was deleted.

From the repository root, run focused controls:

```sh
python -m pytest -q -o addopts= --import-mode=importlib atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/derivation_controls/wdp_appm_t1/test_witness.py
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -j 1 -p omega_wdp --lib paper_derivation_controls
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml -j 1 -p omega_solvers --test finite_belief_game
```

Run at most three pytest files per invocation. Product adapter controls require
the repository and its Python dependencies. Routing additionally requires the
current `omega_symbol_game` executable, selected through `OMEGA_SYMBOL_GAME_HOST`.
No missing native executable is replaced by a successful mock or a skip.

The [October 14 execution receipt](../../manifests/derivation_controls_verification.json)
records the commands, source snapshots and limits of this review.

The migration's source package is a development supplement. Existing versioned
archives, manuscript/PDF bytes and historical execution receipts remain intact.
AuthorityEffect: None.


# One derivation repair round

**AuthorityEffect: None.** The approved single request used the configured
OpenRouter model `stealth/space-bunny-alpha` (Space Bunny Alpha). No separate
“Super Bunny” endpoint was invented. The combined two-level mathematics packet
is retained as `packet.yaml` and `packet.json`, with the exact dispatched copy
under `live_20261004/`. It contains the frozen eight-state observation table,
the two-state unsafe antibody example, ten correction requests, a different
worked example and the required response structure.

The actual generation `gen-1791161698-N4QnW72SRMmTIBU3saic` hit its 4096-token
output limit. OpenRouter returned `finish_reason: length` with no complete
candidate. The host saved **REFUSED_INCOMPLETE_PROVIDER_RESPONSE** and
**NO_ACCEPTED_CANDIDATE**. It did not salvage an incomplete answer, manufacture
a repaired witness, retry, or use a paid fallback. No revised mathematical
statement receives evidence credit from this generation.

Raw usage reports 1783 prompt tokens, 4096 completion tokens and a cost of
**0 USD**. `endpoint_metadata.json` retains the pricing check made immediately
before the request. Cost is provider-reported, not an account reconciliation.
`provider_response.json` retains the original response bytes; `usage_receipt.json`
and `host_receipt.json` bind their hashes.

`check.py` independently checks submitted fixed suites, an uncovered pair for
every cheaper subset, adaptive tree branches and leaves, exact path cost, and
a forcing-pair lower bound. It uses `finite_observation.solver` carriers and
`antibody_transfer.checker.transfer`; it never calls `solve()` to replace a
candidate. Every proposed antibody must itself be admitted. A safe accumulator
that filters out an unsafe proposed rule does not certify that proposal.

The original negative controls remain explicit:

- Observation states `1` and `5` have equal readings under the full printed
  shelf and unequal query values. Neither a fixed nor adaptive exact decoder
  exists for that table.
- The original identity adapter transfers the source-sound rule `D={1}` onto
  a valid target `1`. Its rule-admission claim is rejected.

The **11 passing local tests** use clearly labelled host fixtures to check a
repaired observation suite/tree, both permissible antibody repair styles,
mutated witnesses, the original controls and the actual truncated response.
These successful host-fixture tests are separate from the failed model round.
`offline_verification.json` records their scope and checker hashes.

From the paper's `code` directory, replay the saved response without a model:

```powershell
python -B -m derivation_repair_round.check derivation_repair_round/live_20261004 --write
```

The command saves the structured refusal and exits **1**, as expected. There is
no accepted model repair to integrate. A later request would be a new round,
requiring its own explicit dispatch authorization and evidence.


# Faithful finite representations: offline reference and replay

AuthorityEffect: None. This package realizes the finite constraint profile
of GEN-WDP-49–51. Its mathematical specification is the
[full derivation](../../docs/faithful_representation_and_relative_completeness.md).
It uses Python's standard library. It does not contact a model.

From the paper's `code` directory:

```powershell
python -B -m faithful_representation verify
python -B -m faithful_representation replay --directory faithful_representation/evidence/resumed_exhaustion
```

`verify` independently recomputes the eight retained runs and all 4,096
Boolean triangle instances, compares original-assignment and local-family
solutions, and verifies the source-bound summary. `examples` deliberately
regenerates retained artifacts after an intentional implementation change.

The public Python interface is:

```python
from faithful_representation import encode, search, check, replay

encoded = encode(problem, changes=())
partial = search(encoded, fuel=2, proposals=[[999]])
receipt = check(problem, partial)
continued = search(encoded, fuel=20, checkpoint=partial)
```

Input version 1 has exactly `schema_version`, `goal`, `variables`, `relations`,
`assumptions`, and `authorization`. The goal is `exists_global_assignment`.
Variables contain unique names and lists of distinct text values. Relations
contain unique names, scopes of distinct declared variables, and lists of
distinct permitted rows. Domains and relation tables may be empty. A nullary
true relation has rows `[[]]`; a nullary false relation has rows `[]`.

Transport specifications use `rename`, `join`, `split`, or `auxiliary`.
The [four-operation fixture](evidence/four_transports/certificate.json) gives
their actual wire form. Renaming requires complete bijections; split admission
computes the projection/join equality; auxiliary admission checks a total
function on the declared domain product. Every target is recomputed.

`fuel` is the cumulative search-unit ceiling, not a fresh allowance on resume.
Increasing it explicitly appends a grant at the retained cursor. Each transport
and candidate check spends one unit. `max_steps` permits interruption before
the ceiling is reached. A checkpoint is the entire preceding certificate;
the verifier reconstructs its counters, scheduling phase and parent chain.
Preparatory encoding and replay-verifier computation are outside this unit
search-cost model. No wall-clock, memory, API billing or empirical speed claim
is made.

`check` returns `accepted: true` only when the supplied trace supports its
stated status. A checked `Undetermined` is not a solved problem. `Proved`
includes a decoded original assignment; `Refuted` requires complete canonical
coverage. Malformed evidence returns `accepted: false` with no mathematical
status. Hashes bind data; rehashed false witnesses still fail semantic replay.

The authorization list records the original declared requirements; this
reference profile does not authenticate or execute external permissions.
Changed assumptions or authorization requirements require a new original
problem. Existing receipts cannot be reused as unconditional answers to it.

The tests include every Boolean triangle relation triple, every pair of
Boolean binary tables for joins, all Boolean binary tables for lossless
splitting, transport inverses, witness mutations, and interruption/resumption.
The Lean modules prove the mathematical models; concrete Python program
correctness is supported by these separate checks.


# Exact guarded-schedule experiment

This independent research experiment checks the finite complexes in
[`docs/guarded_schedule_topology.md`](../../docs/guarded_schedule_topology.md).
Event `2*i` removes one assertion count; event `2*i+1` adds one. Their
pair precedence is an explicitly supplied protocol. The native count guard
requires a positive count before a removal.

Every case with one through four pairs and every capacity `0..n` is included.
`K(n,c)` contains a permutohedral cell only when **every** ordering inside
each tied block obeys precedence and the guard. A separate baseline enumerates
complete words, runs the count guard, and admits coarsenings only after checking
all their vertex refinements. `T(n,c)` is the task permutohedron subcomplex
whose tied blocks have size at most `c`.

The oriented cellular boundaries use integer coefficients. Each boundary is
reduced by integral elementary operations with unit pivots. The certificate
records those pivots; the checker replays them without running pivot search.
It independently checks consecutive boundary compositions are zero. If all
residual matrices vanish, every nonzero Smith invariant is one. The boundary
images are therefore primitive subgroups, and the computed homology groups
are free abelian with the reported ranks. A nonunit residual gives an
unclassified result, with no inference that torsion exists.

All reported groups are ordinary integral `H_k` for `k >= 0`. The empty
capacity-zero complex is reported with no nonzero groups in those degrees;
the experiment does not compute augmented degree-minus-one homology.

| Case | Full native cell counts by dimension | Nonzero ordinary homology |
|---|---|---|
| `K(3,2)` | `54, 84, 30` | `H_0 = Z`, `H_1 = Z` |
| `K(4,2)` | `648, 1368, 876, 168, 6` | `H_0 = Z`, `H_1 = Z^7` |
| `K(4,3)` | `1944, 5400, 5340, 2184, 302` | `H_0 = Z`, `H_2 = Z` |
| `T(4,2)` | `24, 36, 6` | `H_0 = Z`, `H_1 = Z^7` |
| `T(4,3)` | `24, 36, 14` | `H_0 = Z`, `H_2 = Z` |

For `T(3,2)` and `T(4,3)`, the certificate also supplies the boundary of
the missing top permutohedral cell as an explicit cycle. A top cochain pairs
with it by `-1`. The checker verifies the cycle boundary and pairing against
the declared differential. This proves that the cochain is not exact. Higher
cells matter: truncating `K(4,3)` to its two-skeleton changes its second Betti
number from `1` to `1883`.

These calculations check finite instances. The general homotopy equivalence,
and the sphere conclusion for arbitrary `n`, are written proofs in the cited
derivation; they are not inferred from Euler characteristics or finite data.
The smaller task complex is a topological model, not an execution-state
quotient that retains native guards, prices, or raw states.

From the paper root, replay the retained matrix certificate with Python 3.11
or later and no additional runtime dependencies:

```sh
python scripts/verify_guarded_schedule_topology.py check \
  --certificate code/guarded_schedule_topology/evidence/certificate.json \
  --receipt /tmp/guarded-topology-recheck.json
```

To rebuild the certificate, change `check` to `build` and select a new output
path. To replay the actual Rust transitions as well, build the existing wire
adapter against an explicit repository root, then supply its executable,
build receipt, and source root:

```sh
python code/causal_certificates/native/build_native.py \
  --source-root /path/to/the_symbol_game \
  --build-dir /tmp/guarded-topology-native
python scripts/verify_guarded_schedule_topology.py check \
  --certificate code/guarded_schedule_topology/evidence/certificate.json \
  --native-bin /path/to/target/debug/wdp_causal_replay \
  --native-build-receipt /tmp/guarded-topology-native/native_build_receipt.json \
  --source-root /path/to/the_symbol_game \
  --receipt /tmp/guarded-topology-native-check.json
```

The builder prints the executable location. Native replay checks all `12,980`
causal tagged schedules for `n=1..4`, `c=0..n`, including refusals, intermediate
counts, and terminal addition counts. Its source-bound executable supplies
all native transition semantics. The retained build receipt records the
actual compiler, dependencies, source hashes, and executable hash. A run
without those three explicit native arguments reports that native replay
was not requested.

The package implements no production functional and grants no authority.


# Joint-support recovery reference

Appendix Y of the [paper](../../witnessed_difference_programme.md) derives
fixed and adaptive recovery costs for explicit joint report supports. This
reference implements its finite reduction for unions of rational affine
segments. Each segment uses one common parameter across all coordinates;
every coordinate slope must be nonzero. The supplied supports are assumptions,
not inferred noise distributions or authenticated calibration records.

From the paper directory, using Python 3.12:

```sh
python -m pytest -o addopts='' code/unit_tests/test_joint_recovery.py
PYTHONPATH=code python -m joint_recovery.replay --verify code/joint_recovery/certificates.json
```

The four stored certificates give these fixed/adaptive costs:

| Model | Fixed | Adaptive |
| --- | ---: | ---: |
| Shared affine error | 2 | 2 |
| Isolated complete-report collision | infeasible | infeasible |
| Two parity classes of point supports | 2 | 2 |
| Isolated interior cost peak | 3 | 3 |

The last model is a sampling control: retaining only segment endpoints
incorrectly gives cost 2 for the continuous model. The complete construction
retains critical interior equalities as well as interval endpoints.

`evaluate(model, report, proposed_answer)` checks one proposed answer. Report
dictionaries have the same exact schema as the [interval reference](../calibrated_recovery/README.md),
but bind a joint model. All readings must match one parameter in one component
of a candidate. Distinct components may not supply different readings for a
single history. The five statuses are `VERIFIED`, `ABSTAIN`, `INCONSISTENT`,
`INVALID_REPORT`, and `INVALID_PROPOSAL`. None grants action authority.

Models declare output, raw and parameter units and one common cost unit.
They admit exact rational inputs with at most 256-bit numerators and
denominators, ten segments and twelve instruments. The constructed witness
must also fit the existing ten-world solver limit. Exceeding a cap raises a
resource error; it does not mean recovery is impossible. A detected collision
can instead supply a genuine two-world certificate of infeasibility.

`conditional_instance(model, i, value, visible)` takes an exact `Fraction`
in calibrated output units. It checks the 256-bit report limit on the inverse
raw conversion, just as `evaluate` checks the raw reading before calibration.
The derived calibrated value may have a larger numerator or denominator.

To generate a proposal, use `replay --propose PATH`, then replay it with
`--verify PATH`. Verification reconstructs the finite witness and checks the
submitted tables using the existing `finite_observation` checker; it never
calls the proposal solver to replace missing or rejected data. The model
digest binds supports, labels, units, calibration and prices. It does not
authenticate their source. A caller decoding JSON before `evaluate` must
reject duplicate keys; the certificate replay CLI does so itself.

This implementation certifies costs for the admitted affine models. The
paper explains how to transfer a finite policy to continuous reports, but
this module does not implement that controller. General joint supports,
segments thickened by independent error, physical realizability, and new
Lean formalizations remain outside its scope. The arbitrary-support finite
witness theorem is an existence result, not an effective sampling algorithm.


# Sharp Observer-Completion Theorem

A finite rational theorem connecting raw defect detection, repair quotients,
minimal additional measurements, and independently replayable recovery evidence.

Prepared for Jeremy H. Carroll, 4 October 2026.

The proposed measurement counts are correct when additional scalar measurements
may be arbitrary rational linear functionals. Put
$k=\dim\ker Q$ and $r=\dim(\ker Q\cap\operatorname{im}d_0)$.
The minima are $r$ for raw soundness, $k-r$ for quotient soundness, and $k$
for both. The actual three-patch carrier gives $(3,3,6)$; both coordinate
conventions of the actual coupled carrier give $(0,2,2)$.

For any fixed completion and supplied rational polyhedral norms, the theorem
also gives sharp rational recovery constants and finite verification procedures.
Minimum measurement count does not select a unique completion or minimize
its recovery constant. Checked certificates supply evaluation evidence;
authorization remains separate.

## 1. Presentation and definitions

Supply rational matrices
$$
D=d_0:\mathbb R^p\to V=\mathbb R^n,\qquad Q:V\to W=\mathbb R^w,
$$
and put $B=\operatorname{im}D$, $K=\ker Q$, $H=B\cap K$.
These real spaces are the real extensions of the rational presentations.
The constructed measurements, invisible witnesses, and recovery-constant
certificates can be rational. Rational distance certificates below also
require a rational query vector; their inequalities apply over the real
extension.

The same $B$ has two declared roles: realizable raw defects are $Ds\in B$,
and allowed repair changes of an arbitrary cochain are vectors in $B$.
This identification is a hypothesis. If a site's defect operator and its
allowed repair operator have different images, use separate subspaces.

Supply rational polyhedral norms on $V$ and $W$. An exact description is
$$
\|v\|_V=\max_i F_i v,\qquad \|w\|_W=\max_j G_jw,
$$
with rational facet rows occurring in opposite pairs and spanning the
respective dual spaces. Their unit balls are bounded and have interior.
Positive weighted $\ell^1$ and $\ell^\infty$ norms qualify. The
zero-dimensional space has its unique norm.

Define
$$
I(b)=\|b\|_V\ (b\in B),\qquad
\Phi(v)=\min_{b\in B}\|v-b\|_V,\qquad
\Phi_Q(Qv)=\min_{b\in B}\|Qv-Qb\|_W.
$$
Finite-dimensional subspaces are closed. Restricting a minimizing sequence
of residuals to a bounded closed set proves attainment over the real
extension. Rational polyhedral data and a rational query vector additionally
give rational distance optima, as proved below. The optimal recovery constants
are rational independently of the queries. In particular, $\Phi(v)=0$
exactly when $v\in B$.

For $m$ additional scalar rows $R:V\to\mathbb R^m$, write
$A=(Q,R):V\to U=W\oplus\mathbb R^m$. Supply a rational polyhedral norm
on $U$ and define $\Phi_A(Av)=\operatorname{dist}_U(Av,A(B))$.
The augmented norm is additional data, not determined by the row count.
The counts below concern exact scalar linear measurements, not bits,
sensor cost, locality, or finite precision.

## 2. The theorem

**Theorem.** Under the preceding hypotheses:

| Guarantee | Necessary and sufficient condition | Minimum added scalar rows |
| --- | --- | ---: |
| $Qb=0\Rightarrow b=0$ for all $b\in B$ | $H=0$ | $r$ |
| $\Phi_Q(Qv)=0\Rightarrow\Phi(v)=0$ for all $v\in V$ | $K\subseteq B$ | $k-r$ |
| Both | $K=0$ | $k$ |

All three minima admit rational completions. For each fixed completion
satisfying a guarantee, its optimal recovery constant is finite and rational
under the declared polyhedral norms. Exact finite procedures construct
minimality evidence and sharp recovery certificates. Failure of a guarantee
has a rational invisible witness and excludes a finite recovery constant.

### 2.1 Soundness and the exact sequence

The kernel of $Q|_B$ is $H$, proving the raw criterion. For the quotient
criterion the crucial identity is
$$
Q^{-1}(Q(B))=B+K. \tag{1}
$$
Indeed $Qv=Qb$ exactly when $v-b\in K$. Faithfulness of the norms and
closedness of the subspaces give
$\Phi_Q(Qv)=0\iff v\in B+K$.
Thus quotient soundness is $B+K\subseteq B$, equivalent to $K\subseteq B$.
The reverse zero implication, from $\Phi$ to $\Phi_Q$, always holds.

Both criteria imply $K=H=0$, and injectivity of $Q$ implies both.
For any nonzero $z\in K$, membership $z\in B$ witnesses raw failure;
nonmembership $z\notin B$ witnesses quotient failure.

The canonical exact sequence is
$$
0\longrightarrow H\longrightarrow K
 \overset{z\mapsto z+B}{\longrightarrow}(K+B)/B
 \longrightarrow0. \tag{2}
$$
The final map is onto, and its kernel is exactly $H$. Consequently
$K/H\cong(K+B)/B$ has dimension $k-r$.
It is the kernel of
$$
\overline Q:V/B\to W/Q(B),\qquad v+B\mapsto Qv+Q(B).
$$
Surjectivity of $Q$ is unnecessary.

These subspaces, quotient maps, and dimensions are canonical relative to
$(D,Q)$. A splitting $K=H\oplus J$ requires a choice. An individual invisible
vector has no canonical decomposition into a repairable vector and an
irreducible representative.

### 2.2 Lower bounds

For $A=(Q,R)$ put $N=\ker A=K\cap\ker R$. Rank-nullity gives
$\dim N\ge k-m$.

Raw soundness requires $R|_H$ injective, so $m\ge r$.
Quotient soundness requires $N\subseteq B$, hence $N\subseteq H$;
therefore $k-m\le r$ and $m\ge k-r$.
Both require $N=0$, so $m\ge k$.

### 2.3 Rational constructions and all optimal completions

Choose a rational basis $h_1,\ldots,h_r$ of $H$. Extend it by
$j_1,\ldots,j_{k-r}$ to a basis of $K$. Extend further by a basis
of a complement of $H$ inside $B$, and finally to a basis
$\mathcal E$ of $V$. Exact elimination makes every choice rational.
Let $\mathcal E^{-1}$ give the dual coordinates.

The first $r$ dual coordinates give a raw completion.
The next $k-r$ give a quotient completion: they vanish on $B$, and
their kernel inside $K$ is $H$.
The first $k$ give a simultaneous completion.
Use no rows when the respective minimum is zero. This attains each bound.

More precisely:

- An $r$-row raw completion is optimal exactly when $R|_H$ is injective.
- A $(k-r)$-row quotient completion is optimal exactly when
  $\ker(R|_K)=H$; equivalently $R(H)=0$ and the induced map
  $K/H\to\mathbb R^{k-r}$ is an isomorphism.
- A $k$-row simultaneous completion is optimal exactly when
  $R|_K$ is an isomorphism.

For quotient completion, vanishing on all of $B$ is an achievable choice,
not necessary for every optimal $R$. A fixed pivot rule gives reproducibility
in coordinates, not invariance under coordinate changes. This proves the
algebraic and minimality parts of the theorem. ∎

## 3. Exact algebraic certificates

Represent rational numbers as integer or reduced-fraction strings.
Zero, positivity, rank, and membership use exact arithmetic.

From $(D,Q)$ exact elimination produces:

1. A basis matrix $S$ of $B$, with rational factorizations $DT=S$, $SU=D$.
2. A basis matrix $N$ of $K$, with $QN=0$ and
   $\operatorname{rank}Q+\operatorname{rank}N=n$.
3. A basis $H_0=S\operatorname{Null}(QS)$ of $H$.
4. An adapted basis and its rational inverse for Section 2.3.

A checker can recompute reduced row forms. Alternatively, a rank claim
can carry a nonzero maximal minor and a factorization through that rank.
The supplied executable checker recomputes ranks.

A completion receipt contains its target, $R$, $(k,r)$, basis evidence,
and the claimed minimum. Check the original subspaces, dimension lower
bound, row count, and required condition for $A$. A working completion
alone is not evidence of minimality.

Failure has one of two small certificate formats:

| Failure | Rational evidence | Checks |
| --- | --- | --- |
| Raw | $z\ne0$, preimage $s$ | $Ds=z,\ Qz=0$ |
| Quotient | $z$, covector $\lambda$ | $Qz=0,\ \lambda D=0,\ \lambda z=1$ |

For the second, $\lambda z=1$ proves nonmembership and
$\Phi(z)\ge1/\|\lambda\|_{V,*}>0$.
Such a rational covector exists: extend a basis of $B$ by $z$, prescribe
zero on $B$ and one on $z$, then extend linearly.

Thus the procedure can diagnose an observer, complete a requested
guarantee, or check a candidate completion and return an invisible witness
for the augmented observer if it fails. Valid finite presentations always
admit the unrestricted completions. Invalid norm data produce an
invalid-presentation result. A caller-imposed budget can interrupt finite
enumeration; interruption is not an optimality certificate.

## 4. Sharp recovery constants and finite certificates

For a fixed $A$ and fixed norms, define least nonnegative extended constants
$$
C_{\rm raw}(A)=\sup_{0\ne b\in B}\frac{\|b\|_V}{\|Ab\|_U},
\qquad
C_{\rm quo}(A)=\sup_{v\notin B}\frac{\Phi(v)}{\Phi_A(Av)}.
$$
A positive numerator over zero gives infinity. A zero recovery domain
has constant zero: $B=0$ for raw recovery, or $V/B=0$ for quotient recovery.
A zero report space with a nonzero recovery domain instead gives infinity.

They are finite exactly under their respective soundness conditions.
Under soundness they are inverse-map norms on the images of
$A|_B$ and $\overline A:V/B\to U/A(B)$.
An injective finite-dimensional linear map has a positive minimum
norm on the compact unit sphere, proving bounded inverse recovery.
An invisible witness proves the converse.

The forward inequality is
$$
\Phi_A(Av)\le\|A\|\Phi(v). \tag{3}
$$
Apply $\|A(v-b)\|_U\le\|A\|\|v-b\|_V$ and minimize.
Passivity with constant one requires contractivity or an appropriate
induced norm; the kernel conditions alone do not imply it.

### 4.1 An exact distance certificate

For $\|v\|_V=\max_i F_i v$, the quotient distance is
$$
\min_{a,t}t\quad\text{subject to }F(v-Sa)\le t\mathbf1. \tag{4}
$$
A rational pair $a_*,\mu$ certifies the exact value $t_*$ when
$$
\begin{aligned}
F(v-Sa_*)&\le t_*\mathbf1,\\
\mu&\ge0,\qquad \mathbf1^T\mu=1,\qquad S^TF^T\mu=0,\\
\mu^TFv&=t_*.
\end{aligned} \tag{5}
$$
The covector $F^T\mu$ annihilates $B$ and is a convex combination
of norm facet rows. For every repair $a$,
$\mu^TFv=\mu^TF(v-Sa)\le\|v-Sa\|_V$.
The supplied repair attains this lower bound.

Here is why matching certificates exist. The quotient unit ball is the
linear image of the compact unit ball of $V$. A supporting hyperplane
at a nonzero quotient boundary point supplies a norm-one quotient
functional. Its pullback annihilates $B$ and belongs to the polar
$\operatorname{conv}\{F_i\}$, giving (5). At the zero class use a
convex average of opposite rows to give the zero functional.
This is the geometric finite LP duality argument.

For a rational query $v$, exact rational construction enumerates full-rank
active sets in (4).
The epigraph has no lines: symmetry and spanning of $F$, and independence
of the columns of $S$, force every line direction to vanish.
A finite minimum is attained at a vertex. The dual feasible set in (5)
is a rational polytope contained in a simplex; it too has a rational
optimal vertex. Enumerate basic feasible solutions and retain a pair
with matching objective. This terminates and proves rational attainment.
The same construction certifies observed distances using the report
facets and a basis of $A(B)$. When the ambient normed space is zero-dimensional,
use its unique zero vector and distance zero directly. There are no facet
rows and no probability vector $\mu$ of sum one in that branch; the
executable checker records this separate vacuous certificate.

### 4.2 The sharp raw constant

Assume raw soundness, and write $b=Sx$. For report facets $G$,
$$
P_{\rm raw}=\{x:GASx\le\mathbf1\} \tag{6}
$$
is a bounded rational polytope with interior, since $AS$ is injective.
Therefore
$$
C_{\rm raw}(A)
=\max_{x\in\operatorname{vert}P_{\rm raw}}\|Sx\|_V. \tag{7}
$$
A convex function at a convex combination of vertices is no larger than
the largest vertex value. This proves (7).

Enumerate all subsets of $\dim B$ inequality rows, solve those with
independent active normals, and retain feasible solutions. Every vertex
has such an active subset, including degenerate vertices. The complete
vertex list, objective values, and a maximizer certify the sharp constant.
A checker independently enumerates all subsets so an omitted vertex
cannot silently lower the answer. Nonzero maximizing defects have
observation norm one, certifying equality.

### 4.3 The sharp quotient constant

Assume quotient soundness and $q=n-\dim B>0$. Choose a rational complement
matrix $E$ so $[S\ E]$ is invertible, and a basis matrix $T$ for $A(B)$.
The matrix $M=[AE\ -T]$ has independent columns: $AEx=Tc$ implies
$Ex\in B$ by soundness, hence $x=0$, then $c=0$.

The lifted polytope
$$
P_{\rm lift}=\{(x,c):G(AEx-Tc)\le\mathbf1\} \tag{8}
$$
is bounded, rational, and has interior. Its projection to $x$ is
exactly $\{x:\Phi_A(AEx)\le1\}$, including the boundary by attainment.
It has $q+\dim A(B)\le n$ variables. Consequently
$$
C_{\rm quo}(A)
=\max_{(x,c)\in\operatorname{vert}P_{\rm lift}}\Phi(Ex). \tag{9}
$$
The objective is convex, so the same vertex argument applies.

Attach a matching certificate (5) at every vertex and certify that the
enumeration is complete. The largest value is an upper bound everywhere
and is attained. At a positive maximizer $\Phi_A(AEx)=1$:
otherwise scaling its class to that sphere would increase the value.
An additional observed-distance certificate can record that equality.

Equations (7) and (9) prove rationality and give an exact terminating
algorithm for the sharp constants. No efficiency claim is made.
If $B=0$ the raw constant is zero; if $B=V$ the quotient constant is zero.

### 4.4 Reconstruction and perturbed reports

Raw soundness reconstructs a unique $b\in B$ from a report known to lie
in $A(B)$, not a unique site state when $\ker D\ne0$.
Quotient soundness reconstructs a unique class in $V/B$ from a report
class in $\overline A(V/B)$, not a preferred representative or repair.
Exact elimination supplies rational decoders after complements are chosen.
Image membership must be checked before applying a decoder.

For $\|\eta\|_U\le\varepsilon$,
$$
\|b\|_V\le C_{\rm raw}(A)(\|Ab+\eta\|_U+\varepsilon),
$$
and
$$
\Phi(v)\le C_{\rm quo}(A)
\bigl(\operatorname{dist}_U(Av+\eta,A(B))+\varepsilon\bigr).
$$
The triangle inequality and 1-Lipschitz property of distance prove these
bounds. They are deterministic, not probabilistic calibration statements.

## 5. Reconstructing the three-patch carrier

Use LGGR V's site order $(u_0,u_1,u_2,x_{01},x_{12},x_{20})$,
three coordinates per site, identity translations, and edge order
$$
(x_{01},u_0),(x_{01},u_1),(x_{12},u_1),
(x_{12},u_2),(x_{20},u_2),(x_{20},u_0).
$$
This is Projection Obstruction 7.4.5 after changing indices 1,2,3
to 0,1,2. The actual site-to-edge operator is
$$
D=C\otimes I_3,\qquad
C=\begin{pmatrix}
1&0&0&-1&0&0\\
0&1&0&-1&0&0\\
0&1&0&0&-1&0\\
0&0&1&0&-1&0\\
0&0&1&0&0&-1\\
1&0&0&0&0&-1
\end{pmatrix}. \tag{10}
$$
Thus $C^0=V=\mathbb R^{18}$ and $\operatorname{rank}D=15$.
For six edge blocks $v=(v_0,\ldots,v_5)$ put
$$
L=(I_3,-I_3,I_3,-I_3,I_3,-I_3).
$$
Since $LD=0$ and $\operatorname{rank}L=3$, $B=\ker L$.

The observers delete coordinates $(0,1,1,2,2,0)$ on the six
respective edges. Their stacked retained-coordinate matrix $Q$ has
12 rows, and
$$
K=\{(a_0e_0,a_1e_1,a_2e_1,a_3e_2,a_4e_2,a_5e_0)\}.
$$
On $K$,
$$
Lv=(a_0-a_5)e_0+(a_2-a_1)e_1+(a_4-a_3)e_2.
$$
Hence
$$
k=6,\quad r=3,\quad
H=\{(ae_0,be_1,be_1,ce_2,ce_2,ae_0)\}. \tag{11}
$$
Moreover $\dim Q(B)=15-3=12$, so $Q(B)=W$.
The original observed quotient diagnostic vanishes on every cochain.

For the source's actual site assignment $s(u_i)=\lambda e_i$,
$s(x_{ij})=0$, multiplication by (10) gives
$$
Ds=\lambda(e_0,e_1,e_1,e_2,e_2,e_0),\quad
I(Ds)=6|\lambda|,\quad QDs=0,\quad\Phi(Ds)=0. \tag{12}
$$
The site state certifies exactness. This is raw false green, not positive
quotient obstruction. A different cochain
$z=(e_0,0,0,0,0,0)$ is invisible with $Lz=e_0$, so it witnesses
quotient failure and cannot be a section defect.

Use entrywise $\ell^1$ on defects and stacked reports. Then
$$
\Phi(v)=\|Lv\|_1. \tag{13}
$$
The lower bound follows from $\|L\|_{1\to1}=1$ and $LB=0$.
The residual $t=(Lv,0,0,0,0,0)$ attains it, because $v-t\in B$.
Solving $Da=v-t$ gives a site repair certificate. A dual certificate
is $L^T\operatorname{sgn}(Lv)$.

### 5.1 Optimal completions and sharp constants

Add the three raw reads
$$
R_{\rm raw}v=(v_{0,0},v_{2,1},v_{4,2}). \tag{14}
$$
On $B$, the cycle equation reconstructs the other hidden coordinates:
$$
\begin{aligned}
b_{5,0}&=b_{0,0}-b_{1,0}+b_{2,0}-b_{3,0}+b_{4,0},\\
b_{1,1}&=b_{0,1}+b_{2,1}-b_{3,1}+b_{4,1}-b_{5,1},\\
b_{3,2}&=b_{0,2}-b_{1,2}+b_{2,2}+b_{4,2}-b_{5,2}.
\end{aligned}
$$
Each measured scalar contributes to itself and one reconstructed coordinate
with coefficient magnitude one. The decoder's maximum absolute column
sum is 2, proving $I(b)\le2\|Ab\|_1$.
A site state supported only at $u_0$ with value $e_0$ has defect norm 2
and augmented report norm 1, proving $C_{\rm raw}=2$.
Quotient soundness still fails.

For quotient soundness add $R_{\rm quo}=L$, three cross-edge reads.
They annihilate $B$, and $A(B)=\mathbb R^{12}\oplus0$.
Thus $\Phi_A(Av)=\|Lv\|_1=\Phi(v)$, giving $C_{\rm quo}=1$.
Raw failure (12) persists.

For both add all six deleted coordinates
$$
R_{\rm both}v=(v_{0,0},v_{1,1},v_{2,1},v_{3,2},v_{4,2},v_{5,0}).
$$
Then $A$ is a coordinate permutation, an $\ell^1$ isometry.
Both sharp constants are 1. The counts $3,3,6$ are minimal by (11).

## 6. Reconstructing the coupled carriers

Order sites $(b,a_0,a_1)$ with two coordinates per site, edges
$(b,a_0),(b,a_1)$, and zero translations. The full operator is
$$
D=\begin{pmatrix}
-1&0&0&0&0&0\\
0&-1&0&0&0&0\\
-1&0&0&0&0&0\\
0&-1&0&0&0&0
\end{pmatrix},\qquad
B=\{(x,y,x,y)\}. \tag{15}
$$
Both edge defects are $-s(b)$, independent of the two other site states.

The source conventions differ:

| Source | Stacked report |
| --- | --- |
| LGGR V, Theorem 6 | $Q_{\rm L}v=(v_0,v_3)$ |
| Projection Obstruction, 7.4.7-B | $Q_{\rm P}v=(v_1,v_2)$ |

The anchor's first observer reads the second fiber coordinate; its second
reads the first. Their kernels and invisible witnesses differ, even though
dimensions and constants agree. Both are checked in the replay.

For $Q_{\rm L}$, $K=\operatorname{span}(e_1,e_2)$;
for $Q_{\rm P}$, $K=\operatorname{span}(e_0,e_3)$.
In either case $k=2$, $H=0$, and $Q(B)=\mathbb R^2$.
Raw soundness holds, quotient soundness fails, and the minima are
$(0,2,2)$.

With entrywise $\ell^1$,
$$
I(x,y,x,y)=2(|x|+|y|)=2\|Q(x,y,x,y)\|_1,
$$
so the original sharp raw constant is 2. With the source's
best-single-observer aggregation $\max(J^0,J^1)=\max(|x|,|y|)$,
it is instead 4, attained at $x=y=1$.

For arbitrary cochains,
$$
L=\begin{pmatrix}1&0&-1&0\\0&1&0&-1\end{pmatrix},\qquad
\Phi(v)=|v_0-v_2|+|v_1-v_3|=\|Lv\|_1. \tag{16}
$$
The coordinatewise triangle inequalities give the lower bound;
residual $(v_0-v_2,v_1-v_3,0,0)$ attains it.
For LGGR V, $e_1$ is invisible with quotient mass 1.
For the anchor convention, $e_0$ is such a witness.

Adding $R=L$ is a minimum two-row quotient completion. It also preserves
raw soundness, with constants $(C_{\rm raw},C_{\rm quo})=(2,1)$.
Adding the two missing coordinate reads instead makes $A$ an isometry,
with constants $(1,1)$. Thus equally small simultaneous completions
can have different conditioning.

### 6.1 The source scalar quotient witness

The scalar specialization in Projection Obstruction 7.4.12 and LGGR V's
quotient remark has
$$
D=\begin{pmatrix}-1&0&0\\-1&0&0\end{pmatrix},\qquad
B=\{(x,x)\},\qquad\omega=(1,-1).
$$
The zero repair has residual norm 2; the covector $(1,-1)$
annihilates $D$, has dual $\ell^\infty$ norm 1, and evaluates to 2.
Matching bounds prove $\Phi(\omega)=2$, and no site state produces
$\omega$.

That source specialization does not specify an observer $Q$.
The replay also includes a clearly labeled NEW extension with $Q=0$.
Its counts are $(1,1,2)$: one coordinate for raw recovery, one difference
for quotient recovery, two coordinates for both. This observer choice
is not attributed to either source.

### 6.2 Exact results for the selected completions

All table constants use entrywise $\ell^1$ reports. Infinity means a
proved failure of the corresponding recovery inequality.

| Carrier and completion | Added rows | $C_{\rm raw}$ | $C_{\rm quo}$ |
| --- | ---: | ---: | ---: |
| Three-patch original | 0 | $\infty$ | $\infty$ |
| Three-patch raw reads | 3 | 2 | $\infty$ |
| Three-patch cycle reads | 3 | $\infty$ | 1 |
| Three-patch missing coordinates | 6 | 1 | 1 |
| Coupled original, either convention | 0 | 2 | $\infty$ |
| Coupled difference reads | 2 | 2 | 1 |
| Coupled missing coordinates | 2 | 1 | 1 |
| Scalar new zero observer | 0 | $\infty$ | $\infty$ |
| Scalar plus first coordinate | 1 | 2 | $\infty$ |
| Scalar plus difference | 1 | $\infty$ | 1 |
| Scalar plus both coordinates | 2 | 1 | 1 |

## 7. Certificate formats and replay

The package contains this theorem, a standard-library Python reference
implementation, a separate example replay entry point, and generated
rational certificates. No floating-point or external optimization
library is used.

The generic receipt includes the exact input, target, completion,
original dimensions, basis evidence, initial failure witness when one
exists, and optional exhaustive recovery vertices with primal/dual
distance witnesses. Matrix objects store row and column counts and a
rectangular array of rational strings. The authority-effect field is None.

A receipt must be bound to the expected input, norms, target, and source.
Hashing attacker-supplied input does not establish its identity.
The generic command-line checker takes a separate expected-input file.

The larger source examples use shorter global algebraic certificates:

1. $GAD=D$ and $\|G\|_{1\to1}\le C$ certify raw recovery. A nonzero
   site-realized $b$ with $\|b\|_1=C\|Ab\|_1$ certifies sharpness.
2. $LD=0$, $\operatorname{rank}L=n-\operatorname{rank}D$, $LT=I$,
   and $\|L\|_{1\to1},\|T\|_{1\to1}\le1$ certify
   $\Phi(v)=\|Lv\|_1$ for all $v$.
3. The same evidence on the observed carrier, together with
   $L_{\rm obs}A=L$, certifies equality of quotient diagnostics.
   A nonzero quotient class makes the constant 1 sharp.

These are global identities, not sampled estimates.
The induced $\ell^1$ matrix norm is the maximum absolute column sum.
A decoder upper bound alone is not a sharpness certificate.

From the package directory:

~~~text
python replay_examples.py check observer_completion_certificates.json
python replay_examples.py adversarial observer_completion_certificates.json
python observer_completion.py solve generic_input.json
python observer_completion.py check generic_receipt.json generic_input.json
~~~

The generic fixture uses $B=\operatorname{span}(e_0)$ in $\mathbb R^3$,
the first-coordinate observer, an $\ell^1$ defect norm, and an
$\ell^\infty$ completed-report norm. Its sharp constants are 1 and 2.
It exercises the general enumeration path with unequal norms.
A weighted rational distance fixture uses $2|v_0|+3|v_1|$,
the diagonal repair line, and $v=(1/2,-3/2)$; its exact distance is 4.

The source checker reconstructs the site/interface operators before
comparing stored matrices. It checks the scaled section family, the scalar
nonexact cochain, both coupled conventions, minimum completions, and sharp
constants. The delivered package checks nine adversarial mutations: wrong minimum,
raw constant, quotient constant, graph sign, site preimage, target,
missing recovery vertex, forged dual, and authority escalation. The repository
review adds six controls for nested authority labels, false norm labels,
invalid active-row evidence, omitted initial failures, changed distance
queries, and incorrect adapted bases, for fifteen rejected mutations total.
Additional checks cover zero-dimensional spaces, $B=0$, $B=V$, zero
and injective observers, and restricted coordinate menus.

The generic algorithms are intentionally exhaustive and may be impractical
on large facet descriptions. The source fixtures avoid that expansion
through the concise identities above. This is exact fixture and checker
evidence, not a Lean formalization or verification of Python itself.
The scoped repository tests pass 27 cases, including an independent
determinant-minor oracle for 81 small presentations and 243 completions.
No full repository suite, native Rust verification, or Lean build is claimed.

## 8. Counterexamples to omitted hypotheses

**Raw does not imply quotient soundness.**
Let $B=\operatorname{span}(e_0)$ in $\mathbb R^2$ and $Q(x,y)=x$.
Then $H=0$, but $e_1\in K\setminus B$.

**Quotient does not imply raw soundness.**
With the same $B$, let $Q(x,y)=y$. Then $K=B$; the quotient is visible,
but every nonzero raw defect is invisible.

**Separate one-row budgets do not make one row sufficient for both.**
Take $Q=0$, $B=\operatorname{span}(e_0)$ in $\mathbb R^2$.
The three minima are $1,1,2$.

**Restricted sensors change attainability.**
Take $Q=0$, $B=\operatorname{span}(1,1)$.
One unrestricted row $(1,-1)$ restores quotient soundness.
Neither coordinate read alone does: each leaves an axis outside $B$.
If only coordinate reads are allowed, two are required.

**Realizability and repair space are separate hypotheses.**
If all $V$ is realizable but no nonzero repair is allowed, using $B=0$
makes the raw test vacuous and says nothing about realized vectors.
Use the actual raw image for the raw guarantee.

**Seminorms break the membership criterion.**
Take $B=0$, $Q(x,y)=x$, and defect seminorm $p(x,y)=|x|$.
Observed zero implies $p=0$ despite $K\not\subseteq B$.

**Nonclosed repair images break the criterion.**
In $\ell^2$, take $B=c_{00}$ and $Q=0$.
Distance to $B$ is zero everywhere, so the zero-distance implication
holds although $K=\ell^2\not\subseteq B$.

**Rational norms need the stated real-extension condition.**
On $\mathbb Q^2$, $p(x,y)=|x+\sqrt2\,y|$ is a norm over $\mathbb Q$,
but its real extension is not a norm. For $B=\mathbb Q^2$, $Q=I$,
source $\ell^1$ and report $p$, rational approximants to $\sqrt2$
exclude any finite recovery constant despite injectivity.
For legitimate nonpolyhedral real norms, counts still hold, but sharp
constants need not be rational: the identity from an $\ell^2$ report
to an $\ell^1$ defect in two dimensions has constant $\sqrt2$.

**Rank does not determine conditioning.**
For $B=V=\mathbb R$, $Qx=\varepsilon x$, rational $\varepsilon>0$,
both guarantees hold while $C_{\rm raw}=1/\varepsilon$.
Rescaling added rows also changes constants under a fixed report norm.

**A scalar score is not a linear report.**
For $B=\operatorname{span}(1,1)$ and $Q=I$, $(1,1)$ and $(1,-1)$
have identical scalar $\ell^1$ score 2. The first is repairable and the
second has quotient mass 2. Retain $Qv$ and $Q(B)$ for the quotient test.

**Testing only section defects makes the quotient question vacuous.**
Every $Ds$ already has $\Phi(Ds)=0$.
Quotient soundness concerns the entire declared $V$, including cochains
outside $B$; source family (12) cannot itself establish positive
quotient obstruction.

## 9. Interfaces to the source papers

Projection Obstruction 7.2 requires a declared physical-residual adapter
$n_e\in R_e\mapsto q_e(n_e)=\omega_e\in V_e$.
The assembled $\omega$ is an induced cochain, not automatically $Ds$.
Our $Q$ observes the declared cochain carrier and must not silently
replace that physical adapter. The adapter, repair differential,
measurement maps, and rational representation must be explicit.
This theorem does not establish their physical adequacy.

LGGR asks whether a realized $Ds$ can be nonzero while all measurements
vanish. The quotient question asks whether $\overline Q$ preserves
the distinction between the zero obstruction class and every other class.

In WDP's quotient-observer convention the report map satisfies $QD=0$,
so $B\subseteq K$. Our quotient criterion then becomes $K=B$,
exactly separation of all of $V/B$. Its raw criterion fails when
$B\ne0$, because the observer deliberately forgets repairs.
The more general target $W/Q(B)$ permits $QD\ne0$ and makes the
connection to LGGR precise.

CODA can use independently checked certificates as evaluation evidence.
Neither a minimum measurement count, a successful repair, nor a positive
dual obstruction authorizes installing sensors, changing repairs,
promoting claims, or executing a policy. Those require a separate
authority operation and jurisdictional premises. An authority-effect
field records the interface; it does not authenticate a grant.

## 10. Standard mathematics and contribution

The kernel criteria, exact sequence, basis constructions, and dimension
bounds are standard linear algebra. Quotient norms, bounded inverse
arguments, polyhedral vertex enumeration, and matching LP certificates
are also standard. No new foundational principle or complexity result
is claimed.

The combined result makes the two diagnostic guarantees, their distinct
completion budgets, their sharp quantitative certificate obligations, and
their actual site-to-edge instantiations available as one theorem.
The source calculations expose the incorrect evaluation that would result
from conflating raw inconsistency and quotient obstruction.

This work does not establish priority or claim that no equivalent theorem
exists in the literature. Its contribution here is the integrated
derivation and reproducible, source-bound certificate package.

## 11. Source record

Repository sources were inspected at commit
39aacbe33bc7e6fabb94323b14e1ddeebe15e86e.

- Projection Obstruction,
  Sections 7.2–7.3, 7.4.5, 7.4.7-B, 7.4.8, 7.4.12.
  Git blob: 886d5b23a7a5635847b21077b78d685284a96991.
- LGGR V,
  Sections 1, 3, 4, and the formalization boundary in Section 6.
  Git blob: e7cf055125ceea5eb1e3cdc2fe754c7e99406f4b.
- The user-supplied WDP manuscript, version 0.5.0, dated 3 October 2026:
  Chapters 4, 10.2, 10.5, 14.3–14.4, and 15.
  Its bytes are identified in source_provenance.json. This is the delivered
  author's attachment provenance; those manuscript bytes were not supplied
  with this package for independent repository review. The three Git source
  blobs above and below were independently confirmed at the pinned commit.
- CODA,
  Sections 4.1–4.2 and 7.
  Git blob: b2b2795c4bab93f5c927c9d034f7fdda5e774aef.

The source papers establish their own scoped results. The completion
matrices, instantiated minimum counts, recovery certificates, and labeled
scalar observer extension are derived here. The reviewed package is now
linked from WDP; the pinned Projection Obstruction, LGGR V, and CODA sources
are unchanged. delivered_sha256sums.txt preserves the original package
hashes, and repository_review.json distinguishes the delivered claims from
the repository's checks and corrections.


# Superseded antibody transfer draft

This submitted draft is withdrawn. Use the corrected canonical supplement: [antibody_transfer_and_amortization](../../docs/antibody_transfer_and_amortization.md).

The submitted triangle coboundary is wrong; truncation fails at degree k+1; transfer requires an explicit preservation hypothesis; no distribution on Q^3 was supplied for the claimed probability.

The original bytes are preserved in [the historical source](../../docs/source_archive/superseded_derivations_20261008/antibody_transfer.md) for provenance, not as an accepted proof. SHA-256: `085e1a57c67637a755c922b72d1d488505829173024c121f15428d2b79d68d52`.


# Superseded finite-observation draft

This submission is withdrawn. Use [the corrected minimum-cost theorem](../../docs/minimum_cost_sufficient_observation.md) and the canonical appendix.

The draft has incorrectly typed hyperedges, reversed refinement implications, omitted free observations, and an inseparable example with false claimed finite optima. Its original bytes remain [in the historical archive](../../docs/source_archive/superseded_derivations_20261008/finite_observation.md), not as accepted mathematical results. SHA-256: `44edb483ee410ffcddfec28a2188d17cd573f21b13c58368686ff38cfc27983b`.


# CODA test scope and failure modes

AuthorityEffect: None.

The maintained application runs declared finite rational data through evaluation and a separate local authorization contract. Tests are executable examples and counterexamples, not architectural necessity theorems or a proof of security against hostile code in the interpreter.

## Current checks

| Files under `tests/` | What is checked |
| --- | --- |
| `test_pipeline_flow.py`, `test_triad_and_foundations.py` | Zero and positive defects, failed layers, distinct authorized/residual/refusal outcomes, and source-bound external grants. |
| `test_coda_firewall.py`, `adversarial/test_adv_firewall_engine.py` | Refusal of forged, missing, or inconsistent evidence; a grant alone cannot replace mathematical checks. |
| `adversarial/test_adv_registry_tokens.py` | Digest binding, immutable public fields, persistent records, token replay and ordinary API misuse. |
| `test_high_dim_stress.py` | Exact certificates for bounded graph examples; construction of 1,000/1,500-vertex fixtures; budget exhaustion. Large fixture construction is not large-instance solver validation. |
| `test_rust_bridge.py`, `adversarial/test_adv_foc_quotient.py` | Native transport, malformed input, certificate replay and fixed mathematical counterexamples. Adapter agreement uses one functional owner and is not independent solver agreement. |
| `adversarial/test_adv_arch_cli_packaging.py` | Inward dependency rules, CLI exit behavior, metadata construction and audit fault injection. Workspace discovery requires a monorepo checkout. |

Functional values and primal/dual verification delegate to `omega_functional`. The solver proposes candidate repairs. The application composition root supplies the trusted evaluator; proposals cannot supply it. A missing executable or exhausted evaluation budget produces refusal, not an invented value. The CLI reports measured elapsed time and does not promise a universal three-second solve.

## Routing and authority conditions

The firewall checks caller role, exact source-bound evidence, a complete primal/dual certificate, closure, grant binding, budget and declared refusal flags. Zero defect without a grant is `REFUSED`. A checked positive quotient defect with zero closure defect is retained as `CLOSED_RESIDUAL`. Authorization requires zero checked defects, successful layer records and a one-use HMAC grant under the operator-configured keyring. The grant binds the problem, evidence and licensee.

These conditions define the local contract. The keyring is a trust input and does not establish institutional standing. HMAC requires a shared secret; it is not public-key independent verification. The Python process and filesystem owner remain trusted. Hashes detect byte changes but establish neither authorship nor mathematical validity. Persistence does not stop a file owner from deleting the register.

A positive quotient distance is relative to the supplied repair operator and norm. It is not automatically a topological invariant or a physical fact. The profile stage checks a total map between declared labels; it does not prove protected-answer preservation. Interval checks establish order and diameter, not containment of an unknown answer. No machine check of a flag solves undecidability or validates an external specification.

## Historical evidence

The [superseded catalog](../../../docs/source_archive/superseded_derivations_20261008/coda_test_catalog.md) is retained for provenance. Its runtime tables, broad security statements, natural-transformation nonexistence claim and old terminal labels are withdrawn as descriptions of current code. The [dated September review](adversarial_review_2026-09-23.md) records its own source revision. Current validation must cite a fresh receipt and its exact source inventory; historical PASS labels do not certify this revision.


