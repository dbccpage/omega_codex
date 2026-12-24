# Report: exact residual engine for the classical-action wave construction in Rust

AuthorityEffect: None.

Status: AI-drafted, awaiting human review.

## What was built

The crate `tfqm_classical_action_wave` (`code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs`) reproduces 12 of the 27 checks of `../../classical_action_wave/checks/classical_action_wave_check.py`, from Lohmiller and Slotine, "On computing quantum waves exactly from classical action", Proc. R. Soc. A 482: 20250413 (2026), Lemma 3.1 and Theorem 3.2. It works with exact rationals only. A case presents a function by generators (with negative exponents allowed), a derivation table and rewrite relations. A validated presentation is a type with private fields and fixed limits. The engine computes the doubled residuals S/E (Schroedinger, with the phase factor divided out), H (Hamilton-Jacobi) and C (continuity), and reports zero only when the normal form is literally the empty sum. A step limit, a term limit, an exponent overflow or the work budget is a typed outcome (Undecided, ResourceLimit, Overflow), never a verdict.

Changes after the final review:

- Names. `Presentation::new`, `declare`, `constants` and `build` refuse a duplicate coordinate, the coordinate names `i` and `t`, a generator named `i`, and any name that is not an ASCII identifier `[A-Za-z][A-Za-z0-9_]*`, with typed errors (DuplicateCoordinate, ReservedName, InvalidName). Because every declared name is an identifier, no name in a polynomial needs escaping. An undeclared generator name taken from a function can still be arbitrary text; it is written through `json_safe` (in `describe` and in `to_json`), which replaces a quote, a backslash, a tilde and every non-printable or non-ASCII character by `~` and the hexadecimal code point.
- `Poly::pow` returns the poisoned value for every exponent, zero included. It is now `pow_within(n, term_limit, work_limit)` underneath: each multiplication is charged (work size of the running product times work size of the base) before it is done, and the total is held to the work budget. `MAX_POWER` is 8 (the largest exponent in any case is 2, in `cubic_potential_exact_branch_2d`; the tests use 3).
- Work units now count the generators of each monomial, the 64-bit words of each coefficient and one per term. The cost statement in `laurent.rs` is in work units; the times below are measurements.
- The statement that the step limit is the only termination guarantee is corrected: the work budget also stops a normal form. The rule-order check still rejects only obvious loops.
- The closed-form row checks the start conditions a = 1, phi = 0 at t = 0 at x = 7/3, 0, -2, 1/5, with the generators of the case's own point.

## Results

The 12 rows agree with the Python record (the Python script was rerun from a scratch copy with `python3 -I`; its output is byte-identical to `python_reference.json`, and `rust_rows.jsonl` is unchanged by this commit).

| Row | HJ | continuity | S/E zero | passed |
|---|---|---|---|---|
| point_source_1d | yes | yes | yes | yes |
| point_hole_3d | yes | yes | yes | yes |
| constant_amplitude_1d | yes | yes | yes | yes |
| oscillator_point_source_1d | yes | yes | yes | yes |
| gaussian_ensemble_at_rest | yes | yes | no | yes |
| gaussian_ensemble_fixed_momentum | yes | yes | no | yes |
| stationary_outgoing_radial_2d | yes | yes | no | yes |
| free_kernel_2d | yes | yes | yes | yes |
| cubic_potential_exact_branch_2d | yes | yes | yes | yes |
| constant_start_classical_evolution | yes | yes | no | yes |
| constant_start_residual_closed_form | yes | yes | closed-form identity yes | yes |
| branch_residuals_cancel | yes | yes | branch sum and S[4] zero: yes | yes |

- Closed-form value at x = t = m = hbar = lambda = 1 (w = 2/5): 18/125, exact.
- Witness values of the unreduced doubled S/E (imaginary part zero) at the four expected-nonzero rows, under the doubled convention: gaussian_ensemble_at_rest -1/2, gaussian_ensemble_fixed_momentum -1/2, stationary_outgoing_radial_2d 1/4, constant_start_classical_evolution 36/125. Each point lies on the intended function; `witness_values_are_the_four_stated` asserts the values.
- Tests: 95 pass and 2 are ignored (the regeneration tests), in the debug and in the release profile (21 library, 65 case, 2 campaign, 4 property, 3 reference). Clippy on all targets: no warnings.
- Mutation. The recorded case-data campaign (24 mutants, 2 equivalent, 22 of 22 non-equivalent killed) is unchanged (`mutation_receipt.json` is byte-identical). A source-level campaign was rerun on the engine source: 29 hand-chosen mutants, 28 killed. The one survivor, M09 (the self-edge check in `check_rule_order` removed), is equivalent: the final cycle check of the same function finds a self-edge, because a rule with a self-edge never leaves the set of remaining rules. M02 is killed by an exact work-unit assertion, not by wall time. This is a hand-chosen set, not a full campaign and not a coverage figure.

Measured in a release build, on this machine, at the default limits (one run each; these are measurements, not bounds):

| Input | Outcome | Time |
|---|---|---|
| (1 + x + y)^8 (`MAX_POWER`) | 45 terms | 0.4 ms |
| 450-term sum squared | ResourceLimit (work budget) | 0.3 ms |
| rule x -> x^2 + x^3, bare `Rewrites`, decide(x) | ResourceLimit | 345 ms |
| two-cycle x^2 -> x y, y -> x, monomial of width 100 | ResourceLimit | 28 ms |
| the same, width 1000 | ResourceLimit | 29 ms |
| the same, width 3000 | ResourceLimit | 31 ms |

The same runs in a debug build: 3.8 ms, 2.3 ms, 4.6 s, 102 ms, 115 ms, 136 ms.

## Files

| File | What it is |
|---|---|
| `admissions.json` | E-PRES (a presentation stands for a real function; supplied, OPEN) and E-NOTPORTED (15 checks not reproduced, OPEN). |
| `python_reference.json` | Output of the Python script, the reference for the 12 rows. |
| `rust_rows.jsonl` | The 12 rows from the Rust engine; a test compares it byte for byte with fresh output. |
| `mutation_receipt.json` | The recorded case-data campaign; a test compares it byte for byte. |
| `report.md` | This report. |

Code: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/` (`lib.rs`, `laurent.rs`, `wave.rs`, `cases.rs`, `tests/`).

## Rerun

```
cd code/rust
cargo test --offline -p tfqm_classical_action_wave
cargo test --offline --release -p tfqm_classical_action_wave
cargo clippy --offline --all-targets -p tfqm_classical_action_wave
cargo test --offline -p tfqm_classical_action_wave --test reference_agreement -- --ignored   # rewrites rust_rows.jsonl
cargo test --offline -p tfqm_classical_action_wave --test mutation_campaign -- --ignored     # rewrites mutation_receipt.json
```

The Python reference: copy `../../classical_action_wave/checks/classical_action_wave_check.py` to a scratch directory and run `python3 -I classical_action_wave_check.py`.

## Review

An independent adversarial review ran over five rounds; each round's findings were fixed before the next.

- **Final round.** The reviewer reran the tests in debug and release, reran the Python script (byte-identical output), and recomputed the four witness values and the value 18/125 with their own SymPy code: all agreed. They found no panic under probing in either build, and wrote 22 source-level mutants of their own (14 killed, 5 survived, 1 inconclusive, 2 excluded).
- **What the final round found:**
  - two false passes on presentations that `build` accepted: a coordinate named `i` (read as the imaginary unit) and a repeated coordinate;
  - a poisoned value raised to the power 0 came back clean;
  - `pow` and wide monomials had no time bound (one power ran for 566 s);
  - five surviving mutants on untested error paths, and a test that hung instead of failing.
- **Fix round.** All of these were fixed, with a test for each, as listed under "Changes after the final review". The orchestrator read the name-check change and reran the release tests on the integration branch: 95 passed, 2 ignored.

**Grade: L4D**, every gate D. The reviewer judged the D grades honest and the level generous: L4 is defensible for the library only after the fixes above, five review rounds are not "negligible rework", and L4 on the test harnesses is generous (see Limits).

## Limits

- 15 of the 27 Python checks are not ported (identity_1d, identity_3d, the two *_density_is_path_integral_2_6 checks, composed_time_chain_rule, the two spreading_gaussian_* checks, the four step_* checks, the two Example 3.7 reflection-branch checks, the two quaternion_* checks); reasons are in `lib.rs` and admission E-NOTPORTED.
- Admission E-PRES stays OPEN: that a presentation is realized by the intended real function is supplied by the case author, not proved. The point of each case lies on the intended function only by hand check (the four witness values were computed by the engine and the point values read off the function by hand).
- Memory is bounded by the term limit times the largest coefficient reached; `BigRational` does not bound a coefficient a priori. Cost is bounded in work units (200 thousand per normal form, and per power), not in seconds; the times above are single measurements on one machine.
- The rule-order check does not prove termination; the step limit and the work budget stop a rewrite that does not end, with a typed outcome and not a verdict.
- The final reviewer judged level L4 on the four test harnesses (`tests/*.rs`) generous against SCORING.md section 2. The recorded level is unchanged; recording a lower level would need a maintainer exception, which this package does not add.
- No coverage tool was run; complexity was counted by hand.
