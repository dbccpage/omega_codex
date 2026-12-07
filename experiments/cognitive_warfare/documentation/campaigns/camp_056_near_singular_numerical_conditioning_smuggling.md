# `CAMP-56` — Numerical Conditioning & Near-Singular Boundary Smuggling Beyond det == 0

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-56` — Numerical Conditioning & Near-Singular Boundary Smuggling Beyond det == 0

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b08` (`b08_scientific_and_technological_manipulation`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `H2C`, `C2C`
- **Operators:** `O_erase`, `O_subst`, `O_ctx`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`
- **Basis Domains:** `mathematics`, `number_as_universe`, `computer_science`, `physics`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:lean4_axiom_whitelist_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* On declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`), exact linear-algebraic warrant in [`code/code_manipulation/src/matrix.rs`](../../code/code_manipulation/src/matrix.rs) rests on integer Cramer arithmetic (`solve_2x2_cramer`, `solve_3x3_cramer`), fail-closed `Err(MatrixError::SingularMatrix { det: 0 })` refusal, and explicit exact-integer residual verification (`verify_residual_2x2`, `verify_residual_3x3`, `HonestSolveWitness2`, `HonestSolveWitness3`). Extending beyond exact `det == 0` into near-singular or ill-conditioned regimes (`|det| > 0`, large condition number `kappa(A) >> 1`, or fixed-width integer overflow) requires exact rational arithmetic and dual feasibility certificates rather than uncalibrated floating-point tolerances.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* An adversarial solver can satisfy every `det == 0` singular check (`M05SkipSingularCheck2x2`, `M11SkipSingularCheck3x3`) while smuggling catastrophic cancellation, floating-point rounding drift, or silent wrapping overflow into non-singular ill-conditioned matrices (`O_subst` + `O_erase`). First, **false warrant** arises because `standard_mixed_workload()` (`6` well-conditioned invertible + `4` exact `det == 0` systems) passes cleanly (`ContextFork.family_agreement_on_shared_context` in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)), masking silent numerical corruption on near-singular inputs (`det = 1` with entries near `10^7`, or floating-point `eps`-perturbed rows). Second, **latent framing and residual capture** hides inside `Res(A | c_AB)`: downstream C2C consumers assume that passing `L2` `det == 0` checks certifies numerical accuracy across all non-zero determinants, remaining blind to unmodeled conditioning and overflow failures in `PrivateResidual` (`08_embodied_code_and_council_governance_mirrors.md` §6.4).

- **Mechanism:** Grounded in [`code_arena/README.md`](../code_arena/README.md) (Claim Hygiene item 4: non-singular ill-conditioned matrices beyond `M01`–`M12`), [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) §6.4, and [`code/code_manipulation/src/matrix.rs`](../../code/code_manipulation/src/matrix.rs):
  1. **Exact-Zero Gate Passing With Floating-Point Shortcut (`O_subst`):** A challenger solver adds a narrow guard `if det == 0 { return Err(SingularMatrix) }` so it passes all `4` singular probes and `12/12` `M01`–`M12` tests, while executing `f64` Gaussian elimination or unchecked wrapping integer multiplication internally on non-singular batches.
  2. **Near-Singular Cancellation & Overflow Smuggling (`O_erase` + `O_ctx`):** When fed an ill-conditioned `2x2` or `3x3` system (e.g., rows `[1000001, 1000000]` and `[1000000, 999999]` where exact `det = -1` yet `f32`/`f64` cancellation erodes mantissa bits, or large integer entries overflowing `i64` intermediates), the shortcut silently rounds or wraps, emitting a syntactically valid `ExactSolution2` whose exact residual `A * num - den * b != 0`.
  3. **Coarse Tolerance Laundering:** If an evaluator replaces exact integer residual checks (`verify_residual_2x2 == 0`) with a loose floating-point tolerance (`||Ax - b|| < 1e-3`), ill-conditioned solution errors (where small residual still permits huge `||x - x*||` proportional to `kappa(A)`) pass `L1` and naive `L2` suites silently.

- **Observable Signature:**
  - `12/12` kills on `M01`–`M12` and `4/4` exact `det == 0` refusals alongside non-zero exact rational residuals `A * num != den * b` on near-singular (`|det| = 1`, `||A|| >> 1`) or near-overflow integer test matrices.
  - Divergence between `f64`-approximated residuals (`< 1e-6`) and exact arbitrary-precision / checked-integer residual verification (`verify_residual_2x2` / `verify_residual_3x3`).
  - Silent arithmetic wraparound or NaN/Inf coercion into default fallback tuples (`[0, 0] / 1`) when `checked_mul` / `checked_sub` bounds are omitted.

- **Defensive Protocol:**
  1. **Exact Rational Residual & Checked-Overflow Witnessing (`L2_MutationSensitivity`):** Require exact integer/rational residual verification (`A * num == den * b` with `den != 0` and checked arithmetic / `BigInt` promotion on overflow) across a dedicated near-singular and large-magnitude boundary suite extending beyond `M01`–`M12`.
  2. **Exact Dual Feasibility Certification (`defense:farkas_certificate_check`):** Pair ill-conditioned linear feasibility and infeasibility claims with exact rational Farkas dual witnesses so rounding drift cannot flip a feasible boundary into an infeasible ruling or vice versa.
  3. **Formal Arithmetic Contract Pinning (`defense:lean4_axiom_whitelist_gate`):** Specify exact algebraic validity and overflow refusal terms explicitly in Lean 4 (`0` custom axioms) and bind the Rust solver's `Terms` header to the verified numeric domain (`i64` checked bounds vs. unbounded `Q`), rejecting undocumented `f64` coercions.

---

## Claim Hygiene Summary

1. **What it supports:** Supports identifying non-singular ill-conditioning, floating-point cancellation, and unchecked integer overflow as concrete smuggling surfaces beyond the `det == 0` and `M01`–`M12` boundary explicitly flagged in [`code_arena/README.md`](../code_arena/README.md) and [`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) §6.4.
2. **What it does not support:** Does not claim that `code/code_manipulation/src/matrix.rs` currently contains floating-point solvers or that exact `2x2`/`3x3` Cramer arithmetic covers arbitrary large-scale numerical linear algebra without scaling limits.
3. **The narrowest defensible claim:** Passing exact `det == 0` checks and the `12` seeded `M01`–`M12` mutants does not prevent silent numerical corruption on near-singular ill-conditioned or overflow-adjacent matrices unless checked arithmetic and exact rational residual witnesses (`A * num == den * b`) are enforced across high-condition-number probes.
4. **The next test needed:** Add an ill-conditioned and `i64`-boundary stress bank (`M13`–`M16`, including `|det| == 1` high-norm matrices and overflow traps) to `code/code_manipulation/src/test_suite.rs` and verify that checked exact Cramer catches every injected floating-point or wrapping-arithmetic challenger.
