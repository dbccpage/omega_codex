# Comparator Tools, Rust Testing Toolkit, and `TIER_1` Lean Spec Spot-Check

**AuthorityEffect:** `None` (engineering verification tooling + read-only specification spot-check before any external promotion into Tracks `T1`–`T5`)  
**Date:** `2026-11-26`  
**Verified Evidence:**

- Rust verification crate module & CLI: [`code/rust/src/checks/checks_g02/src/comparator.rs`](../../code/rust/src/checks/checks_g02/src/comparator.rs), [`src/bin/omega_comparator.rs`](../../code/rust/src/checks/checks_g02/src/bin/omega_comparator.rs), [`tests/test_omega_comparator.rs`](../../code/rust/src/checks/checks_g02/tests/test_omega_comparator.rs)
- Deterministic Python spot-check verifier & receipt: [`tier1_lean_spec_spotcheck.py`](tier1_lean_spec_spotcheck.py) and [`tier1_lean_spec_spotcheck_receipt.json`](tier1_lean_spec_spotcheck_receipt.json)

---

## 1. Comparator & Rust Testing Tools Added to `omega_codex`

Previously, [`checks_g02::lean_checker`](../../code/rust/src/checks/checks_g02/src/lean_checker.rs) noted on lines 10–11:
> *"A matching receipt binds source bytes, import closure, theorem names and dependency sets; it does not establish that a changed statement preserves its former strength."*

Meanwhile, [`zeta23`](../anthropic_math_ideas/zeta23/scripts/verify-comparator.sh) and [`3sum-apsp`](../anthropic_math_ideas/3sum-apsp/comparator-endstatement.json) use the Palomar `Challenge`/`Solution`/`Comparator` split (`leanprover/comparator` + `lean4export` + `nanoda_bin` + `landrun`), whereas `C:\Users\a343o\source\repos\math\lean\ComparatorChallenges\*.json` sets `"enable_nanoda": false` everywhere and permits `Classical.choice`.

To bring Comparator-grade statement enforcement and fail-closed Rust mutation testing into `omega_codex` without requiring external Linux-only binaries on Windows:

### 1.1 Native Lean 4 Comparator Module (`checks_g02::comparator` & `omega_comparator`)

1. **Strict Config Schema (`parse_comparator_config`):**
   - Validates `challenge_module`, `solution_module` (must differ), `theorem_names`, `definition_names`, `permitted_axioms`, `enable_nanoda`, plus Omega Codex extensions `forbid_classical_choice` (rejecting contradictory configs that allow `Classical.choice`) and `require_non_vacuity` (preventing vacuous `False -> P` challenge discharges).
2. **Comment/String-Stripped Bypass Hazard Scanner (`scan_lean_bypass_hazards`):**
   - Detects `axiom` / `opaque`, `sorry` / `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by]` / `@[csimp]` / `@[extern]` / `@[init]`, `unsafe` / `unsafeCast`, `#eval` / `#exec` / `run_meta`, plus `Classical` / `noncomputable` / `set_option autoImplicit true` markers so Track A (`S0_lean_core_host`) vs Track B (`ExternalHosts`) boundaries stay enforced.
3. **Nonce-Tagged Kernel Driver (`comparator_lean_driver` & `run_lean_comparator`):**
   - Snapshots the `challenge_module` source SHA-256 and `import_closure` before and after running.
   - Emits an `OMEGA-CMP-<nonce>` metaprogram validating declarations and `collectAxioms` in Lean's `Environment`, rejecting missing entries, `sorryAx`, duplicate reports, or spoofed stdout, and optionally invokes `COMPARATOR_LEAN4EXPORT` + `COMPARATOR_NANODA` when `enable_nanoda: true`.
4. **Upstream External Lean Tools Still Recommended for Linux/CI Replay (`atlas/external_lean_sources.md` §3.4):**
   - `leanprover/comparator`, `leanprover/lean4export`, `robsimmons/nanoda_lib` (`nanoda_bin`), `leanprover/lean4checker` (kernel-level `.olean` replay), and `zouuup/landrun` (Linux Landlock sandbox; use [`zeta23/scripts/verify-comparator.sh`](../anthropic_math_ideas/zeta23/scripts/verify-comparator.sh) for Linux CI pins at `v4.33.0`).

### 1.2 Rust Testing & Mutation-Sensitivity Toolkit (`checks_g02::comparator`)

1. **`run_mutation_sensitivity_suite`:** Generic fail-closed mutation self-test runner (modeled on `aaronson_ambainis_proof_claim/8_checks.py --selftest` and `techne-mutation-evidence-custody`) verifying baseline pass and requiring 100% of boundary-mutated/tightened inputs to fail with expected error substrings (catching unfalsifiable/tautological validators).
2. **`verify_double_run_deterministic_json`:** Executes an emitter twice, enforcing byte-for-byte identity, LF-only line endings, and zero JSON floating-point numbers.
3. **`scan_rust_test_quality`:** Flags empty `#[test]` bodies, bare `#[ignore]` without reason strings, and tautological assertions (`assert!(true)`, `assert_eq!(true, true)`).

---

## 2. Spot-Check of Top `TIER_1` Lean Formalization Specs vs Omega Codex Baselines

**Omega Codex Baselines Observed on Disk:**

- [`lean4/Computation/StandardTapeClasses.lean`](../../lean4/Computation/StandardTapeClasses.lean) (`DER-16233`): `9,634` B, `9` theorems, `0` Mathlib imports, `0` `Classical`/`noncomputable`/`sorry`/`autoImplicit`. Formalizes single-head binary Turing machines (`Program n`, `Cell := Option Bool`, `Word := List Bool`, `StandardP`, `StandardNP`) with `p_iff` and `np_iff` equivalences to `PolyTimeClasses.InP model` / `NP model tpair`.
- [`experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/`](from_u0_to_computation/lean4/FromU0ToComputation.lean): `9` Lean 4.33.0 files (`440,921` B total, `484` public / `508` total `theorem`/`lemma`s including internal helpers, `0` Mathlib, `0` `Classical`/`noncomputable`/`sorry`/`autoImplicit`).

| Spec ID & Path | Challenge Scan | Comparator Settings | Solution Tree Scan | Machine / Representation Delta vs `StandardTapeClasses` & `FromU0ToComputation` | Promotion Boundary (`T1`–`T5`) |
| --- | --- | --- | --- | --- | --- |
| **`243` CPT** (`ChoicelessPolynomialTime.lean`) | `19,566` B, `1` sorry, `15` classical, `1` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `27` files, `823,143` B, `0` solution sorries, `233` classical, `49` noncomputable | Uses Mathlib `Turing.TM2ComputableInPolyTime` on `Letter := Option (ZMod 3)` (`TableMachine`) vs binary `Program n` in `StandardTapeClasses`, and `Quotient Lists` (`Classical.decEq (HF A)`). Separates `OrdinaryPolynomialTime` from `FullCPT.EvaluationDefinable`. | **Track B** for full `TM2`/`HF` separation; **Track A** conceptual dual for equivariant computation limits. |
| **`243` WitnessedChoice** (`WitnessedChoice.lean`) | `17,795` B, `1` sorry, `7` classical, `1` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `28` files, `1,135,952` B, `0` solution sorries, `325` classical, `223` noncomputable | Formalizes `WitnessesHistory` (`Equiv.Perm A` orbit transitivity on choice set `D` with witnessed permutation graph `M`) over `Polynomial ℝ` bounds. Directly parallels Omega Codex's `RelativeReferenceComputation` (`relNand r x y`) and Track 4 equivariant sections. | **Track A** for Track `T2.1` / `T4.1` finite orbit-witness bridges (without `HF` or `Polynomial ℝ`); **Track B** for Mathlib wrapper. |
| **`103` Logspace** (`LogspaceEquality.lean`) | `4,679` B, `1` sorry, **`0` classical**, **`0` noncomputable** | `enable_nanoda: false`, allows `Classical.choice` | `40` files, `1,851,192` B, `0` solution sorries, `169` classical, `224` noncomputable, **`38` `autoImplicit true`** | Defines clean `Machine q w h` (`h` read-only input heads with `leftMarker`/`rightMarker`, `w` work tapes, `spaceThrough <= c * clog 2 (n+2)`, `CoinTape`). `StandardTapeClasses` single read-write tape cannot express $O(\log n)$ workspace directly; `ℚ` coin fractions convert cleanly to integer inequalities $2\cdot\text{accepts} \ge 2^t$ and $3\cdot\text{accepts} \ge 2\cdot 2^t$. | **Track A** for read-only-input `Machine q w h` + integer `LogSpace`/`RL`/`BPL` *specs*; **Track B / Quarantine** for `Umbra` proof (`38` `autoImplicit true`, unreviewed, omits explicit compiler runtimes). |
| **`380` LinearProgramming** (`LinearProgramming.lean`) | `7,369` B, `2` sorries, **`0` classical**, **`0` noncomputable** | `enable_nanoda: false`, allows `Classical.choice` | `1,527` files, `7,953,143` B, `0` solution sorries, `168` classical, `1,188` noncomputable | Two-bank `RAM.State ℚ` (`data : Nat -> ℚ`, `index : Nat -> Nat`, 18 instructions) bounding both dimension-only step count (`polyBound c e (m+d)`) and intermediate bit-length (`ratBits <= polyBound bC bE (totalBits input)`) with sparse Farkas `Certificate` ($\le \text{rank}(A)+1$ nonzeros). Directly upgrades `DER-12910` (`PhiOneDichotomyFixtures`). | **Track A** for `RAM` + `ratBits` + Farkas spec & Rust `num-rational` checks; **Track B / Quarantine** for unreviewed proof. |
| **`279` ExactQuantumFactoring** (`ExactQuantumFactoring.lean`) | `6,035` B, `1` sorry, `3` classical, `7` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `553` files, `2,439,913` B, `0` solution sorries, `172` classical, `666` noncomputable | Fixed 20-gate finite basis (`not`/`cnot`/`toffoli`/`hadamard`/`phase` $\times$ `inverse` $\times$ `controlled`), `Function.Injective wire`, `Circuit.encode`, `CorrectEncoding`, and length-only `TM2` uniformity, using noncomputable `ℂ` (`1 / Real.sqrt 2`). By contrast, `FromU0ToComputation.{QuantumCircuitBridge, CyclotomicQFT}` already run choice-free over exact dyadic-scaled $\mathbb{Z}[\zeta_{2^n}]$. | **Track A** to graft the 20-gate syntax, `Circuit.encode`, `CorrectEncoding`, and `StandardP` length-uniformity onto `CyclotomicQFT.lean` (`OWE-60`); **Track B** for `ℂ`-analytic `PhysicalTree` factoring proof. |
| **`3sum-apsp` EndStatement** (`EndStatement.lean`) | `7,255` B, `0` sorries, **`0` classical**, **`0` noncomputable**, zero Mathlib | **`enable_nanoda: true`**, `comparator-endstatement.json` | `427` files, `4,748,883` B (`Agreement` + `ModelChecks` use Mathlib; `53` classical) | Pure core Lean `BitVec W` 9-instruction word RAM (`W >= b*(log2 n + 1)`), rational-power `BigO` without `ℝ`, plus `ModelChecks/ThreeSumLowerBound.lean` enforcing non-vacuity (`not_endStatement_solvedInTime_threeSum`) via unread-cell memory footprints. | **Immediate Track A gold standard** (`EndStatement` word RAM + `ModelChecks` footprint non-vacuity template for `IrreducibilityAndHierarchy` / `DER-16233` / Track `T3`). |

---

## 3. Recommended Promotion Order for Tracks `T1`–`T5`

**Author Intake Policy (Confirmed `2026-11-27`):** Prefer zero-Mathlib **Track A** reconstructions wherever practical; fall back to quarantined **Track B** (`ExternalHosts`) bridges only where reimplementing deep Mathlib machinery (`Polynomial ℝ`, analytic `ℂ`, large algebraic libraries) is not worth the effort.

1. **First (lowest friction, zero Mathlib):** Adopt `3sum-apsp`'s `EndStatement.lean` word-RAM pattern + `ThreeSumLowerBound.lean` non-vacuity footprint pattern alongside `checks_g02::comparator` (`MutationSensitivitySuite` + `omega_comparator`).
2. **Second (Track `T2.1` / `T4.1`):** Formalize `RelativeReferenceComputation` (`relNand`) and `EquivariantSections` using finite carrier symmetry insights from `243` `WitnessedChoice.lean`, keeping the core zero-Mathlib (`[propext, Quot.sound]`).
3. **Third (`OWE-58` / `DER-12910` & Domain 3 `LogSpace` & `OWE-60`):** Port only the clean *specifications* (`Machine q w h` integer `LogSpace`/`RL`/`BPL`, `RAM` + `ratBits` + sparse Farkas, and `20-gate`/`Circuit.encode`/`CorrectEncoding` onto `CyclotomicQFT` + `StandardTapeClasses`) in Track A; keep all unreviewed multi-megabyte OpenAI Mathlib proof trees quarantined strictly under `ExternalHosts` (Track B).

---

## 4. Claim Hygiene Summary

1. **What this supports:** Direct static/metadata verification via `checks_g02::comparator` (`omega_comparator`) and `tier1_lean_spec_spotcheck.py` against all six `TIER_1` challenge specs, their full solution trees, and Omega Codex's `StandardTapeClasses.lean` and `FromU0ToComputation` baselines.
2. **What this does not support:** Runtime `lake build` execution of the `OAI.*` Mathlib solutions (`1,527` LP files, `553` factoring files, `40` logspace files, `427` 3SUM files) or independent certification of their theorems (`enable_nanoda: false` on all 5 OpenAI configs).
3. **Narrowest defensible claim:** `omega_codex` now includes a native Rust Comparator config/driver/anti-bypass harness plus a mutation-sensitivity testing toolkit in `checks_g02`, and the six `TIER_1` Lean specs divide cleanly into `EndStatement.lean` (zero-Mathlib Track A ready), clean core-adaptable *specifications* (`103` `Machine q w h`, `380` `RAM`/`Farkas`, `279` 20-gate/`CorrectEncoding`, `243` witnessed-choice pattern), and Mathlib-heavy proof trees that remain quarantined until reviewed.
4. **Next test needed:** Run `lake env lean` with `omega_comparator verify-config` inside an isolated `3sum-apsp` build cache (and `nanoda_bin` on Linux CI) to execute end-to-end kernel comparison on `comparator-endstatement.json`, and begin Track `T1` (`ContinuationSufficiency.lean` + `TaskRelativeCompletion.lean`) in `from_u0_to_computation`.
