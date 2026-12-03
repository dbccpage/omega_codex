# Comparator Tools, Rust Testing Toolkit, and `TIER_1` Lean Spec Spot-Check

**AuthorityEffect:** `None` (engineering verification tooling + read-only specification spot-check before any external promotion into Tracks `T1`–`T5`)  
**Date:** `2026-11-26`  
**Verified Evidence:**

- Rust verification crate module & CLI: [`code/rust/checks/checks_g02/comparator.rs`](../../code/rust/checks/checks_g02/comparator.rs), [`bin/omega_comparator.rs`](../../code/rust/checks/checks_g02/bin/omega_comparator.rs), [`tests/test_omega_comparator.rs`](../../code/rust/checks/checks_g02/tests/test_omega_comparator.rs)
- Deterministic Python spot-check verifier & receipt: [`tier1_lean_spec_spotcheck.py`](code/tier1_lean_spec_spotcheck.py) and [`tier1_lean_spec_spotcheck_receipt.json`](tier1_lean_spec_spotcheck_receipt.json)

---

## 1. Comparator & Rust Testing Tools Added to `omega_codex`

Previously, [`checks_g02::lean_checker`](../../code/rust/checks/checks_g02/lean_checker.rs) noted on lines 10–11:
> *"A matching receipt binds source bytes, import closure, theorem names and dependency sets; it does not establish that a changed statement preserves its former strength."*

Meanwhile, [`zeta23`](../anthropic_math_ideas/zeta23/scripts/verify-comparator.sh) and [`3sum-apsp`](../anthropic_math_ideas/3sum-apsp/comparator-endstatement.json) use the Palomar `Challenge`/`Solution`/`Comparator` split (`leanprover/comparator` + `lean4export` + `nanoda_bin` + `landrun`), whereas `C:\Users\a343o\source\repos\math\lean\ComparatorChallenges\*.json` sets `"enable_nanoda": false` everywhere and permits `Classical.choice`.

To bring Comparator-grade statement enforcement and fail-closed Rust mutation testing into `omega_codex` without requiring external Linux-only binaries on Windows:

### 1.1 Native Lean 4 Comparator Module (`checks_g02::comparator` & `omega_comparator`)

1. **Strict Config Schema (`parse_comparator_config`):**
   - Validates `challenge_module`, `solution_module` (must differ), `theorem_names`, `definition_names`, `permitted_axioms`, `enable_nanoda`, plus Omega Codex extensions `forbid_classical_choice` (rejecting contradictory configs that allow `Classical.choice`) and `require_non_vacuity`.
2. **Comment/String-Stripped Bypass Hazard Scanner (`scan_lean_bypass_hazards`):**
2. **Comment/String-Stripped Bypass Hazard Scanner (`scan_lean_bypass_hazards`):**
   - Uses single-pass comment/string stripping (`blank_comments_and_strings`) plus modifier-aware keyword scanning to detect `axiom` / `private axiom` / `opaque`, `sorry` / `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by]` / `@[csimp]` / `@[extern]` / `@[init]`, `unsafe` / `unsafeCast`, `#eval` / `#exec` / `run_meta`, plus `Classical` / `noncomputable` / `set_option autoImplicit true`.
   - Executed **fail-closed inside `run_lean_comparator`** on BOTH `solution_module` root + import closure and `challenge_module` root BEFORE invoking `lake build` or `lake env lean`.
3. **Separate-Environment Two-Way Comparator Driver (`comparator_lean_driver` & `run_lean_comparator`):**
   - Validates all config module and declaration names are Lean identifiers (`require_lean_ident`), returning `Result<String, String>`.
   - Resolves and hashes **both** root `.lean` files (`challenge_root_sha256`, `solution_root_sha256`) and both transitive `import_closure`s before and after Lean runs (failing explicitly if either root `.lean` source is missing).
   - Loads `challenge_module` and `solution_module` into **two separate Lean `Environment`s** (`importModules`), rejecting solutions that import `challenge_module`.
   - Verifies Challenge ownership (`envCh.getModuleIdxFor? nm == chIdx`), enforces strict declaration kinds (`.thmInfo` vs `.defnInfo`), checks structural universe/binder-alpha equality of theorem types and definition types+values, checks non-vacuity witnesses against pinned non-trivial Challenge obligations (rejecting `False` hypotheses and `True`/`PUnit`/`Unit` types), runs `Lean.collectAxioms` inside `envSol` across **all three** categories (`THM`, `DEF`, `NV`), and optionally invokes `COMPARATOR_LEAN4EXPORT` + `COMPARATOR_NANODA` when `enable_nanoda: true`.
4. **Upstream External Lean Tools Still Recommended for Linux/CI Replay (`atlas/external_lean_sources.md` §3.4):**
   - `leanprover/comparator`, `leanprover/lean4export`, `robsimmons/nanoda_lib` (`nanoda_bin`), `leanprover/lean4checker` (kernel-level `.olean` replay), and `zouuup/landrun` (Linux Landlock sandbox). `experiments/anthropic_math_ideas/zeta23/scripts/verify-comparator.sh` is not in this commit.

### 1.2 Rust Testing & Mutation-Sensitivity Toolkit (`checks_g02::comparator`)

1. **`run_mutation_sensitivity_suite`:** Generic fail-closed mutation self-test runner (modeled on `aaronson_ambainis_proof_claim/8_checks.py --selftest` and `techne-mutation-evidence-custody`) verifying baseline pass and requiring 100% of boundary-mutated/tightened inputs to fail with expected error substrings (catching unfalsifiable/tautological validators).
2. **`verify_double_run_deterministic_json`:** Executes an emitter twice, enforcing byte-for-byte identity, LF-only line endings, and zero JSON floating-point numbers.
3. **`scan_rust_test_quality`:** Flags empty `#[test]` bodies, bare `#[ignore]` without reason strings, and tautological assertions (`assert!(true)`, `assert_eq!(true, true)`).

---

## 2. Spot-Check of Top `TIER_1` Lean Formalization Specs vs Omega Codex Baselines

**Omega Codex Baselines Observed in `tier1_lean_spec_spotcheck_receipt.json`:**

- [`lean4/Computation/StandardTapeClasses.lean`](../../fm/lean/math/Computation/StandardTapeClasses.lean) (`DER-16233`): `9,634` B, `9` theorems, `0` Mathlib imports, `0` `Classical`/`noncomputable`/`sorry`/`autoImplicit` (`core_clean: true`). Formalizes single-head binary Turing machines (`Program n`, `Cell := Option Bool`, `Word := List Bool`, `StandardP`, `StandardNP`) with `p_iff` and `np_iff` equivalences to `PolyTimeClasses.InP model` / `NP model tpair`.
- [`experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/`](from_u0_to_computation/lean4/FromU0ToComputation/): `8` library `.lean` files (`324,137` B in `FromU0ToComputation/*.lean`) plus `1` root barrel `FromU0ToComputation.lean` (`405` B) = `9` project `.lean` files (`324,542` B total), `0` Mathlib, `0` `Classical`/`noncomputable`/`sorry`/`autoImplicit` (`core_clean: true`).

Counts in this table are the exact fields of `tier1_lean_spec_spotcheck_receipt.json` (the script does not count theorems; external rows reflect the pinned machine-local scan because `EndStatement.lean` and `C:\Users\a343o\source\repos\math\lean` are outside this repository commit, and the script errors if a scanned directory is missing or empty). Solution counts report `*.lean` files inside `solution_dir` alongside the `+1` separate challenge file.

| Spec ID & Path | Challenge Scan | Comparator Settings | Solution Dir `*.lean` Scan (`+1` challenge file) | Machine / Representation Delta vs `StandardTapeClasses` & `FromU0ToComputation` | Promotion Boundary (`T1`–`T5`) |
| --- | --- | --- | --- | --- | --- |
| **`243` CPT** (`ChoicelessPolynomialTime.lean`, external local) | `20,126` B, `1` sorry, `15` classical, `1` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `26` files, `822,038` B, `0` solution sorries, `218` classical, `48` noncomputable | Uses Mathlib `Turing.TM2ComputableInPolyTime` on `Letter := Option (ZMod 3)` (`TableMachine`) vs binary `Program n` in `StandardTapeClasses`, and `Quotient Lists` (`Classical.decEq (HF A)`). Separates `OrdinaryPolynomialTime` from `FullCPT.EvaluationDefinable`. | **Track B** for full `TM2`/`HF` separation; **Track A** conceptual dual for equivariant computation limits. |
| **`243` WitnessedChoice** (`WitnessedChoice.lean`, external local) | `18,269` B, `1` sorry, `7` classical, `1` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `27` files, `1,144,538` B, `0` solution sorries, `318` classical, `222` noncomputable | Formalizes `WitnessesHistory` (`Equiv.Perm A` orbit transitivity on choice set `D` with witnessed permutation graph `M`) over `Polynomial ℝ` bounds. Directly parallels Omega Codex's `RelativeReferenceComputation` (`relNand r x y`) and Track 4 equivariant sections. | **Track A** for Track `T2.1` / `T4.1` finite orbit-witness bridges (without `HF` or `Polynomial ℝ`); **Track B** for Mathlib wrapper. |
| **`103` Logspace** (`LogspaceEquality.lean`, external local) | `4,821` B, `1` sorry, **`0` classical**, **`0` noncomputable** | `enable_nanoda: false`, allows `Classical.choice` | `39` files, `1,889,558` B, `0` solution sorries, `169` classical, `224` noncomputable, **`38` `autoImplicit true`** | Defines clean `Machine q w h` (`h` read-only input heads with `leftMarker`/`rightMarker`, `w` work tapes, `spaceThrough <= c * clog 2 (n+2)`, `CoinTape`). `StandardTapeClasses` single read-write tape cannot express $O(\log n)$ workspace directly; `ℚ` coin fractions convert cleanly to integer inequalities $2\cdot\text{accepts} \ge 2^t$ and $3\cdot\text{accepts} \ge 2\cdot 2^t$. | **Track A** for read-only-input `Machine q w h` + integer `LogSpace`/`RL`/`BPL` *specs*; **Track B / Quarantine** for `Umbra` proof (`38` `autoImplicit true`, unreviewed, omits explicit compiler runtimes). |
| **`380` LinearProgramming** (`LinearProgramming.lean`, external local) | `7,543` B, `2` sorries, **`0` classical**, **`0` noncomputable** | `enable_nanoda: false`, allows `Classical.choice` | `1,526` files, `8,106,402` B, `0` solution sorries, `168` classical, `1,188` noncomputable | Two-bank `RAM.State ℚ` (`data : Nat -> ℚ`, `index : Nat -> Nat`, 18 instructions) bounding both dimension-only step count (`polyBound c e (m+d)`) and intermediate bit-length (`ratBits <= polyBound bC bE (totalBits input)`) with sparse Farkas `Certificate` ($\le \text{rank}(A)+1$ nonzeros). Directly upgrades `DER-12910` (`PhiOneDichotomyFixtures`). | **Track A** for `RAM` + `ratBits` + Farkas spec & Rust `num-rational` checks; **Track B / Quarantine** for unreviewed proof. |
| **`279` ExactQuantumFactoring** (`ExactQuantumFactoring.lean`, external local) | `6,189` B, `1` sorry, `3` classical, `7` noncomputable | `enable_nanoda: false`, allows `Classical.choice` | `552` files, `2,488,235` B, `0` solution sorries, `169` classical, `659` noncomputable | Fixed 20-gate finite basis (`not`/`cnot`/`toffoli`/`hadamard`/`phase` $\times$ `inverse` $\times$ `controlled`), `Function.Injective wire`, `Circuit.encode`, `CorrectEncoding`, and length-only `TM2` uniformity, using noncomputable `ℂ` (`1 / Real.sqrt 2`). By contrast, `FromU0ToComputation.{QuantumCircuitBridge, CyclotomicQFT}` already run choice-free over exact dyadic-scaled $\mathbb{Z}[\zeta_{2^n}]$. | **Track A** to graft the 20-gate syntax, `Circuit.encode`, `CorrectEncoding`, and `StandardP` length-uniformity onto `CyclotomicQFT.lean` (`OWE-60`); **Track B** for `ℂ`-analytic `PhysicalTree` factoring proof. |
| **`3sum-apsp` EndStatement** (`EndStatement.lean`, external local) | `7,255` B, `0` sorries, **`0` classical**, **`0` noncomputable**, zero Mathlib | **`enable_nanoda: true`**, `comparator-endstatement.json` | `426` files, `4,741,628` B (`Agreement` + `ModelChecks` use Mathlib; `53` classical, `110` noncomputable) | Machine-local external scan (`EndStatement.lean` is not committed in `omega_codex`). Pure core Lean `BitVec W` 9-instruction word RAM (`W >= b*(log2 n + 1)`), rational-power `BigO` without `ℝ`, plus `ModelChecks/ThreeSumLowerBound.lean` enforcing non-vacuity via unread-cell memory footprints. | **Track A reference pattern** when machine-local `3sum-apsp` is brought into reviewable tracks. |

---

### Replaying the recorded scan

The six-spec receipt records the Lean package at revision `7d7875ae2b5f9a3f0c5ca0dd3076dbcec555630f`. Use its `experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation` directory with `--u0-dir`. The exact ThreeSum–APSP tree is available at `5add6bb4b7d4dc2872e14464e8fa3b6159fc0d6a:experiments/anthropic_math_ideas/3sum-apsp`. Pass that directory to the live `code/tier1_lean_spec_spotcheck.py` checker via `--threesum-root`. The snapshot-recovery script retains its original directory conventions. Its directory scan accepts an empty tree, so use the live checker for the U0 module count. The recorded `EndStatement.lean` SHA-256 is `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`.

The live checker’s `--check` compares the serialized receipt byte for byte, including the absolute challenge paths. For exact historical replay, use the input locations recorded in `tier1_lean_spec_spotcheck_receipt.json`. Use `--stdout` to inspect a current checkout’s scan without updating the recorded receipt.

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
