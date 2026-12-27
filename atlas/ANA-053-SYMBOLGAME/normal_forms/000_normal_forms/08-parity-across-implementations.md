---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Parity across Python, Rust, Lean, and the techne skills

## Abstract

The same normal-form vocabulary is implemented in more than one tree. This paper states the parity obligation that is actually tested, the Rust checker that a 2026-11-10 plan says does not yet exist as a single owner, the Lean identity that is proved, and three places where the skills and the contracts use different words for the same id.

## 1. The frozen Python capture

This comparison is the evidence record `evidence.frozen_python_rust_v1`. It is not a replay against the Simplex simulator. That later replay is `bqnf.simulator_replay`, with its own receipt.

The pinned file is anomalon `703dd6de38ecd1b244f19811f2957f781538e687`, path `omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json`. SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, 191004 bytes. `omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs` at the same commit compares `omega_solvers::cert_normal_forms::wire` with that fixture. The fixture's `freeze` string is `python-pfp-normal-forms-and-finite-dpo-v1`. Its `source_commit` field is the prefix `eb5b7d675`, which resolves in that repository to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. The file holds 249 cases: 177 `relational`, 8 `relational_raw`, 26 `dpo`, 16 `bqnf`, 12 `micnf`, and 10 `tsnf`. The test `every_captured_case_matches` requires more than 200 cases and compares Rust answers to the captured expected values. A second test, `empty_payloads_are_refused_not_dropped`, checks that empty payloads for relational, TSNF, MICNF, and finite DPO are refusals with an error code, not dropped requests. Neither test was run for this record. The receipt is [`dag/derivations/bqnf/receipts/frozen_python_rust_v1.json`](../../dag/derivations/bqnf/receipts/frozen_python_rust_v1.json), result `not_replayed`.

The test comment states the capture conventions. Python rendered sets in hash order. The capture sorts set literals in messages, and Rust follows that sorted rendering. Python BQNF amounts were floats. The capture writes them as exact fractions, and every captured amount is dyadic. AuthorityEffect on the test module is None.

`cert_normal_forms/mod.rs` describes the crate as the finite normal-form checks and bounded graph rewriting moved from the PFP Python mathematics context. Submodules are `bqnf`, `chase`, `finite_dpo`, `micnf`, `pyrepr`, `relational`, `tsnf`, and `wire`. `wire` decodes one JSON request, runs one function, and answers `{"ok": ...}` or `{"error": {"code", "message"}}`. A refusal is a decided answer. Messages follow the retired Python text. `Refusal` carries a static code and an owned message. `Outcome<T>` is `Result<T, Refusal>`.

The PFP package `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/` is the Python side of that move. `relational.py` documents the host action `relational_normal_form_evaluate`. `bqnf_validator.py` defines `BqnfBoundary`, `BqnfCdcEvent`, `BqnfEvaluationResult`, and `BqnfValidator`. `topology.py` defines `verify_tsnf` and `compute_smith_normal_form`. `quantum_forms.py` defines `verify_micnf`. `contracts.py` is a Pydantic model of identity, purpose, classification, proof obligation, contract, and verification receipt. `__init__.py` lazy-loads names. These modules are callers and models. The parity test is the statement that their retired answers match the Rust wire on the frozen cases.

## 2. What the parity test does not cover

The 249 cases do not include the physics YAML family, the epistemic YAML family, the derivation tower, or the studio's SQLite lowering. `normal_forms_rust_checker.md` (status `SPEC_ONLY`, dated 2026-11-10, AuthorityEffect None) asks for one Rust checker over the relational, epistemic, evidence, and `zfnf` families, and for the retirement of the float Python evaluator. Its own reader notes, pinned to commit `ac9fdc2fdbd2fe7a2358de2d77982842acedcf2f`, say the opposite of a finished port on several rows:

- The application layer it inspected was still Python, using `sqlite3` and float amounts, under `omega_engine_pfp/infrastructure/normal_forms/`.
- Rust then had descriptor types in `omega_normal_forms/src/normal_forms.rs` and two BCNF compilers, `auto_p/src/compiler/sql_normal_form.rs` and `omega_wdp/src/sql_normal_form.rs`. Prior plan D8 picks `auto_p`.
- The claim that Rust already owned relational decisions was wrong on that reading. Functional-dependency closure and binary decomposition lived in `omega_category_theory/src/finite_functional_dependencies.rs`. Python `relational.py` was, at the time of that note, the 1NF–6NF checker. The note says to port it.
- `check_6nf` still did not compare a join dependency's heading with the schema. The example that used to show the bug was no longer constructible, because `JoinDependency.__post_init__` already requires at least two components whose union is the heading.
- Operad index shift `O4-01` was still live in Python and absent from the Rust law audit.
- YAML counts in that note are 85, then 120, then 135 files under a PFP infrastructure directory. Those counts are not the 112 distinct ids of this repository. The note sends CDT and Regge forms to papers rather than to the checker.

The `cert_normal_forms` crate is a later move of the PFP mathematics context, with a parity fixture. It should not be cited as the completion of every row in that plan. The plan's status field remains `SPEC_ONLY` in the file itself.

## 3. The SQL compiler is a BCNF profile, not the checker

`sql_normal_form.rs` lowers one AutoP profile, `sqlite_strict_text_set_v1`, through PTIR. The checker id is `autop.binary-fd-decomposition.v1`. The embedded contract bytes are a copy of `nf.classical.bcnf.yaml`, with a revision pin for line endings. The public functions are `compile_sql_normal_form` and `verify_sql_normal_form`. The artifact records Blake3 digests of the contract, the source, the instance, and the checker inputs, and it emits schema SQL, two projections, and a reconstruction query. The governance contract `auto_p_compiler_sql_normal_form.contract.yaml` names those symbols, sets authority effect to none, and caps evidence at `LocalReplay`. It explicitly does not own authority promotion or unscoped claims.

That is a checked binary decomposition for one contract profile. It is not `check_1nf` through `check_6nf`, and it is not BQNF.

## 4. Lean

Paper 06 inventories every theorem group in `BQNF.lean`, not only `d1_d0_cancellation`. The parity fixture does not mention Lean. The file header still says elaboration was not observed in that edit. A separate receipt, [`lean_build.json`](../../dag/derivations/bqnf/receipts/lean_build.json), records that the vendored copy of those bytes elaborated in this repository. That receipt does not replay `every_captured_case_matches`, and it does not replay the Simplex simulator. The simulator comparison is `bqnf.simulator_replay`. The frozen 249-case comparison remains `evidence.frozen_python_rust_v1`.

## 5. Three skill conflicts worth keeping visible

The developer skill specifies attribute closure, minimal cover, Heath decomposition `R1 = X ∪ Y`, `R2 = R \ (Y \ X)`, Bernstein 3NF synthesis, and a clean-architecture split across domain, use cases, and infrastructure. That algorithm list agrees with `relational.rs` and with `relational_advanced.py`. The same skill then defines BQNF as BigQuery Normal Form. The wiki defines BQNF as a cochain quotient. Both texts cannot be the definition of `nf.change.bqnf`.

The developer skill's sample YAML sets `verification_status: verified` and `family: classical` on BCNF. `normal_forms/nf.classical.bcnf.yaml` sets `verification_status: absent` and `family: shape`.

The reviewer skill's census is 82 ids and its data-posture enum is three values. The tester skill requires `fractions.Fraction` or exact integer counts and forbids float comparisons. The studio scope document still uses stored float bounds for quantile buckets, compared with exact half-open tests, and refuses a non-representable interval rather than using a tolerance. The tester rule and the studio implementation are different policies. The parity fixture is the place that converted the old float BQNF amounts into dyadic fractions.

The tester skill also fixes the classical boundary example the BCNF contract uses. For `R(Student, Course, Instructor)` with `{Student, Course} -> Instructor` and `Instructor -> Course`, Course is prime, so the skill says the schema is in 3NF, and Instructor is not a superkey, so it is not in BCNF. A test that fails to split those two verdicts is, under that skill, not a verifier.

## 6. Quotient descent remains an open list

`22_normal_form_quotient_descent.md` does not claim that every canonicalizer in the estate descends. It claims that descent holds where canonicalization precedes digest binding and where readback recomputes the digest, and it names `RUST-01`, `O4-01`, and `O6-1` as the gaps. The next test it asks for is to bind residual, repair, and closure digests inside `CheckedPacket::new_checked`.

## Sources

`normal_forms_parity.rs`. `fixtures/python_normal_forms_v1.json` (keys `freeze`, `source_commit`, `cases`, and the case-kind histogram). `cert_normal_forms/mod.rs` and `relational.rs`. PFP `normal_forms/*.py`. `sql_normal_form.rs`. `auto_p_compiler_sql_normal_form.contract.yaml`. `normal_forms_rust_checker.md`. `22_normal_form_quotient_descent.md`. `BQNF.lean`. The three techne skills. `normal_forms/nf.classical.bcnf.yaml`. `docs/CORRECTNESS_SCOPE.md`.

---

## Overnight and wiki records beside the frozen comparison

This intake does not restate or replay `evidence.frozen_python_rust_v1` or `bqnf.simulator_replay`. The overnight log's GitHub Actions counts, the smoke-test names, and the wiki status totals are separate prose records. They are not the frozen 249-case Python-to-Rust comparison, and they are not the simulator replay. The Home regime-table aliases and the Extended Form column are wording mismatches with the contract files. They are not an implementation parity result.
