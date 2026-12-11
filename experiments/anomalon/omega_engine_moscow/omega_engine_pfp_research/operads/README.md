# PFP Operads Experiment (`v0.0`)

> **Canonical Consolidation Pointer:** The single canonical documentation hub for consolidated Moscow and Woland swarm operads is [`../../anomalon/moscow/operads/README.md`](../../anomalon/moscow/operads/README.md), and the canonical Archive Band 008 operads paper is [`../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md`](../../../atlas/papers/008_proposal_fidelity_protocol/operads/paper.md). This `v0.0` + `OP-18` experiment remains preserved intact as the isolated reference oracle (`OP-DEC-01`).

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**DAG Status:** Nothing landed in `dag/derivation_dag.json` yet (standalone experiment under `experiments/pfp/operads/`, per [`experiments/README.md`](../../README.md)).  
**Target Milestone:** `v0.0` core kernel baseline (Day 1 of the 7-day `v0.0` -> `v1.0RC` migration plan).

---

## 1. What This Experiment Asks

Can the eight diverging legacy operad implementations across `proposal_fidelity_protocol_pfp`, `anomalon`, and `education/9_omega_engine_documentation/008_oeop` be reconstructed into **one** closed ten-colour (`C_10`), strictly planar, polarized, zero-float, non-authoritative operad kernel that:

1. Establishes genuine operadic unit laws and sequential/parallel associativity (plus type preservation, refusal monotonicity, capability-slice closure, exact residual contractivity, exact Treg tolerance, and `AuthorityEffect.none`) in standalone core-only Lean 4.33.0 (`import Init` only, zero `sorry`, zero custom axioms);
2. Eliminates the reproduced legacy defects catalogued in `008_oeop/atlas/12` (open colour drift, vacuous associativity/unit checks, `id_*` prefix spoofing, composite ID collisions, double residual counting, 1-tuple unpacking, floating-point leaks, unchecked executor exceptions, duplicate-colour dict collapse, and mutable authority fields); and
3. Achieves byte-identical cross-language parity across pure-stdlib Python 3.12 and standalone `std`-only Rust on shared `parity_vectors.json` fixtures—including canonical sorted compact JSON, resolver trees, exact rational Treg verdicts, refusal codes, and FIPS 180-4 SHA-256 receipt digests?

---

## 2. Pinned Read-Only Sources

No legacy repository was modified or bulk-copied. All reconstructed vocabularies, algorithms, and defect entries trace to three pinned read-only snapshots:

- **`proposal_fidelity_protocol_pfp`** @ `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` (`operads/` — 23 top-level entries, 2,113 files)
- **`anomalon`** @ `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` (`omega_engine_operads/` — 24 top-level entries, 4,079 files; plus 4 Rust crates `omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`)
- **`omega_codex` local reference** [`education/9_omega_engine_documentation/008_oeop/`](../../../education/9_omega_engine_documentation/008_oeop/README.md) (`00_current_source_map.md` review date 2026-11-16; Atlas chapters 00–29, Levels 00–10, `lean4/WasOperads.lean`)

---

## 3. Folder Map

| Path | Contents |
|---|---|
| [`paper.md`](paper.md) | Technical `v0.0` paper: source reconciliation, formal definitions, theorems, exact rational Treg/residuals, tri-language parity, non-claims, and 7-day `v0.0` -> `v1.0RC` plan. |
| [`paper_claim_ledger.md`](paper_claim_ledger.md) | Structured claim-to-evidence ledger (`OP-01`–`OP-24`, with `OP-13` split into `OP-13a`/`OP-13b`) binding every claim to status, `holds_on` terms, exact file/symbol witnesses, falsifiers, and `v1.0RC` deltas. |
| [`docs/00_source_map_and_reconciliation.md`](docs/00_source_map_and_reconciliation.md) | Pinned SHAs, 23-vs-24 directory + 4-crate matrix, 8-implementation unification, reconciled closed `C_10`, and legacy-vs-`terms` phrasing map. |
| [`docs/01_architecture_v0.md`](docs/01_architecture_v0.md) | Unified `v0.0` specification and shared canonical JSON/SHA-256 schema contract across Lean, Python, and Rust. |
| [`docs/02_roadmap_v0_to_v1rc.md`](docs/02_roadmap_v0_to_v1rc.md) | Day-1 to Day-7 `v0.0` -> `v1.0RC` roadmap and boundary contracts with sibling pillars (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`). |
| [`operads_redesign.md`](operads_redesign.md) | Rust-checks operad redesign note moved from `dbccpage/proposal_fidelity_protocol_pfp` (`docs/plans/operads_redesign.md` @ `a0ed449bddd342a022262741bed7209cb6bed1f4`, SHA-256 `d67380b4a6a042af2d82bf4b2b60d4a9272d114c0c6b80efcd0054b1dfecdf65`; `AuthorityEffect: None`). |
| [`PFP_HOST_AGENTS.md`](PFP_HOST_AGENTS.md), [`VERSION`](VERSION), `antibodies/`, `patterns/`, `registry/`, `rules/`, `skill_operads/`, `skills/` | Deduplicated `626`-file union from `dbccpage/proposal_fidelity_protocol_pfp` @ `a0ed449bddd342a022262741bed7209cb6bed1f4` (`.claude/` and `.codex/`, `577` files each, were 100% byte-identical subsets of `.agents/`, plus `49` `.agents`-only files; top-level `AGENTS.md` renamed to `PFP_HOST_AGENTS.md` to prevent IDE auto-loading; `AuthorityEffect: None`). |
| [`lean4/PfpOperads.lean`](lean4/PfpOperads.lean) & [`lean4/README.md`](lean4/README.md) | Self-contained core-only Lean 4.33.0 formal kernel (`52` audited public theorems; `13` zero-axiom, `18` `[propext]`, `21` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorry`, `0` custom axioms). |
| [`code/pfp_operads/`](code/README.md) | Pure Python 3.12 stdlib, zero-float (`fractions.Fraction` + `int`) kernel (11 modules) and runnable CLI. |
| [`code/tests/`](code/tests/parity_vectors.json) | Falsifying Python `unittest` suite (`28/28` passing, including zero-float/zero-legacy-import/zero-assert AST gate) and shared `parity_vectors.json`. |
| [`code/rust/`](code/rust/Cargo.toml) | Isolated standalone `std`-only Rust crate `pfp_operads` (`#![forbid(unsafe_code)]`, zero external dependencies, internal FIPS 180-4 SHA-256, exact `Ratio { num: i64, den: u64 }`, `25/25` passing unit + integration tests, `clippy` clean). |
| [`../README.md`](../README.md) | Parent `experiments/pfp/` index and five `v0.0` sibling placeholders (`eis/`, `pciv/`, `actors/`, `institutions/`, `workflows/`). |

---

## 4. Exact Offline Replay Commands

Run all commands from the `omega_codex` repository root. All three checks are completely offline and require zero network access or root workspace mutations.

### Lean 4.33.0 (standalone `lean` — no `lake build`)

```powershell
lean --version
lean experiments/pfp/operads/lean4/PfpOperads.lean
```

- **Observed baseline:** `Lean (version 4.33.0, x86_64-w64-windows-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)`; exit code `0`; `52` audited `#print axioms` public theorems (`13` zero-axiom, `18` `[propext]`, `21` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` custom axioms).

### Python 3.12 (pure stdlib, zero floats)

```powershell
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v
```

- **Observed baseline:** `Python 3.12.10`; `28/28` tests PASS (exit code `0`), including zero-float / zero-legacy-import / zero-production-assert AST scan over all `11` package modules and exact `parity_vectors.json` agreement.
- **CLI replay:**
  ```powershell
  $env:PYTHONPATH = "experiments/pfp/operads/code"
  py -3.12 -m pfp_operads resolve --inputs Code,State --goal Receipt
  py -3.12 -m pfp_operads check-treg --false-positives 3 --total-suppressions 5
  py -3.12 -m pfp_operads emit-receipt --inputs Code,State --goal Receipt
  ```

### Rust (isolated standalone crate, zero external dependencies)

```powershell
# Check for competing Cargo/rustc builds first
Get-Process cargo,rustc -ErrorAction SilentlyContinue

cargo test --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml
cargo clippy --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml --all-targets -- -D warnings
```

- **Observed baseline:** `rustc 1.99.0` / `cargo 1.99.0`; `25/25` tests PASS (`src/treg.rs` unit: 1, `tests/operad_laws.rs`: 8, `tests/hostile_refusals.rs`: 8, `tests/parity_vectors.rs`: 5, `tests/sha256_and_receipts.rs`: 3; exit code `0`), `cargo clippy` exits `0` with zero warnings, `0` occurrences of `f32`/`f64` in `src/`, and byte-identical agreement with Python on `code/tests/parity_vectors.json`.

---

## 5. Where Findings Landed

- **Current status (`v0.0`):** Nothing has landed in `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/Cargo.toml`. All `v0.0` code, proofs, docs, and tests remain isolated under `experiments/pfp/`.
- **Path to landing (`v1.0RC`):** Selective promotion after Day-7 hardening requires explicit human author consent and all five hard gates in [`docs/02_roadmap_v0_to_v1rc.md`](docs/02_roadmap_v0_to_v1rc.md#3-hard-gates-blocking-any-promotion-beyond-experimentspfp).

---

## 6. Claim Discipline Summary

1. **What this experiment supports:** A single, zero-float, non-authoritative coloured planar polarized operad kernel over closed `C_10` with `52` core-only Lean 4.33.0 theorems and byte-identical Python (`28/28`) / Rust (`25/25`) parity on `parity_vectors.json`.
2. **What it does not support:** Symmetric operad equivariance, behavioral equivalence across arbitrary external host functions, empirical claims about real LLM safety, production execution authority, or DAG promotion.
3. **Narrowest defensible claim:** On the declared `terms` (`holds_on`), the `v0.0` kernel unifies the closed `C_10` planar/polarized operad core across Lean 4.33.0, Python, and standalone Rust while resolving the targeted `008_oeop/atlas/12` structural, arithmetic, and receipt defects.
4. **Next test needed:** Independent verifier replay of all six gates (layout, Lean 4.33.0, Python `unittest`, Rust `cargo test --offline`, cross-language `parity_vectors.json`, and paper/ledger/link audit) followed by Day-2 subcolour refinement and 5-axis lifecycle facets.
