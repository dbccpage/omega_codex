# ANA-003-GEN (`atlas/papers/000_anomalon_cosmos/ANA-003-GEN/`)

The path `atlas/papers/000_genesis/` is a historical name for this package. The current directory is `ANA-003-GEN`. The 255 theorems and 48 claim rows below are a historical GenesisAtlas receipt. They are not automatic Aleph owners. Reusable mathematics is `fm/lean/Aleph`. See [`../CANONICAL_ALEPH_ALIGNMENT.md`](../CANONICAL_ALEPH_ALIGNMENT.md).

**AuthorityEffect:** None.
**Status:** Steady-State Unified Package (post-cutover recomposition of the Omega Codex Genesis arc through the `06_wdp` interface).
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`Init`-only; checked identically under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
**Legacy Baseline Reference:** `10f3346a48` (`2,537` retired legacy files catalogued by Git blob SHA-1 in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv)).

---

## Core Artifacts

- **Unified Manuscript:** [paper.md](paper.md) — Chapters 1–8 (`GCA-C1-01..06` through `GCA-C8-01..06`), five-field claim headers, explicit `Terms` / `(task, comparison class, cost measure)` triples, and typed handoff into `dag/derivations/06_wdp`.
- **Canonical Claim Ledger:** [claim_ledger.md](claim_ledger.md) — all `48` canonical claims mapped 1-to-1 to compiled Lean 4 theorems and Python controls.
- **Change Log:** [change_log.md](change_log.md) — Chunk 0 through cutover audit history.

## Lean 4 Formalization (`lean4/GenesisAtlas/`)

- **Chapters 1–8 (`Ch01`–`Ch03` active core; `Ch04`–`Ch08` deferred scope):** `Ch01_GroundAndDiff.lean` (`33` theorems), `Ch02_FibersAndU1.lean` (`35`), `Ch03_SnMssnCapacity.lean` (`51`), `Ch04_HorizonAndEndogenous.lean` (`17`), `Ch05_ObstructionAndGluing.lean` (`36`), `Ch06_SignedBell.lean` (`15`), `Ch07_AuthTriadOpenTerms.lean` (`46`), and `Ch08_WdpInterface.lean` (`22`).
- **Complete Footprint Census:** [lean4/GenesisAtlas/Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) (`255` `#print axioms` directives; `0 Classical.choice`, `0 sorryAx`, and `0` custom `axiom` declarations under pinned `v4.33.0`).

## Executable Controls, Grammar Helper & Verifiers (`code/`)

- **Dual-Toolchain Lean Audit:** [code/verify_lean4_atlas.py](code/verify_lean4_atlas.py) (`--also-v435` supported, writes `.olean`s only to temporary directories).
- **1-to-1 Cross-Binding Gate:** [code/verify_atlas_bindings.py](code/verify_atlas_bindings.py) & [code/tests/test_atlas_bindings.py](code/tests/test_atlas_bindings.py).
- **Custody & Steady-State Gate:** [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py).
- **Finite Controls & Tests (`16` tests):** `code/controls/` (`chunk1`–`chunk4`) & `code/tests/` (`test_chunk1`–`test_chunk4`).
- **Shared EBNF Recognizer Helper:** [code/grammar/check_grammars.py](code/grammar/check_grammars.py) (used by the active `education/` grammar conformance checkers).

## Teaching strand (`education/`)

`education/` is the U1 Genesis course. On 2026-12-07 it moved from `experiments/0_u0_u1_genesis_results/_archive/education_004_u1_genesis`. Its former path was `education/004_u1_genesis`. The entrance is [education/README.md](education/README.md). This tree is the teaching strand. It is outside the 34-file steady-state package counted below.

## Documentation & Custody Registers (`docs/`)

- [docs/architecture_blueprint.md](docs/architecture_blueprint.md) — authorized `10`-root corpus census and `8`-chapter target architecture.
- [docs/provenance_crosswalk.md](docs/provenance_crosswalk.md) & [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv) — Git blob SHA-1 manifest for all `2,537` retired legacy files.
- [docs/caller_impact_audit.md](docs/caller_impact_audit.md) & [docs/caller_impact_audit.tsv](docs/caller_impact_audit.tsv) — `419`-file caller census at `10f3346a48`.
- [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) — anti-inflation firewall preserving all withdrawn claims, refutations, and `OPEN` obligations.
- [docs/worked_examples_appendix.md](docs/worked_examples_appendix.md) — side-by-side summary table of worked finite witnesses and Lean theorems.
- [docs/cutover_runbook.md](docs/cutover_runbook.md) — post-review cutover checklist executed in the cutover PR.

---

## Claim Hygiene Summary

1. **What it supports:** A historical `34`-file GenesisAtlas layout, previously described under `atlas/papers/000_genesis/`, with a recorded census of `255` public Lean 4 theorems. That census is not an Aleph ownership claim. The EBNF helper [check_grammars.py](code/grammar/check_grammars.py) remains a grammar tool. A passing parse is not a decoder.
2. **What it does not support:** Discharging any of the `13` typed `.openObligation` frontier items, the `ANA-000` admission/folding contract, Hilbert/Tsirelson attainment in Chapter 6, CH11 Lean credit for `(0, 6, 4)`, or `TFQ-0581` ceiling capacity.
3. **Narrowest defensible claim:** On their stated `Terms`, this package indexes and verifies the recomposed `8`-chapter Genesis-to-WDP spine (`255` Lean theorems — `Ch01`–`Ch03` active core with explicit boundary witnesses, `Ch04`–`Ch08` deferred scope — and `18` Python unit tests) while keeping every retired legacy file hash-pinned at `10f3346a48` in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv).
4. **Next test needed:** Run `verify_lean4_atlas.py`, `verify_atlas_bindings.py`, and `verify_chunk0_custody.py` from `ANA-003-GEN/code/` when a historical chapter proof changes. Those commands were not re-run for this ownership pass. Do not treat a green historical build as an Aleph transfer.
