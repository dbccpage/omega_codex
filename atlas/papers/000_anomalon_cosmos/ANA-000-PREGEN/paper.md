# ANA-000: Pre-Genesis — Containerless Ground, Difference Kernel, and First-Admission Boundary

- **Level ID:** `ANA-000`
- **Status:** `SKELETON / PENDING INTAKE` (`lean4/`, `code/`, `code/test/`, `docs/` initialized; content migration pending)
- **Depends On:** None (`Terms` and host assumptions declared explicitly)
- **Holds On (Terms):** Explicit difference kernel `(X, D, Z)`, finite witness terms, and comparison rules supplied for each local construction
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/001_pregenesis/`, `22` files)*
- **AuthorityEffect:** None.

---

## 1. Core Question & Target Scope

`ANA-000` remains **Pre-Genesis**. It establishes the minimal pre-arithmetic ground preceding the supplied interfaces of [`ANA-001-SN`](../ANA-001-SN/paper.md):

1. Containerless ground `<>` and the four-state byte-vs.-grammar boundary (`OWE-05` open until the supplied occasion/performances bind cleanly to receipt bytes).
2. Typed difference kernel `D : X × X → R`, `Z : R → P`, `ZeroRel`, irreflexive apartness, and behavioral quotient descent (`unary_descends_iff`).
3. Non-transitive 3-point indiscernibility control (`G3`) blocking single-label quotients, and `S2` ($C_2$-torsor) vs. pointed `D2`.
4. `U0` cut, initial-admission transition gap into inhabited expressions (open Question 1 of `ANA-001`), and `U1` `(D, F, I, U, Q)` with cost-2 unary minimum `(2, 1)`.

---

## 2. Compression Intake Targets (Pending)

| Source Estate | Planned Target Path | Disposition Status |
| --- | --- | --- |
| [`ANA-003-GEN/`](../ANA-003-GEN/README.md) *(relocated from `atlas/papers/000_genesis/`)* (`Ch01_GroundAndDiff.lean`, `Ch02_FibersAndU1.lean`) | `lean4/`, `paper.md` | `PENDING` |
| [`fm/lean/AnomalonCosmos/`](../../../../fm/lean/SourceTaxonomy.md) (`Apartness*`, `Beginning`, `Minimality*`, `MinimalSeparation`, `Primitive*`) | `lean4/` | `PENDING` |
| [`dag/derivations/01_pregenesis/`](../../../../dag/derivations/01_pregenesis/) & [`02_genesis/`](../../../../dag/derivations/02_genesis/README.md) | `paper_claim_ledger.md` | `PENDING` |
| [`experiments/0_u0_u1_genesis_results/`](../../../../experiments/0_u0_u1_genesis_results/FINDINGS_AND_ROADMAP.md) (`u0_decision_memory/`, `finite_record_controls/`) | `code/`, `code/test/` | `PENDING` |
| [`education/`](education/README.md) *(relocated from `education/001_pregenesis/`)* | `lean4/`, `code/`, `docs/` | `RELOCATED / PENDING` |

---

## 3. Typed Handoff to `ANA-001-SN`

- Must define an initial-admission transition moving from an empty expression carrier to an inhabited expression stage without relying on an unchanged total forgetting map (`empty_expr_no_lawful_lift_to_unit` in `ANA-001-SN`).
- Preserves `OWE-05` and host univalence obstruction (`OWE-350`) explicitly open rather than assuming them closed.

---

## 4. Claim-Hygiene Summary

1. **What it supports:** Folder scaffold (`lean4/`, `code/`, `code/test/`, `docs/`), intake roadmap for `ANA-000` Pre-Genesis, and relocation of the educational Pre-Genesis strand (`22` files) from `education/001_pregenesis/` into [`education/`](education/README.md).
2. **What it does not support:** Any compiled Lean theorems, verified Python checks under `ANA-000-PREGEN/code/`, or completed resolution of `OWE-05` or `ANA-000 -> ANA-001` initial admission (`0` compressed core Lean/Python files populated outside [`education/`](education/README.md)).
3. **Narrowest defensible claim:** Establishes the target `ANA-000-PREGEN` document skeleton and houses the relocated [`education/`](education/README.md) Pre-Genesis strand inside `atlas/papers/000_anomalon_cosmos/`.
4. **Next test needed:** Populate `lean4/`, `code/`, `code/test/`, and [`paper_claim_ledger.md`](paper_claim_ledger.md) from `Ch01`/`Ch02` and `01_pregenesis/`, then verify with Lean `4.33.0` (`-DwarningAsError=true`) and unit tests.

