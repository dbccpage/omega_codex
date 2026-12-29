# ANA-003-WOLAND Evaluation Ledger (RN-021 / RN-022)

- **Level ID:** `ANA-003` (integrated from `ANA-998-WOLAND-RETINUE`)
- **AuthorityEffect:** None.
- **Owner of the record type:** `_v0::domain::evaluation`
  (`src/omega_engine_v0/src/domain/evaluation.rs`).

Each row classifies one item on three independent fields:

- **Validity** — `Valid`, `Invalid`, or `Unassessed`. Whether the
  item's statement holds, at the scope stated in
  `paper_claim_ledger.md`.
- **Novelty** — `Novel` or `Established` (or `Unassessed`).
  Independent of validity: a verified result can be entirely
  established mathematics, and a novel claim can be invalid.
  Neither axis is derived from the other (RN-021).
- **Provenance** — exactly one of `Imported`, `Represented`,
  `IndependentlyReconstructed`, `IndependentlyVerified`
  (RN-022). `IndependentlyVerified` is assigned only when the
  row's checker-run field names the checker and its run record
  for this item. A hash, a label, or a self-report is not a
  checker run.

The rows below are the first entries: the twelve nuggets
integrated on 2026-12-25. Every row is
`IndependentlyVerified` because every row's evidence in that
pass is the named checker run; the other three classes are
exercised, with refusal controls, in
`domain::evaluation::tests::rn022_verified_class_requires_a_checker_run`.
Uniformity here is a fact about this pass, not a default for
future rows.

| Item | Validity | Novelty | Provenance | Checker run |
| --- | --- | --- | --- | --- |
| RN-011 obstruction is not repair (finite form) | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn011` (PR arlo/rn011-022-woland-v0) |
| RN-012 reduced is not adequate (finite form) | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn012` (same PR) |
| RN-013 Forget / Refine / Lift separation | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn013` (same PR) |
| RN-014 result exposure, five sections | Valid | Established | IndependentlyVerified | `cargo test domain::verification::rn014` (same PR) |
| RN-015 no concealed obligation at the gate | Valid | Established | IndependentlyVerified | `cargo test domain::gate` incl. the exhaustive 64-combination table (same PR) |
| RN-016 endpoint composition erases a binding | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn016` (same PR) |
| RN-017 W by natural join (definition; finite join laws) | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn017` (same PR) |
| RN-018 tree obstruction, cycle rank 0 | Valid | Established | IndependentlyVerified | `cargo test domain::witness::rn018` (same PR) |
| RN-019 witness memory growth, finite atoms k = 1..=6 only | Valid | Unassessed | IndependentlyVerified | `cargo test domain::witness::rn019` (same PR) |
| RN-020 six-field template audit | Valid | Established | IndependentlyVerified | `cargo test domain::template::rn020` and runtime `cargo test --test template_audit` (same PR) |
| RN-021 validity and novelty independent | Valid | Established | IndependentlyVerified | `cargo test domain::evaluation::rn021` (same PR) |
| RN-022 four provenance classes, verified gated on a checker run | Valid | Established | IndependentlyVerified | `cargo test domain::evaluation::rn022` (same PR) |

RN-019's novelty is `Unassessed` on purpose: the nugget itself
records novelty as unresolved, and this pass did not assess it.
Its validity is scoped to the finite atoms; the general growth
step and the CSP correspondence are carried as qualified/open
in `paper.md` section 5, not in this row.
