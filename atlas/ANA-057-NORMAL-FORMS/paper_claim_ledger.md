# Claim Ledger — `ANA-057-NORMAL-FORMS`

**AuthorityEffect:** None. `certified_implies_authorized: false`.
**Canonical Lean home:** [`fm/lean/NormalForms/`](../../fm/lean/NormalForms/README.md) (`lake build NormalForms` under `leanprover/lean4:v4.35.0`).
**Temporary Lean testing ground:** [`lean4/`](lean4/README.md) (non-canonical staging only).
**Target Rust crate:** [`src/normal_forms/`](../../src/normal_forms/README.md) (legacy sources remain under `code/rust/` pending consolidation).
**Lean reference map:** [`paper_lean_reference_map.yaml`](paper_lean_reference_map.yaml).
**Rust reference map:** [`paper_rust_reference_map.yaml`](paper_rust_reference_map.yaml).

## Status Vocabulary

- `MECHANIZED_CANONICAL`: Elaborated with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide` in `fm/lean/NormalForms/`.
- `MECHANIZED_SIBLING_ALEPH`: Elaborated in sibling canonical module `fm/lean/Aleph/NormalForm.lean` (cross-referenced, not duplicated).
- `STAGED_TEMP_LEAN4`: Present in `atlas/ANA-057-NORMAL-FORMS/lean4/` only; has not cleared promotion to `fm/lean/NormalForms/`.
- `TESTED_RUST_ONLY`: Finite checker or invariant implemented and tested in `src/normal_forms/`; the general Lean proof remains open.
- `TESTED_RUST`: Implemented in existing Rust code under `code/rust/`; consolidation into `src/normal_forms/` is pending.
- `OPEN`: Contract obligation or theorem statement not yet discharged in canonical Lean.
- `SCOPE_FENCE`: Explicit boundary rule constraining interpretation of all rows.

## Ledger Rows

### Scope Fences

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-01` | Scope | `SCOPE_FENCE` | `AuthorityEffect: None` and `certified_implies_authorized: false`. A passing normal-form check, schema certificate, or Lean elaboration does not authorize execution, promotion, or external claims. | `code/rust/core/contracts/normal_forms.rs`; `fm/lean/NormalForms/NormalFormsCore.lean` |
| `NF-02` | Scope | `SCOPE_FENCE` | Strict demarcation (`CATEGORY_CONFUSION` excluded): the 11 classical relational true normal forms (`qualifies_as_true_normal_form: true`: 1NF, 2NF, 3NF, EKNF, BCNF, 4NF, ETNF, RFNF, SKNF, 5NF, 6NF) are kept separate from the 101 extended/operational/cochain/epistemic/physics form contracts (`qualifies_as_true_normal_form: false`). | `docs/normal_forms/09-contract-register.md`; `src/normal_forms/src/contracts/mod.rs` |

### Regime 1 — Data at Rest (Classical Relational)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-03` | Data at Rest | `MECHANIZED_CANONICAL` | Any non-trivial FD list passing the BCNF superkey checker `is_bcnf_compliant` also passes Zaniolo's 3NF checker `is_3nf_compliant`. `R(Student, Course, Instructor)` `3NF=true / BCNF=false` split tested in `src/normal_forms/`. | `fm/lean/NormalForms/NormalFormsCore.lean` (`NormalForms.bcnf_implies_3nf`); `src/normal_forms/src/relational/schema.rs` |
| `NF-04` | Data at Rest | `MECHANIZED_CANONICAL` | If equivalence `eqv1` refines `eqv2`, a distinguished row (and the existence of one) under `eqv1` is preserved under `eqv2`. Full-fixpoint chase confluence (`early_exit = false`) across 6 FD permutations tested in `src/normal_forms/`; full Lean chase soundness/completeness stays `OPEN`. | `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4377`); `src/normal_forms/src/relational/chase.rs` |
| `NF-05` | Data at Rest | `MECHANIZED_CANONICAL` | Semantic 6NF (no proper covering lossless decomposition of at least two parts) holds iff every lossless covering JD is trivial, and for heading size ≥ 2 iff the maximal-proper projection family is not lossless (`OWE-7005`). Uses `Classical.choice` in `trivial_jd_characterization`. Heading-coverage refusal tested in `src/normal_forms/`. | `fm/lean/NormalForms/SnfRetirement/SixNf.lean`; `src/normal_forms/src/relational/six_nf.rs` |
| `NF-06` | Data at Rest | `MECHANIZED_CANONICAL` | A faithful finite-column countermodel establishes 6NF on `finiteFDModels fds`, whereas singleton (`Subsingleton`) column domains fail 6NF for any `legal` predicate at heading size ≥ 2 (`OWE-7005`). Subsingleton boundary tested in `src/normal_forms/`. | `fm/lean/NormalForms/SnfRetirement/SixNfDomains.lean`; `src/normal_forms/src/relational/six_nf.rs` |
| `NF-07` | Data at Rest | `MECHANIZED_CANONICAL` | Constructive 0NF parse-soundness (`route0NF_sound`), decidable FD soundness (`satisfiesFDB_sound`), `fd_implies_mvd`, Heath (1971) FD binary lossless join (`heath_lossless_join`), and Fagin (1977) MVD binary lossless join (`fagin_mvd_lossless_join`), all with zero axioms (`import Init`). Lossy-join rejection and splits tested in `src/normal_forms/`. | `fm/lean/NormalForms/RelationalDecompositions.lean`; `src/normal_forms/src/relational/decomposition.rs` |
| `NF-27` | Data at Rest | `OPEN` | Remaining unpromoted classical relational obligations: ETNF/5NF inclusions, DKNF fragment characterization, and NF2 nest/unnest isomorphism. Codd↔Zaniolo 3NF equivalence and EKNF subsumption are now discharged under `NF-37`. Finite Rust checkers for ETNF/RFNF/SKNF/DKNF, NF2 nest/unnest, GYO, temporal 6NF, and Tsou-Fischer decomposition are implemented under `NF-31`; the general Lean theorems remain open. | `lean4/NormalForms.lean` (staged draft placeholders) |
| `NF-37` | Data at Rest | `MECHANIZED_CANONICAL` | Constructive Codd/Zaniolo 3NF equivalence (`codd_iff_zaniolo_3nf`, `codd_literal_iff_zaniolo_3nf`, `codd_literal_iff_zaniolo_3nf_semantic` discharging `obl.3nf.zaniolo_membership`), EKNF/BCNF subsumption via constructive FD determinant minimization (`bcnf_implies_eknf`, `eknf_implies_3nf`, `bcnf_implies_3nf_schema` discharging `obl.eknf.subsumption_of_3nf`), and concrete `R(Student, Course, Instructor)` strict 3NF-not-BCNF separation witness (`sci_is1nf`, `sci_is_3nf_zaniolo`, `sci_is_3nf_codd`, `sci_not_bcnf`). Imports `RelationalDecompositions` only; zero `sorry`, zero axioms on all 29 public theorems. | `fm/lean/NormalForms/ClassicalThreeNf.lean`; `src/normal_forms/src/relational/schema.rs` |

### Regime 2 — Data in Motion (BQNF & Change)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-08` | Data in Motion | `MECHANIZED_CANONICAL` | On oriented arrows with integer weights, `ω = d0 α` leaves zero residual; `d0 α` has zero 3-cycle circulation; nonzero 3-cycle circulation rules out any zero-residual potential; `d1 (d0 α) = 0` on a chained face; and appending a row matches recomputed grouped integer `SUM` independently of `d1 ∘ d0`. | `fm/lean/NormalForms/SnfRetirement/BqnfSlice.lean` |
| `NF-09` | Data in Motion | `MECHANIZED_CANONICAL` | Affine repairs compose additively, preserve `d1t` and 3-cycle circulation; scalar mean 3 fails insertion update agreement across `{1,5}` and `{2,3,4}`; `(SUM, COUNT)` separates those fibers and agrees with insert/update/delete (empty delete refused); balanced defect `(1, -1, 0)` has zero circulation yet is not cancelled by the zero potential. | `fm/lean/NormalForms/SnfRetirement/ExternalBqnf.lean` |
| `NF-10` | Data in Motion | `MECHANIZED_CANONICAL` | BQNF terminal routing maps zero defect to `Preserve` and exact defect to `Repair`; non-invertible extremum deletion routes by cochain presence (`OWE-4368`); scalar `maxL` fails quotient descent on `[10,9]` vs `[10,2]`, separated by `extremum2Cochain` (`OWE-4369`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-11` | Data in Motion | `MECHANIZED_CANONICAL` | Bounded quantile-sketch deletion routing returns `Repair` iff a non-empty sketch stays within scaled tolerance, and `Recompute` when missing, empty, or exceeding tolerance (`OWE-4370`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-12` | Data in Motion | `TESTED_RUST_ONLY` | Finite directed-multigraph exactness checker returns either a vertex potential verified edge-by-edge or a closed walk with nonzero signed circulation using checked `i64` arithmetic (overflow refuses). Consolidated with typed `ExactnessError` in `src/normal_forms/`. | `src/normal_forms/src/cochain/exactness.rs` (legacy: `code/rust/checks/checks_g03/{bqnf_exactness,bqnf_slice}.rs`) |
| `NF-13` | Data in Motion | `MECHANIZED_CANONICAL` | 5-way exhaustive routing on `SignPacketMetrics` (`ExactRepair`, `ClosedResidual`, `OpenSignObstruction`, `SplitBrainRefusal`, `ClosureFailure`). | `fm/lean/NormalForms/BqnfSignPacket.lean` |
| `NF-14` | Data in Motion | `OPEN` | General contract obligations `bqnf.boundary_exactness` (section 6.1) and `bqnf.boundary_repair_soundness` (section 6.2) of `nf.change.bqnf` remain open beyond the finite integer slices above. The finite CDC slice is now implemented and tested in Rust: a non-insert CDC event with a missing before-image and corrupt CDC payloads refuse fail-closed (`NF-30`). | `docs/normal_forms/atlas_claim_ledger.md` |

### Regime 3 — Data in Representation (Canonicalizers & AlephIR)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-15` | Representation | `MECHANIZED_SIBLING_ALEPH` | Restricted-context observational equivalence (`equivL`), complete hitting-profile invariant (`profile`), unique maximal saturated representative (`satL`), and unrestricted observable-region recovery (`A04`–`A07`). Cross-referenced without copying; finite mirror tested in `src/normal_forms/`. | `fm/lean/Aleph/NormalForm.lean`; `src/normal_forms/src/domain/hitting_profile.rs` |
| `NF-16` | Representation | `MECHANIZED_CANONICAL` | Constructive `Canonicalizer`, `MasterNormalForm`, finite kernel-refinement decoder (`decodeFromFinite_correct`), BQNF update congruence, extremum/quantile routing, and certificate/authority separation (`mintAuthority`), promoted from staging into the canonical home with `import Init` only and `#print axioms` recorded for all 17 public theorems (zero `Classical.choice`). The staging file remains in `lean4/` as historical provenance. | `fm/lean/NormalForms/AlephIR.lean` (promoted from `lean4/AlephIR.lean`) |

### Regime 4 — Data Under Observation (Epistemic, AONF & EQNF)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-17` | Observation | `MECHANIZED_CANONICAL` | Observer freshness preorder (`ObserverLeq`), scope-firewall precedence (`Refuse`), missing-lag `ConservativeInvalidate`, SLA step routing, observer-relative monotonicity, and asymmetric evaluation (`OWE-4371`). Mirrored and tested in `src/normal_forms/`. | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean`; `src/normal_forms/src/domain/freshness.rs` |
| `NF-18` | Observation | `MECHANIZED_CANONICAL` | For any 2×3 integer linear map `M`, shifting an input vector by a perturbation in `ker(M)` leaves the observed output unchanged (`OWE-4376`). Mirrored with checked `i128` arithmetic in `src/normal_forms/`. | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean`; `src/normal_forms/src/domain/epistemic_quotient.rs` |
| `NF-19` | Observation | `MECHANIZED_CANONICAL` | AONF passage contracts (`OWE-7100`..`7103`) over `Aleph.«1.1.0.0.137.PrimitivePassage»` (repair-or-extension disjunction, unlicensed proposal does not execute, licensed funded step resolves, refusal leaves object/halt inert, halt absorbs events) and declared triangle nilpotence (`OWE-7302`). State machine mirrored and tested in `src/normal_forms/`. | `fm/lean/NormalForms/SnfRetirement/PassageAndFaceContracts.lean`; `src/normal_forms/src/domain/passage.rs` |

### Regime 5 — Simplicial, Cochain, Switching & Runtime Substrate

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-20` | Substrate | `MECHANIZED_CANONICAL` | Integral cochain gauge normal form and F2 triangle sign normal form satisfy soundness, idempotence, and completeness; an odd-parity triangle cannot be switched all-positive. | `fm/lean/NormalForms/NormalFormLaws.lean` |
| `NF-21` | Substrate | `MECHANIZED_CANONICAL` | General F2 spanning-forest switching normal form (`T1`–`T5`): soundness, idempotence, gauge invariance, completeness, chord bijection, class count identity, and cycle-parity obstruction criterion on finite graphs with loops/parallel edges/multiple components. | `fm/lean/NormalForms/SwitchingNormalForm.lean` |
| `NF-22` | Substrate | `MECHANIZED_CANONICAL` | On the directed 4-cycle `C_4`, `dotProduct4 (d0_cycle4 α0 α1 α2 α3) (harmonic_cycle4 k) = 0` (`OWE-4372`). Does not state or establish a general finite Hodge direct-sum decomposition (stays `OPEN`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-23` | Substrate | `MECHANIZED_CANONICAL` | Single-edge F2 sign-switching elimination (`bssnf_gauge_sign_elimination`, `OWE-4373`) and equal-weight opposite-sign Meron pair cancellation (`micnf_involutive_cancellation`, `OWE-4374`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-24` | Substrate | `MECHANIZED_CANONICAL` | ZFNF integer arithmetic step (`dualObj - primalObj = 0 → primalObj = dualObj`) and positive-gap escalation routing (`OWE-4375`). Full LP feasibility/duality optimality stays `OPEN`. | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-25` | Substrate | `TESTED_RUST_ONLY` | `smplx.nf.contract.v0` envelope deserialization, strict `AuthorityEffect::None` fence, closed 16-member terminal enum, `CATEGORY_CONFUSION` demarcation, and live 112-ID corpus audit (11 true NFs, 101 extended forms, known duplicate `nf.physics.bqnf_fsign`) verified in `src/normal_forms/`. | `src/normal_forms/src/contracts/mod.rs` (legacy: `code/rust/core/contracts/normal_forms.rs`, `code/rust/checks/normal_forms/`) |
| `NF-26` | Substrate | `OPEN` | Remaining declared corpus proof obligations across the 112 distinct contract IDs (60 `proof_obligations` rows logged in `docs/normal_forms/atlas_claim_ledger.md` and `dag/derivations/10_snf_retirement/`). Sealed SHA-256 `LossLedger` custody and tamper refusal implemented in `src/normal_forms/src/composition/`. | `docs/normal_forms/atlas_claim_ledger.md`; `src/normal_forms/src/composition/ledger.rs` |

### Regime 6 — Added Subsystems & Full NF-IR Port (v0.6.0)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-28` | Substrate | `TESTED_RUST_ONLY` | Typed ROP carriers (`RopResult`, structured `Refusal` with typed `RefusalBuildError`, canonical terminal, defect code, and evidence boundary) with non-escalating conversion; finite authority law mechanized. | `src/normal_forms/src/rop/mod.rs`; `fm/lean/NormalForms/FinitePipelineLaws.lean` |
| `NF-29` | Substrate | `TESTED_RUST_ONLY` | Bounded golden schemas (aligned to live `smplx.nf.contract.*` corpus), contract parser, v0/v1 validators, v0-to-v1 migration, catalog/inventory, schema totality, allowlisted SQL rendering, fail-closed `contract_paths_in`, and domain index. | `src/normal_forms/src/contracts/{golden,parser}.rs` |
| `NF-30` | Data in Motion | `TESTED_RUST_ONLY` | Bounded BQNF repair/validator/strict `fsign`/fixture ports, explicit-op CDC replay with checked sums (`CDC_MISSING_BEFORE_IMAGE` and overflow refusal), sales total, and S(n) dispatch. | `src/normal_forms/src/cochain/repair.rs` |
| `NF-31` | Data at Rest | `TESTED_RUST_ONLY` | Bounded relational extension checkers: MVD triviality/superkey, ETNF/SKNF JD screens, RFNF, syntactic DKNF constraint-kind screen, PNF nest/unnest round-trip, GYO acyclicity, temporal 6NF intervals, and local-superkey Tsou-Fischer BCNF tree. | `src/normal_forms/src/relational/extensions.rs` |
| `NF-32` | Observation | `TESTED_RUST_ONLY` | Bounded domain checks: ASRF guard, integer weight normalization, ledger key diff, finite topology closure, and checked level-index monotonicity; ASRF and freshness finite laws mechanized. | `src/normal_forms/src/domain/forms.rs`; `fm/lean/NormalForms/FinitePipelineLaws.lean` |
| `NF-33` | Representation | `TESTED_RUST_ONLY` | Bounded level-sequence tower parser (`form@count < ...`) and golden corpus with empty-input refusal and render round-trip (full MSS-N Grammar-000 not yet ported). | `src/normal_forms/src/tower/mod.rs` |
| `NF-34` | Representation | `TESTED_RUST_ONLY` | Full 7-file modular NF-IR subsystem (`value.rs`, `prng.rs`, `kernel.rs`, `subsumption.rs`, `wiring.rs`, `lowering.rs`, `mod.rs`): WDP/OBNF witness micro-kernel, FD/CODA_MUR lowering with sealed `LossLedger`, `decode_from_finite`, 13-arrow subsumption poset & DCE, 7-level terminal severity semilattice, pure-`std` SHA-256 Merkle loss-chain custody, independent verifier guard, SQLite trigger DDL, seeded counterexample fixture synthesis, and strict scalar lowering (`tests/ir_{kernel,subsumption,wiring,lowering}_tests.rs`). Canonical `AlephIR.decodeFromFinite_correct` is owned by `NF-16`; finite laws are in `FinitePipelineLaws`. | `src/normal_forms/src/ir/`; `fm/lean/NormalForms/FinitePipelineLaws.lean` |
| `NF-35` | Data in Motion | `TESTED_RUST_ONLY` | Bounded multi-hop composition helpers: lossless key-based project-and-rejoin, transport hop with sealed loss ledger, monotone watermarks, paid-revenue agreement, and evidence-only certificate binding status; ledger-seal, Option-watermark, and `regionSum` laws mechanized. | `src/normal_forms/src/composition/multi_hop.rs`; `fm/lean/NormalForms/FinitePipelineLaws.lean` |
| `NF-36` | Observation | `TESTED_RUST_ONLY` | Bounded AI/RAG/MCP pipeline: structured WDNF Level 00 cut, structured OBNF collision, CODA_MUR token conservation and protected-determinant drop/collision/eviction checks, ASRF guard, and observer freshness gate (`AuthorityEffect::None`); token conservation and generalized protected-determinant refusal mechanized. | `src/normal_forms/src/ai/mod.rs`; `fm/lean/NormalForms/FinitePipelineLaws.lean` |
