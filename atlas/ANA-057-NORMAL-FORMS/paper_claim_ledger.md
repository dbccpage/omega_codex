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
- `TESTED_RUST`: Implemented in existing Rust code under `code/rust/`; consolidation into `src/normal_forms/` is pending.
- `OPEN`: Contract obligation or theorem statement not yet discharged in canonical Lean.
- `SCOPE_FENCE`: Explicit boundary rule constraining interpretation of all rows.

## Ledger Rows

### Scope Fences

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-01` | Scope | `SCOPE_FENCE` | `AuthorityEffect: None` and `certified_implies_authorized: false`. A passing normal-form check, schema certificate, or Lean elaboration does not authorize execution, promotion, or external claims. | `code/rust/core/contracts/normal_forms.rs`; `fm/lean/NormalForms/NormalFormsCore.lean` |
| `NF-02` | Scope | `SCOPE_FENCE` | Strict demarcation (`CATEGORY_CONFUSION` excluded): the 11 classical relational true normal forms (`qualifies_as_true_normal_form: true`: 1NF, 2NF, 3NF, EKNF, BCNF, 4NF, ETNF, RFNF, SKNF, 5NF, 6NF) are kept separate from the 101 extended/operational/cochain/epistemic/physics form contracts (`qualifies_as_true_normal_form: false`). | `docs/normal_forms/000_normal_forms/09-contract-register.md` |

### Regime 1 — Data at Rest (Classical Relational)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-03` | Data at Rest | `MECHANIZED_CANONICAL` | Any non-trivial FD list passing the BCNF superkey checker `is_bcnf_compliant` also passes Zaniolo's 3NF checker `is_3nf_compliant`. | `fm/lean/NormalForms/NormalFormsCore.lean` (`NormalForms.bcnf_implies_3nf`) |
| `NF-04` | Data at Rest | `MECHANIZED_CANONICAL` | If equivalence `eqv1` refines `eqv2`, a distinguished row (and the existence of one) under `eqv1` is preserved under `eqv2`. This states monotonicity of one existence predicate; full chase soundness and completeness stay `OPEN`. | `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4377`) |
| `NF-05` | Data at Rest | `MECHANIZED_CANONICAL` | Semantic 6NF (no proper covering lossless decomposition of at least two parts) holds iff every lossless covering JD is trivial, and for heading size ≥ 2 iff the maximal-proper projection family is not lossless (`OWE-7005`). Uses `Classical.choice` in `trivial_jd_characterization`. | `fm/lean/NormalForms/SnfRetirement/SixNf.lean` |
| `NF-06` | Data at Rest | `MECHANIZED_CANONICAL` | A faithful finite-column countermodel establishes 6NF on `finiteFDModels fds`, whereas singleton (`Subsingleton`) column domains fail 6NF for any `legal` predicate at heading size ≥ 2 (`OWE-7005`). Does not connect to the Rust chase. | `fm/lean/NormalForms/SnfRetirement/SixNfDomains.lean` |
| `NF-07` | Data at Rest | `STAGED_TEMP_LEAN4` | Draft statements of Heath (1971) binary FD lossless join and Fagin (1977) binary MVD lossless join reside in temporary staging; Codd↔Zaniolo 3NF, EKNF, ETNF, 5NF, and DKNF remain `OPEN`. | `lean4/NormalForms.lean` (pending promotion) |

### Regime 2 — Data in Motion (BQNF & Change)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-08` | Data in Motion | `MECHANIZED_CANONICAL` | On oriented arrows with integer weights, `ω = d0 α` leaves zero residual; `d0 α` has zero 3-cycle circulation; nonzero 3-cycle circulation rules out any zero-residual potential; `d1 (d0 α) = 0` on a chained face; and appending a row matches recomputed grouped integer `SUM` independently of `d1 ∘ d0`. | `fm/lean/NormalForms/SnfRetirement/BqnfSlice.lean` |
| `NF-09` | Data in Motion | `MECHANIZED_CANONICAL` | Affine repairs compose additively, preserve `d1t` and 3-cycle circulation; scalar mean 3 fails insertion update agreement across `{1,5}` and `{2,3,4}`; `(SUM, COUNT)` separates those fibers and agrees with insert/update/delete (empty delete refused); balanced defect `(1, -1, 0)` has zero circulation yet is not cancelled by the zero potential. | `fm/lean/NormalForms/SnfRetirement/ExternalBqnf.lean` |
| `NF-10` | Data in Motion | `MECHANIZED_CANONICAL` | BQNF terminal routing maps zero defect to `Preserve` and exact defect to `Repair`; non-invertible extremum deletion routes by cochain presence (`OWE-4368`); scalar `maxL` fails quotient descent on `[10,9]` vs `[10,2]`, separated by `extremum2Cochain` (`OWE-4369`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-11` | Data in Motion | `MECHANIZED_CANONICAL` | Bounded quantile-sketch deletion routing returns `Repair` iff a non-empty sketch stays within scaled tolerance, and `Recompute` when missing, empty, or exceeding tolerance (`OWE-4370`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-12` | Data in Motion | `TESTED_RUST` | Finite directed-multigraph exactness checker returns either a vertex potential verified edge-by-edge or a closed walk with nonzero signed circulation using checked `i64` arithmetic (overflow refuses). Target consolidation: `src/normal_forms/`. | `code/rust/checks/checks_g03/{bqnf_exactness,bqnf_slice}.rs` |
| `NF-13` | Data in Motion | `MECHANIZED_CANONICAL` | 5-way exhaustive routing on `SignPacketMetrics` (`ExactRepair`, `ClosedResidual`, `OpenSignObstruction`, `SplitBrainRefusal`, `ClosureFailure`). | `fm/lean/NormalForms/BqnfSignPacket.lean` |
| `NF-14` | Data in Motion | `OPEN` | General contract obligations `bqnf.boundary_exactness` (section 6.1) and `bqnf.boundary_repair_soundness` (section 6.2) of `nf.change.bqnf` remain open beyond the finite integer slices above. | `docs/normal_forms/000_normal_forms/atlas_claim_ledger.md` |

### Regime 3 — Data in Representation (Canonicalizers & AlephIR)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-15` | Representation | `MECHANIZED_SIBLING_ALEPH` | Restricted-context observational equivalence (`equivL`), complete hitting-profile invariant (`profile`), unique maximal saturated representative (`satL`), and unrestricted observable-region recovery (`A04`–`A07`). Cross-referenced without copying. | `fm/lean/Aleph/NormalForm.lean` |
| `NF-16` | Representation | `STAGED_TEMP_LEAN4` | Draft constructive `Canonicalizer`, `MasterNormalForm`, finite kernel-refinement decoder (`decodeFromFinite_correct`), BQNF update congruence, and certificate/authority separation (`mintAuthority`) reside in temporary staging. | `lean4/AlephIR.lean` (pending promotion) |

### Regime 4 — Data Under Observation (Epistemic, AONF & EQNF)

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-17` | Observation | `MECHANIZED_CANONICAL` | Observer freshness preorder (`ObserverLeq`), scope-firewall precedence (`Refuse`), missing-lag `ConservativeInvalidate`, SLA step routing, observer-relative monotonicity, and asymmetric evaluation (`OWE-4371`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-18` | Observation | `MECHANIZED_CANONICAL` | For any 2×3 integer linear map `M`, shifting an input vector by a perturbation in `ker(M)` leaves the observed output unchanged (`OWE-4376`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-19` | Observation | `MECHANIZED_CANONICAL` | AONF passage contracts (`OWE-7100`..`7103`) over `Aleph.«1.1.0.0.137.PrimitivePassage»` (repair-or-extension disjunction, unlicensed proposal does not execute, licensed funded step resolves, refusal leaves object/halt inert, halt absorbs events) and declared triangle nilpotence (`OWE-7302`). | `fm/lean/NormalForms/SnfRetirement/PassageAndFaceContracts.lean` |

### Regime 5 — Simplicial, Cochain, Switching & Runtime Substrate

| ID | Regime | Status | Statement | Canonical Owner / Reference |
| --- | --- | --- | --- | --- |
| `NF-20` | Substrate | `MECHANIZED_CANONICAL` | Integral cochain gauge normal form and F2 triangle sign normal form satisfy soundness, idempotence, and completeness; an odd-parity triangle cannot be switched all-positive. | `fm/lean/NormalForms/NormalFormLaws.lean` |
| `NF-21` | Substrate | `MECHANIZED_CANONICAL` | General F2 spanning-forest switching normal form (`T1`–`T5`): soundness, idempotence, gauge invariance, completeness, chord bijection, class count identity, and cycle-parity obstruction criterion on finite graphs with loops/parallel edges/multiple components. | `fm/lean/NormalForms/SwitchingNormalForm.lean` |
| `NF-22` | Substrate | `MECHANIZED_CANONICAL` | On the directed 4-cycle `C_4`, `dotProduct4 (d0_cycle4 α0 α1 α2 α3) (harmonic_cycle4 k) = 0` (`OWE-4372`). Does not state or establish a general finite Hodge direct-sum decomposition (stays `OPEN`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-23` | Substrate | `MECHANIZED_CANONICAL` | Single-edge F2 sign-switching elimination (`bssnf_gauge_sign_elimination`, `OWE-4373`) and equal-weight opposite-sign Meron pair cancellation (`micnf_involutive_cancellation`, `OWE-4374`). | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-24` | Substrate | `MECHANIZED_CANONICAL` | ZFNF integer arithmetic step (`dualObj - primalObj = 0 → primalObj = dualObj`) and positive-gap escalation routing (`OWE-4375`). Full LP feasibility/duality optimality stays `OPEN`. | `fm/lean/NormalForms/NormalFormsCore.lean`; `FiniteNormalFormObligations.lean` |
| `NF-25` | Substrate | `TESTED_RUST` | `smplx.nf.contract.v0` envelope deserialization, `AuthorityEffect::None` tagging, and existing Rust normal-forms checker crate (`cochain`, `composition`, `contracts`, `domain`, `ir`). Target consolidation: `src/normal_forms/`. | `code/rust/core/contracts/normal_forms.rs`; `code/rust/checks/normal_forms/` |
| `NF-26` | Substrate | `OPEN` | Remaining declared corpus proof obligations across the 112 distinct contract IDs (60 `proof_obligations` rows logged in `docs/normal_forms/000_normal_forms/atlas_claim_ledger.md` and `dag/derivations/10_snf_retirement/`). | `docs/normal_forms/000_normal_forms/atlas_claim_ledger.md` |
