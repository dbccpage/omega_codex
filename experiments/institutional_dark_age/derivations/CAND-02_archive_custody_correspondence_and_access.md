# CAND-02: Archive Custody, Keyed Correspondence, Protected Issuance Root & Access Denial

**Classification:** Operational Candidate Extension (Three-Way Failure Separation + Root-Pin Integrity)  
**Target Domain:** `CheckedArchive.lean`, `Papers009to014.lean`, `dag/derivations/cw_migration/der_10525*.md`, `OWE-121`  
**Evidence Status:** `[FORMALLY CHECKED]` (Lean `4.33.0` core `archive_three_way_separation` & `protected_root_catches_coherent_store_forgery`, Rust `code/cognitive_warfare` (`institutional_dark_age`), and `repair01_retry.py`)

---

## 1. Exact Objects and Types

- **Public Archive Store:** sequence of keyed entries `ArchiveEntry := { key : Option KeyId, cut : u8, band : Band, expected_digest : u64 }`.
- **Protected Issuance Root (`ArchiveRoot` / `_root`):** read-only root map `pins : KeyId → u64` storing `docket_digest(key, issued_band)` outside mutable archive store mutations.
- **Public Reader View & Failure Dispositions:**
  - `alignedArchive : Band → Band` (cumulative keyed Cut-1 entries readable publicly)
  - `unkeyedArchive : Band → Lane` (missing Cut-1 band payload -> public collapses `M` and `R`)
  - `brokenLinkageView : Band → WorkMark × Lane` (rows present somewhere, key correspondence broken/swapped)
  - Dispositions on port query: `MissingArchiveRow`, `BrokenCorrespondence` (unkeyed or duplicate hit), `Conflict` (self-digest mismatch or `ArchiveRoot` pin mismatch), and `AccessDenied` (barred port at `0` read debit).

---

## 2. Assumptions / Terms

- **T-01 (`CHOSEN`):** Lean `4.33.0` core `{propext, Quot.sound}` and exact integer/hash Rust checks.
- **T-05 (`CHOSEN`):** Separating mutable archive row storage (`ArchiveEntry`) from a separately protected issuance root pin (`ArchiveRoot`). **Crucial explicit boundary:** checking `entry.expected_digest == docket_digest(key, entry.band)` inside mutable store rows alone does **not** catch coherent replacement of `(band, digest)`.
- **T-06 (`FORCED UNDER STATED TERMS`):** Port lookup is keyed by docket `key` and refuses `0`-cost reads when `PortKind = Denied` without inspecting `REF`.
- **OWED outside slice:** Multi-writer archive revocation protocols, non-monotone deletion policies across concurrent clerks, and cryptographic PKI signatures across untrusted networks (`OWE-121` items 2 & 3).

---

## 3. Quantified Statement

1. **Keyed Cumulative Archive Preserves Public Recovery Across Desk Coarsening:**
   Across Cuts `1, 2, 3`, `FiberConstant alignedArchive qA` and `FiberConstant alignedArchive qB` both hold on `{L, M, R}`, falsifying the unqualified claim that internal desk coarsening destroys public archive recoverability (`REJ-05`).
2. **Three-Way Archive Failure Separation:**
   There exist concrete instances distinguishing four operational causes of public/retry failure:
   - *Missing data (`MissingArchiveRow`):* Cut-1 row absent for `key` (or key moved to another docket `"S7/other"` leaving `"S7/d"` unindexed).
   - *Broken correspondence (`BrokenCorrespondence`):* all three bands `(L, M, R)` remain present in the store under stripped/unkeyed (`key = None`) or duplicate keys, yet keyed recovery for `"S7/d"` fails (`¬ HasReportDecoder brokenLinkageView qB`).
   - *Denied access (`AccessDenied`):* archive store and `ArchiveRoot` remain completely intact, yet terminal `PortKind::Denied` returns `AccessDenied` while charging `0` query budget (`credit` stays `1`).
3. **Coherent Store Replacement Requires Separate Protected Issuance Root (`ArchiveRoot`):**
   Let `unpinnedStoreAccepts (b, d) := (d = digest(b))` and `pinnedRootAccepts root (b, d) := (d = digest(b) ∧ d = digest(root))`. Then:
   - `unpinnedStoreAccepts (.M, digest .M) = true` even when true issuance is `.R` (witnessing `AST-08 ADV-07` / `REPAIR-01` coherent forgery);
   - `pinnedRootAccepts .R (.M, digest .M) = false`, and `∀ root row, pinnedRootAccepts root row = true → row.1 = root`.

---

## 4. Proof or Construction

- **Lean `4.33.0` (`Experiment.InstitutionalCorrectionModel`):**
  - `archive_three_way_separation` checks `FiberConstant alignedArchive qA ∧ FiberConstant alignedArchive qB`, `¬ Papers009to014.HasReportDecoder unkeyedArchive qB`, and `¬ Papers009to014.HasReportDecoder brokenLinkageView qB`.
  - `protected_root_catches_coherent_store_forgery` checks both the coherent forgery counterexample `(M, digest M)` against `.R` and soundness `pinnedRootAccepts root row = true → row.1 = root`.
- **Rust (`code/cognitive_warfare` (`institutional_dark_age`)) & Python (`repair01_retry.py`):**
  - `execute_review_with_root` verifies: unpinned check fails on coherent `(band=M, expected_digest=docket_digest(key,M))` (`Append` on true `R`), whereas `Some(&r_root)` rejects it as `ReviewDisposition::Conflict` with unchanged `book`.
  - `test_ast01_288_grid_and_case1_to_case6` and `test_ast08_carried_evidence_retry_and_erased_negative_control` verify missing rows (`MissingArchiveRow`), unkeyed `(L,M,R)` store (`BrokenCorrespondence`), swapped `"S7/other"` store (`MissingArchiveRow`), foreign `PaidEvidence` rejection (`CutKey` mismatch), and `0`-credit `AccessDenied`.
  - `repair01_retry.py` independently verifies identical dispositions (`MissingData`, `BrokenCorrespondence`, `IntegrityConflict`, `AccessDenied` at `0` cost).

---

## 5. Independent Check & Reproduction Command

```powershell
Set-Location c:\Users\a343o\source\repos\omega_codex
lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean
lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean
Set-Location c:\Users\a343o\source\repos\omega_codex\code\cognitive_warfare
$env:CARGO_INCREMENTAL="0"; $env:CARGO_PROFILE_DEV_DEBUG="0"; cargo test --offline --test institutional_dark_age --test institutional_dark_age --test papers_009_011
python experiments/institutional_dark_age/runs/python_replays/repair01_retry.py
```

Observed results: Lean builds (`{propext, Quot.sound}`), Rust `5/5` pass + `coherent_root_forgery_rejected = true`, and `repair01_retry.py` exits `0`.

---

## 6. Failure Boundaries & Negative Controls

- **Unpinned Self-Digest Vulnerability (`REJ-14`):** Without `ArchiveRoot` external to the mutable archive table, store-local hash verification catches incoherent `(M, digest R)` swaps yet accepts coherent `(M, digest M)` replacement. Coherent store forgery without a separate trusted pin is uncatchable from the store row alone.
- **Port Denial Accounting:** In `PortKind::Denied`, credit must stay unspent (`credit: 1 -> 1`); charging `1` credit on terminal refusal would conflate `AccessDenied` with `BudgetExhausted` on a retryable port.

---

## 7. Novelty Audit Against `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`

- **Reuses from `40baab7b`:** `CheckedArchive` append/recall checking and `InstitutionsCore.recoverable_iff_fiber_constant`.
- **Genuine finite delta beyond `40baab7b`:** Separates keyed public archive preservation across internal desk coarsening (`REJ-05`) from a 4-way operational taxonomy (`MissingArchiveRow`, `BrokenCorrespondence`, coherent `Conflict` gated on `ArchiveRoot`, and `0`-credit `AccessDenied`), sharpening `OWE-121`'s trust boundary for archive authenticity.

---

## 8. Workflow vs Mathematical Dependency Note

`AST-08 ADV-07` identified naive store poisoning, `REPAIR-01` proposed `_root` pinning, and our Lean/Rust check caught coherent store replacement under single-row digests. Mathematically, `protected_root_catches_coherent_store_forgery` depends only on `T-01` and `T-05`, independent of call order.
