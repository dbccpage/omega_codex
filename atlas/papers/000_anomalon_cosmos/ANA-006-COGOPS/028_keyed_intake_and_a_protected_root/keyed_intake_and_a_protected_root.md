# Keyed intake, reader access, and a protected root

Whether the answers remain recoverable depends on the reader interface. An accessible, correctly aligned cumulative Cut-1 intake record retains both question answers across internal desk coarsening. The finite model separates four failures that can leave raw bands somewhere in the store: a missing row, broken key correspondence, lookup denied without spending credit, and conflict with a root supplied independently of the mutable row.

On the injective fixture digests 11, 22, and 33, with protected reference band $b_0$, pinned acceptance implies that the row band equals $b_0$. A self-consistent unpinned replacement can pass a store-local digest check. The protected root rejects that replacement as `Conflict`.

The four failures are:

1. `MissingArchiveRow`: the Cut-1 entry is absent for the key, or stored only under another key.
2. `BrokenCorrespondence`: the raw bands $\{L, M, R\}$ are in the store, while docket keys are stripped, duplicated, or mismatched.
3. `AccessDenied`: the archive row and root are valid, and `PortKind::Denied` bars the terminal lookup without spending credit.
4. `Conflict`: store-local equality `digest = docket_digest(key, band)` accepts a coherent replacement, and the externally protected pin does not.

This manuscript states no bound. Simultaneous archive faults and their precedence have no general theorem here. Digest injectivity is for the stated fixture, not for every digest function. This is not computational unforgeability and not an authentication protocol. Multiple writers, deletion, reindexing, and external key management remain open.

The names T-05 and T-06 in the assumption ledger are a broader honest-work bundle and a fixed review procedure. This manuscript uses only the independent-root and readable-row pair required by IDA-A01 through IDA-A03.

[Institutional Darkening, §6](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-A01 through IDA-A03](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [Institutional machine](../../../../../experiments/007_institutional_darkening/lean4/InstitutionalCorrectionModel.lean)

## Supporting material

[Custody and access derivation](CAND-02_archive_custody_correspondence_and_access.md).
