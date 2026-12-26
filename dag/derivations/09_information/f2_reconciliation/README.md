# LGGR I F2: current remote correspondence

At main `e544387c25cf564fef1b05a44a2f4941bca15b88`, PR #165 supplies the canonical local-calculus development: DER-9125 is `LocalCalculus` (44 theorems) and DER-9126 is `ActivationScore` (15). The [record](evidence/remote_reconciliation.json) binds all 46 changed remote blobs, six raw source files, the source manifest, and fresh replay logs. Both receipts and all five enabled F2 Rust/Lean tests passed, including ten rejected mutants, 48 comparison rows and sixteen rejected tables. This is review by the implementation author; no independent review is asserted.

The product derivative and necessary strict-interior maximum condition are present. The archived integer definitions and proofs remain an algebraic baseline, with names and formatting adapted in the active module. The original archive is unchanged. Reuse these existing remote proofs for subsequent work.

The literal real-valued specialization remains missing. The admitted field has a decidable linear order; a real model and derivative compatibility must be constructed or their exact additional assumptions exposed. The original Python helper fixture (C=0.8, D=0.2, Cprime=0.5 and Dprime=0.5) and its strict tolerance behavior also lack a bound Rust port in the canonical development. Finite differences and algebraic checks do not close the real-host gap.

## Preserved alternative branches

PR #167 is draft because its DER-9125 and evidence paths collide with the canonical remote import. Its tested calculus and Unpointed integration are preserved at `a48036df15ec7a52f4e973450305e30f0f8d9656` on `codex/lggr-f2-ordered-field-calculus`. The separate activation implementation is preserved at `79ee79b056903d6a3ab08639c0ca713ff6c6aad3` on `codex/lggr-volume-i-f2-activation`. No files or branches are deleted.

Those alternatives include minimum, relative-derivative and arbitrary-polynomial extensions and additional generated comparison tables. They are not part of this canonical import, and the generated tables are not published-paper fixtures. This record keeps their locations and scope explicit; it does not relabel them as canonical DER-9125 or DER-9126 evidence.

The paper remains intact. Complete F2 import and LGGR deletion eligibility both remain false.
