# Author review of the F3 numerical supplement

Reviewed implementation, published source at the pinned revision, all corpus groups, the executable oracle, and custody links. This is the implementation author's review, not an independent reviewer or GitHub approval.

- The actual published NumPy implementation generated the reference; no Rust-produced output was relabeled as a source oracle. The runtime meets the source Python/NumPy minimums. Capture used -B and asserted the source hash before and after.
- Corrected a source-level difference found by the original implementation comparison: ndarray ** Python float 0.5 selects sqrt, including negative-infinity behavior. Retained the initial failed run.
- Grid creation keeps rounded-step multiplication and both endpoints; direct per-index division has a concrete differing bit pattern. Strict score comparisons retain the first tie, and the first NaN is selected. The published low-defect endpoint case remains alpha=1, score=0.99.
- The software oracle does not call native powers. It validates only its declared exponent models using independent square-root/arithmetic evaluation, within its declared rounding budget. It does not assert proof of arbitrary libm powers, NumPy compatibility on all platforms, real differentiation, or a continuous optimum.
- The source Python accepts more ndarray metadata/types than the one-dimensional float64 Rust API. This difference, warning behavior, platform precision and NaN representation limits are documented. The binary source outputs preserve every original bit even where comparisons allow numeric equivalence.
- The existing 20 Lean theorem declarations and receipt are unchanged. Their analytic assumptions remain in OWE-204. Full import and deletion flags remain false.
- Every comparison suite first accepts the valid table and then rejects its listed malformed alternatives; a failed oracle launch or compilation is not a successful negative control.

Final executed gates and exact outcome are in validation.json. No merge, source deletion, physical execution or independent review is claimed.
