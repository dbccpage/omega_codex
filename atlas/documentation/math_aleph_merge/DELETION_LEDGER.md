# Deletion ledger — tranche 1 (execute at landing, before merge)

Base main `51e744d816eeb9d7d52ec96d4246f60d023d2ab7`. Each old path below is
replaced by a byte-identical staged copy at the new path (SHA-256 verified in
CENSUS_AND_RECEIPT.md). Delete only after verifying the branch blob at the old
path still equals the listed base blob SHA; abort that row if it differs.

| # | Old path (delete) | Base blob SHA | New path |
|---|---|---|---|
| 1 | `fm/lean/Math/OmegaCodex/Bridge.lean` | 69e9569233e16568cbdb59bad6d9d02ff386f9ee | `fm/lean/Aleph/OmegaCodex/Bridge.lean` |
| 2 | `fm/lean/Math/OmegaCodex/Presentation.lean` | 5590256f9ee19ea77be62c686c5ccf1d92acd1f4 | `fm/lean/Aleph/OmegaCodex/Presentation.lean` |
| 3 | `fm/lean/Math/OmegaCodex/ReadoutDescent.lean` | facff9e7acd2a156bd0dbd0a418e939317d27f3f | `fm/lean/Aleph/OmegaCodex/ReadoutDescent.lean` |
| 4 | `fm/lean/Math/OmegaCodex/Recovery.lean` | 61817e30344affd8d71e8eaf0b56c27cede3aa36 | `fm/lean/Aleph/OmegaCodex/Recovery.lean` |
| 5 | `fm/lean/Math/RiemannHypothesis.lean` | d61564428c03040e5d0161bc03721333dabdea19 | `fm/lean/Math/RiemannHypothesis/RiemannHypothesis.lean` |
| 6 | `fm/lean/Math/RiemannZetaAbelContinuation.lean` | 76fb9d783f9a0f06b8b2d28cea8247291b1010ce | `fm/lean/Math/RiemannHypothesis/RiemannZetaAbelContinuation.lean` |
| 7 | `fm/lean/Math/QuasiRiemannHypothesis.lean` | 844505df7a7eaeb726f6b11e17fa7c0798597611 | `fm/lean/Math/RiemannHypothesis/QuasiRiemannHypothesis.lean` |

After rows 1–4, `fm/lean/Math/OmegaCodex/` is empty and the directory goes away.
No other deletions in this tranche. In particular `fm/lean/Math/LGGR/LggrVII.lean`
is NOT deleted here: it is byte-identical to
`atlas/ANA-096-LGGR-VII/lean4/LggrVII.lean` and its retirement is part of the
LGGR consolidation decision (see CENSUS_AND_RECEIPT.md).
