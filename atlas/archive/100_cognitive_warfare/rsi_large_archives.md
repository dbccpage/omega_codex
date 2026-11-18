# RSI and Bell: imported packages and large archives

**AuthorityEffect:** `None`

On 5 November 2026 the RSI and Bell paper packages moved here from
[local_green_global_red_lggr](https://github.com/dbccpage/local_green_global_red_lggr).
The source tree is commit [`90d941c`](https://github.com/dbccpage/local_green_global_red_lggr/tree/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi).

Imported byte for byte (every Git blob id matches the source commit):

- [`papers/`](README.md): Papers 000 to 003, the RSI research records and the Bell release history. They arrived as `papers/012_rsi/` and were moved up one level on 6 November 2026.
- [`papers/rsi_and_bell_packages.md`](rsi_and_bell_packages.md): the original package index. Its three links were updated for the move; nothing else in it changed.
- [`receipts/pr51_research_restoration.json`](../../receipts/pr51_research_restoration.json): the receipt for the restored research records.

Other paths inside these files still describe the source repository layout. They are sealed bytes and have not been rewritten.

## Large archives not copied

Ten Git LFS archives (6.6 GB together) were left in the source repository's history rather than duplicated here.
The paths below are as they were in the source repository. Each link opens the file at the pinned source commit, where GitHub serves the LFS object.
The SHA-256 is the LFS object id, so a downloaded file can be checked with `sha256sum` or `Get-FileHash`.

| Archive | Size (bytes) | SHA-256 |
|---|---:|---|
| [`012_rsi/020_contextual_prediction_and_self_certification/001_contextual_prediction_and_self_certification_2026-10-23.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/001_contextual_prediction_and_self_certification/001_contextual_prediction_and_self_certification_2026-10-23.zip) | 557596467 | `976cdccd121afdbfd1f5554b7734c3a3d36ab886fd0b98ef8c4329f119e7aeb9` |
| [`012_rsi/020_contextual_prediction_and_self_certification/lean4/vendor/dependencies.tar.gz`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/001_contextual_prediction_and_self_certification/lean4/vendor/dependencies.tar.gz) | 559752326 | `9e3aeb94d4d2b0992e6485a3c8ea79c5f2bee49006913c43ff141f2d1b9ec3f5` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.10.0.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.10.0.zip) | 708403425 | `e54f263be8e305e01dc97b1b476414d7767638f0967ad8604105362e5f3b0a45` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.11.0.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.11.0.zip) | 708526677 | `82540e1ac96e36440714f4aa3d21acdb1ec6c4be8039688d3a8b36e82306e1a5` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.12.0.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.12.0.zip) | 708623832 | `41d8805ec943d2f6ad5df5df49effef155aed6c0a88975f921dc691d8e4b06d7` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.13.0.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.13.0.zip) | 708798815 | `c0b9258649b4b4f0e42b0e78c7122ab0020c166764866bbbb7537c28614c9591` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.7.1.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.7.1.zip) | 707759665 | `cab5bc08a19e57df75b61e2f7b97d84c197468d6d238bd6e3f7d4009db8134eb` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.9.0.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/dist/bell_positive_extensions_v0.9.0.zip) | 708334177 | `63944bdf236a72ce57bfbfc36b56a071898b805d1361518b5f1603d817f87fe0` |
| [`012_rsi/040_bell_positive_extensions_and_projection_residuals/lean4/vendor/dependencies.tar.gz`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/003_bell_positive_extensions_and_projection_residuals/lean4/vendor/dependencies.tar.gz) | 703034151 | `4ba752aeb082b6997cf88ea316d7d6603c6b876b6973b01a38b8e363625cc6b3` |
| [`012_rsi/180_research/2026_10_23_contextual_review/historical_release/contextual_prediction_v1_8_2_2026-10-23.zip`](https://github.com/dbccpage/local_green_global_red_lggr/blob/90d941cece517b55caf011a5524570e7507e97e4/papers/012_rsi/research/2026_10_23_contextual_review/historical_release/contextual_prediction_v1_8_2_2026-10-23.zip) | 557546525 | `5766c177f3cb489e2a8d011f29790ee637a5fa321b7d31337765d2fd2ec0906d` |
