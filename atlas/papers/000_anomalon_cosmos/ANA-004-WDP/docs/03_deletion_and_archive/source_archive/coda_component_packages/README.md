# CODA source estate and the integrated WDP mathematics

The shared mathematics of these component papers is now organized in
[WDP Appendix P](../../../../witnessed_difference_programme.md)
and its [mathematical decomposition](../../../01_substantiated/coda_mathematical_decomposition.md).
That is the integrated reading route: six reusable constructions connect
the component results, with explicit assumptions and implementation limits.

| Retained component source | WDP construction |
| --- | --- |
| [Stack](coda/coda.md) | Witnessed cut, explicit admissions and layer interfaces. |
| [FOC](../../../../../ANA-108-CODA-FOC/coda_foc.md) | Repair quotient, dual certificates and closure modulo a second repair space. |
| [MUR](../../../../../ANA-106-CODA-MUR/coda_mur.md) | Quotient transport, square pasting, collisions and loss. |
| [CS](cs/coda_cs.md) | Realized-image factorization and refinement. |
| [CS_Q](../../../../../ANA-103-CODA-CS-Q/coda_cs_q_bridge.md) | Approximate decoder bounds and their separation premises. |
| [Q](q/coda_q.md) | Uniform completion and common-target enclosures. |
| [A](a/coda_a.md) | Residual projection and a chosen quotient splitting. |
| [OR](../../../../../ANA-105-CODA-OR/coda_or.md) | Compatible overlap gluing and support conditions. |
| [FDA](../../../../../ANA-107-CODA-FDA/coda_fda.md) | Terminal paths, guards and conditional standing soundness. |
| [GTLA](../../../../../ANA-109-CODA-GTLA/coda_gtla_monograph.md) | Comparison spans, trace erasure, prices and terminal variants. |

The component manuscripts, proof files, computational companions and release
artifacts remain retained sources. Their publication records and older
verification receipts keep their original scopes. This consolidation does
not declare a new deposit or a fresh build of every component proof estate.

The [finite Python application](../../../../code/coda_application/README.md) and native
`omega_coda` implement selected finite contracts. Native `omega_q` is a
compatibility re-export of `omega_coda::q`; `omega_wdp` retains source-specific
adapters and observation assembly. The WDP decomposition records their
differences, including the Rust pipeline's refusal of unverified grants.
No Rust crate decomposition is performed. The component directories here are now partial historical overlays, not standalone release packages.

The [current source errata](../../source_errata_20261008.md) qualify claims retained in these historical manuscripts.

## Byte-identical retirement and historical custody

The comparison baseline is commit `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. Exactly 478 duplicate files were retired from the ten component directories; 96 files remain (including historical checksum controls). The live owners are ANA-100 through ANA-109. Deleted paths and original bytes are retrievable at the [pinned baseline](https://github.com/dbccpage/omega_codex/tree/a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831/atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/coda_component_packages). The retained MANIFEST.sha256 and SHA256SUMS files are historical controls, not manifests of the partial overlay; they are not refreshed or asserted to validate this checkout. The historical custody recovery JSON remains unchanged, including its original target paths. Its paths are historical identifiers, not new live paths. Historical release and axiom-census tools require the original complete packages and are not evidence of a fresh replay here. Do not run release refresh against these partial directories.

Run `python atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/coda_component_packages/tools/check_retired_duplicates.py` from the repository root to verify the deleted blobs against their pinned owners and the preserved historical controls. The verifier reads committed Git trees, not mutable working-copy files.
