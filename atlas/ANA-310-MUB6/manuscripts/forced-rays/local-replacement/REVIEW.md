# Review of the merged MUB derivation

The review concerns Omega Codex revision c4ab577e0b439645a0b7fcb53dab04fa0c7441f6. Its local Fourier and seed-1912 conclusions reproduced. Three substitution tests exposed gaps in the verification tools.

| Substitution | Repair | Verification |
| --- | --- | --- |
| Assign seed 1912’s 1,716 contained bins to the outside while preserving the total of 44,913. | The saved-graph audit binds the bin partitions of all 24 receipts to their graph and floor. The geometry replay separately compares the saved partitions, graph statistics and floor with the regenerated narrow and wide rows. | The forged count failed before clique counting. The original 24 graphs passed with Python and the standalone Rust counter. Width 15 on 1912 retained 1,461 six-cliques. Width 16 retained zero. |
| Change the parent and every child’s chart index from 4 to 99, or move only the final leaf radius by one binary64 ULP. | Both Rust source homes and the raw Python entry point now hash the complete normalized geometry projection derived from the authenticated producer packet. | Both substitutions failed for all three checkers. Reordered valid JSON still produced the named seed, 16 cells and 32 linked side branches. All 14 geometry parity controls passed, as did the historical and current side-bridge replays. |
| Give the ISP appendix builder an unrelated one-page PDF. | The builder checks the recorded SHA-256 of the bytes it actually appends. | The changed builder rejected the blank PDF and preserved its previous output. The default and explicit authentic sources produced identical eight-page editions. |

The geometry checks exercised the two Rust binaries with their pinned direct dependency versions. The 809-leaf interval replay and workspace-wide Cargo suites fall outside these tests.

On the standard Fourier pair, exact arithmetic enumerated all 16 orthogonal six-subsets of the 48 eligible rays and reproduced the minimum eight-ray witness. On the near-Fourier tile, a separate finite check reproduced the 68 labels, 310 candidate cliques, zero compatible pairs, and the obstruction to a single common safe set at that graph’s resolution. [Tile checker](fourier_tile.py)

For seed 1923 the reviewer used the Stage C edge predicate. The five-seed ZIP uses integer bounds from the same midpoints. The received archive passed all its checksums. Both widths were rebuilt against the original whole seed; the stage and integer vertices were matched by their five-coordinate centers. The only differences were edges retained by the integer test, 281 at width 15 and 282 at width 16. [Full row comparison](data/1923-edge-differences.tsv)
