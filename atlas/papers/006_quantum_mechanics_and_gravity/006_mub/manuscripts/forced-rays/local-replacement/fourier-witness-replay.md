# Fourier–Diţă witness replay

The two checks use the same 36,636,590-byte input. Its file SHA-256 is `347f32a19ac6ce42a2d84ddecaeffd188107950f5688798d843594c139757a25`. The manifest SHA-256 reported by `verify-dita` is `b4dbd55e87473bbd9f5ae895a1e7aa59a664edae84513afc24482248ae4b8086`. [Committed input](../../../implementation/lean4/dita_torus_global_cover.json)

## Geometry and label soundness

Run from a checkout of `87b22190d8c76e4d424b35944ad2b67f39e5597f`. On this run every build input in the standalone crate was compared against its blob ID at that commit. Rust `1.100.0 (0ef1bc386 2026-11-09)` and Cargo `1.100.0 (3acc79c0c 2026-11-05)` were used with the locked dependencies and four Rayon workers.

```sh
input=atlas/papers/006_quantum_mechanics_and_gravity/006_mub/lean4/MUB/dita_torus_global_cover.json
printf '%s  %s\n' 347f32a19ac6ce42a2d84ddecaeffd188107950f5688798d843594c139757a25 "$input" | sha256sum -c -
cargo build --release --locked --offline --manifest-path code/rust/math/mub_n6_cover/Cargo.toml
RAYON_NUM_THREADS=4 MUB_PROGRESS=1 code/rust/math/mub_n6_cover/target/release/mub_n6_cover \
  verify-dita "$input" --eps-num 3 --eps-den 2000
```

```text
[progress] verified quartet leaves 725/725
verify-dita global OK (598490 ms): eps_cert=3/2000, leaf_count=809, exterior=84, quartet=725, min_margin=15/549755813888, sha256=b4dbd55e87473bbd9f5ae895a1e7aa59a664edae84513afc24482248ae4b8086
elapsed=599.978 s user=2217.361 s sys=1.551 s
```

This run closed every active five-dimensional ray-to-label traversal. The deposited generator counts total 5,432,393,940 ray leaves. The verifier's traversal uses its own subdivision and does not print the same counter. The stored minimum margin belongs to the partition and ray exclusions.

## Cross-overlap gap and returned indices

Use the edition that contains `verify-dita-witness`. This check recomputes the parameter partition and clique exclusions, then bounds the overlap on each omitted edge including the diagonal. It reads the same authenticated label boxes used by `verify-dita`.

```sh
RAYON_NUM_THREADS=4 cargo run --release --locked --offline \
  --manifest-path code/rust/math/mub/n6_cover/Cargo.toml -- verify-dita-witness "$input"
```

```text
verify-dita-witness labels OK (31411 ms): active=725, exterior=84, label_pairs=3007008, omitted_unbiased=1495225, min_gap=68142414119905/2594073385365405696, input_sha256=347f32a19ac6ce42a2d84ddecaeffd188107950f5688798d843594c139757a25
```

The indexed-witness test used the deposited near-Fourier tile and two distinct ordered candidate cliques. It found an absent cross edge and rejected out-of-range and repeated intra-basis labels.

Given rational parameters in the fundamental triangle, `active_tile_for` selects a closed active tile. A caller with actual ordered completing bases supplies one containing label per ray from this tile, then `cross_indices` checks both candidate cliques and returns the two zero-based cross indices. The mathematical proof also covers real parameters, including split boundaries. [Witness and transport](fourier-witness.md)
