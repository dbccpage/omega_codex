# Exact local witness replay

From `experiments/mub_derivations/code`, run the dependency-free checker.

```sh
rustc --edition=2021 -O -C overflow-checks=yes src/local_witness.rs -o /tmp/mub-local-witness
/tmp/mub-local-witness
```

The checker proves the strict real-part threshold for the five-seed hitting box
and the feasible denominator threshold for both projected collars. It reconstructs
the refined 64-direction masks by outward integer cosine bounds, intersects them
with the cosine-sum enclosures, enumerates orthogonal six-cliques, and checks the
two displayed products and all 36 one-product refutations per tile. It also
checks the one-bit selector and the stronger lower bound with free shared-label
rejection. The disjoint-pair replays exhaust 97 and 213 states. It counts the
deposited masks separately. The whole-ball and projected ray covers have their own
receipts.

The text inputs project the witness fields at revision
`375396f99ad9747978c1863a9ff5450151a46ef3`. Each gives the tile name, label count, six
lower/upper phase pairs per label (units of 1/512 turn), four length-prefixed region
sides, two length-prefixed lists of refutation cliques, and the original
possible-unbiased edge list, followed by the number of disjoint-pair constraints
and their ordered pairs of six-label lists. The reflected tile uses the left leaf of the reflected
fixture. The near-Fourier tile uses the only leaf of the Fourier fixture. The
fixture SHA-256 values are `83f64f57ee0efd4088e00d29e1b5637630997937516da3c102cfbeb1459edccf`
and `4c8d47b37b6ad0d7d7008753889aa461268e52bc783cc721d275f0d9288d8074`, respectively.
[Reflected fixture](../../lean4/MUB/dita_torus_lean_slice.json) · [Fourier fixture](../tests/fixtures/dita_fourier_tile.json) · [Regions](../../manuscript/forced-rays/local-replacement/region-pairs/regions.json) · [Rust receipt](../tests/fixtures/local-witness/receipt.json)
