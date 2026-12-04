# Exact local witness replay

From this directory, run the dependency-free checker.

```sh
rustc --edition=2021 -O -C overflow-checks=yes main.rs -o /tmp/mub-local-witness
/tmp/mub-local-witness
```

The checker proves the strict real-part threshold for the five-seed hitting box
and the feasible denominator threshold for both projected collars. It reconstructs
the refined 64-direction masks by outward integer cosine bounds, intersects them
with the cosine-sum enclosures, enumerates orthogonal six-cliques, and checks the
two displayed products and all 36 one-product refutations per tile. It counts the
deposited masks separately. The whole-ball and projected ray covers have their own
receipts.

The text inputs project the witness fields at revision
`375396f99ad9747978c1863a9ff5450151a46ef3`. Each gives the tile name, label count, six
lower/upper phase pairs per label (units of 1/512 turn), four length-prefixed region
sides, two length-prefixed lists of refutation cliques, and the original
possible-unbiased edge list. The reflected tile uses the left leaf of the reflected
fixture. The near-Fourier tile uses the only leaf of the Fourier fixture. The
fixture SHA-256 values are `83f64f57ee0efd4088e00d29e1b5637630997937516da3c102cfbeb1459edccf`
and `4c8d47b37b6ad0d7d7008753889aa461268e52bc783cc721d275f0d9288d8074`, respectively.
[Reflected fixture](../../../lean4/MUB/dita_torus_lean_slice.json) · [Fourier fixture](../mub_n6_cover/tests/fixtures/dita_fourier_tile.json) · [Regions](../../../manuscript/forced-rays/local-replacement/region-pairs/regions.json)
