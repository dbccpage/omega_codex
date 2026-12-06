# MUB mathematics in Rust

The `omega_mub_math` library owns the exact kernels below. The `omega_mub` physics crate re-exports their modules at the existing paths and provides the `mub_invariant_systems` command, cyclotomic checks, interval covers and dimension-ten replays. [Math library](lib.rs) · [Physics library](../../sciences/physics/quantum_physics/mub/lib.rs) · [CLI](../../sciences/physics/quantum_physics/mub/bin/mub_invariant_systems.rs) · [Earlier replay protocol](../../sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md)

| Module | Input and result |
| --- | --- |
| [Agreement margin](agreement.rs) | Takes a rational lower bound for agreement, a reported tolerance and an additive per-entry error. It returns the signed gap between that lower bound and the ceiling allowed by all 18 readings. A positive gap excludes the proposed tolerance. |
| [Quaternionic quartet](quaternionic_quartet.rs) | Reconstructs Erlwein’s four bases over the exact twelfth cyclotomic field. It checks every entry of the four within-basis Gram matrices and all six cross-basis norm matrices. |
| [Two circulants](two_circulant.rs) | Builds the six-symbol Laurent exponent of each column of the signed two-circulant matrix and its transpose. For both balanced charges and every choice of three positive rows it checks each coefficient is zero. |
| [Sixth-root cube fibers](cube_fibers.rs) | Checks both power sums and both cube-fiber sums exactly in the twelfth cyclotomic field for every multiset of six sixth roots. |
| [Center locus](center_locus.rs) | Specializes Erlwein's center witness at primes 1009 and 1033. It checks a 132-by-1,048 jet of rank 132, kernel dimension 916, 36 rays, cubic rank 36 and quartic rank 90. Dropping a clock class, dropping a ray, or altering one coordinate is rejected. |
| [Frame potential](frame_potential.rs) | Evaluates the identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix. The order-2 potential is 45, the ideal value is 36, and the defect is 9. The total lies above the Welch bound 192/7. A repeated Fourier basis, an altered identity entry, and a nonexistence reading are rejected. |
| [Isolated wall](isolated_wall.rs) and [published row margins](published_ratios.rs) | For the named complex triple, reconstructs the pure witness and mixed-state control, checks the polynomial identity and PSD certificate, then compares all 370 row margins exactly. The large matrix comes from Erlwein’s v1.3 deposit. |
| [Isolated equality locus](isolated_locus.rs) | Verifies the 72-ray orbit and Macaulay ranks 1,104, 734 and 1,470 using the certified wall matrix at primes 241 and 1201. |
| [Center Gram](t1_center_gram.rs) | Checks the exact value and first derivatives on 36 projective rays, jet rank 132, six positive Gram blocks and the correction inside the 916-dimensional jet kernel. |
| [Family extrema](family_bounds.rs) | Replays the boundary, maximum and minimum archives, including the hydrated LFS object, the chart partition, strict exterior bounds and endpoint joins. |
| [Quaternionic obstruction certificates](quaternionic_obstructions/mod.rs) | Replays the fixed pair, 384 isolated boxes, 816 candidate edges, circle graph and phase checks. On the four equal-sign components of `v = iu` it checks five contiguous closed Cayley intervals spanning `[-1/200000, 1/200000]`. |

Run these commands from the repository root with the Rust workspace cache available.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- agreement-margin 6671528671451/39062500000000 1/40 1/1000
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- two-circulant
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- quaternionic-quartet
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- cube-fibers
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- center-locus
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- frame-potential
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub_math --lib
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib canonical_frame_potential_matches_the_math_library
```

The first command returns `gap = 8023514353/117187500000000` and `excluded_on_supplied_floor`. At zero gap the verdict is `inconclusive`. The second returns 80 verified identities, evaluated symbolically in six independent variables. The quartet command returns 144 within-basis and 216 between-basis entries with squared column lengths 1, 24, 24 and 24. The cube-fiber command checks 462 histograms and returns exactly three. Its negative control has vanishing first moment and second moment six. The center-locus command returns kernel dimension 916 when the jet rank is 132. The frame-potential command returns total 45, ideal 36, defect 9, and Welch bound 192/7, and it leaves the nonexistence flag false. The focused tests also change the lower-right sign, try an even multiplier, replace a quaternionic axis, drop a center clock class, alter one witness coordinate, repeat a Fourier basis, and alter one identity entry.

The [paper](../../../../experiments/mub_derivations/paper.md) explains the mathematics. The [job-by-job implementation plan](../../../../experiments/mub_derivations/paper_change_log.md) tracks which December calculations still use the author's verifier. For the optional Lean library run `lake build MUB` from the repository root. [Formal source and migration index](../../../../fm/lean/Math/MUB/README.md)


## Replaying the deposited certificates

The Rust modules adapt Noah Erlwein’s verification software and proof data. The December package identifies his software under Apache-2.0 and his explanatory text under CC BY 4.0. The fixed-pair and v1.3 inputs carry their published notices. [December attribution and licenses](../../../../experiments/mub_derivations/kits/one-equator-three-axes/LICENSE.md) · [v1.3 deposit](https://doi.org/10.5281/zenodo.24637309)

From the repository root, hydrate `kits/family-minimum.zip` and run the optimized crate tests. For the additional wall test, set `MUB_V13_ZIP` to the downloaded `mub6-wall-artifacts-v1.3.zip` and `MUB_V1_EVIDENCE` to the extracted `public-export/evidence` directory inside its `baseline/mub6-wall-artifacts-v1.zip`. The test checks the published input digests. The Lean comparison generates and checks 36 exact rational equalities against the four component certificates.

```sh
git lfs pull --include='**/kits/family-minimum.zip'
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub_math -- --test-threads=1
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub_math --test published_deposit -- --ignored
lake build MUB
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub_math --test interval_lean -- --ignored
```

The directory also contains the independent exact cover verifier. Its library and
CLI use the `n6_*.rs` files and the manifest in [n6_cover](n6_cover/Cargo.toml).
Run its tests with `cargo test --locked --manifest-path code/rust/Cargo.toml -p mub_n6_cover`.
For a self-contained Cargo distribution of the cover verifier, use the
[standalone package](../../../../experiments/mub_derivations/code/rust/mub_n6_cover).
