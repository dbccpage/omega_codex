# MUB mathematics in Rust

Use the existing Cargo package `omega_mub` and its `mub_invariant_systems` binary. Its public library mounts the mathematics in this directory. It also exposes the existing cyclotomic, Gram-certificate, interval-cover and dimension-ten routines. New MUB mathematics belongs here. Existing callers can continue to import the package and its historical module paths. [Library](../../sciences/physics/quantum_physics/mub/lib.rs) · [CLI](../../sciences/physics/quantum_physics/mub/bin/mub_invariant_systems.rs) · [Earlier replay protocol](../../sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md)

| Module | Input and result |
| --- | --- |
| [Agreement margin](agreement.rs) | Takes a rational lower bound for agreement, a reported tolerance and an additive per-entry error. It returns the signed gap between that lower bound and the ceiling allowed by all 18 readings. A positive gap excludes the proposed tolerance. |
| [Quaternionic quartet](quaternionic_quartet.rs) | Reconstructs Erlwein’s four bases over the exact twelfth cyclotomic field. It checks every entry of the four within-basis Gram matrices and all six cross-basis norm matrices. |
| [Two circulants](two_circulant.rs) | Builds the six-symbol Laurent exponent of each column of the signed two-circulant matrix and its transpose. For both balanced charges and every choice of three positive rows it checks each coefficient is zero. |
| [Sixth-root cube fibers](cube_fibers.rs) | Checks both power sums and both cube-fiber sums exactly in the twelfth cyclotomic field for every multiset of six sixth roots. |
| [Center locus](center_locus.rs) | Specializes Erlwein's center witness at primes 1009 and 1033. It checks a 132-by-1,048 jet of rank 132, kernel dimension 916, 36 rays, cubic rank 36 and quartic rank 90. Dropping a clock class, dropping a ray, or altering one coordinate is rejected. |
| [Frame potential](frame_potential.rs) | Evaluates the identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix. The order-2 potential is 45, the ideal value is 36, and the defect is 9. The total lies above the Welch bound 192/7. A repeated Fourier basis, an altered identity entry, and a nonexistence reading are rejected. |

Run these commands from the repository root with the Rust workspace cache available.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- agreement-margin 6671528671451/39062500000000 1/40 1/1000
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- two-circulant
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- quaternionic-quartet
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- cube-fibers
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- center-locus
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- frame-potential
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib -- agreement::tests two_circulant::tests quaternionic_quartet::tests cube_fibers::tests center_locus::tests frame_potential::tests
```

The first command returns `gap = 8023514353/117187500000000` and `excluded_on_supplied_floor`. At zero gap the verdict is `inconclusive`. The second returns 80 verified identities, evaluated symbolically in six independent variables. The quartet command returns 144 within-basis and 216 between-basis entries with squared column lengths 1, 24, 24 and 24. The cube-fiber command checks 462 histograms and returns exactly three. Its negative control has vanishing first moment and second moment six. The center-locus command returns kernel dimension 916 when the jet rank is 132. The frame-potential command returns total 45, ideal 36, defect 9, and Welch bound 192/7, and it leaves the nonexistence flag false. The focused tests also change the lower-right sign, try an even multiplier, replace a quaternionic axis, drop a center clock class, alter one witness coordinate, repeat a Fourier basis, and alter one identity entry.

The [paper](../../../../experiments/noah_invariant_systems_mub/paper.md) explains the mathematics. The [job-by-job implementation plan](../../../../experiments/noah_invariant_systems_mub/paper_change_log.md) tracks which December calculations still use the author's verifier. For the optional Lean library run `lake build MUB` from the repository root. [Formal source and migration index](../../../../fm/lean/mub/README.md)
