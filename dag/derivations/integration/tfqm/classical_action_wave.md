# TFQM classical-action wave import

Source revision `f80d98a507de34edfb3e77527ffd59ffc73ae73b`.
The [TFQM Atlas rows](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/atlas/atlas.md#L2423-L2427)
identify TFQ-2622 through TFQ-2626. The [Rust engine record](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md)
is TFQ-2652.

| TFQM record | Codex evidence |
| --- | --- |
| TFQ-2623 and TFQ-2624 | The general-ring single-branch residual identities and amplitude criteria remain linked to their TFQM sources. DER-11514 independently proves corresponding identities for differential algebras over Gaussian rationals, with an arbitrary finite number of spatial derivations. |
| TFQ-2625 | DER-11514 carries the formal Gaussian-at-rest counterexample. The imported Rust replay checks nonzero residual witnesses in its declared Laurent presentations. |
| TFQ-2626 | DER-15101 registers the one-spatial-derivation residual sum identity and the exactness criterion for a finite sum of branches. The Rust replay includes a case in which two nonzero branch residuals cancel. |
| TFQ-2652 | The imported Rust engine replays 12 recorded symbolic cases and compares its emitted rows with the original fixture. |

## Lean terms and result

[`ClassicalActionWave`](../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean) uses a
commutative ring with supplied time and spatial derivations and the same
doubled one-dimensional residual operator as TFQM. The residual is additive.
A finite sum has zero residual exactly when the sum of its individual
residuals is zero. The Rust cancellation witness realizes this case in a
declared Laurent presentation. The checked scope is algebraic identities and
exact finite examples.

The upstream module compiles on 4.33.0, but its `grind` proofs use
`Classical.choice`. This slice replaces those tactics with direct additive
proofs for the four TFQ-2626 statements, preserving their terms. The
single-branch identities, which also use `grind` upstream, are outside this
Lean port. DER-11514 carries the independent Gaussian-rational development.

The input Lean Git blob is `631f575bd8ab71ebe74f14577fce6c1ef52b3f1e`.
The [Lean receipt](evidence/classical_action_wave_verification.json) records the
checked Omega source and theorem dependencies. All four theorems replayed
under Lean 4.33.0 with dependencies limited to `propext` and `Quot.sound`.

## Rust custody and consumers

The [crate](../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/Cargo.toml)
keeps the TFQM layout so the original tests resolve their relative fixture
paths. Its four Rust implementation files and four test files are verbatim
Git blobs. The manifest uses the existing Omega numeric dependencies.
TFQM's governance hook and score sidecars remain in the source repository.

| Preserved fixture | TFQM Git blob |
| --- | --- |
| [Historical reference output](../../evidence/least_action/classical_action_wave_engine/python_reference.json) | `08deb19da8679665074c763e0811f2b8fb50c8b5` |
| [Rust rows](../../evidence/least_action/classical_action_wave_engine/rust_rows.jsonl) | `64329962d45ce5e3256d87f250af48702bbac550` |
| [Mutation receipt](../../evidence/least_action/classical_action_wave_engine/mutation_receipt.json) | `2d5d8d0e73e8616b40f4a8bcd9e428b767ff846a` |

The TFQM least-action harness refers to the package and fixtures.
`VarietyFisher.lean` imports `ClassicalActionWave` in TFQM. A search of the
Anomalon Rust and Lean trees at `a2d11a64453d27c19afc604aa11b6cd1c3484f9c`
found no direct references by these package or module names. DER-11514
keeps its own Lean proof, Rust checks and receipt.

## Replay

```powershell
$env:TFQM_WRITE_EVIDENCE = $null
cargo test --offline --locked --release --manifest-path code/rust/Cargo.toml -p tfqm_classical_action_wave -- --include-ignored
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module ClassicalActionWave --verify-receipt
```

With the write variable unset, the ignored tests compare the saved rows and
mutation results in read-only mode. The JSON reference is an archived
fixture and the replay runs entirely in Rust.

The locked release replay passed all 97 tests. It matched all 12 archived
reference cases and the emitted rows. The retained case-data mutation
battery killed all 22 non-equivalent mutants. Both equivalent controls survived.
