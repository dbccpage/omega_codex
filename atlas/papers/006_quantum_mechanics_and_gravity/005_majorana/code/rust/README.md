# Majorana Rust copies

**AuthorityEffect:** None.

The finite readout witnesses that used to live only in the workspace crate are byte copies in `src/`. The package `majorana_paper_witnesses` is not a workspace member. Edit [engine_majorana](../../../../../../code/rust/sciences/physics/quantum_physics/majorana/Cargo.toml), then refresh these files.

| Paper file | Estate source | SHA-256 |
| --- | --- | --- |
| [src/gf2_terminalizer.rs](src/gf2_terminalizer.rs) | `majorana/gf2_terminalizer.rs` | `1A1AEB7161C355C539B468BBFB2E2642B9D6BE1D6EC3F913190895A0F9A35273` |
| [src/complexes.rs](src/complexes.rs) | `majorana/complexes.rs` | `BE7AA07AE2472B40B3A2FF8E78ABEDF430EEA2A81F17F65E3E6CB78255CED41B` |
| [src/harmonic.rs](src/harmonic.rs) | `majorana/harmonic.rs` | `9F16135EBF0859ADB7541BF36AD389A5956EA478838E65BC63DEE92D1BBC9F46` |
| [src/lp_dual.rs](src/lp_dual.rs) | `majorana/lp_dual.rs` | `D938D2DA582C6914D835694E44CC280A191B79F36BDE7D37A729E91FCF6C9AEE` |
| [src/majorana_fock_algebra.rs](src/majorana_fock_algebra.rs) | `majorana/majorana_fock_algebra.rs` | `92E45FC853CD51508CDBF19038B59BAD7C4C1FA8F2AAF742A6CD93A19CA07800` |
| [src/repair_limit.rs](src/repair_limit.rs) | `majorana/repair_limit.rs` | `2198789D09E9772FC18436598AA03A16A3C8E091883FDFCDA1B72784EB947B0E` |
| [src/tetron.rs](src/tetron.rs) | `majorana/tetron.rs` | `BB29F3ABADC10D9A12F6C1A22281CBEF6A60C29856D9ECBB824F830C5F54AE3F` |

`gf2_terminalizer.rs`, `complexes.rs`, and `harmonic.rs` are the import closure of `lp_dual.rs`, `repair_limit.rs`, and `tetron.rs`. `complexes.rs` names `engine_homology` and `harmonic.rs` calls `engine_functional`. The tetron scaling test reads [src/fixtures/tetron_lattice_scaling.json](src/fixtures/tetron_lattice_scaling.json), SHA-256 `7A565BE0A73B25D8B1BA3B4D17E5F8FD9555594EE58FEF4AA5BD9B6F05BF8581`. `majorana_fock_algebra.rs` is the Kitaev-ring Pfaffian census. The integer replay [readout_replay.rs](readout_replay.rs) stays separate: `rustc readout_replay.rs`. It does not link this package.

From this directory in a checkout of the repository, run the locked test suite. The manifest resolves shared Rust dependencies through the repository’s `code/rust` tree. The offline command assumes the locked registry dependencies are cached.

```powershell
cargo test --offline --locked --manifest-path Cargo.toml --lib
```

The estate suite, from the repository root, remains:

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_majorana
```
