# ANA-200 Rust

One crate, `omega_general_relativity`. Library and programs live in `src/`, tests in `tests/`, inputs in `fixtures/`.

| Module | Contents |
|---|---|
| `regge_exact`, `exact_regge` | Exact 4D Regge geometry over big rationals |
| `alpha_from_topology` | The archived alpha expression with exact bounds on pi |
| `null_cone` | Native calculations for the review of arXiv:2611.34924v1 (Apache-2.0) |
| `ship_claims` | Two Ships claims A-01 to A-29, OP-3.5, OP-06 to OP-10, S6 |
| `two_ships_videos` | Twin films and the joined Bell table (TS-V) |
| `two_ships` | Two gravitating clocks and the linearized Regge backend (TS-C) |

Run from this folder:

```sh
cargo test
cargo run --bin regge_4d -- --output fixtures/regge_4d_receipt.json
cargo run --bin null_cone_replay
cargo run --bin null_cone_replay -- gram fixtures/gram_example.json
cargo run --bin null_cone -- fixtures/native_cone.json
cargo run --bin characteristic_cut -- 0.2 64 96
cargo run --bin boundary_gluing -- fixtures/boundary_gluing.json
cargo run --bin alpha_from_topology
```

`regge_4d` writes the receipt that the Python package reads. `null_cone_replay` prints its 41 checks as JSON and exits nonzero if one fails.

`boundary_gluing` compares the state Gram matrix with the Hilbert–Schmidt Gram matrix of two fillings, for equation (5.71) of the reviewed paper. A real scalar in its input is a quoted integer or fraction, and a complex scalar is a pair of those strings. It exits 0 when the two forms agree, 1 when they differ and 2 on invalid input. The bundled input differs. Set the last state entry of each filling to `"0"` to make them agree.
