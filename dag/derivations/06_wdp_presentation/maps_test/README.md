# DER-12200: the maps test, first run (Milestone 2)

Milestone 2 of `dag/derivations/08_spine/milestones/top_ten_milestones.md` asks for a
checker that tests, on fixed terms, whether a report `q` with `q(x) = q(y)` forces the same
readout `r`, and for a first real execution. This is that checker and that execution, on
the smallest number family: `Z/n` with reduction maps.

## Fixed before running

| Item | Value |
|---|---|
| Carriers | `0..n`, `1 <= n <= 24` |
| Context | one: the step `x -> x + 1 mod n` |
| Permitted maps | reduction `x -> x mod m`, `1 <= m <= n`; for existence, every carrier map |
| Readouts | `x -> x mod d`, `1 <= d <= n` |
| Terms | `m | n` (the reduction is a map of the family), `d | n` (the readout belongs to `Z/n`), decidable equality of readouts |
| Resource model | table lookups per claim, cap 1,000,000; exhaustion is `unresolved`, never a pass |
| Checker | `code/rust/src/presentation/maps_test.rs`; runner `checks_g07 --bin run_maps_test` |
| Source | `lean4/OmegaCodex/ReadoutDescent.lean` (core only, `propext` only) |

A packet is refused without a negative control, without terms, with a claim not bound to a
Lean declaration, or with an out-of-range table. A descent pass builds `r_bar` on the report
image and re-checks `r = r_bar ∘ q`; a failure returns the refuting pair. Compression claims
check DER-600's squares (surjective, action, observer); existence is exhaustive search.

## Lean (DER-12200)

- `mod_descends_iff`: with `m | n`, `d | n`, readout `mod d` descends along report `mod m`
  iff `d | m`. Refuting pair `(0, m)`.
- `compression_exists_iff`: with the same terms, some compression `(Z/n, step, mod d) ->
  (Z/m, step, mod d)` exists iff `d | m`; otherwise no carrier map at all is one
  (`no_compression`).
- `mod_descends_iff_general`: with no divisibility terms, descent holds iff `d | m` or
  `n <= m`.
- `factor_of_descends`, `compression_of_descends`: with a section as data, descent gives the
  explicit factor `r ∘ s`, and a compression.

## What the run found

Run 001 (`zmod_run_001.json`), the packet as first written: 5,146 claims, 0 disagreements,
259 retained counterexamples on the terms. Off the terms, 917 descents held and 216 of them
had `d` not dividing `m`. All 216 had `m = n`: the report is injective there. That led to
`mod_descends_iff_general`, so the `d | n` term of `mod_descends_iff` was stronger than the
descent needs (`mod_descends_without_dvd_N` keeps the control `n = m = 4, d = 3`).

Run 002 (`zmod_run_002.json`): every descent predicted by the general theorem: 5,673 claims,
1,120 descents hold, 3,780 refuted, 0 disagreements. Existence searched off the terms
(`n <= 12`): 43 compressions found, all the identity at `m = n`; 484 refuted. The general
existence statement is OWE-10201.

`tests/test_maps_test.rs` re-derives every descent by an all-pairs scan, every existence by
offset enumeration, and compares both receipts byte for byte with a fresh run.

## Not claimed

Only this family, these maps and readouts, these bounds. No verdict on the working
hypothesis that the world is nothing but maps. Z[ζ_N], Z[√2], Q and the dyadic tower are
OWE-10200.
