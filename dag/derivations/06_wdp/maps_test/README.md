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
| Source | `fm/lean/Math/OmegaCodex/ReadoutDescent.lean` (core only, `propext` only) |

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

Run 001 (`evidence/zmod_run_001.json`), the packet as first written: 5,146 claims, 0 disagreements,
259 retained counterexamples on the terms. Off the terms, 917 descents held and 216 of them
had `d` not dividing `m`. All 216 had `m = n`: the report is injective there. That led to
`mod_descends_iff_general`, so the `d | n` term of `mod_descends_iff` was stronger than the
descent needs (`mod_descends_without_dvd_N` keeps the control `n = m = 4, d = 3`).

Run 002 (`evidence/zmod_run_002.json`): every descent predicted by the general theorem: 5,673 claims,
1,120 descents hold, 3,780 refuted, 0 disagreements. Existence searched off the terms
(`n <= 12`): 43 compressions found, all the identity at `m = n`; 484 refuted. The general
existence statement is DER-12202, which discharges OWE-10201.

`tests/test_maps_test.rs` re-derives every descent by an all-pairs scan, every existence by
offset enumeration, and compares both receipts byte for byte with a fresh run.

## Not claimed

Only this family, these maps and readouts, these bounds. No verdict on the working
hypothesis that the world is nothing but maps. Z[ζ_N], Z[√2], Q and the dyadic tower are
OWE-10200.

# DER-12201: a readout that descends to Z[ζ_p] and not to F_l (run 003)

Second slice, from OWE-10200: PR #293's `finite_field_breaks_the_histogram_converse` as a
descent question.

| Item | Value |
|---|---|
| Carriers | count vectors on `p` phases, entries `0..=k`: `(p, k)` = (3, 4), (5, 3), (7, 2) |
| Readout | `Flat`: every count equals the first |
| Maps | `nf c = (c_j - c_{p-1})_j`, the normal form in `Z[x]/(1 + x + ... + x^(p-1))`; `ev_z mod l` for every prime `l < 50` and `z` in `2..l` |
| Terms | root relation `Φ_p(z) ≡ 0 mod l` where the reduction `x -> z` is used |
| Source | `fm/lean/OmegaCodex/HistogramDescent.lean` (core only, 10 theorems) |

## Lean (DER-12201)

- `flat_descends_nf`: `Flat` descends along the characteristic-zero report.
- `ev_factors_iff_root`: the report modulo `l` factors through `nf` on every histogram iff
  `l | Φ_p(z)`; the converse direction (`root_of_factors`) came from run 003, where every
  factorization without the root relation failed.
- `reduction_loses_the_fibre`: `11 | Φ_5(3) = 121`, `Flat` descends along `nf`, and the
  pair `(0,0,0,2,3)`, `0` has equal `F_11` reports and different `Flat` readouts.

## What run 003 found

`evidence/histogram_run_003.json`: 933 claims, 0 disagreements. `ev mod l` factors through `nf` in all
36 cases with the root relation and in none of the 858 without. With the root relation,
`Flat` failed to descend along `ev mod l` in 28 of 36 cases, each with a retained pair. The 8
where it held are `p = 3` with `l` in 19, 31, 37, 43: there counts up to 4 are too small
to collide, which says nothing beyond that bound.

Not claimed: Galois maps, `Z[√2]`, `Q` and the dyadic tower (still OWE-10200), any statement
for all `l`, or a verdict on the working hypothesis.

# DER-12202: a compression exists with no divisibility terms (run 004)

OWE-10201 asked for the existence statement with no divisibility terms. Run 002 had found a
compression off those terms only for the identity at `m = n`.

## Lean

- `dvd_of_compression`: `N` steps return every point of `Z/N` to itself, so a compression onto
  `Z/m` forces `m | N`.
- `compression_exists_iff_general`: for `0 < N` and `0 < m`, some compression
  `(Z/N, step, mod d) -> (Z/m, step, mod d)` exists iff `m | N` and (`d | m` or `m = N`).
- `fixture_six_four_none`: `Z/6` onto `Z/4` has no compression for any readout, since `4` does
  not divide `6`.
- `fixture_four_four_three`: `Z/4` onto `Z/4` with readout `mod 3` has the identity, although
  `3` does not divide `4`.

Source: `fm/lean/Math/OmegaCodex/ReadoutDescent.lean` (core only, `propext` only). The module receipt
now counts 20 theorems.

## What run 004 found

`evidence/zmod_run_004.json`: 4,900 claims, 0 disagreements, for `n <= 24` with existence searched at
`n <= 12`. 216 compressions where `m = n` and `d` does not divide `m`, each the identity;
3,704 refuted where `m` does not divide `n`; 777 refuted where `m` divides `n`, `m < n` and
`d` does not divide `m`; 203 where `m | n` and `d | m`.

`tests/test_maps_test.rs` compares that receipt with a fresh run. Thirteen statement mutations
of the module fail to compile, four of them on these statements. Finite runs are evidence for
the cases run only. Other number families stay OWE-10200.
