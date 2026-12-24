# DER-12800. Finite horizon: a reversible step whose report loses its fibre

Milestone 8 (black holes, finite only), sub-derivations 8.1 and 8.5 of
[the milestone plan](../08_spine/milestones/top_ten_milestones.md). No claim is made
about astrophysical black holes, Hawking radiation, Page curves or the information problem.

## §1. Terms

The result holds on these terms and no others:

- a carrier `α` of full states;
- a step `U : α → α` together with an explicitly supplied two-sided inverse (`Reversible`);
- a report `r : α → β`, the part of the state the outside keeps.

A *read-back* of `r` is a map `g : β → α` with `g (r x) = x` for every `x`. In this file a
*horizon* means only a report with no read-back: some report value has a fibre of two or more
states. Two questions are kept separate:

1. Is the full step reversible? (Checked by its supplied inverse.)
2. Can the state be recovered from the report? (A read-back exists.)

## §2. Statement

Checked in `fm/lean/Math/BlackHoles/ReportFibre.lean` (core only, no imports, axioms within propext
and Quot.sound; 18 theorems):

| Theorem | Content |
| --- | --- |
| `readsBack_injective`, `no_readBack_of_merge` | a read-back forces an injective report; two states with one report rule it out |
| `reversible_injective` | a step with a two-sided inverse is injective |
| `readBack_after_step_iff` | for a reversible `U`, `r ∘ U` has a read-back exactly when `r` has one; the read-backs are `U⁻¹ ∘ g` and `U ∘ h` |
| `merge_keeps_mass`, `merge_not_injective`, `mass_keeping_not_injective` | the population map of `[[1,1],[0,0]]` keeps the total of every count vector and merges `(1,0)` and `(0,1)`; so keeping mass does not give injectivity |
| `hadamard_twice`, `hadamard_injective`, `hadamard_no_integer_inverse` | `(a,b) ↦ (a+b, a−b)` on integer pairs is injective and applied twice is doubling, yet no integer linear map undoes it |
| `tangle_tangle`, `outside_after_tangle_no_readBack`, `outside_no_readBack`, `fibres_after_tangle`, `full_report_readBack` | fixture on `(inside, outside)` bits: `(i,o) ↦ (i, o xor i)` is its own inverse; the outside bit after it has no read-back, each value has a fibre of 2; adding the inside bit restores a read-back |

So reversibility of the full state and recovery from a report are different questions: a
reversible step moves report loss along without creating or removing it
(`readBack_after_step_iff`), mass keeping does not give reversibility, and an injective
integer map with `K K = 2 I` needs the coefficients extended by `1/2` before it has an inverse.
That extension is a term this file does not supply.

## §3. Rust

`code/rust/math/information_theory/information/report_fibre.rs` (exact integers, no floats) and
`code/rust/checks/checks_g07/tests/test_report_fibre.rs`:

- every bijection `u` of `0..n` for `n ≤ 5` and every report `r : 0..n → 0..m` for `m ≤ 3`
  (35,722 pairs): read-back of `r ∘ u` exists exactly when read-back of `r` does, the fibre
  sizes agree, and `u⁻¹ ∘ g` is checked to read back `r ∘ u`. The count of reports with a
  read-back equals the falling factorial `m (m−1) ⋯ (m−n+1)`, computed independently;
- every square count matrix of size 2 or 3 with entries `0..=2` (81 and 19,683 matrices):
  mass is kept on the box of count vectors exactly when every column sums to 1 (4 and 27
  matrices), and among those exactly the permutation matrices (2 and 6) are injective;
- every 2 × 2 integer matrix with entries in `−3..=3` and `Kᵀ K = 2 I` (8 matrices): none has
  an integer inverse, each is injective on a box.

`code/rust/checks/checks_g09/tests/test_report_fibre_mutations.rs`: seven statement mutations
of the Lean module fail to compile.

## §4. What is owed

- OWE-10800: fibre sizes kept by a reversible step on any finite carrier, as a Lean statement.
  Lean here carries read-back existence for every carrier and fibre sizes on the 4-state
  fixture only; Rust checks the fibre sizes for `n ≤ 5`.
- The physical reading of "horizon" is not claimed. DER-34 (finite distinction horizons) uses
  the word for a bound on separating words; the two are related only by name here, and no
  Lean module is shared.

## §5. Where it stops

Page curves, Hawking radiation and the black-hole information problem are not touched; they
stay open or imported (plan §8.6). Entropy of the fibre (8.2), the HaPPY min-cut patch (8.3)
and the area spectrum (8.4) are later slices.
