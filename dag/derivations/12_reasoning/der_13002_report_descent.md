# DER-13002, DER-13003 · Report descent, its memory cost, and additive transport

Milestone 10.3 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainders: OWE-11002 (the check as an engine gate) and OWE-11003 (reading a tally
as elapsed time). Test civ companion: [DER-10604](../test_civ/der_10604_identity_across_presentations.md).

## The question

Three occurrences P1, P2, P3. The separation report of P3 equals that of P1: the ships are
back together. At the reunion the comparison of the people differs: the astronaut reports
forty years, she screams. "The arrangement has returned, so we are back where we were" is
an inference that carries a readout across equal reports. It has force only if the readout
descends through what was kept.

## What is stated

| Piece | Where |
|---|---|
| Lean, 16 theorems, no imports | `fm/lean/ReportDescent.lean` |
| Lean, 16 theorems, no imports | `fm/lean/Math/Probability/WalkHolonomy.lean` |
| Rust kernel (descent check, memory, exactness; checked `i128`, carrier and shape refusals) | `code/rust/math/information_theory/information/report_descent.rs` |
| Rust tests (fixtures, 7,381 tables, source census) | `code/rust/checks/checks_g03/tests/test_report_descent.rs` |

**Descent (DER-13002).** For `q : Fin n → K` and `a : Fin n → Int`,
`a = ā ∘ q` for some `ā` iff `q x = q y → a x = a y` (`descends_iff_fibre_constant`). On a
finite carrier the factor is found by search, so no section is supplied as a term (compare
DER-12200, where it is). On the reunion report the separations descend and the comparison
of the people does not.

**Memory.** An actor keeping `m : Fin n → Fin k` beside the report answers exactly when the
readout descends through `(q, m)` (`answers_iff_joint_descent`). Inside one fibre `j`
different readouts need `j ≤ k` states (`fibre_memory_bound`, pigeonhole). Readouts in
`[-B, B]` need at most `2B + 1` states per report, so `N (2B + 1)` joint states
(`bounded_memory_suffices`); with walks of length `L` over links with `|w| ≤ M`,
`B = L M` (`tally_length_bound`). No `k`-state memory answers `k + 1` repeats of a loop
with nonzero drift (`unbounded_repeat`). For an institution: what it must record to answer
a question without surprise is set by the joint image of report and readout.

**Transport (DER-13003).** On a finite graph with one common integer tally, exact
(`w = dφ`) iff every closed walk tallies zero iff equal tallies on walks with common ends
(`exact_iff_closed_zero`, `closed_zero_iff_path_indep`; the converse direction uses a root
that reaches every place). Transport `z ↦ z + W(γ)` composes and a formal reverse undoes it;
a formal reverse subtracts a record and is not a return journey.

## Corrections the source made, kept as theorems

- Exactness on the chain P1 → P2 → P3 does not forbid a discrepancy at a repeated report:
  the potential `0, 1, 2` is exact and differs at P1 and P3 (`chain_exact_not_descending`).
  What is missing is that the potential descend through the report.
- Exactness of each participant's tally separately does not forbid unequal reunion tallies
  (40 and 1 on one link compare to 39, `separate_exact_unequal`). One common tally is needed.
- With a direct aggregated passage P1 → P3 of tally 40 beside the chain, the scream witness
  is `40 − 2 = 38` and the tally is not exact (`reunion_scream`, `reunion_not_exact`).

## Not claimed

That a tally counts years; the sign of a twin comparison from signal counts alone (min, mean
and max rules disagree, a product rule is a chosen term); any gravitational rate law; that
losing a distinction is contextuality. These are OWE-11003. Source: GPT-6 Astra Pro,
"finite reunion" (2026-11-18), unverified, Lean statements only; everything here is
re-derived.
