# BOOKED-PHASE ROUNDS 3–7 (2026-11-16)

Core Lean 4.33.0. Axioms ⊆ {propext, Quot.sound} throughout (`report/lean_output_affinebook.txt`,
`_ccz.txt`, `_supportaware.txt`, `_round6.txt`). No sorry, native_decide, axiom or opaque; Fable
rechecked this independently.

## Receipts
| Round | File | Main theorem | Status |
|---|---|---|---|
| 3 | AffineBook.lean | `bookedEvalCQ_correct`: booking affine forms through support rows gives 2^k AQ branches, exact | PROVED_LEAN |
| 4 | CCZCompiler.lean | `ccz_amplitude` (H, S, CX, CCZ amplitudes = booked evaluation); `ccz_book_count` (k = #CCZ) | PROVED_LEAN |
| 5 | SupportAware.lean | `reduce_correct`: XOR-ing support rows into cubic factors and dropping matched terms preserves the amplitude | PROVED_LEAN |
| 6 | Round6.lean, python/minimal_k.py | e3 on 4 variables: coordinate k = 2, affine k ≤ 1 (`e3_coordinate_k2`, `e3_affine_k1`) | PROVED_LEAN (fixture) |
| 7 | referees/astra_r7_report.md, fable_r7_report.md | verdict | see below |

## Corrections from the Round 7 referees (scope, not soundness)
* `reduce_k` (Fable): `reduce` re-books one form per remaining cubic term with no deduplication, so
  k can go **up**. `sharedCCZ` has k = 1, but `reduce sharedCCZ []` has k = 2. The theorem is
  correct as stated, but it is not a reduction of k in general.
* `ccz_book_count` (Fable): k = #CCZ is an upper-bound certificate only. Two cancelling CCZs still
  give k = 2, and `gateOK` admits `CCZ 0 0 1` (a CZ in disguise) and charges a booked form for it.
* Round 6 (Fable): the e3 witness proves affine k ≤ 1 only, not minimality. e3 on 4 variables is
  GL(4,2)-equivalent to one CCZ, so it is the hidden-CCZ example again. Fable's exhaustive run finds
  k_aff = 1 for every cubic with n ≤ 5. The coordinate/affine gap is unbounded for a trivial reason:
  e3 = σ1σ2 gives k_coord = n−2 and k_aff = 1.
* The Hadamard convention is unnormalised. Physical amplitudes need the factor 2^{-h/2} restored
  (Astra).

## Known-result identification
Both referees, independently and with high confidence, say k_aff is a known invariant.
* Astra: the linear rank of a Boolean polynomial (f = q + Σ_{i≤r} ℓ_i q_i), citing Tsang-Wong-Xie-Zhang
  (FOCS 2013) with moderate confidence in the attribution.
* Fable: the strength (Schmidt rank) of the cubic part modulo quadratics, citing Schmidt,
  Ananyan-Hochster, Green-Tao, Kaufman-Lovett, Haramaty-Shpilka, Cohen-Tal and Hou 1996.
* Quantum-side neighbours: Amy-Mosca, Heyfron-Campbell, Peleg-Shpilka-Volk, Qassim-Pashayan-Gosset.

All citations are from the models' memory and were not looked up.

## Verdict
* Fable: NO-GO. There is no plausibly new theorem, and the value is the verified compiler.
* Astra: GO only narrowly, for verified synthesis (a support-aware, complete affine-booking
  compiler), and NO-GO for a new invariant.

These do not conflict on the key point: **this target yields no new mathematics.** The open obligation
from their disagreement is whether the verified synthesis is worth continuing as engineering.

**Target A (a new classification via booked phases) is closed as REFUTED-for-novelty.** The checked
artifacts stand.

## Next target (B): certified lower bounds that sort presentations
For a phase *map*, the question is which properties are invariant across presentations, and when a
presentation is provably optimal. Planned receipts:
1. A third Z4-difference of every AQ phase vanishes (a general Lean theorem).
2. Hence a certificate-independent lower bound: no CQ certificate with k booked forms exists if Δ³
   is nonzero on the kernel of every k forms. Task, comparison class and cost measure are stated.
3. A first certified minimum: two disjoint CCZs need k = 2 against all affine bookings.
4. Invariance of the minimum under invertible affine change, i.e. it is a property of the map.
5. Fixes to `reduce` (deduplication) and `gateOK` (distinct CCZ indices), then a referee pass.
