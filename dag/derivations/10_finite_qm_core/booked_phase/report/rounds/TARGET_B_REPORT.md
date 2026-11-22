# TARGET B (Rounds 8–12): certified lower bounds (2026-11-16)

Core Lean 4.33.0, axioms ⊆ {propext, Quot.sound} (`report/lean_output_lowerbound.txt`,
`_invariance.txt`).

## Receipts
| Round | Theorem | Statement |
|---|---|---|
| 8 | `aq_third_difference` | Every AQ phase has third Z4-differences divisible by 4 |
| 9 | `lower_bound`, `cq_third_difference` | A pointwise CQ certificate forces 4 ∣ Δ³Q along directions fixing all booked forms |
| 9+ | `local_aq_bound` (referee repair) | 4 ∣ Δ³Q whenever Q agrees mod 4 with *some* AQ phase on the 8 points of the coset. The obstruction therefore covers every piecewise-AQ booking scheme |
| 10 | `twoCCZ_min` | Q = 2(x0x1x2 + x3x4x5): k = 2 is attained, and no CQ certificate has k ≤ 1 |
| 11 | `booking_invariant`, `twoCCZ_min_invariant` | Booking numbers are preserved by pulling back along an invertible affine change; CCZ indices must be distinct |

## Referees (Round 12, independent)
* Both: sound as stated.
* Both: CQ is **not** every booking scheme. Controlled-S `x0x1` has no CQ certificate for any k, yet
  coordinate booking handles it with k = 1. Both proposed the coset-local repair, now proved as
  `local_aq_bound`. `twoCCZ_min` itself is still stated over CQ only.
* Fable: `cqPhase` ignores support rows, so this concerns the phase on the whole cube and not the
  amplitude. `booking_invariant` is pullback functoriality, and "belongs to the map" was
  over-claimed. k is not a faithful cost: disjoint CCZ amplitudes factorise, so 2t branches suffice
  rather than 2^t (Fable's reasoning, not checked).
* Known: the criterion is strength / slice rank of the cubic's trilinear form. The general k ≥ t for
  t disjoint CCZs would follow from slice-rank additivity for direct sums (Gowers, c. 2021, from
  memory). The certified minimum is new **as a formal artifact only**.
* Verdict split:
  * Astra: GO, for one structural theorem (k ≥ t over all piecewise-AQ schemes).
  * Fable: NO-GO.

  Open obligation: the structural theorem is plausible, but it would re-derive known slice-rank
  results.

**Target B status:** PROVED_LEAN for the receipts. It yields no new mathematics. For Jeremy's goal it
contributes a working tool: a checked obstruction certifying that no presentation in a stated class
does better.

## Next: target C (Rounds 13–17): certified equivalence of Clifford-class presentations
"Sorting presentations by the map they denote": a decision procedure, proved correct in Lean, that
decides whether two AQ presentations (phases plus support rows) denote the same function
x ↦ aterm A x, and so whether two Clifford circuits prepare the same unnormalised output state.
1. Coefficient extraction: an AQ phase on the full cube is determined by O(n²) evaluations. This
   gives a canonical form and `normPhase A = normPhase B ↔ (∀ y, pval A y ≡ pval B y mod 4)`.
2. Support: a canonical description of the affine support via elimination.
3. A combined, polynomial-time decision procedure for `∀ x, aterm A x = aterm B x`.
4. Application to circuits: whether C₁ and C₂ give the same ⟨x|·|0⟩ for all x.
5. Referee pass and verdict.
