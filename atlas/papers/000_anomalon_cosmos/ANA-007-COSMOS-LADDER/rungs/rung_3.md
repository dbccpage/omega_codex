# Rung 3 — Ten Observers, Kernel Inclusion, the 3-Symbol Failure, LGGR, DER-52 (`T-08`..`T-12`)

- **Rung ID:** `ANA-007-R3`
- **Purchases:** `T-08` OBSERVER-SET-10, `T-09` KERNEL-INCLUSION, `T-10` THREE-SYMBOL-FAILURE, `T-11` LGGR-DE, `T-12` DER-52-H1
- **Holds On (Terms):** Rung 2's tower and lossy memory
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | tower + memory | — (attempt) | derive reporters from reports | refused: reports need reporters (circular) | no observers exist |
| 2 | tower + memory | `T-08` OBSERVER-SET-10 | ten observer carriers `O1..O10` over a shared state space `S` | kernel talk has carriers | `S` itself is a purchased container — the 080 critique is recorded on the row |
| 3 | observers | `T-09` KERNEL-INCLUSION | `ker(Q_A) ⊆ ker(Q_B)` with strict witness | the translation criterion between kernels | the converse inclusion fails |
| 4 | observers | `T-10` THREE-SYMBOL-FAILURE | pigeonhole over all `3^10` maps | no 3-symbol common invariant separates 10 reports | merging reports is the only route to a small `S` |
| 5 | observers | `T-11`, `T-12` | LGGR ledger `Δ_E = −1`; `DER-52` triangle cocycle | local-green/global-red bookkeeping; a disagreement class no re-report cancels | no duration, no speech acts, no factions |

## Claim Cards

**ANA-007-C09**
- claim: the observer set and the shared state space `S` are purchases; nothing above Rung 2 derives carriers that report.
- buys: `T-08`
- countermodel: zero observers — kernel talk with nothing to attach to; and observers-as-derivatives-of-reports — circular, since reports need reporters (the 080 critique: `S` is a purchased container).
- obstructs: treating the observer set as given by the tower.
- witness: Python receipt `R3-C09`.

**ANA-007-C10**
- claim: `ker(Q_A) ⊆ ker(Q_B)` is the translation criterion; the converse fails on the witness pair `(i1, i2) ∈ ker(Q_B) \ ker(Q_A)`.
- buys: `T-09`
- countermodel: the reversed claim (`ker(Q_B) ⊆ ker(Q_A)`) — refuted by the same witness pair.
- obstructs: free translation between kernels in both directions.
- witness: Python receipt `R3-C10`.

**ANA-007-C11**
- claim: no classification of the 10 distinct observer reports into 3 symbols is collision-free: 0 of `3^10` maps separate all reports.
- buys: `T-10`
- countermodel: a degenerate team whose observers emit ≤ 3 distinct reports — then a 3-element `S` exists; the failure is contingent on report diversity, not a law.
- obstructs: a 3-element common invariant over diverse reports.
- witness: Lean `Cosmos.pigeon10into3` (axioms: `propext, Quot.sound`); Python receipt `R3-C11` (exhaustive over all 59049 maps).

**ANA-007-C12**
- claim: with local evaluations `(1, 1, 1)` and global evaluation `0`, the LGGR ledger reads `Δ_E = E_G − Πᵢ Eᵢ = −1`: local green, global red.
- buys: `T-11`
- countermodel: `Δ_E = 0` everywhere (free local composition) — then local greens would compose and this row would never fire.
- obstructs: reading local check-passing as global check-passing.
- witness: Python receipt `R3-C12`.

**ANA-007-C13**
- claim: the disagreement pattern `(1, 1, 1)` on the observer triangle is a Z/2 1-cocycle that is no coboundary — `H¹ ≠ 0` (DER-52); no local re-report cancels it.
- buys: `T-12`
- countermodel: the same three observers arranged as a tree — every 1-cocycle on a tree is a coboundary; the pattern cancels locally.
- obstructs: local re-reporting as a cure for the triangle's disagreement class.
- witness: Python receipt `R3-C13` (0 of 8 vertex labelings reproduce the edge pattern).

## Discriminating Pair `(x, y)`

- `x = i2`, `y = i3` (two items).
- `R(x) = R(y)` under `Q_B`'s kernel — `Q_B` merges them.
- `A(x) ≠ A(y)` under `Q_A`'s kernel — `Q_A` splits them; with `T-09` the split is recordable exactly because the inclusion direction is known.

## Lower-Bound Quadruple

task: classify 10 distinct reports into 3 symbols without collision · comparison class: all `3^10` classification maps · cost measure: collision pairs per map · bound: **0 collision-free maps** (pigeonhole; minimum collision count is 1 pair per map, witnessed by `f n = n mod 3`).
