# Rung 2 — Finite Report Tower and Lossy Memory (`T-06`, `T-07`)

- **Rung ID:** `ANA-007-R2`
- **Purchases:** `T-06` REPORT-TOWER-MSS-N, `T-07` LOSSY-MEM-NO-XOR
- **Holds On (Terms):** Rung 1's kernel `(X, D, Z)` with Irrefl
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | kernel | — (attempt) | a report that quotes itself | refused: no grammar yet | unbounded self-report |
| 2 | kernel | `T-06` REPORT-TOWER-MSS-N | height-4 tower; level-`n` quotes only levels `< n` | a finite tower the grammar checks | the tower holds only what its rows hold |
| 3 | tower | — (attempt) | perfect memory of all rows | refused: memory substrate not yet purchased | history is not derivable from the tower |
| 4 | tower | `T-07` LOSSY-MEM-NO-XOR | three lossy channels (drop / flip / truncate), parity included in the lossiness | a memory that stores less than happened | recovery below the earliest surviving row |
| 5 | memory | — (recorded) | the XOR-recovery census | recovery is not injective: 3 originals per observation | observers do not exist yet |

## Claim Cards

**ANA-007-C06**
- claim: the grammar MSS-N admits level-`n` reports quoting only strictly lower levels; the self-report `rep4(rep4(...))` and the level-2 quote of `rep3` are refused.
- buys: `T-06`
- countermodel: an uncapped tower with self-quotation — the tower asserts its own conclusions and no base case exists.
- obstructs: tower self-validation; infinite descent replaced by grammar.
- witness: Python receipt `R2-C06`.

**ANA-007-C07**
- claim: the three memory channels (drop / flip / truncate) each alter the stored body; memory is purchased lossy, with the parity channel inside the lossiness.
- buys: `T-07`
- countermodel: a clean-channel purchase — history becomes derivable and Rung 4's open chain collapses.
- obstructs: treating memory as faithful-by-default.
- witness: Python receipt `R2-C07`.

**ANA-007-C08**
- claim: XOR recovery fails: the stored observation `(body, parity)` is consistent with 3 distinct originals; the naive XOR reconstruction returns the wrong byte because the parity channel is itself lossy (cf. `disturb_no_xor_recovery`).
- buys: — (recorded on `T-07`)
- countermodel: purchase a clean parity channel — then the single dropped byte is uniquely determined and recovery closes.
- obstructs: parity-based restoration of what the lossy memory dropped.
- witness: Python receipt `R2-C08` (candidates constructed and counted in the script).

## Discriminating Pair `(x, y)`

- `x` = the true original message; `y` = an alternative original constructed by the census.
- `R(x) = R(y) = (body, parity)` — the observation the lossy memory actually stores.
- `A(x) ≠ A(y)` — `x` is the message whose lineage the tower asserts; `y` is not assertable (its drop position is not the recorded one).

## Lower-Bound Quadruple

task: recover the dropped byte from the stored observation · comparison class: all recovery functions over the three lossy channels · cost measure: injectivity of recovery (distinct originals per observation) · bound: **0 injective maps** — 3 distinct originals share one observation.
