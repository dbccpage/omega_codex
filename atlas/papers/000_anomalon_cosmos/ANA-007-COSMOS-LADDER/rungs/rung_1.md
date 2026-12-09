# Rung 1 — Matched Scope and the Difference Kernel (`T-03`, `T-04`, `T-05`)

- **Rung ID:** `ANA-007-R1`
- **Purchases:** `T-03` SCOPE-MATCH, `T-04` DIFF-KERNEL `(X, D, Z)`, `T-05` IRREFL
- **Holds On (Terms):** Rung 0's atoms and carrier reading
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | atoms + carrier | `T-03` SCOPE-MATCH | scope-tagged items `('J-status', -200)` vs `('J-status', -199)` | comparisons carry an explicit scope; cross-scope splits are recorded | no disagreement predicate yet |
| 2 | scope | — (attempt) | compare with a content-only kernel | refused as silent: the cross-scope pair merges | without the token, splits never register |
| 3 | scope | `T-04` DIFF-KERNEL | `(X, D, Z)` over the purchased item range | disagreement becomes a recordable predicate | `D` must not fire on self |
| 4 | kernel | `T-05` IRREFL | exhaustive check `D(x, x) = false` on `X = [10, 11, 12]` | the zero-sign `Z` is usable | agreement-chaining still tempting |
| 5 | kernel | — (recorded) | the G3 witness on 10/11/12 | non-transitivity of agreement is on file | no tower, no memory, no observers |

## Claim Cards

**ANA-007-C03**
- claim: with a content-only kernel the items `('J-status', -200)` and `('J-status', -199)` merge silently; the scope token splits them.
- buys: `T-03`
- countermodel: the unscoped world — all cross-scope comparisons return "same"; two teams compare different items believing they compare one.
- obstructs: kernel-level disagreement across unmatched scopes.
- witness: Python receipt `R1-C03`.

**ANA-007-C04**
- claim: the kernel `(X, D, Z)` with `D(x, x) = false` on all purchased `x` is a purchase, verified exhaustively on the item range.
- buys: `T-04`, `T-05`
- countermodel: a reflexive `D` — every item disagrees with itself; `Z` cannot mark any row.
- obstructs: deriving the kernel from atoms or from the carrier reading.
- witness: Lean `Cosmos.D_irrefl` (axioms: `propext, Quot.sound`); Python receipt `R1-C04`.

**ANA-007-C05**
- claim: agreement (within one unit) is reflexive and symmetric but not transitive: `near(10,11)`, `near(11,12)`, `¬near(10,12)` — the G3 obstacle (cf. `nearCm 10/11/12 cm`).
- buys: — (recorded on the purchased kernel; no new Term)
- countermodel: an agreement-chaining rule — it concludes `D(10,12) = false` from two chained agreements, contradicting the kernel.
- obstructs: replacing the kernel purchase by chained agreement.
- witness: Lean `Cosmos.g3_not_transitive` (axioms: none); Python receipt `R1-C05`.

## Discriminating Pair `(x, y)`

- `x = ('J-status', -200)`, `y = ('J-status', -199)`.
- `R(x) = R(y)` under the content-only kernel (identical content tag).
- `A(x) ≠ A(y)` once `T-03` is purchased: `x` and `y` are distinct items; disagreement can attach to either and not to their merge.

## Lower-Bound Quadruple

task: conclude non-agreement by chaining agreements · comparison class: reflexive, symmetric agreement relations on 3 points at unit distance · cost measure: transitivity violations · bound: **1** (the chain 10–11–12 violates transitivity exactly once).
