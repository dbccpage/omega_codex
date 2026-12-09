# Rung 4 — Finite Clock and the Two-Layer Assertion (`T-13`, `T-14`, `T-15`)

- **Rung ID:** `ANA-007-R4`
- **Purchases:** `T-13` DURATION-APPEND, `T-14` POLARITY-LAYER, `T-15` UNANCHORED-CHAIN
- **Holds On (Terms):** Rung 3's observers and kernels
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | observers | — (attempt) | a continuous time axis | refused: no metric purchase | duration has no substrate |
| 2 | observers | `T-13` DURATION-APPEND | appended tick counts, hard budget 16; `t₀ − 200` as index arithmetic | a finite clock; "ago" as count arithmetic | the anchor count `t₀` is itself a purchase |
| 3 | clock | `T-14` POLARITY-LAYER | layer-1 records: `A asserts ¬P`, `B refuses the assertion of ¬P` | speech acts as distinct records; refusal ≠ assertion of `P` | polarity carries no support |
| 4 | polarity | — (attempt) | close the support chain for `¬P` from surviving rows | refused: the `C⁰` anchor `f(0)` is absent | the chain stays open |
| 5 | polarity | `T-15` UNANCHORED-CHAIN | the open-chain record for `P = Alive(J, t₀ − 200y)` (claims 222 / 228 / 225) | the gap is explicit and located | no factions yet; the split has no carriers |

## Claim Cards

**ANA-007-C14**
- claim: the clock is additive appended counts with a finite budget: 16 appends succeed, the 17th is refused; `t₀ − 200` is index arithmetic on purchased counts, not a calendar (cf. `WitnessedDifference.Succession.duration_append`).
- buys: `T-13`
- countermodel: a continuous-time purchase — "200 years" becomes a metric fact, the anchor gap closes, and the two-layer split never forms.
- obstructs: calendar-free duration talk; deriving "ago" from entry order (Rung 0's residue).
- witness: Python receipt `R4-C14`.

**ANA-007-C15**
- claim: the polarity layer records `A asserts ¬P` and `B refuses the assertion of ¬P` as distinct acts; refusing ¬P is not asserting `P`.
- buys: `T-14`
- countermodel: a single-layer assertion model (assertion = support+content fused) — B's refusal must then be the assertion of `P`, masking the polarity split.
- obstructs: collapsing refusal into assertion.
- witness: Python receipt `R4-C15`.

**ANA-007-C16**
- claim: the support chain for `¬P` (claims `222_checking_a_chain_of_assertions`, `228_teaching_after_record_loss`, `225_how_many_referents_must_be_shared`) closes only under the countermodel anchor purchase; in the actual world it stays open — the `C⁰` anchor `f(0)` is absent.
- buys: `T-15`
- countermodel: a purchased registry anchor — `chain_close(f0 = registry) = closed`; A and B would then localize their disagreement to the anchor's validity instead of splitting.
- obstructs: closing the chain by re-reporting the surviving rows.
- witness: Python receipt `R4-C16`.

## Discriminating Pair `(x, y)`

- `x` = the item `anchor-claim` as recorded in A's polarity layer; `y` = the same item as recorded in B's polarity layer.
- `R(x) = R(y)` — identical item identifier, identical surviving-row content under the tower and memory of Rungs 2–3.
- `A(x) ≠ A(y)` — `x` carries the act `assert ¬P`; `y` carries the distinct act `refuse (assert ¬P)`.

## Lower-Bound Quadruple

task: close the support chain for `¬P` · comparison class: all re-reports of the surviving chain rows under the lossy memory · cost measure: chain-closing re-reports · bound: **0** (the `C⁰` anchor is absent from every stored row; only a new purchase closes it).
