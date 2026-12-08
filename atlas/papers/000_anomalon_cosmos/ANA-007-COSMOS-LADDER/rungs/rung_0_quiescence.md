# Rung 0 — Quiescence: the Raw Frame and Its Underdetermination (`ANA-000-PREGEN` floor)

- **Level ID:** `ANA-007-R0`
- **Status:** `WITNESSED` (53 finite witnesses across the ladder; this rung contributes `R0-W1`..`R0-W7`)
- **Depends On:** None (zero demand, zero assertions; the host bookkeeping itself is declared below)
- **Holds On (Terms):** `T-01` frame license `receive`, `T-02` host type theory, `T-03` carrier floor, `T-04` total readout `report` + `UniqueFibers`, `T-05` external semantic license `OWE-05` (`OPEN`), `T-06` entry-order residue
- **Witness:** [code/cosmos_ladder_witness.py](../code/cosmos_ladder_witness.py), function `rung0()`; receipts `R0-W1`..`R0-W7` in [code/receipts.json](../code/receipts.json)
- **AuthorityEffect:** None.

---

## 1. Core Question

Before any counting, grammar, observer, clock, or body exists: what does the raw two-byte frame `<>` (`[0x3C, 0x3E]`) supply, what must the parties supply, and what can be derived — with nothing smuggled? This rung is the floor of the whole ladder: every container used later (space, linear time, sets, truth tables, strings, people, calendars, history, consensus, bodies) is absent here and must be purchased at a rung that can afford it.

## 2. Five-Step Transition (entering Rung 0)

| Transition Field | Specification |
| --- | --- |
| **(1) Old report** | None. There is no previous report; the ladder begins at zero demand and zero assertions. |
| **(2) Failed demand** | Demand that the raw frame alone yield an occurrence with two comparable, oriented ends (a `beginningBill` model). |
| **(3) Counterexample exposing failure** | `R0-W2` (`genesis_underivable`): the 1-point floor has exactly one endofunction (the identity), so the frame supplies zero internal transitions. `R0-W4` (`bytes_underdetermine_occurrence`): the only relations on a 1-point floor are empty and diagonal — no irreflexive inhabited relation exists. `R0-W3` (`inscription_underdetermines_floor`): the 1-point and 2-point floors return the identical frame receipt, so no classifier reading frames alone can separate them. |
| **(4) Proposed change (`Terms`)** | Purchase `T-01` exact byte recognition (`receive`), `T-02` the host type theory doing the bookkeeping, `T-03` a supplied carrier floor, `T-04` a total readout with `UniqueFibers`; record `T-05` (`OWE-05`, the external semantic license passing raw bytes to an inhabited occurrence) as explicitly `OPEN`, and `T-06` (entry-order residue: external supply order is not yet an internal clock). |
| **(5) Argument that the change works** | Under those `Terms` the two offers of the running pair separate (`R0-W7`), while every refusal is constructive: five malformed frames return `none` (`R0-W1`), and the internal trace of any supply sequence is order-blind (`R0-W6`), so no clock has been smuggled in. |

## 3. Claim Cards

### `ANA007-R0-01` Exact frame recognition vs. malformed bytes

- **Statement** `receive frame = "mark"` iff `frame = [0x3C, 0x3E]`; every other byte list — `[0x3C, 0x3F]` (`"<?"`), `[]`, `[0x3C, 0x3E, 0x00]`, `[0x3E, 0x3C]`, `[0x3C]` — returns `none`.
- **Holds On (Terms)** `T-01` frame license; `T-02` host type theory. No carrier, occurrence, or transition is supplied at this stage.
- **Extends / Discharges** Mirrors `ANA000-GND-01` (`receive_exact`, `malformed_bytes_refused`) at the Python exact-arithmetic layer; feeds the running pair.
- **Counterexamples / Excluded Scope** `receive` inspects bytes only; acceptance carries zero carrier endpoints and zero transitions.
- **Witness / Receipt Pointer** `rung0()` receipts `R0-W1`; [code/cosmos_ladder_witness.py](../code/cosmos_ladder_witness.py).

countermodel: Supplying `frame = [0x3C, 0x3F]` fails `receive` while `[0x3C, 0x3E]` returns the mark receipt on both a Bool floor and a Unit floor.
obstructs: Reading `receive frame = "mark"` as an occurrence witness, carrier separation, or transition rule.

### `ANA007-R0-02` The inscription underdetermines the floor

- **Statement** Both a 1-point floor (Unit) and a 2-point floor (Bool) extend the same frame observable; any classifier whose input is the frame receipt alone assigns both floors the same verdict. The 1-point floor admits no irreflexive inhabited relation (its only relations are empty and diagonal); the 2-point floor admits three.
- **Holds On (Terms)** `T-02` host type theory; `T-03` carrier floor (as a supplied, not derived, structure); `T-04` total readout + `UniqueFibers`.
- **Extends / Discharges** Mirrors `ANA000-GND-02` (`inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`).
- **Counterexamples / Excluded Scope** No lower bound over arbitrary encodings is claimed without fixing the interface `R = receive`.
- **Witness / Receipt Pointer** `rung0()` receipts `R0-W2`, `R0-W3`, `R0-W4`.

countermodel: `x = ("<>", Bool, id)` and `y = ("<>", Unit, const false)` share `R(x) = R(y) = "mark"` while `A(x) = true` (Bool floor admits an irreflexive inhabited relation) and `A(y) = false`.
obstructs: Any decoder or verifier that decides the carrier floor, occurrence, or `beginningBill` solely from `receive(frame)`.

### `ANA007-R0-03` `OWE-05` external license stays open; entry order is not a clock

- **Statement** No internal construction passes from the raw bytes to an inhabited occurrence: the external semantic license (`T-05`, `OWE-05`) remains `OPEN`. External supply order leaves no internal trace: the sequences `(s1, s2)` and `(s2, s1)` produce identical internal receipts, so the ladder at this rung has no duration structure and none may be read into it.
- **Holds On (Terms)** `T-05` (`OPEN`), `T-06` residue acknowledgment; all of `T-01`..`T-04`.
- **Extends / Discharges** Records the standing obligation inherited from `ANA-000-PREGEN`; blocks every later rung from treating supply order as elapsed time.
- **Counterexamples / Excluded Scope** The residue acknowledged here is the external order itself; no claim is made about what an external supplier could do with it.
- **Witness / Receipt Pointer** `rung0()` receipts `R0-W5`, `R0-W6`.

countermodel: An outside viewer sees `(s1, s2)` precede `(s2, s1)` in time; the internal record shows both as the same mark receipt, so no internal quantity distinguishes the orders.
obstructs: Deriving a clock, a calendar, or "200 years ago" from supply order at this rung.

## 4. Running Pair `(x, y)` at Rung 0

`x = ("<>", Bool, id)` vs `y = ("<>", Unit, const false)`: shared old report `R(x) = R(y) = "mark"` (`receive [0x3C, 0x3E]`); required split `A(x) = true` (the Bool floor supports a licensed two-point oriented occurrence once `T-04` is on the table) vs `A(y) = false` (the Unit floor admits no irreflexive inhabited relation). Witness `R0-W7`. This pair is transported rung by rung in [COSMOS_LADDER.md](../COSMOS_LADDER.md) §3.

## 5. Four-Layer Separation (this rung)

| Layer | Content here |
| --- | --- |
| (1) Formal distinction | `receive`, carrier floors as plain finite sets, relations as pair sets. |
| (2) Structural obstruction | Enumerated censuses: 1 endofunction on 1 point, 16 relations on 2 points, 2 floors sharing one receipt. |
| (3) Operational specification | `receive` with explicit refusal verdicts; the `OPEN` status of `OWE-05`. |
| (4) Performed witnessing | Executed asserts in `rung0()` emitting `R0-W1`..`R0-W7` with `authority_effect: None`. |

Lower-bound quadruple (representative): task = derive an internal transition from the raw frame; allowed reports = endofunction censuses on the declared floors; comparison class = all endofunctions on the 1-point floor; cost measure = number of non-identity transitions derivable; result = 0 (`R0-W2`).
