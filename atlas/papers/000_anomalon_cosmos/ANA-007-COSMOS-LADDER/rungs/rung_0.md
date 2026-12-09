# Rung 0 — Byte Atoms and the Purchased Carrier (`T-01`, `T-02`; OWE-05 stays OPEN)

- **Rung ID:** `ANA-007-R0`
- **Purchases:** `T-01` BYTE-ATOMS, `T-02` CARRIER-READING
- **Holds On (Terms):** the channel yields byte atoms and nothing else
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | nothing | `T-01` BYTE-ATOMS | `receive(b"<>") == [0x3C, 0x3E]` | Two distinct atoms on the wire | No carrier, no comparison, no time |
| 2 | atoms | — (attempt) | read the stream as a Bool carrier | refused: two readings fit | the carrier is not in the bytes |
| 3 | atoms | `T-02` CARRIER-READING | a purchased reading convention over `<>` | a Bool carrier with a recorded provenance: *purchased, not derived* | `OWE-05` (semantic license from raw bytes to a licensed occurrence) stays **OPEN** |
| 4 | carrier | — | `observe` both readings | identical observations, opposite carriers | no byte-level test can recover the choice |
| 5 | both readings | — | Lean `carrier_underspecified` | the underspecification is shown in Lean, not argued | space, time, sets, truth-values, people, calendars, bodies: none exist |

## Claim Cards

**ANA-007-C01**
- claim: `receive(b"<>")` yields exactly the two distinct atoms `[0x3C, 0x3E]`.
- buys: `T-01`
- countermodel: a channel over the alphabet `{0x20}` yields a single atom; no two distinct atoms, no carrier, no ladder.
- obstructs: any derivation of distinct comparison targets from a one-atom channel.
- witness: Python receipt `R0-C01`.

**ANA-007-C02**
- claim: the same stream carries two internally consistent readings with opposite carriers; the carrier is a purchase, and the semantic license `OWE-05` (raw bytes → licensed occurrence) stays OPEN.
- buys: `T-02`
- countermodel: `Cosmos.carrier_underspecified` — readings `r₁, r₂` with `observe r₁ = observe r₂` and `r₁.carrier ≠ r₂.carrier`; no byte-level observer separates them.
- obstructs: reading the carrier off the atoms; closing `OWE-05` by inspection.
- witness: Lean `carrier_underspecified` (axioms: none); Python receipt `R0-C02`.

## Discriminating Pair `(x, y)`

- `x = (stream = [0x3C, 0x3E], carrier = true)`, `y = (stream = [0x3C, 0x3E], carrier = false)`.
- `R(x) = R(y) = [0x3C, 0x3E]` — byte-identical under every observation the channel offers.
- `A(x) ≠ A(y)` — the purchased reading convention assigns `x` the `true` carrier and `y` the `false` carrier.

## Lower-Bound Quadruple

task: separate two carrier readings from the stream alone · comparison class: all byte-level observers of the stream · cost measure: number of distinguishing observations · bound: **0** (no such observer exists; see `carrier_underspecified`).
