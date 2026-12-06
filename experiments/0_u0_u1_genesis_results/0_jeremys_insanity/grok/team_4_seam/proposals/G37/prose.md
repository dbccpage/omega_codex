# G37 — two records, not one obligation

AuthorityEffect: None. Side draft. Kill of the merge between `OWE-4264` and the no-total-decider consequence.

## Five fields

1. **Source.** Record A is the open hash-replay obligation: `OWE-4264` / `INTAKE-4264`, title “concrete SHA-256 replay packet with 23 unit cases and 21 rejected mutations” (`dag/v2/nodes/ea/owe-4264.json`, lines 30, 36, 48–50, and 87; audit lines 1–4 and 34–36 of `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`). Record B is the conditional terminal consequence: given `NoTotalDecider`, a terminalizer that is acceptance-sound and acceptance-complete yields `False` (`fm/lean/U1/19L57G1/Terminal.lean`, lines 103–116; card `dag/derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md`, lines 13–20). The pass inventory already separates them (`documentation/grok_passes/grok_passes_5_plus_results.md`, lines 28 and 143).
2. **Assumptions.** The parties share the two identifiers and the hypothesis list of Record B. `NoTotalDecider` is defined as a refused existence inside a supplied decision class (`fm/lean/U1/19L57G1/GlobalLift.lean`, lines 39–43). It is supplied in the terminal theorem; it is not derived from a hash. Terms are those two records. A prose sentence does not supply `propext`, `Classical.choice`, or `Quot.sound`. The card at `tfq_1349`, line 20, says the terminal proof prints `propext`. That print is not a Term of this packet.
3. **Intended result.** Kill the identification. A supplied `NoTotalDecider` hypothesis is not a hash replay, and a hash replay with `terminal: open` is not that hypothesis.
4. **Checks.** Python stores two records and asserts they differ in at least one field the parties named: the hash record has no `NoTotalDecider` component; the consequence record has no SHA-256 case count. This reader does not write the Python.
5. **Unresolved.** Both obligations stay on their own words. `OWE-4264` stays `OPEN_PROOF_OBLIGATION`. The terminal theorem stays conditional on premises the card calls undischarged (`tfq_1349`, lines 16–17). This packet does not prove or refute a Rice sentence. `Terminal.lean`, lines 11–28, already says the module is not Rice’s theorem.

## What the parties can check

They can lay the two records on one sheet and see the mismatch.

| row | Record A, `OWE-4264` | Record B, no-total-decider consequence |
| --- | --- | --- |
| object | replay flags and a hash-bound case count named in the title | a terminalizer into `authorized`, `rejected`, `unresolved` |
| hypothesis the statement uses | none in the three-field replay exhibit of G36 | `NoTotalDecider`, plus membership of the acceptance bit in the allowed class |
| status the opened files give | `OPEN_PROOF_OBLIGATION` after a verified replay whose terminal is `open` | `PROVED_LEAN` on the card, conditional, not a hash |
| what a finite Bool fixture does | not a field of the replay JSON | `finite_closed_terminalizer_remains_possible` (`Terminal.lean`, lines 184–191) when the no-decider premise is not in force |

`Terminal.lean`, lines 24–28, states the boundary in the file’s own words: the closed-terminal consequence does not say that every terminalizer must return `open`, and a finite Boolean fixture remains possible when the no-decider premise does not hold.

## What the check does not support

- It does not discharge `OWE-4264` by citing `no_total_decider_blocks_sound_complete_authorization`.
- It does not promote Record B into the 23 cases and 21 mutations.
- It does not say the finite closed Bool terminalizer is impossible. That fixture is the countermodel to “no total decider, therefore no closed terminalizer on every carrier.”
- It does not execute CODA, Prime, or DDC, and it does not grant standing.
- The brief’s older phrase “OWE-4264 G5-full” joins two ids (`grok_passes_5_plus_results.md`, line 28). This packet leaves that join killed.

The killed reading is one sentence with two subjects. The subjects are two records.
