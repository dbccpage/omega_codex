# OWE-10 · Which lifts does the C4 successor perform?

**Rank 17.** On the four settings, two forward C4 steps exchange the two lifts of each coarse reading. A full turn restores the setting. On the original PR support there is a stronger, conditional result. Retaining the supported local outcome and matching it across each overlap gives an eight-state orbit. These statements concern different records available to the parties. [Lean proofs](../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean)

## The two lifts from order 2 to order 4

Let J be the source successor `prNext(x,y) = (y,!x)`. The right endpoint of the overlap at each setting is precisely J of that setting. Agree to start at 00 and count forward, giving the cyclic phase φ. The origin and the directed unit increment uniquely determine φ. For the coarse reading use the first sheet coordinate from `sheetCoordinates`, namely x XOR y. Its values 0 and 1 distinguish equal and unequal settings. The original overlap also identifies whose setting is shared on the outgoing edge. Identifying these settings or their parity with a different retained record takes a readout preserving that handoff. [Context cover](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/Research/UnnamedStructure/C4/ContextualModels.lean#L8-L23) · [Sheet coordinates and handoff](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/ProbeAndLiftSelection.lean#L24-L56)

| Shortest word from 00 | Current setting | Shared setting | Next setting | φ | Coarse = φ mod 2 |
| --- | --- | --- | --- | ---: | ---: |
| Empty | 00 | Alice | 01 | 0 | 0 |
| J | 01 | Bob | 11 | 1 | 1 |
| J² | 11 | Alice | 10 | 2 | 0 |
| J³ | 10 | Bob | 00 | 3 | 1 |

Thus coarse 0 has lower and upper witnesses reached by the empty word and J². Coarse 1 has witnesses reached by J and J³. From any setting, J² complements both settings, preserves parity and adds 2 to φ modulo 4. `words_for_both_lifts` connects all four results to the lower and upper constructors of `Reached`. `first_visit` proves the minimum costs 0, 1, 2 and 3 when the starting state is 00, the only command is forward J, and the cost counts command calls. Supplying and reading the initial settings is a separate term. [Dyadic history owner](../../../fm/lean/Math/FiniteToContinuum/ReachableDyadicGrowth.lean) · [Four-state proofs](../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean)

## What survives a full turn?

Every setting-only word of length n+4 ends at the same setting as the word of length n. A hypothetical setting readout incrementing by one modulo 8 would therefore have to assign both r and r+4 to the same setting. `no_setting_clock_eight` rules out that readout, independently of the choice of origin.

The source also gives two supported local outcomes per setting, indexed by Alice's bit a. At an edge, require the two actual PR restriction maps to give the same common bit. For each starting pair ((x,y),a) exactly one next supported bit satisfies this equation. `unique_overlap_successor` checks uniqueness and `local_state_supported` binds the local states to positive entries of the source PR table. Starting at (00,0) gives the following sequence. [PR restrictions and supported outcomes](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/Research/UnnamedStructure/C4/ContextualModels.lean#L25-L59)

| Length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Setting | 00 | 01 | 11 | 10 | 00 | 01 | 11 | 10 | 00 |
| Alice's local bit | 0 | 0 | 1 | 1 | 1 | 1 | 0 | 0 | 0 |

The eight-state coordinate is φ when a equals x and φ+4 otherwise. Its reduction modulo 4 is φ at every state. One forward step increments it modulo 8. Four steps flip a, and eight restore the original local state. Merely carrying an unchanged extra bit gives two four-cycles and fails the actual overlap at 01→11. At that edge retaining Bob's common outcome forces Alice's bit to flip. Assigning just one local value to each setting around the loop also fails, as the source's `pr_no_section` already proves. [No-section proof](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/Research/UnnamedStructure/C4/ContextualModels.lean#L64-L71) · [Eight-state clock and controls](../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean)

**OWE-10 remains open.** On a record limited to settings, returning to 00 loses the distinction between phases 0 and 4. The presheaf supplies restriction maps and the matching equation. A performed eight-state handoff additionally needs the parties to retain a particular local outcome and actually move to the matched outcome at the next setting. The construction yields one finite extension on those terms. A rule permitting further refinements and realization of threads in the original state carrier remain owed. [Presheaf interface](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/Research/UnnamedStructure/C4/LocalDifference.lean#L8-L26) · [Growth and tower terms](reachable_dyadic_growth.md)

## Replay and proof dependencies

```sh
lake env lean ../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean
```

Lean 4.33.0 checked all fourteen declarations. `settings_table`, `settings_repeat`, `unique_overlap_successor`, `local_state_supported` and `inert_bit_control` use no axioms. `setting_readings`, `phase_forced`, `two_steps_exchange_lifts`, `first_visit` and `no_setting_clock_eight` use `propext`. `words_for_both_lifts`, `local_clock`, `reaches_eight_local_phases` and `no_factor_through_settings` use `propext` and `Quot.sound`. [Checked module](../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean)
