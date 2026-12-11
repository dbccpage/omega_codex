<!-- markdownlint-disable MD013 -->

# Stop-bit fiber collisions

AuthorityEffect: None.

This note records four executable machines from sources `022` and `023` and the computation paper in [`experiments/projection_obstruction`](https://github.com/dbccpage/omega_codex/tree/13f5b5b248095eb2c63ad176ac8c1c916311d074/experiments/projection_obstruction) at `13f5b5b248095eb2c63ad176ac8c1c916311d074`. That directory is not in this working tree. They realize both fiber collisions of the binary stopping observation on one concrete carrier. They are not theorems of papers `010`, `060`, `070`, `080`, or `110`, and this note leaves the undecidability transport obligations of `PO-023` open.

## Statement

On a declared deterministic write-only machine model with a finite control-state set, a stage-relative finite write-only output log/tape (at step \(n\), a finite string of length at most \(n\); no completed infinite tape or completed infinite run object is assumed), and absorbing `HALT-ACCEPT` and `HALT-REJECT` states, the stopping observation \(h\) maps a run to \(1\) on reaching a halting state and to \(0\) otherwise. Four machines realize the four dispositions:

| Machine | Transition | Disposition | Stop bit |
| --- | --- | --- | --- |
| \(b_c\) | \(q_0 \mapsto\) write `7`, `HALT-ACCEPT` | Completed | \(1\) |
| \(b_r\) | \(q_0 \mapsto\) `HALT-REJECT` | Refused | \(1\) |
| \(b_z\) | \(q_0 \mapsto q_1\), \(q_1 \mapsto q_0\) | Cyclic | \(0\) |
| \(b_p\) | \(q \mapsto\) write `1`, \(q\) | Productive | \(0\) |

Then \((b_c, b_r)\) is a stopped-side collision and \((b_z, b_p)\) is a non-stopping-side collision for the disposition demand. Any report sufficient for the four-valued disposition on these four runs needs at least four values, and the disposition map itself is the coarsest sufficient report: a sufficient report must be constant within each answer class, and four distinct answers are realized.

## Terms

The terms are the four machines with the transition tables above, the reader \(h\), the four-valued disposition map into `{Completed, Refused, Cyclic, Productive}`, and the four-run fixture set. Both \(h\) and any candidate report act only on the declared finite machine data; no ungrounded external observer is assumed. For the minimality claim, the `task` is fiber-preserving reporting for the four-valued disposition, the `comparison class` is the class of all report maps on the four-element fixture set, and the `cost measure` is the number of realized report values. Graphs, norms, cohomology, and quantum structure are not terms of this note.

## Receipt

The deterministic simulator in [code/stop_bit_machines.py](code/stop_bit_machines.py) and its test suite `code/test_stop_bit_machines.py` replay all four machines constructively to depth 64. The cycle witness for \(b_z\) is the period-2 configuration repeat (at steps \(0, 2, 4, \ldots\) the control state is \(q_0\) with an empty tape, and no halting state is entered). The productivity witness for \(b_p\) is the one-line induction: for every \(n \ge 0\), the step-\(n\) configuration is state \(q\) with a tape of \(n\) `'1'` marks, so the run never halts and the output grows by one mark per step; the depth-64 constructive replay instantiates this invariant. The collision checks are set-theoretic: \(h(b_c) = h(b_r) = 1\) with differing dispositions (`Completed` versus `Refused`), and \(h(b_z) = h(b_p) = 0\) with differing dispositions (`Cyclic` versus `Productive`).

Witness costs on this carrier separate cleanly: the `Completed` and `Refused` witnesses are halting traces of length 1; the `Cyclic` witness is a cycle detection of cost at most the number of reachable configurations (2 steps here); and the `Productive` witness is the one-line induction. The stop-bit report \(h\) has no decoder for the disposition demand at any cost, because the two collision pairs defeat every decoder. The identity report preserves every answer and leaves the classification to the decoder; on this finite machine family that classification is a finite inspection of the control-state transition table, whereas the stop bit costs one bit and fails.

## Boundary

This note decides no halting problem and contradicts no undecidability theorem. The transport obligations of `PO-023` (embedding, transition and predicate preservation, encoding effectivity, and horizon representation) remain open; a typed refusal is not a halting oracle. On this four-machine carrier, `Refused` is realized by the absorbing state `HALT-REJECT`, whereas full `PO-022` finite-presentation calculus keeps non-absorbing `Refused` distinct from `Absorbed`. A 1-state silent-cycle variant of \(b_z\) (\(q \mapsto q\), no writes; distinct from `PO-022` quiescence where no event is enabled) shares \(b_p\)'s constant state trace, so no report depending only on the control-state trace can separate the non-stopping pair in general; the stage-relative tape growth is the load-bearing distinction. On carriers with unbounded registers, the `Productive` disposition loses uniformly bounded witnesses because non-halting is not recursively enumerable, while both collision pairs persist unchanged because they are fiber arguments.

## Countermodel

The stop bit \(h\) itself is the countermodel to sufficiency for the four-valued disposition demand. A two-bit disposition tag is a working repair on this fixture set and is minimal in the declared comparison class. A state-trace reader separates the displayed pair \((b_z, b_p)\) but is defeated by the 1-state silent-cycle variant (\(q \mapsto q\), no writes) against \(b_p\), so state-trace reporting is not a repair for the demand class.
