# G37 — statement, hypotheses, countermodel

AuthorityEffect: None. Kill of a merge. Not a positive undecidability theorem, and not a discharge.

## Statement

Let Record A be the obligation `OWE-4264` as opened: an `OWED` node whose title names a SHA-256 replay, 23 unit cases, and 21 rejected mutations, with no `extends_to` edge in the opened JSON.

Let Record B be the implication actually written at `Terminal.lean`, lines 106–116: from

- `NoTotalDecider allowed valid`,
- `allowed (acceptanceBit terminalize)`,
- acceptance soundness,
- acceptance completeness,

infer `False`.

The kill is the inequality of records

\[
A \neq B
\]

on the terms below. In particular, a supplied `NoTotalDecider` hypothesis is not a component of A, and a hash replay is not a component of B.

The transport theorem at `GlobalLift.lean`, lines 83–97, is a third statement: it blocks a total authorizer only after a reduction, a closure hypothesis, and `NoTotalDecider` on the source are supplied. It is not A either. This packet does not need that third statement to separate A from B. It is cited so the parties do not paste it into A.

## Hypotheses

1. A carries the status word `OPEN_PROOF_OBLIGATION` and the replay shape of G36. It does not carry a field `NoTotalDecider`.
2. B carries an explicit premise `NoTotalDecider`. It does not carry a SHA-256 digest, the numeral 23, or the numeral 21.
3. `NoTotalDecider allowed predicate` means there is no `decider` with `allowed decider` and `Decides predicate decider` (`GlobalLift.lean`, lines 39–43). The definition is class-relative. The class is a hypothesis, not a hash.
4. The finite fixture `boolTerminalize` maps `true` to `authorized` and `false` to `rejected`, and `finite_closed_terminalizer_remains_possible` states that this map is acceptance-sound, acceptance-complete, rejection-sound, and `TerminalClosed` (`Terminal.lean`, lines 157–191). The file’s comment on that theorem says the fixture has an ordinary total Boolean decider, so it does not contradict B.

No hypothesis identifies A with B. No hypothesis says the fixture’s carrier is a Turing encoding.

## Countermodel where the stronger reading fails

Stronger reading: `OWE-4264` is the no-total-decider consequence, so a verified replay with `terminal: open` is that consequence, and the consequence is a hash replay.

Countermodel, in two independent pieces.

First piece, against “A is B.” The opened replay object (`auth_incompleteness_formal_replay.json`, lines 43–49) has `formal_replay`, `terminal`, and `verification_status`. It has no `NoTotalDecider` field. B’s statement is false unless that premise is supplied (`tfq_1349`, lines 16–20). A record that does not contain the premise is not the implication that uses it.

Second piece, against “B forbids every closed terminal.” Drop `NoTotalDecider`. On carrier `Bool`, with `boolValidity` the predicate `proposal = true`, the map `boolTerminalize` is a closed two-sided terminalizer (`Terminal.lean`, lines 184–191). The module header, lines 24–28, states that this is the intended fence: bounded decidable terminalization remains possible when the premise does not hold. The merge would erase that fence by treating every open terminal flag as Record B.

A third false gloss fails with them: “printing `propext` on B makes B a kernel certificate for A.” The card records a `propext` print for B. Kernel prints are not Terms, and A’s discharge gate, as the audit states it, is an `extends_to` edge rather than that print.

## Obstructed inference

From “`NoTotalDecider` is an allowed hypothesis on a named class” one may not infer “the SHA-256 replay obligation is discharged” or “the replay record is that hypothesis.” From “one replay left `terminal: open`” one may not infer “`NoTotalDecider` holds.”
