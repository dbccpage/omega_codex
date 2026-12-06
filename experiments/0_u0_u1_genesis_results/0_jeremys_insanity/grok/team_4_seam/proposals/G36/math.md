# G36 — statement, hypotheses, countermodel

AuthorityEffect: None. Kill of a discharge reading. Not a theorem that `OWE-4264` is closed, and not a theorem that every terminal is open.

## Statement

Let a replay record be a triple of strings

\[
R = (\mathrm{verification},\ \mathrm{replay},\ \mathrm{terminal}).
\]

On the terms below,

\[
R_0 = (\texttt{verified},\ \texttt{pass},\ \texttt{open})
\]

is a record the parties can write down. Discharge is a different object: an incoming `extends_to` edge from a `DERIVED` node whose Lean theorems the parties have registered against `OWE-4264`. The record \(R_0\) does not contain that edge.

The obstruction is the refusal

\[
\mathrm{VerifiedReplay}(R_0) \nRightarrow \mathrm{Discharge}(\texttt{OWE-4264}).
\]

`VerifiedReplay` here means only the first two components of \(R_0\). It does not mean the historical SHA-256 suite.

## Hypotheses

Shared rows, and nothing else:

1. `verification` is the string `verified`.
2. `replay` is the string `pass`.
3. `terminal` is the string `open`.
4. The live node opened at `dag/v2/nodes/ea/owe-4264.json` has `bucket` `OWED` (line 28), `outgoing_edge_ids` empty (line 42), and `status_detail` `OPEN_PROOF_OBLIGATION` (line 50).
5. No hypothesis supplies a hash, a mutation count, a `NoTotalDecider` premise, or a function.

These rows are the Terms. Force of the refusal is only between parties who share them.

## Countermodel where the stronger reading fails

Stronger reading: a replay that verifies and passes thereby discharges `OWE-4264`, whether or not the terminal component is `open`.

Countermodel: \(R_0\) itself, as stored at `auth_incompleteness_formal_replay.json`, lines 43–49, and as reported by `owe_4264_auth_incompleteness_replay_audit.md`, lines 29–36. The first two components match the stronger reading’s antecedent. The audit’s consequent is the opposite: the node stays `OPEN_PROOF_OBLIGATION`. The terminal component is additional structure, not a hidden discharge bit. Collapsing `open` into `discharged` identifies two strings the record keeps apart.

A second, narrower false reading also fails on the same triple: “`terminal = open` is by itself the discharge.” Open is the flag the audit left in place while refusing the gate. The flag is evidence that the gate did not flip. It is not the gate.

## What a later Lean or Python check may exhibit

The developer may exhibit \(R_0\) and the inequality of `verified` with `open` as strings, or of a Boolean verification bit `true` with a terminal tag that is not the tag `discharged`. That exhibit is the kill. It must not be stated as `OWE-4264` is discharged, and it must not quantify over all replay packets outside this triple.

## Obstructed inference

From “the opened replay record verifies” one may not infer “`OWE-4264` is discharged.” The missing term is the discharge edge named in the audit at lines 34–36, which this packet does not supply.
