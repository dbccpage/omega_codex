# G38 — statement, hypotheses, countermodel

AuthorityEffect: None. Kill. The empty slot is the obstruction. Do not restate it as a theorem that a named programme ran, halted, or was refused by a computation this packet does not contain.

## Statement

Let the packet be a pair \((E, N)\) where \(N = \{\texttt{CODA}, \texttt{Prime}, \texttt{DDC}\}\) is a set of labels and \(E\) is the executor component.

On the terms below, \(E\) is empty: there is no function

\[
f : N \to \mathrm{Runs}
\]

in the packet, and there is no element of \(\mathrm{Runs}\) at all. Equivalently, the parties store

\[
E = \mathrm{none}
\]

of an optional type whose `some` branch would have been a function, and they store no `some`.

The kill is

\[
\neg \exists f \in E.\ \mathrm{Applies}(f, \texttt{CODA}) \lor \mathrm{Applies}(f, \texttt{Prime}) \lor \mathrm{Applies}(f, \texttt{DDC}).
\]

The negation is witnessed by emptiness of \(E\), not by a simulated failure of a present function.

## Hypotheses

1. Labels are strings. Application is a relation that needs a function inhabitant.
2. The packet’s only executor field is `none`.
3. `authority_effect = None` on the opened replay JSON (lines 1 and 20) is a recorded flag. It is not promoted to a function.
4. Path strings under `unresolved_evidence` (lines 11–17 of that JSON) are not inhabitants of \(E\).
5. No hypothesis asserts that a frozen demonstration is byte-identical to a live executor.

`GEN-WDP-O05` (`genesis_bridge_register.md`, line 91) is context for why the stronger reading is already refused in the register: a replay receipt does not create the execution maps. This packet does not close that row by repeating the refusal.

## Countermodel where the stronger reading fails

Stronger reading: an empty slot that is documented beside the three names is still an execution mandate, because the names occur in the packet and `O05` discusses them.

Countermodel: \(E = \mathrm{none}\). A mandate that executes would be an element \(f\) and a name \(n\) with \(\mathrm{Applies}(f, n)\). The optional value `none` has no \(f\). Mention of \(n\) in a killed-readings list, or in line 91 of the register, does not construct \(f\).

The same countermodel kills a softer variant: “`unresolved_evidence` lists coda paths, therefore the replay executed those files.” The array holds strings. The adjacent fields are `authority_effect: None`, `formal_replay: pass`, and `terminal: open`. Pass-and-open was separated from discharge in G36. It is also separated here from execution of the three names. A verified flag is not an inhabitant of \(E\).

`WdpBatch13.lean`, lines 37–45, defines `RespectsInstitutionalBoundary` as a condition on a map `GovernancePacket → Bool`. Even that map is not in \(E\). Importing it would be a different packet, and it would still not be CODA, Prime, or DDC unless a further definition said so. No such definition is a hypothesis here.

## Obstructed inference

From “the names CODA, Prime, and DDC occur in the charter’s killed list, the register’s open row, or a path string” one may not infer “a function in this packet executes them.” The missing term is an inhabitant of the executor slot.
