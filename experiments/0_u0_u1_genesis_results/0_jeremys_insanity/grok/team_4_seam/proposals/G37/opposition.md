# G37 opposition

Attack: merge `OWE-4264` with the no-total-decider consequence, treat a supplied `NoTotalDecider` hypothesis as the SHA-256 replay, and call that merge a discharge. A side reading executes CODA from the same identification.

The filed check refuses the merge. `proposals/G37/Witness.lean:9-16` has two constructors, `owe4264` and `noTotalDecider`, and proves they are not equal. `proposals/G37/example.py:6-10` asserts the two tags differ and that the string `NoTotalDecider` is not the string `hash replay`. No function in either file sets a status to discharged or calls an executor.

The records stay apart in the sources this attack uses. `OWE-4264` at `dag/derivation_dag.json:85519-85525` is the owed AIT-G3 replay intake: a concrete SHA-256 packet, 23 unit cases, 21 rejected mutations, empty `lean_theorems`. AIT-G5c at `experiments/0_u0_u1_genesis_results/authorization_incompleteness/sources/authorization_incompleteness_theory_claim_ledger.md:40` and `authorization_incompleteness_theory.md:329-347` is the conditional claim that, given `NoTotalDecider` and allowed acceptance-bit membership, no terminalizer is jointly acceptance-sound and acceptance-complete, while a finite Boolean fixture can still close locally. `documentation/grok_passes/grok_passes_5_plus_results.md:29` and `:143` say AIT-G5c is not Rice and not `OWE-4264`, and that it stays the conditional consequence rather than a full terminalization theorem. Line 49 keeps the replay's terminal `open` and the obligation `OPEN_PROOF_OBLIGATION`.

Reading verdict: killed. Any packet that identifies the two records, uses `NoTotalDecider` as the hash replay, discharges `OWE-4264` by that identification, or executes CODA, Prime, or DDC from it, is killed. This filed inequality does not perform that identification.

What survives: the two tags are not one tag. What does not survive as a theorem of this packet: the string check is not the content of AIT-G5c, the Lean statement does not mention SHA-256, and tag inequality is not a terminalization theorem. A finite Boolean fixture that closes locally remains a different row from the open replay.
