# Apeiron continuation experiment

Run from this directory. The old AA itinerary and its receipts are historical.
The generic Nano prompt builder rejects bracketed AA and AC assignments.
Use this entry point for new research.

```sh
python test_restart.py
python restart.py --preview 1
```

AC-001 asks for a proof language that can reuse a derivation after a client
changes what it observes. Compare against a Lean encoding with the same
observations, trusted computation, and edits. Count reopened obligations and
certificate bytes. Charge adapters. Separate measured costs from estimates.

The first client observes weak-head termination in a partial object language.
Under call by name, a lambda is already a value even when its body diverges.
This tests whether an eta certificate survives. A closed lambda is the positive
control. A capture-avoiding substitution exercises an independent dependency.
An answer that only describes the counterexample leaves the checker and
invalidation algorithm open.

## How a prompt grows

Only the seed is scheduled. The 100 slots bound spending opportunities.
Each answer supplies state.next_test, a prediction, a falsifier, the next
mode and one or two source cards. The host carries the parent prompt and
response digests, working state, checkpoint summaries and the complete
candidate operad and antibody collections. A stalled answer changes mode.
A repeated test after whitespace and case normalization halts the run.
Semantic paraphrases can escape this check. No candidate gains authority.

The tests simulate branching, resume, stale references and the outgoing
OpenRouter body offline. They do not establish a performance gain over Lean.
The initial eight source choices are a curated subset of the existing cards.

## Optional live checkpoint

With OPENROUTER_API_KEY configured, this example permits one call with a
USD 0.04 ceiling. Nano quotes the request before dispatch. No retries.

```sh
python restart.py --live --through 1 --budget 0.04 --per-call 0.04
python restart.py --preview 2
```

Inspect continuation_expedition/TR-001 and the actual proposed next test.
Increase --through and the cumulative --budget to continue on continuation.jsonl.
Preview refuses to fabricate missing parents. Keep the script, sources, model
and token ceiling fixed for replay. Old restart.jsonl and nano_walk1.jsonl
are separate. The full candidate collection grows in cost with the walk.
