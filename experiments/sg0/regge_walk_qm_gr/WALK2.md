# Regge Walk 2 — exact recovery before transfer

PR 1946 at 6984381a0e9c6651dace37c04cdc56ba36655d19. The first walk followed
model-generated prompts about cycle records and lifts. RW-007 truncated before
its record. Those rounds do not measure compression at fixed task difficulty.
Keep them frozen. This offline benchmark makes no model calls.

## Run from this directory

    python walk2.py prompt full > prompt.txt
    python walk2.py size full
    python walk2.py score full < reply.txt
    python -m unittest test_walk2
    python PonzanoRegge.py

Use full, compact and glyph in separate fresh contexts. Send only the exact
UTF-8 prompt file, with no repository, hints, previous outputs or tools.
Keep the same system message, model snapshot, sampling and output budget.
Save prompt, raw reply, finish reason, model settings, billed input tokens,
cost and score per trial. The level on score labels the trial and cannot
authenticate which prompt was sent. Count truncations and format failures
as misses. No retries. Code points including the output contract are
344/196/154 and UTF-8 bytes are 368/220/193. Neither counts model tokens.

Historical proposal, superseded by the protocol in SCREEN.md: run five shuffled blocks containing all three variants
at ordinary j=2. Require full to pass 5/5 before interpreting compression.
Freeze the shortest by code points passing 5/5 and compare it against full
on five fresh blocks with --spin 3 on both prompt and score. Report all
counts and token costs. This only ranks these rewrites on these tasks.
The public holdout checks generalization to other spins, with memorization still possible.

The fixed j=2 target is W(2,2) = -3/70 and both sides = 9/4900.
The checker requires all five ordered 6j values and signed cubic terms,
so copying one total twice is insufficient. It cannot verify how a model
derived its answer. For a harder next check, ask for the contributing
doubled DE labels, each signed term and both normalized amplitudes for
mixed1, then mixed5. Supply the boundary order and radical convention from
move23. Check against a per-term expansion and independent SymPy values
before counting success. A zero total alone is particularly weak evidence.
Any subsequent open gravity question needs independent predictions and
counterexamples. This local 3D identity establishes no new gravitational law.

## Review against atlas/ANA-200-SR-GR/code/python

At 2137343bb11fb34c401575de9430c2137ffb944f the simpler overlapping test is
tests/test_regge_deficit_and_6j.py. domain/regge/ponzano_regge_6j.py
provides integer exact and floating half-spin paths. Its wigner_6j_exact
agreed with W(j,x) for j=0..12 and x=0..2j (169 entries).
domain/regge/ponzano_regge.py has broader semiclassical geometry and
envelope machinery. domain/regge/walk.py builds simplices and tracks
obstructions. I found no equivalent exact mixed 2↔3 compression benchmark.
The PR's SymPy comparison also passed 169 entries and 100 mixed cases.

Lean mirrors the doubled boundary labels and ordinary W indices.
The native_decide candidates check three diagonal values, two families
over Fin 13 and five normalized mixed fixtures. Compiled evaluation adds
trust in native code. Lean was unavailable, so elaboration and axiom
dependencies remain unchecked. PachnerSpec (all valid boundaries) and
SemiclassicalSpec (scaled error tends to zero) are definitions only.
The sampled errors are not monotone and cannot certify that limit.
