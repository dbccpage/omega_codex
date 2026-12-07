# Intervention indistinguishability

`AuthorityEffect: None`. This note records one argument. It does not land in
`dag/`, root `lean4/`, or `code/rust/`. It does not derive S(n) from bare
glyphs, and it does not add a glyph or a larger report alphabet.

## Conclusion

Candidates remain indistinguishable under every permitted intervention and its
resulting observations.

The definitions of candidate, permitted intervention, and resulting observation
stand before the inference. A candidate is an element of a set. Two candidates
can share admitted evidence and remain distinct elements. A permitted
intervention returns an observation determined by that admitted evidence alone.
The classes are re-presenting the evidence, processing it by a function of that
evidence alone, and answering an outside task index by a function of that
evidence alone.

The given premise is: whatever remains indistinguishable under an actor's total
admitted evidence cannot be uniquely recovered by processing the available
evidence alone. Processing is not an observation that names one candidate
uniquely.

## What the argument refuses

Asking two records with the same admitted evidence for their own names returns
different observations. That act is not permitted under the definition stated
before the inference. If "permitted" included every observation whatsoever, the
conclusion would be false on that pair. The decider accepts the argument only
under the stated definition.

Indistinguishable candidates are not thereby the same object. The pair witness
in `indistinguishability-check.md` is not the proof. `check_observations.py`
recomputes that witness. It is not a proof for every larger family.

## Files

| File | Role |
| --- | --- |
| `swarm-record.md` | Proposer argument, opposer attack, and decider judgment |
| `proposer.md` | Definitions, premise, and inference |
| `opposer.md` | Separating attempts, including the name-reading attack |
| `decider.md` | Judgment of that argument against that attack |
| `indistinguishability-check.md` | One unseparated pair and the observations |
| `check_observations.py` | Recomputes the pair witness |
| `indistinguishability-run.txt` | Captured output of that recomputation |
