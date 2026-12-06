# Opposition to G04

No `prose.md` or `math.md` was on disk. The statement opposed is `Witness.lean` and `example.py`, read against the brief's sentence: on a two-point `Bool` carrier, symmetry and transitivity force a nothingness witness to exclude a somethingness witness, and the packet must give the concrete relation.

## What stays inside the brief

The concrete relation is on the disk. The comparison returns the left input. Every result counts as zero. The offer is both points of `Bool`. Nothingness holds at `false` against that offer, and somethingness does not (`proposals/G04/Witness.lean` lines 26–52). The exclusion step itself is the one-line fact that does not use symmetry or transitivity (`fm/lean/DifferenceVocabulary.lean` lines 43–47). On this relation the exclusion conjunct is true, so a break aimed at that conjunct does not land.

## Where the wider statement breaks

The header says symmetry and transitivity do the forcing (`proposals/G04/Witness.lean` lines 1–4). In the proof they are not the terms of the exclusion. Lines 51–52 use only the nothingness clause. The laws are used later, to get sameness between every offered pair (lines 39 and 53–54). That pairwise conjunct is `nothingness_pairwise_of_symm_trans`, not the exclusion sentence (`fm/lean/DifferenceVocabulary.lean` lines 64–70). The theorem also states that the raw results differ (line 40). The brief asked for the exclusion and the relation. The pairwise clause and the raw-result clause are extra.

Those extras are true for the constantly true zero test. They are not companions of exclusion in general. Zero below means that the result bit is `false`.

Symmetry is not what forces the exclusion. Let the comparison return the left input. Then `false` compared with either point returns `false`, so nothingness holds at `false` against both points and somethingness at `false` fails. The reverse step fails: `false` with `true` is zero and `true` with `false` is not. Symmetry is absent. Exclusion has already held. On this particular table transitivity still holds, because a zero step starts at `false`, and every comparison that starts at `false` is zero. That is why the next table is a different comparison.

Transitivity is not what forces the exclusion either. Keep the same zero test and set the four results to `D false false = false`, `D false true = false`, `D true false = false`, and `D true true = true`. Nothingness at `false` against both points still excludes somethingness at `false`. Symmetry holds on the three zero pairs, and the missing `true` with `true` does not break the implication. Transitivity fails: `true` with `false` is zero and `false` with `true` is zero, while `true` with `true` is not. The same missing pair is a failed pairwise clause: `true` is offered and is not sameness with itself.

The pairwise reading also breaks if it is taken to collapse the carrier or the raw results. The packet's own last conjunct says `boolLeft false true ≠ boolLeft true false`, and `false ≠ true`. Constant zero makes the zero test hold across distinct results. It does not make those results equal, and it does not make the two points equal. That boundary is the pass's strongest kill of a gloss on this vocabulary (`documentation/grok_passes/grok_passes_0-4_results.md` lines 18–30), not a second copy of the exclusion.

Sufficiency still stands: if symmetry, transitivity, and nothingness are all present, somethingness on that same offer is still absent, because nothingness alone already excludes it. What does not stand is the wider claim that those two laws are the operative terms, or that exclusion comes packaged with pairwise sameness.
