# ANA-005 LGGR integration into Aleph

**AuthorityEffect:** None.

## Canonical ownership

| Owner | Integrated result |
| --- | --- |
| `Aleph.Relation` | Shared `SameAt` and `CriterionRefines` from PR #1265, indexed infimum and supremum of supplied predicates, a countermodel to representability within the supplied family, and attainable common lower bounds |
| `Aleph.Relation.finite_nested_attains_infCriterion` | On a fixed finite candidate list, if every nested stage has a witness then some candidate survives all stages |
| `WitnessedDifference.DyadicThreadTopologyPrices` | Prefix agreement and DER-14703 nonattainment using `Thread.ext`, `thirdThread_prefix_indistinguishable` and `not_isIntegerThread_thirdThread` |
| `WitnessedDifference.EvaluatorGluingDefect` | Universal zero product defect supplies a decoder via `Aleph.Obstruction.Factors`. The singleton exhibits the failed converse. Boolean absolute defect mass equals `egd`, and zero integer mass detects pointwise zero defects |
| `Aleph.Obstruction` and `Aleph.Refinement` | Existing report collisions, total-decoder counterexample, and least distinguishing joint refinement |
| `lggr_controls.py` | Six-interface, three-watcher rational realization with independent hidden amplitudes and positive detection |

On paired results `(a,b)`, the infimum requires every relation on that
pair and the supremum requires a witness to one relation. Their existence
as predicates uses only a supplied index type. Representing either bound
by an existing criterion index is a further obligation. The two singleton
criteria on Bool give a countermodel to both representability claims.

## KWIK

- Indexed bounds and the general nonattainment theorem use the same
  preorder as the #1265 criterion foundation. Since every dyadic finite
  criterion is attainable, absence of an attainable common lower bound
  also rules out a least attainable criterion in the family with its infimum.
- For a fixed finite list the classical proof takes the maximum of finitely
  many failure stages under the assumption that every candidate fails
  eventually. Nestedness then contradicts survival at that maximum.
- For Woland or the Symbol Game, a finite alphabet and length cap give a
  finite packet list. The result applies when that list and the interpretation
  and terms determining each candidate stay fixed, and the criteria remain
  nested. A bound on syntax by itself leaves the set of semantic
  interpretations unconstrained.
- `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, and
  `Muse003Criterion.lean` preserve the draft proofs. The reconciliation
  and verification receipt record their historical claims and checks.

## KWIO

- Effective witness discovery and a stopping-time bound require additional
  information about the criteria.
- The open completion, analytic, and runtime questions are tracked in
  `LGGR_OBSTRUCTION_REGISTER.md` and `LGGR_OPEN_QUESTIONS.md`.
- PR #1265 retains its judged-recovery and report-fiber work. This slice
  adopts its criterion definitions in the existing `Relation` owner.
- The verification receipt gives the exact check scope and axiom footprints.
