# Completion terms for a stopped finite search

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/02_review_finite_completion.md`

A fresh-target search can stop while the stored pair `(0,1)` is unsatisfied. A budget stop is a different outcome. DER-08’s class-count bound applies only on steps that raise the class count.

Task: decide whether a finite requirement store is complete. Comparison class: fresh-target searches with a stored unsatisfied pair, and zero-budget stops on an empty store. Cost measure: certificates beyond the stop (a policy-terminal judgement, or an exhaustive scan of nonstored pairs). Lower bound: at least one such certificate. The stop by itself is not that certificate.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Connects to [DER-08](../01_pregenesis/der_08_oq_05_rt_09_multi_round_closure.md) (`RT-09` re-collapse hazard under non-fresh steps) and is distinct from M1's conditional `OWE-05` occurrence-licensing bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: A search can halt cleanly (zero budget or exhausted trace) while an unvisited pair `(0, 1)` remains unsatisfied in the store.

obstructs: Halting state without a terminal completeness certificate or exhaustive check cannot establish finite-search completeness (`stopped_search_completion` stays OPEN).
