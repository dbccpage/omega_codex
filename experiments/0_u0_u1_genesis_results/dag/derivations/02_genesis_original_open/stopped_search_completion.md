# Completion terms for a stopped finite search

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/02_review_finite_completion.md`

A fresh-target search can stop while the stored pair `(0,1)` is unsatisfied. A budget stop is a different outcome. DER-08’s class-count bound applies only on steps that raise the class count.

Task: decide whether a finite requirement store is complete. Comparison class: fresh-target searches with a stored unsatisfied pair, and zero-budget stops on an empty store. Cost measure: certificates beyond the stop (a policy-terminal judgement, or an exhaustive scan of nonstored pairs). Lower bound: at least one such certificate. The stop by itself is not that certificate.
