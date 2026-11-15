# LGGR Volume I P1 — benchmark instrumentation remains open

P1 is an **empirical program**, not a theorem supplied by the finite calculus. It proposes instrumenting multi-step benchmark tasks with a declared local/global evaluator split. The published paper explicitly says the named benchmark families do not provide that split automatically. No benchmark adapter or experiment is supplied by this assessment.

## Current remote match and reuse

At remote main `fd8ce2aa37ef211c7d6059a1844ea56b4ba53521`, the inspected DAG has 580 nodes. A declared statement search found no matching benchmark-instrumentation result, and a named-data-path search found no matching CSV/TSV/JSONL/Parquet artifact. The complete local commit tree was checked against GitHub's remote tree `4047a306a37bb083b529cae65a0b037d9ed6de2c`. These searches are bounded inventory evidence, not a claim that every conceivable experiment artifact was semantically reviewed.

The existing [F1 assessment](../lggr_volume_i_f1/assessment.md) already records all eight source protocol requirements. Reuse it without rewriting its historical evidence. DER-162 supplies Boolean defect/count identities; DER-364 the exact five-trace example; DER-9105/E1 the sample rates; DER-9106/E2 the signed count gap; DER-9122/E18 the failure partition. Their source paths, declarations and hashes at current main are recorded in [assessment.json](assessment.json). These proofs operate on supplied verdicts and do not establish benchmark-specific evaluator adequacy.

There is no named P1 Lean proof to move or re-derive. The missing work is operational specification, Rust instrumentation and empirical evidence, rather than a missing algebraic identity. No synthetic theorem or trace fixture is substituted for an observed benchmark run.

## Missing Rust checks and evidence

The eight rows in [the assessment](assessment.json) pair each source protocol requirement with its missing evidence and Rust check:

1. Freeze evaluator definitions and versions before collection; reject version/registration mismatches.
2. Retain positive/negative controls and the domain justification that local checks are nonconstant and non-tautological.
3. Bind task and stage identities to a genuine intermediate cut and lawful trace composition.
4. Audit feature availability and historical lineage before the terminal evaluator, rejecting target leakage.
5. Check frozen, disjoint training/held-out task membership and task-family lineage.
6. Reuse exact counters while independently reconciling all denominators, defect classes and global failures.
7. Pair candidate and fixed local-pass-baseline predictions on the same held-out tasks, with a declared score and uncertainty procedure.
8. Retain every attempted, failed, refused and retried trace under an explicit missingness policy.

Same-trace NGD on a locally green trace contains the terminal verdict; it is accounting after the outcome and cannot itself supply a prospective predictor. Selecting a benchmark and its evaluator semantics, and obtaining complete timestamped observations, remain necessary. No external benchmark, metric, experiment or deployment result is silently selected.

## Status and preservation

P1 remains EMPIRICAL_OPEN. The Atlas and DAG review checkpoint record this assessment without adding a derived theorem node or claiming a performed experiment. [Validation](validation.json) records the actual source/hash, graph and Atlas checks. Review is by the implementing author. The published paper, earlier F1 assessment, Lean proofs and historical receipts remain unchanged. Complete import and LGGR deletion eligibility remain false.
