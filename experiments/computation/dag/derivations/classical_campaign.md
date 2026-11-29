# When can a computation continue from its record?

AuthorityEffect None

**Statement**

Suppose two parties save a report of the current state and later choose which actions to perform. The record determines every future finite report exactly when equally reported states agree, for each action, on whether it can run and, if it can, on the report one step later. This gives a check for the [continuation obligation](cmp-008.md). It also explains how a finite-state comparison in the classical-computation campaign differs from comparing a finite sample of two unrestricted streams.

**Holds On (Terms)**

Supply states \(S\), action labels \(A\), a report \(q:S\to O\), and a deterministic partial transition \(\delta:S\times A\to\mathrm{Option}(S)\). A successful empty action list returns the current report. A disabled action returns a distinguishable failure and stops. All finite words over \(A\) are available as tests. If an interface hides failure or permits fewer tests, it defines another question. Lean supplies types, functions, equality, lists, options and induction. The source campaign separately supplies finite enumerated carriers, its observation maps and its prices. Each campaign prompt and archive entry describes an experiment on those terms.

**Discharges / Extends**

Let \(F(s,w)\) be the optional report after attempting word \(w\) from \(s\). The new theorem proves

\[
(\forall s,t,\ q(s)=q(t)\ \Longrightarrow\ \forall w,\ F(s,w)=F(t,w))
\quad\Longleftrightarrow\quad
(\forall s,t,a,\ q(s)=q(t)\ \Longrightarrow\
 \operatorname{map}(q,\delta(s,a))=\operatorname{map}(q,\delta(t,a))).
\]

The Lean statement expresses the right side by matching the two optional successors. Equality of future reports itself preserves current reports and related transitions. Conversely, induction on the action word proves that every relation preserving reports and related transitions is contained in future equality. Thus future equality is the largest such relation. The claim establishes agreement of observations. To actually run the program from its encoded report requires an effective update procedure, resources and a correspondence to the engine's enabled actions. [Lean statements and proofs](../../lean/ComputationReview/Continuation.lean)

For two deterministic generators with \(m,n\) states and one total action, the archived kernel proves that agreement for times \(0,\ldots,mn-1\) implies agreement forever. After a product state repeats, every subsequent pair of outputs repeats. A six-cycle that emits true at state 5 and a four-cycle that emits true at state 3 first disagree at time 3. For unrestricted Boolean streams, a terminating query tree reading only indices 0, 3, 5 and 9 cannot distinguish the all-false stream from the stream with its only true bit at 10. The archived obstruction requires that the same returned value cannot faithfully realize two different streams. [Classical-computation kernel](../../../z_jhc/pfp_classical_computation/lean4/ClassicalComputationDefinitive.lean)

The bundled theorem in the campaign kernel, lines 1615–1645, proves two-point coverage, support preservation and finite regrouping of weights. Its structure stores a positive natural step cost and a Boolean field named endpointQuotient. Its conclusion uses neither field, and the structure contains no transition function. Instantiating it therefore supplies neither an action implementation nor a bound on runtime. The local continuation proof takes the missing transition explicitly.

**Counterexamples / Excluded Scope**

- Three states can all report false while a single action moves \(0\to1\to2\) and is disabled at 2. From 0 and 1 the first action succeeds and both results still report false. A second action succeeds from the first starting state and fails from the second. The Rust check compares an exhaustive search of pairs against the local criterion on all 324 two-state, two-action and 512 three-state, one-action Boolean-report machines. [Rust controls](../../rust/src/continuation.rs)
- The DER-35 card lists `rust_oracle: "NONE_YET"`. Its cited Python path is absent from the pinned Git tree. The same revision contains a standalone [Rust implementation of relational retention](https://github.com/dbccpage/omega_codex/blob/25f6b6b2db89bb77b968e6746528e0d95a805cb0/code/rust/src/spine/succession/relational_retention.rs). Its six tests include all 512 one-label transition relations on three states with each of eight Boolean reports. A seven-state fixture shows why branching matters: two starts permit the same action words (empty, a, ab), but only one has an a-successor that cannot take b. The starts fail strong bisimulation. The Rust source explicitly excludes general uniqueness of a quotient comparison map from its finite checks. [Original DER-35 card](../../../../dag/derivations/06_wdp/der_35_wdp_relational_retention_bisimulation_and_acyclic_reachability.md)
- A single present history carrying natural weight zero contributes zero. In the source kernel, the presence detected by a zero-sum-free aggregate is the presence of a **nonzero-weight** contribution. A rewrite history alone does not supply its weight.
- The campaign drafts propose that a cosmos proceeds by finite local rewrites of witnessed distinctions. The source supplies operational tests on a carrier. The choice of physical states and observation procedure, and their agreement with any actual measurement, remain separate obligations. The program still owes its own map from U0 to states, available actions, reports and physical execution.

**Lean / Rust / Receipt Pointers**

The [offline review](classical_campaign_evidence.json) ties each attempt to the frozen [source inventory](../../source_inventory.jsonl). All three local theorems use `propext`. The standalone campaign kernel explicitly imports `Init`. Lean 4.33.0 reproduced the archived axiom lists for the 54 named theorems. Ten lists were empty and the only dependencies across the other lists were `propext` and `Quot.sound`. The three-theorem submitted snippet was checked separately. Each artifact retains its original source identity and historical verdict.

## What the campaign actually checked

The archive contains 57 attempts in 16 task families, with 287 run files. The [checker](../../code/claims/classical_campaign.py) reads every run file, verifies prompt/reply hashes and canonical host-receipt hashes, matches every attempt with its budget entry, and cross-checks all four wave summaries. Twenty historical attempts were accepted. For the 37 attempts on eight finite math tasks, we computed the requested answer fields from the task data independently. Fourteen matched and 23 failed to match, including empty replies. These field comparisons agree with the corresponding historical verdicts. Broader written syntheses still need their own source and reasoning review.

| Record | Independent finding |
|---|---|
| H2 accepted chart comparison | The final four Booleans are correct. Identifying only the linked poles gives five two-pole classes for PentagonTwist and four for HexagonSplit. The accepted explanation instead claims one and two components, respectively. Its proposed split-family coloring violates the first equality link. There are four valid split-family colorings, including all four chart-base colors false. A host check of the answer fields lets these errors through. |
| H1 accepted weight comparison | The three classification rows are correct. Its explanation says a single infinite operand makes the tropical minimum infinite. The pair \((0,\infty)\) gives minimum 0. Both inputs must be infinite for the minimum to be infinite. |
| Wave 2 square-chart control | The source synthesis describes the baseline and steered outputs as invalid JSON. Both byte streams parse and are identical. Their coloring violates a link and their partner-descent answer is wrong. This was a mathematical answer failure. |
| Wave 3 submitted Lean proof | The snippet checks zero-sum-freedom at a fixed positive denominator, natural-number support under addition and a signed cancellation fixture. Its local Lean subreceipt passed. The enclosing host rejected the run because its checker ID was unregistered. The similarly named wave 4 run contains a truncated reply and a separate rejection. |

The original formulation, hypotheses and named campaign outputs are credited to the z_jhc sources. The correction above keeps their original text and dispositions available for comparison. [Source synthesis](../../sources/snapshot_recovery/what_is_a_classical_computation.md) · [Classical-computation collation](../../sources/snapshot_recovery/what_is_classical_computation.md)

Run the review from the worktree root with the following command.

~~~text
python -B experiments/computation/code/review_corpus.py replay
~~~
