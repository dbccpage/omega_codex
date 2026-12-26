# Aleph and Math | Detecting normal forms in Lean

**Design and measured pilot** · [omega_codex at 0b2f2e207788](https://github.com/dbccpage/omega_codex/tree/0b2f2e2077885c0dc55cee1cf08f9abe7404b680) · AuthorityEffect = None

**Recommendation.** Index a declaration by the operations and laws it supports. Preserve its elaborated expression as evidence. Ask which differences a proposed report loses, and whether any permitted use can expose the loss. Keep the [last-literal report checker](https://github.com/dbccpage/omega_codex/tree/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/experiments/anomalon/aleph_llr) for the ordered data it already certifies.

The target is a query such as “Find all encodings that classify equal observations, permit append and recover the original values. Show the first counterexample for each weaker encoding.” Recovering duplicate definitions is one useful subtask.

## 1. Evidence from this pilot

I used the root Lean 4.33.0 toolchain, verified the Git blob of each selected source, and compiled 32 Aleph files and seven Math files. The sample deliberately concentrates on reports and compression. It includes the relevant Discovery modules, the LLR dependency chain and selected InformationTheory modules. It is unsuitable for estimating corpus prevalence or global recall.

| Measurement | Aleph | Math |
|---|---:|---:|
| Files compiled | 32 | 7 |
| Definition records | 893 | 194 |
| Theorem records | 1,096 | 232 |

The 2,415 records are compiler declarations after a visibility filter. They include some generated helpers. The definition comparison additionally skips names containing a `match_N` component. It joins opposite corpora on equal elaborated type trees, with binder names and metadata erased and universe parameters numbered. Each generated equality uses explicit universe parameters where needed.

| Evidence for 29 candidate pairs | Count | What was checked |
|---|---:|---|
| Same body tree and `rfl` | 5 | Complete serialized definition bodies agree after the stated normalization |
| Different body trees and `rfl` | 7 | Lean accepts equality despite syntactic differences |
| Pointwise logical equivalence | 1 | A separate proof uses the quotient recovery theorem |
| Separated | 1 | A concrete instance satisfies only one predicate |
| Unresolved | 15 | No further conclusion from a failed reflexivity check |

The 12 successful equalities were recompiled separately. All 12 report zero axiom dependencies. Body matching alone would miss seven of these direct equalities. This measures the gain over body-tree matching in the selected type buckets. LLR supplies no general declaration detector against which to compute a recall score.

### One Math predicate, four different comparisons

Hold [`ReportFiberDescent.ConstantOnFibers`](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Math/InformationTheory/ReportFiberDescent.lean) fixed.

| Aleph definition | Evidence | Meaning |
|---|---|---|
| `InstitutionalReasoning.FiberConstant` | `pair6`, `rfl` | Same predicate with renamed binders |
| `Anomalon.Reports.FibreConstant` | `pair1`, `rfl` | A wrapper obscures the same predicate |
| `InstitutionalReasoning.Recoverable` | `Probe.quotientIff` | A decoder on the quotient exists iff the demand is constant on fibers |
| `Anomalon.Reports.Factors` | `Probe.separated` | A decoder over every report can require an answer outside the realized image |

For the last row take $X=\varnothing$, $R=\{\star\}$ and $D=\varnothing$. The functions $r:X\to R$ and $d:X\to D$ exist. Fiber constancy is vacuous. A total decoder $R\to D$ would produce an element of the empty type. The distinction survives identical declaration types.

The quotient and subtype-image decoder propositions can also be related. `Probe.transport` uses `Classical.choice` and `Quot.sound` through the Math proof. `Probe.quotientIff` uses only `Quot.sound`. The identical fiber predicates themselves need neither. Record the proof actually used. An observed dependency does not prove that every proof needs it.

## 2. What counts as a normal form?

Declare a carrier $X$, report $N:X\to R$, comparison $E$ on $X$, protected questions $q$, and permitted transformations $T$. Place domain restrictions in the types or keep them as explicit hypotheses. Different tasks require different evidence.

| Requested use | Proof to look for | A weaker result that does not suffice |
|---|---|---|
| Classify | $N(x)=N(y)\iff E(x,y)$ | Only the forward or reverse implication |
| Choose a representative | $c:X\to X$ classifies $E$ and $E(x,c(x))$ | Idempotence alone |
| Preserve a readout | $p(c(x))=p(x)$ | A lemma name ending in `idempotent` |
| Decode | $d(N(x))=x$ or $d(N(x))=q(x)$ | Equality of the report partitions |
| Reuse after a change | $N(x)=N(y)\Rightarrow N(Tx)=N(Ty)$ | Adequacy on the starting data alone |
| Combine | $m(N(x),N(y))=N(x\star y)$ | Separate evidence for both operands |
| Validate a packet | Acceptance iff the structural conditions hold, with source binding checked separately | A matching content digest |

For an endomap classifying an equivalence, $E(x,c(x))$ implies $c(x)=c(c(x))$. For a report taking values in a different type, $N(N(x))$ can be ill-typed. Search instead for a representative map, a decoder or a reconstruction theorem.

**A checked transfer rule.** `Probe.transportCriterion` combines classification with [`adequate_iff_quotient`](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Aleph/Discovery/TransformationDescent.lean). A transformation respects $E$ iff there exists an induced map on the realized quotient commuting with the source transformation. A total executable operation on an arbitrary report codomain is a further obligation.

**Concrete test.** The partition words of `[7]` and `[8]` are both `[0]`. Append `7` and the corresponding words become `[0,0]` and `[0,1]`. The first pair rules out any append decoder on words alone. Full LLR has `combine_normalizeColumn`. The existing [append obstruction theorem](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Aleph/Discovery/PartitionAppendObstruction.lean) goes further. Every refinement of that partition adequate for every singleton append is injective. This is an information requirement, with no claim about minimum bytes.

## 3. Build a detector from the laws

1. **Inventory first.** Record repository revision, source path and digest, module owner, package and toolchain, import closure digest and status. Distinguish missing inputs, unsupported builds and unscanned files. The root pins [4.33.0](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/lean-toolchain). The nested [Math package](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Math/lean-toolchain) pins 4.34.1. The [collection record](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Math/README.md) documents 189,504 sources at the import update. A current census must count the pinned tree independently.
2. **Extract one typed IR per declaration.** Keep the full telescope, binder kind, de Bruijn indices, universe structure, qualified constants, applications, projections, literals and computational body where visible. Keep proof dependencies and versioned source bindings separately. For scale, intern expression DAG nodes, read only local declarations from trusted matching compiler artifacts, and use bounded shards. A missing artifact stays unverified.
3. **Generate several candidate keys.** Exact tree equality handles renaming. Type buckets catch wrappers. Law patterns recover operations from theorem conclusions. A further retrieval pass can expand a small whitelist of aliases and compare typed subterms across different signatures. Preserve the original trees. Use hashes as indexes and compare actual records before claiming structural agreement.
4. **Join by the operation and its parameter substitution.** A classifier for $N_D$ and a decoder for $N_{D'}$ cannot be combined unless the domains align. Keep hypotheses, direction, universe mapping, relation and side conditions on each edge. Rebuild authoritative edges in a common Lean environment. Where no common build is available, retain only a candidate.
5. **Test the proposed reduction.** Look for $x,y$ merged by a report but separated by a protected demand or a permitted operation. Store the first reproducible counterexample. A passing finite search has the scope of its enumeration. When the action is “choose any lawful response,” test joint intersection on each fiber. Pair tests suffice for single-valued disagreements but can miss three-way failure.
6. **Refine only where needed.** On a fixed finite test set closed under a finite family of total transitions, start with the protected readouts and repeatedly split by current successor classes. Each strict pass adds a class. At most $|X|-b_0$ strict passes occur. The resulting partition is the coarsest stable refinement because every stable refinement must preserve each successive split. Save a distinguishing operation sequence with every split. The [existing Aleph proof](https://github.com/dbccpage/omega_codex/blob/0b2f2e2077885c0dc55cee1cf08f9abe7404b680/fm/lean/Aleph/Discovery/ObservationalAdequacy.lean) covers a supplied single transition. Missing transitions require an explicit domain policy.

### What the executable pilot covers

It implements extraction, exact type and body comparison, five theorem-shape searches, generated direct equality checks and two manually selected adjudications. It reports **42 candidate law hits** consisting of 18 classifier shapes, 15 round trips, seven readout invariances, one strict idempotence and one binary transport. They are syntactic leads, with possible overlaps in meaning and generated declarations. The pilot deliberately leaves hypotheses in the input tree. It does not automatically verify that every lead satisfies a complete contract.

For example, `normalizedRows_idempotent` proves `labels (normalizedRows rows) = labels rows`. The detector correctly routes this to readout invariance. It finds `members_members` as strict idempotence, both `canonicalLabels_eq_iff` and `llr_classifies_pointwise` as classifiers, and `combine_normalizeColumn` as binary transport. The latter two classifiers preserve different relations. Their shared shape is useful for retrieval.

## 4. Scaling and acceptance

Use indexed relations `module_build`, `declaration`, `expr_node`, `law_candidate`, `checked_edge` and `counterexample`. Store the evidence owner, source revision, terms, exact theorem, checked environment and dependency audit on every accepted edge. Keep many owners for one class. Never automatically delete or rewrite a source because it shares a key.

Partition postings by package, declaration kind, universe count, type skeleton and operation head. In high-frequency buckets, rank by rare typed subterms or a shared law before sending bounded candidates to Lean. Record cutoffs as incomplete. Exact bucketing is linear in emitted tree size with expected constant-time hashing. Pair generation can still be quadratic in a hot bucket. Invalidate changed declarations and affected importers, then reuse unchanged extracts. Recheck proof bridges in their dependency environments.

**Next evaluation.** Freeze the 39-file slice as a regression test. Hold out whole import families and duplicated source lineages. Compare name search, normalized trees, typed law matching and matching with Lean replay. Measure eligible-source coverage, candidates per query, verified hits in the first ten, missed known bridges, false promotions, time and storage. Include changed guards, reversed arrows, reordered arguments, different universes, changed literals, empty domains and toolchain mismatch. The production gate should require a replayable proof for every promoted positive edge and a replayable separating instance for every promoted negative edge. Report the unresolved count. No full-corpus performance or recall claim is made here.

