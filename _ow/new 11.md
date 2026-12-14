# ANA-667 — Aleph IR and Gemini's proposals

**PR:** [#1294 — Check the five-path Aleph IR component boundary](https://github.com/dbccpage/omega_codex/pull/1294)  
**Head:** `f57579bc8fa9ca67c46c838a9cabdb2fcf6919e1`

I reviewed both Gemini submissions against the current PR, its mathematical commitments, the existing Python refinement engine, and the proposed Rust architecture.

Gemini has proposed something considerably more ambitious than a conventional Lean expression index: a system for experimentally rediscovering mathematical abstractions by removing representational distinctions and observing which distinctions mathematics forces it to recover.

**The research direction is worth pursuing. The implementation, as proposed, contains several defects that would invalidate its most interesting experimental results.** Some of these defects are themselves excellent examples of projection obstruction.

## 1. Overall assessment

| Proposal | Assessment | Disposition |
|---|---|---|
| PR #1294 component boundary | Valid finite witness | Retain |
| Lean kernel expression harvesting | Necessary infrastructure | Develop |
| De Bruijn normalization | Useful syntactic compression | Retain with context |
| Universe normalization | Potentially valuable | Verify separately |
| Cross-shard Merkle DAG | Strong engineering direction | Repair identity semantics |
| Myhill–Nerode refinement | Sound on fixed, complete terms | Formalize |
| Valmari refinement engine | Appropriate candidate algorithm | Benchmark |
| Operational probes | Valuable but insufficiently typed | Redesign |
| Mathematical ablation | Excellent research experiment | Redesign |
| FNV name anonymization | Inadequate for blind discovery | Replace |
| Deterministic conflict resolution | Mathematically destructive | Reject |
| Integer NMI | Useful secondary metric | Repair |
| MDL arbiter | Premature as governing mechanism | Defer |
| Rediscovery of mathematical structures | Central research objective | Pursue |
| Harvesting 180,000 files immediately | Premature | Defer |

Gemini explicitly states that neither the proposed Lean harvester nor the extended Rust crate has been compiled. The arithmetic examples have a different evidential status from the implementation.  

---

# 2. Gemini has accidentally reproduced the problem Aleph is supposed to solve

This is the most serious finding in the Rust proposal.

When two observations of an apparently identical expression yield different operational successors, Gemini resolves the conflict as follows:

```rust
if existing_dst != dst_global {
    self.probe_conflicts += 1;

    if self.arena.digest_of(dst_global)
        < self.arena.digest_of(existing_dst)
    {
        entry.insert(src_global, dst_global);
    }
}
```

It chooses whichever successor has the smaller digest. 

Consider what has happened mathematically.

Suppose two source expressions \(a,b\) were interned into the same node:

\[
I(a)=I(b).
\]

An operation subsequently produces:

\[
I(T(a))\neq I(T(b)).
\]

That is precisely the obstruction around which ANA-667 is organized.

Gemini's implementation detects it, increments a counter, and deletes one side of the witness.

**The engine destroys evidence of the distinction it was designed to discover.**

The same problem occurs in `MerkleExprArena::intern`, where conflicting reports are reconciled by selecting the larger report ID. 

Neither policy is mathematically justified.

### Proposed correction

```rust
enum Admission {
    Existing(NodeId),
    New(NodeId),
    Obstructed(ObstructionId),
    Unknown(FrontierId),
}
```

A conflict should produce an obstruction packet:

```rust
struct InterningObstruction {
    candidate_identity: Digest,
    left_occurrence: OccurrenceId,
    right_occurrence: OccurrenceId,
    operation: OpId,
    left_result: NodeId,
    right_result: NodeId,
    evidence: EvidenceId,
}
```

The engine should retain both occurrences and determine what was forgotten.

It must never repair an obstruction merely by selecting one of the conflicting answers.

This should become a foundational Aleph regression test:

\[
\boxed{
\text{Conflict}\neq\text{Permission to select}
}
\]

---

# 3. The distinction between an expression and its occurrence

Gemini's Lean harvester interns de Bruijn-normalized expressions:

```lean
| .bvar idx => pure (.bvar idx)
```

The proposed canonical key contains the index, but not the context in which that index acquires meaning.  

Consider these two expressions:

```lean
fun x : Nat => x

fun x : Bool => x
```

The bodies are syntactically represented by the same de Bruijn expression:

```text
bvar 0
```

But their types are different.

| Occurrence | Expression | Context | Inferred type |
|---|---|---|---|
| A | `bvar 0` | `x : Nat` | `Nat` |
| B | `bvar 0` | `x : Bool` | `Bool` |

The expression DAG can legitimately share the syntax node.

The semantic operation cannot ignore the occurrence context.

Gemini attempts to avoid the problem by restricting certain probes to expressions without loose bound variables. However, that avoids the obstruction rather than providing a representation adequate for contextual mathematics.

## Proposed three-layer identity model

| Identity | Represents |
|---|---|
| `SyntaxId` | Shared expression syntax |
| `OccurrenceId` | Expression as encountered in a particular context |
| `JudgmentId` | Checked typing or mathematical judgment |

Conceptually:

\[
\Gamma\vdash e:\tau.
\]

The mathematical object admitted for semantic operations should often be the judgment rather than the expression alone.

```rust
struct Occurrence {
    syntax: SyntaxId,
    context: ContextId,
    environment: EnvironmentId,
    universe_context: UniverseContextId,
}
```

This does not require introducing a universal ambient container. The context is a locally supplied condition of interpretation.

The same syntactic object can participate in multiple mathematical judgments.

**This is a very promising place to connect Aleph IR to presentation relativity.**

---

# 4. The strongest new idea: an IR of distinctions rather than objects

Gemini's architecture begins with expressions and progressively partitions them.

I would investigate a more fundamental representation.

Instead of taking the expression as the primary mathematical unit, consider a witnessed distinction:

\[
\mathcal W=(a,b,O,w).
\]

Here:

\[
O(a)=O(b)
\]

but:

\[
O(w(a))\neq O(w(b)).
\]

The engine stores what was indistinguishable, what exposed the difference, and under which conditions.

It can then discover that multiple apparently unrelated mathematical problems share the same obstruction structure.

| Mathematical domain | Forgotten distinction | Exposing operation |
|---|---|---|
| Lean module names | Component boundary | Parent |
| Word partitions | Literal identity | Append |
| Lean expressions | Binder context | Type inference |
| Modular arithmetic | Residue information | Mixing |
| Algebra | Operand order | Multiplication |
| Quantum mechanics | Relative phase | Basis transformation |
| Dependency systems | Unvisited dependency | Invalidation |
| Quotient spaces | Representative-dependent information | Attempted descent |

The expression DAG becomes the supporting evidence store.

The obstruction DAG becomes a candidate **mathematical discovery store**.

```text
Expression DAG
      │
      ▼
Typed occurrence
      │
      ▼
Admitted observation
      │
      ▼
Continuation
      │
      ▼
Witnessed distinction
      │
      ▼
Obstruction schema
      │
      ▼
Reusable mathematical construction
```

I would develop this in parallel with the ordinary expression interner, but without prematurely creating another large framework.

---

# 5. Gemini's probe system is not operationally complete

Gemini proposes eight operations:

| ID | Operation |
|---:|---|
| 0 | `infer_type` |
| 1 | `whnf` |
| 2 | `app_fn` |
| 3 | `app_arg` |
| 4 | `binder_dom` |
| 5 | `binder_body` |
| 6 | `unfold_head` |
| 7 | `eta_reduce` |

These are a sensible initial collection of probes. 

But the harvester evaluates them using:

```lean
let initialCount := (← stRef.get).nodes.size

for idx in [0:initialCount] do
```

During execution, new nodes are generated and interned. Those newly generated nodes do not receive the same complete probe evaluation. 

Consequently, the resulting graph is not necessarily closed under the admitted operations.

The merger subsequently initializes missing transitions with:

```rust
let mut targets = vec![None; num_nodes];
```

This conflates unevaluated transitions with absent operational successors. 

It violates the wire contract already specified in ANA-667.

### Required distinction

```rust
enum Transition {
    Defined(NodeId),
    Refused(RefusalId),
    OutsideDomain,
    Unknown(FrontierId),
    Failed(EvidenceId),
}
```

These five outcomes are not equivalent.

In particular:

\[
\text{Not examined}
\neq
\text{Examined and absent}.
\]

An incomplete graph may support a particular witnessed obstruction. It cannot automatically support a claim of coarsest stable equivalence.

---

# 6. An experiment Gemini should conduct: separation depth

I would introduce a new mathematical observable:

\[
d_O(a,b)
=
\min\{
|w|:O(w(a))\neq O(w(b))
\}.
\]

This measures the shortest continuation required to expose an erased distinction.

For example, consider five states with observation and transition:

| State | Observation | \(g\) |
|---|---:|---|
| \(a\) | 0 | \(c\) |
| \(b\) | 0 | \(d\) |
| \(c\) | 0 | \(a\) |
| \(d\) | 0 | \(e\) |
| \(e\) | 1 | \(e\) |

For \(a,b\):

\[
O(a)=O(b),
\]

\[
O(g(a))=O(g(b)),
\]

but:

\[
O(g^2(a))\neq O(g^2(b)).
\]

Therefore:

\[
d_O(a,b)=2.
\]

A system that examines only direct operations concludes that the distinction is unnecessary.

A system that permits composition discovers otherwise.

Define the finite hierarchy:

\[
a\sim_n b
\iff
\forall |w|\leq n,\quad
O(w(a))=O(w(b)).
\]

Then:

\[
\sim_0\supseteq
\sim_1\supseteq
\sim_2\supseteq\cdots
\]

This could become the basis of a **bounded operational calculus** for Aleph, potentially connecting to your \(S^n\) work without assuming that the two constructions are already equivalent.

More interestingly, Aleph could study the distribution of separation depths across mathematical domains.

---

# 7. Gemini's mathematical ablation experiment is worth saving

The proposed ablation experiment attempts to remove recognizable traces of existing mathematical abstractions and determine whether Aleph reconstructs them.

Gemini selects two particularly interesting families:

| Suite | Target |
|---|---|
| B | Semigroup, Monoid, Group, Ring, Module |
| C | Filter, neighborhoods, continuity, convergence and almost-everywhere constructions |

The proposed implementation unfolds selected definitions, normalizes expressions, masks names, and scores resulting classes. 

However, the implementation does not actually remove these abstractions from the Lean environment.

The kernel operations still run against the original imported environment, and the proposal exports expressions derived from it.

Furthermore, targeted inductive structures are not generally removed by the definition-unfolding branches.

This is better described as **representation ablation**, not environment ablation.

### Separate four experiments

| Experiment | What is removed |
|---|---|
| A0 | Names only |
| A1 | Names and selected definitional wrappers |
| A2 | Named mathematical schemas and their recognizers |
| A3 | Selected declarations and their solution-bearing dependency cones |

A0 tests whether the system recognizes structure without familiar labels.

A1 tests whether it identifies underlying expressions.

A2 tests whether the system can reconstruct reusable abstractions.

A3 is the strongest discovery experiment, but requires carefully constructing an environment in which the target construction is genuinely unavailable to the discovery process.

The distinction matters because recognizing anonymized Mathlib machinery is not the same achievement as independently reconstructing it.

---

# 8. Gemini's name anonymization is not blind

The proposed harvester uses salted FNV-1a:

```lean
def fnv1a64 (salt : UInt64) (s : String) : UInt64 :=
  ...
```

It then writes the salt into the shard manifest.  Pasted text(20261214-024417).txt

A participant with the original corpus can construct a dictionary of candidate names and their salted hashes.

Moreover, stable anonymized names still preserve identity and frequency information.

That can be useful in some experiments, but it is not zero leakage.

The correct architecture should use an evaluator-controlled mapping:

```text
Original environment
        │
Trusted evaluator
        │
Opaque expression presentation
        │
Discovery engine
        │
Frozen predictions
        │
Independent verification
```

The evaluator retains the original identities. The discovery engine receives only the admitted presentation.

Even then, structural fingerprints and dependency leakage require auditing.

---

# 9. Independent check of Gemini's numerical examples

I executed the supplied Python Q16 NMI calculation and independently reconstructed the artificial two-shard refinement example from Gemini's JSON records.

## Arithmetic results

| Test | Gemini prediction | Independently reproduced |
|---|---:|---:|
| Perfect agreement | 10,000 bps | 10,000 bps |
| Complete collapse of two labels | 0 bps | 0 bps |
| Oversplit | 6,667 bps | 6,667 bps |
| Noisy classification | 6,190 bps | 6,190 bps |

## Synthetic shard example

| Quantity | Gemini prediction | Independent Python reconstruction |
|---|---:|---:|
| First shard nodes | 10 | 10 |
| Second shard nodes | 8 | 8 |
| Total unique nodes | 14 | 14 |
| Initial classes | 4 | 4 |
| Final classes | 5 | 5 |
| Filter-labelled declarations | 4 | 4 |
| Monoid-labelled declarations | 3 | 3 |
| NMI | 10,000 bps | 10,000 bps |

**These examples are numerically consistent.**

However, the fixture assigns different report labels to the successors of Monoid and Filter declarations in advance. The classification is effectively supplied by the synthetic transition table. 

That makes it a valid integration fixture.

It does not make it a mathematical rediscovery experiment.

---

# 10. The NMI evaluator can reward vacuous rediscovery

I also executed this additional case using Gemini's supplied Python code:

```python
compute_nmi_bps([("Filter", 1)] * 10)
```

Result:

```text
10000
```

All ten declarations have one gold label and occupy one discovered class.

This is the conventional treatment of identical constant partitions in some clustering implementations. But for Aleph's purposes it can misleadingly suggest perfect abstraction discovery.

Gemini's Rust implementation uses the same convention and computes a single pooled NMI score for Suites B and C.  

The current ANA-667 design explicitly requires degenerate measurements to remain unscored and the suites to be assessed separately.

The evaluator should distinguish:

```rust
enum MetricResult {
    Measured(EntropyMetrics),
    Degenerate,
    InsufficientCoverage,
    MissingGoldStandard,
    InvalidEvidence,
}
```

I would add a more important primary measurement:

\[
\boxed{
\text{Number of independently checked mathematical consumers enabled}
}
\]

A clustering score is at most indirect evidence of discovering an abstraction.

---

# 11. Merkle DAG: good idea, incomplete identity contract

Gemini correctly proposes hashing parents using child content digests rather than ephemeral node IDs.

That is a strong foundation for persistent structural sharing.

But the implementation contains several engineering and mathematical defects.

| Defect | Required change |
|---|---|
| Digest equality treated as structural equality | Compare canonical payloads |
| Unchecked `usize as u32` conversion | Checked capacity admission |
| Manifest not read during ingestion | Validate environment, schema and input digests |
| Different toolchain shards potentially merged | Explicit compatibility contract |
| Partial ingestion mutates persistent state | Transactional ingestion |
| Repeated ingestion duplicates declarations | Idempotent shard identity |
| Conflicting reports reconciled by numeric maximum | Preserve obstruction |
| Conflicting transitions reconciled by digest order | Preserve obstruction |
| Order-independent root asserted but not tested | Compare actual canonical roots |
| Custom JSON parser | Prefer established implementation or rigorous parser tests |

The ingestion method reads three JSONL files but does not validate the fourth, `manifest.json`. Its current test of ingestion order compares aggregate counts and scores without comparing the actual partition Merkle roots.  

The proposed JSON parser also accepts some invalid numeric syntax, silently overwrites duplicate object keys and rejects valid escaped Unicode surrogate pairs.  Pasted text (2)(20261214-024815).txt

I would not spend valuable reasoning tokens maintaining a custom JSON parser unless eliminating dependencies is itself an explicit project requirement.

---

# 12. A more radical idea: mathematics as an operational fingerprint

Instead of representing a mathematical object primarily through syntax:

\[
e,
\]

represent its finite observable behavior:

\[
\Phi_n(e)
=
\left(
O(w(e))
\right)_{|w|\leq n}.
\]

Two objects may have radically different syntax but identical operational fingerprints under a particular contract.

The fingerprint can grow only when a new demand requires it.

This suggests three different forms of compression.

| Compression | What is shared |
|---|---|
| Syntactic | Identical expression trees |
| Operational | Indistinguishable behavior |
| Constructive | Reusable mathematical construction |

The third is the most valuable.

For example, instead of discovering thousands of expressions that share a partition class, the engine discovers:

\[
\text{A construction } S
\]

with typed instantiations:

\[
S(\theta_1),S(\theta_2),\ldots,S(\theta_n).
\]

Each instantiation has its own evidence and remainder.

The result is not merely a smaller index.

It is a new piece of mathematical machinery.

---

# 13. What would rediscovering a monoid actually mean?

Suppose Aleph encounters mathematical structures involving:

\[
(\mathbb N,+,0),
\]

\[
(\mathbb N,\times,1),
\]

\[
(\mathrm{List}(A),++,[]).
\]

It could discover that they share obligations of the form:

\[
(a\star b)\star c=a\star(b\star c),
\]

\[
e\star a=a,
\]

\[
a\star e=a.
\]

That alone identifies a familiar common structure.

A stronger experiment asks Aleph to discover why those obligations are useful.

Suppose a new consumer requires:

\[
\operatorname{fold}(xs++ys)
=
\operatorname{fold}(xs)\star\operatorname{fold}(ys).
\]

Aleph must determine:

1. Which commitments are required.
2. Which distinctions can be erased.
3. Which operations descend.
4. Which general construction satisfies the consumer.
5. Whether the construction survives another independent mathematical family.

The discovery artifact should not merely be:

```text
Class 172 contains 4,817 expressions.
```

It should be something more like:

```lean
structure DiscoveredStructure (X : Type) where
  combine : X → X → X
  unit : X
  associative :
    ∀ a b c, combine (combine a b) c =
             combine a (combine b c)
  unit_left :
    ∀ a, combine unit a = a
  unit_right :
    ∀ a, combine a unit = a
```

Followed by independent checked instances and a general theorem enabled by that structure.

**The clustering is evidence for a proposal. The reusable construction is the mathematical discovery.**

---

# 14. The Omega Engine connection

The original fixed-terms rule says:

\[
\text{Retain exactly the distinctions that admitted continuations can expose.}
\]

But that rule cannot explain the first distinction.

If:

\[
O(x)=r
\qquad\forall x\in X,
\]

and every admitted operation is total, then:

\[
O(w(x))=O(w(y))
\qquad\forall x,y,w.
\]

The quotient collapses.

There is nothing inside that fixed contract capable of generating the first observable contrast.

This gives us two distinct computational activities:

### Obstruction removal

Given an admitted contrast, recover the distinctions required to preserve it.

### Structure creation

Introduce an additional admissible construction or comparison when the existing contract cannot express or satisfy a demand.

The first has a general mathematical theorem.

The second remains the research frontier.

Gemini's architecture currently implements the first approximately and assumes that sufficient scale will yield the second.

I would explicitly investigate the second rather than allow it to disappear into an MDL optimization routine.

---

# 15. Recommended Aleph architecture

```text
                    ALEPH
                      │
         ┌────────────┴────────────┐
         │                         │
    Evidence store           Demand store
         │                         │
    Syntax DAG              Typed consumers
         │                         │
    Occurrence DAG          Admitted contexts
         │                         │
         └────────────┬────────────┘
                      │
              Operational probes
                      │
               Obstruction DAG
                      │
         ┌────────────┴────────────┐
         │                         │
  Distinction refinement    Structure construction
         │                         │
         └────────────┬────────────┘
                      │
               Independent check
                      │
               Reusable schemas
                      │
                 Erasure tests
                      │
             Independent consumers
                      │
               Compression ledger
```

The existing Python engine can remain the transparent reference implementation.

Rust provides scalable deterministic computation.

Lean supplies independent mathematical verification.

The LLMs propose constructions and counterexamples without possessing promotion authority.

---

# 16. Proposed research sequence

| Stage | Development | Priority |
|---|---|---|
| IR-001 | Generic descent theorem | Critical |
| IR-002 | Actual component identity and dependency repair | Critical |
| IR-003 | Syntax/occurrence/judgment separation | Critical |
| IR-004 | Typed operational probes | Critical |
| IR-005 | Unknown-frontier calculus | Critical |
| IR-006 | Conflict-preserving interning | Critical |
| IR-007 | Separation-depth calculus | High |
| IR-008 | Independent refinement certificates | High |
| IR-009 | Context-sensitive Merkle DAG | High |
| IR-010 | Obstruction DAG | High |
| IR-011 | Mathematical schema representation | High |
| IR-012 | First independent schema discovery | High |
| IR-013 | Controlled ablation experiments | Experimental |
| IR-014 | Exact restricted MDL theorem | Experimental |
| IR-015 | Verified proof compression | Experimental |
| IR-016 | Large-scale prospective corpus intake | Later |

I would prefer sixteen small, independently replayable developments to one enormous AI-generated crate.

---

# 17. Next prompt for Gemini

I would not ask Gemini to generate more infrastructure yet. I would ask it to attack the mathematical architecture it has already proposed.

# MUSE-IR-007 — The obstruction of the obstruction engine

AuthorityEffect: None.

You previously proposed a Lean expression harvester, a Merkle expression DAG, a Rust shard merger, a Myhill–Nerode partition refiner, mathematical ablation and an integer MDL/NMI evaluator.

Your implementation contains a fundamental contradiction.

When two occurrences interned into the same node produce distinct operational successors, your merger selects one successor by digest order.

You have discovered an obstruction and subsequently destroyed it.

Do not extend the existing crate until you resolve this contradiction mathematically.

## Problem 1 — Identity

Distinguish:

- Syntactic identity.
- Occurrence identity.
- Contextual identity.
- Typed judgment.
- Definitional equality.
- Operational equivalence.

Construct the smallest counterexamples showing why these cannot generally be represented by a single NodeId.

Include de Bruijn variables in different binder contexts and identical expression syntax in distinct environments.

## Problem 2 — Obstruction-preserving admission

Design an interning calculus in which conflicting reports and conflicting successors produce persistent witnessed obstructions.

Never select a successor merely because its digest is smaller.

Determine the minimum additional information required to repair each example.

Prove the relevant descent obstruction theorem in core Lean.

## Problem 3 — Partial knowledge

Distinguish defined transitions, observed refusals, outside-domain operations, unknown transitions and failed evaluations.

Formalize what a partially explored transition system can establish.

In particular, determine which separating witnesses survive incomplete exploration and which minimality claims require closure.

## Problem 4 — Separation depth

Define bounded continuation equivalence and minimum separating continuation length.

Construct finite systems requiring separation depths 1 through 8.

Implement a small exhaustive Python checker.

Prove bounded refinement monotonicity in Lean.

Investigate whether separation depth itself provides a useful structural invariant.

## Problem 5 — Mathematical schema discovery

Do not rediscover mathematics merely by assigning expressions to equivalence classes.

Construct a reusable schema from an operational obstruction.

The schema must contain a recognizer, constructor, decoder, preservation obligation and explicit remainder.

Demonstrate its applicability to an independent mathematical family.

## Problem 6 — Genuine ablation

Distinguish name masking, definitional unfolding, schema removal and removal of solution-bearing dependency cones.

Design an experiment that prevents the discovery engine from consulting the very abstraction it is supposed to reconstruct.

Do not claim rediscovery based solely on NMI.

## Problem 7 — The limits of the construction rule

Prove that constant observation with total operations cannot generate its own first observable distinction.

Investigate the smallest extension capable of admitting a new comparison without presupposing a global observer or universal mathematical container.

Separate what is derived from what is admitted.

## Deliverables

Produce mathematics first.

Then provide the smallest executable Python examples and core Lean proofs.

Rust design follows only after the mathematical contracts survive the counterexamples.

Limit new infrastructure. Do not perform the large corpus harvest.

Classify every result as PROVED, FINITELY CHECKED, MEASURED, CONJECTURED, REFUTED or OPEN.

Conclude with the smallest surviving obstruction that the proposed engine cannot remove.

---

# Final assessment

I would keep Gemini's more ambitious ideas in the research programme. In particular, I would prioritize these five:

| Idea | Research value |
|---|---:|
| Mathematical ablation | Very high |
| Operational fingerprints | Very high |
| Obstruction-preserving interning | Foundational |
| Cross-domain schema discovery | Very high |
| Verified constructive proof compression | Very high |

The most interesting possible outcome is not that Aleph compresses 190,000 Lean files into 10,000.

It is that Aleph discovers a construction once, establishes precisely why it is needed, and subsequently recognizes where that construction can replace independently developed mathematics.

That would be substantially different from accumulating millions of AI-generated Lean proofs.

**The unit of accumulation should be reusable mathematical knowledge, not verified lines of code.**

**Review limitations:** PR #1294 remains unchanged at the previously reviewed commit. I inspected both Gemini submissions, refreshed the GitHub PR, executed the supplied Python arithmetic, and independently reconstructed its synthetic shard-refinement example. Lean and Rust toolchains are unavailable in this execution environment, so neither proposed implementation was compile-tested. I did not modify or merge the PR. The architectural changes above are proposals, not established results.