# The Anomalon Project
## The fundamental question

**How can a system learn, from its own failures, which distinctions a demand forces it to make and which distinctions its present way of asking the question has imposed?**

A harder version turns the question back on the system. Can it change the way it represents a problem, the tests it uses to judge a solution, and eventually the way it learns, while still being able to account for what it promised, what it changed and what it lost?

We are building **a system that learns how to represent its own problems**. Its most valuable output may be a new way of asking a whole family of questions that makes their answers easier to construct and check.

The product of a successful run should survive the run. When somebody else poses a problem in an unfamiliar form, Omega should recognize which earlier failure matters, recover the operation that repaired it and show why it applies here. The system should also recognize when a superficially identical problem requires a different answer.

**The ambition is to learn how to represent a problem so that the difficulty of solving it changes.**

## Where does the observer come from?

Before asking how much information a representation contains, ask **who can make which distinction, by what means, and on what terms?**

Anomalon starts with a demand and whatever presentation is actually available. A report is what a particular reading of that presentation makes available for use. An admission records what the parties allow to count. Assuming a reader, a persistent object, a comparison, a shared clock or a common space can silently supply part of the answer. Whenever one does, the system owes an account of where it came from.

The attached foundations make four different contributions.

- **PreMark.** Give a reader inputs indexed by a shape and require its reading to commute with every change of output type by a function. The reader is already evaluating at a particular slot. Feed it the identity and it reveals the slot. There is no such reader on the empty shape. Even this very spare notion of reading carries a commitment. [1]
- **Mark.** One exhibited token gives us something to read. It supplies no second case. The difference between no presentation and a presentation with one possibility matters before we count anything else. [2]
- **Relation.** A comparison produces a result. A criterion says what counts as sameness. If two criteria disagree on that result, a single unqualified verdict cannot give both judgments. A witnessed difference requires actual endpoints and the relation that separates them. [3]
- **MinusOne.** Begin locally with an occurrence, two roles and a hit or miss. State which ports may be linked. Wiring two occurrences together and finding them indistinguishable under the available reports are different claims. A miss has a witness. Silence supplies neither verdict. [4]

These are complementary models. Lean supplies types, functions, equality and logic to express them. The deeper ambition of Aleph is to make every such commitment visible at the point where the mathematics needs it. A Lean proof can expose the price of an assumption even when Lean itself uses that assumption.

## Presentation irreducibility

> Is the apparent necessity of performing a computation intrinsic to the demand, or is it an artifact of the presentation through which we have expressed that demand?

Call a presentation **irreducible for a demand under specified changes** if it is adequate and every permitted strict coarsening loses some required distinction. A strict coarsening merges cases the presentation currently separates. To justify irreducibility, exhibit what would break under each possible further merge or give a proof covering them all. Failure to find a smaller presentation leaves the question open.

There may be several incomparable irreducible presentations. To claim a **least** one, show that every adequate alternative preserves all the distinctions it makes. To claim a **cheapest** one, also specify what is being charged. The fewest distinctions, the shortest description and the least work can give three different answers.

### What the system must preserve

Once a comparison domain has been supplied, let `P(x)` be the retained report. Let `D` contain the protected questions and `T` the allowed changes. In a deterministic setting, write `w` for any permitted finite sequence of changes, including doing nothing. Let `observe(d,w,x)` include every outcome the agreement protects, including refusal and, when required, its reason and cost.

```text
P(x) = P(y)  implies  observe(d,w,x) = observe(d,w,y)
                       for every d in D and every allowed w.
```

This is a design contract for one supplied setting. It makes the idea of a bad representation precise. **One pair, one demand and one continuation with incompatible answers identify exactly what the report erased.** This is a projection obstruction. Processing the same report again cannot recover the missing distinction. A repair must get it from somewhere. [4–6]

The converse gives us a target. Group together precisely those cases that agree under every protected observation. In this setting that grouping gives the coarsest adequate distinction pattern. Describing the grouping leaves open how to discover it, realize it in the permitted language and reconstruct an answer efficiently. Even the existence proof for a decoder on realized reports in `SymbolGame.lean` uses classical choice. The file separately shows how to decode given a way to recover a representative. [5]

Three kinds of change have different obligations.

| Change | What survives | What Omega owes |
|---|---|---|
| A new presentation of the same demand | The original success criterion | A translation and replay that recover the required result under the original terms. |
| A new operation on an existing presentation | Every protected continuation | A preservation argument, or the first separating continuation found. Include the case where only one side refuses. |
| A new or revised demand | The record of what the previous answer established | Retain the old demand by name. Recheck the new demand, recover missing evidence or state exactly why the old representation is insufficient. |

A useful diagnostic is to ask which row a proposed simplification belongs to. If it succeeds only because the question got easier, record the new demand and leave the old one open. Preserve the ability to answer a changed question even when the answer itself must change.

### The limit that gives the project its shape

The result that most directly constrains the design is `all_boolean_demands_iff_injective`. When equality on the input is decidable, a report supports **every** Boolean question exactly when it never identifies distinct inputs. For any two different inputs, asking “is this the first one?” separates them. [5]

That leaves enormous room for compression. A compact rule can regenerate thousands of distinct results. A shared derivation can replace thousands of copies. A representation can preserve every distinction while eliminating repeated work. But if we promise to answer arbitrary future questions, every distinction must remain recoverable somewhere. The decoder, retained sources, exceptions and outside services all count.

**What can we stop storing repeatedly because we have learned how to reconstruct it?** That is the engineering opportunity. It does not require a universal shortest-program algorithm or a claim that all computations admit shortcuts.

## What counts as learning?

The unit of learning is **a reusable change in what the system knows to distinguish**. The clearest evidence is a difference in its next decision.

Here is what a successful cycle would look like. The engine once accepted a representation that hid a distinction. It retained the original demand, the presentation, the operation that exposed the loss and the two incompatible outcomes. It learned how to obtain the missing distinction. Now a new problem arrives under different names, in a different order or through another formalism. The engine recognizes the same obstruction, applies the repair under matching terms, and checks the result. When the terms differ, it can explain why the old repair does not apply.

That gives each part of the project a specific job in one system.

| Part | Responsibility in the intended system |
|---|---|
| **Aleph and Witnessed Difference** | State what has been supplied, what can be distinguished and what justifies identifying two occurrences. |
| **Symbol Game and rewriting** | Give the system a language for changing its own presentations. Expose the meaning of each change through protected questions and possible future operations. |
| **AlephIR** | Retain the shared construction, the terms under which it works, its exceptions, provenance, credit and the means of reconstruction. |
| **Lift and Forget** | Enrich a representation from a named source when it lacks a distinction. Remove structure when replay shows the remaining representation suffices. Record the loss on any partial return. |
| **Discrete Deformation Calculus** | Describe what changed, what the change cost, what it repaired and which residuals remain. |
| **Operads and antibodies** | Compose operations whose inputs and outputs match. Turn failures into conditions on reuse, linked to the prompt, context and evidence that produced them. |
| **Woland and the Retinue** | Hella screens the request. Begemot proposes alternatives. Koroviev tries to separate cases they merge. Woland weighs the challenge and routes the result to review. |
| **Omega Engine** | Execute the process, bind evidence to the original demand and candidate, preserve the history and submit changes to its own rules to the same scrutiny. |

This is the architecture we intend to finish. The seven files establish parts of it. The team may use a language model to propose a transformation. The system must be able to reject the proposal, remember why and replay a valid alternative without trusting its author.

This is why reconstruction matters more than classification or decomposition. Classifying a proof names its family. Decomposing it identifies its parts. Reconstructing it shows which parts the system can supply again, and varying the terms reveals where that construction stops working.

### Where the code already connects

In the integer triangle model, Omega proves a lower bound on the remaining error and constructs a potential attaining it. The Sieve recomputes the error against the original terms. This is the form of an answer we want at larger scales. **Show what cannot be removed, then exhibit a construction that leaves exactly that much.** The theorem concerns that model and its specified measure of error. [7]

There is also a direct connection between observation and repair. Omega's `Membrane.grow` adds an admitted observation to an existing report. The Symbol Game defines the pairs of cases a report confuses. Combining the two gives a precise answer to a development question.

> **When has a new observation fixed the representation for a question?** Exactly when it separates every pair the old report confused that needs different answers to that question.

I checked this implication in both directions in Lean using the supplied files. The proof appears below. It explains why repairing the pair that first exposed a failure can still leave the system wrong. It also gives the opponent a precise job. Find **another** pair the proposed repair still confuses.

The present boundary is visible in the source. Omega can retain prior errors and flag an unchanged candidate by hash. It also defines a threshold for recurring failure patterns. Neither result shows that an unfamiliar presentation will be recognized as the same mistake. In the attached `OmegaEngine.lean`, the observation extension is live code. The associated audit, probe proposal and recursive driver in that section are commented drafts. Discovering the right observation and reusing it safely across problems is the step that would turn those pieces into a learning system. [7]

## What should come out of a hundred thousand Lean files?

**A smaller body of mathematics from which the demanded results can be rebuilt, together with a precise account of what remains independent.**

Start with the whole corpus. Preserve its declarations, dependencies, assumptions, versions and attribution as the reference. Identify which conclusions the corpus actually supports. Where its authors had different aims, keep those aims separate. A dependency graph alone cannot tell us what all the authors meant to solve.

AlephIR should expose the common constructions behind differently presented proofs. For each shared construction, say which hypotheses it consumes, which conclusions it generates, which transformations preserve it and where it stops working. A proof that does not fit is valuable. It may be the only place the corpus uses a distinction the proposed reduction would erase.

The deliverable is a **reconstructible account of the corpus**. A reader can ask for the central mathematical result, expand it into its dependencies, recover a checked proof, or change a hypothesis and learn exactly which conclusions lose support. Recovering a proof of the original proposition, recovering the author's particular proof and recovering the original source bytes are three different demands. Report them separately.

Count the full cost of the shared rules, retained libraries, residual proofs, external lookups, search and replay. Keep every failed, skipped and unsupported declaration visible. An index that points back to the complete corpus is useful for retrieval. Its size alone tells us nothing about how much mathematics the system learned to regenerate.

## Will it be revolutionary?

**It could be. The decisive capability is transfer.** Can a failure in one body of mathematics teach the system a change of representation that makes a different body of mathematics easier to reconstruct?

The strongest demonstration would be a later corpus whose authors, vocabulary and proof structure differ from the first. Give the same engine the same inputs and resources with and without its accumulated repairs. Show which new proofs it recovers, which false identifications it prevents, what it costs and which earlier failure explains the improvement. Remove the relevant learned operation and show what advantage disappears. Include a case where applying the old lesson would be wrong.

If the benefit survives those changes and compounds as the system works, a mathematical library becomes a means of improving how the next library is understood. That would change what we get from formalizing mathematics. We would accumulate both checked results and **checked ways of reorganizing future problems**.

The seven files give this ambition mathematical substance. They establish neither a universal minimum nor a demonstrated advantage across corpora. The question that decides the project is the one the system should be able to answer about itself.

> **What can you now reconstruct, under a change you have never seen, because of something you once got wrong?**

---

## Technical notes and evidence

**AuthorityEffect: None.** The following references are to the seven supplied files. All seven compiled in a temporary workspace under Lean 4.35.0. The two large consolidations name 4.33.0 as their target. The review used 4.35.0 and encountered warnings, including deprecations and unused bindings. A separate check imported all seven together. Compilation checks active declarations. It cannot execute commented drafts, validate external services or establish that a declared policy has been deployed.

1. **`0.0.0.0.0.PreMark.lean`, lines 22–49.** `representation`, `possible`, `noAnonymousChoice` and `no_empty_reader`. The naturality requirement and the input shape are supplied.
2. **`0.0.0.0.0.Mark.lean`, lines 30–87.** `EmptyCarrier.no_witness`, `Mark.no_two_cases` and `Mark.only_read`.
3. **`0.0.0.0.1.Relation.lean`, lines 35–101, 150–199 and 220–245.** `criterion_disagreement_no_unindexed` and `mark_no_witnessed`. Progress through stricter criteria alone gives no completion certificate. `finite_nested_attains_infCriterion` supplies a classical existence result for nested stages with a survivor at each stage **on a fixed finite list**. It gives no stopping time.
4. **`0.0.0.0.0.MinusOne.lean`, lines 20–33, 74–97, 199–224, 501–508 and 687–700.** `LocusEq`, `primitive_obstruction_forces_distinct_loci`, the oriented Boolean bridge and `scope_not_decodable`. The host supplies token types, verdicts and the gluing relation.
5. **`SymbolGame.lean`, lines 119–160, 211–302, 420–451 and 693–726.** `DemandRewrite`, `LiftForget`, `unique_realized_decoder_iff`, `decode_with_section_correct`, `obstruction_survives_postprocessing`, `stable_preserves_word_report_and_cost`, `joint_coarsest` and `all_boolean_demands_iff_injective`. Round-trip recovery is required on the old image. The cost theorem assumes one-step stability. Neither assumption is automatic.
6. **`Rewriting.lean`, lines 70–81 and 699–754.** `forcedLift`, `replayNecessary`, `future_of_stable`, `refusal_separates` and `path_preserves_future`. The partial-action model observes failure versus success. Distinct refusal reasons require richer observations.
7. **`OmegaEngine.lean`, lines 65–143, 209–254, 303–355, 796–848, 10762–10830, 12762–12914 and 13076–13109.** The triangle result, scoped receipts, repair versus licensed extension, scars, membrane and antibody threshold. A receipt supplies no independent grant of authority. A search budget running out supplies no proof of impossibility.

### Checked connection between Omega and the Symbol Game

This short lemma was written for this review. It assumes an admitted probe and decidable equality on answers. It covers a single question over the supplied world. It neither searches for the probe nor certifies its cost or minimality. For future behavior, the question must include the protected continuations or be accompanied by a stability argument. Lean reported only `propext` for this lemma.

```lean
import Aleph.«0.0.0.0.1.Relation»
import Aleph.«0.0.0.0.0.MinusOne»
import Rewriting
import SymbolGame
import OmegaEngine

open OmegaEngineCoherent OmegaEngineCoherent.Membrane SymbolGame

theorem probe_repairs_iff {W : World} {Y : Type} [DecidableEq Y]
    (c : Cell W) (p : W.X → W.V) (hp : W.Req p) (q : W.X → Y) :
    FiberConstant (present (grow c p hp)) q ↔
      ∀ x y, Obstructs (present c) q x y → p x ≠ p y := by
  have split (x y : W.X) :
      present (grow c p hp) x = present (grow c p hp) y ↔
      p x = p y ∧ present c x = present c y := by
    simp only [present, project, grow, List.map_cons, List.cons.injEq]
  constructor
  · intro good x y clash same
    exact clash.2 (good x y ((split x y).mpr ⟨same, clash.1⟩))
  · intro separates x y same
    obtain ⟨hp', old⟩ := (split x y).mp same
    by_cases h : q x = q y
    · exact h
    · exact (separates x y ⟨old, h⟩ hp').elim
```
