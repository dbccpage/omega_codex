# The Anomalon Project
## The fundamental question

**How can a system learn, from its own failures, which distinctions a demand forces it to make and which distinctions its present way of asking the question has imposed?**

A harder version turns the question back on the system. Can it change the way it represents a problem, the tests it uses to judge a solution, and eventually the way it learns, while still being able to account for what it promised, what it changed and what it lost?

We are building **a system that learns how to represent its own problems**. Its most valuable output may be a new way of asking a whole family of questions that makes their answers easier to construct and check.

The product of a successful run should survive the run. When somebody else poses a problem in an unfamiliar form, Omega should recognize which earlier failure matters, recover the operation that repaired it and show why it applies here. The system should also recognize when a superficially identical problem requires a different answer.

**The ambition is to learn how to represent a problem so that the difficulty of solving it changes.**

**The decisive question for transfer** is what Omega must learn about the correspondence between two presentations to carry a lesson from one to the other. Can it obtain just that much, from evidence available before it knows the answer?

A proof that someone could solve every version with the right interpretation can hide the whole job of learning. Put the interpreter inside the question. What can **one** system do when it sees only what the presentation actually gives it?

## Where does the observer come from?

Before asking how much information a representation contains, ask **who can make which distinction, by what means, and on what terms?**

Anomalon starts with a demand and whatever presentation is actually available. A report is what a particular reading of that presentation makes available for use. An admission records what the parties allow to count. Assuming a reader, a persistent object, a comparison, a shared clock or a common space can silently supply part of the answer. Whenever one does, the system owes an account of where it came from.

The attached foundations make four different contributions.

- **PreMark.** Give a reader inputs indexed by a shape and require its reading to commute with every change of output type by a function. The reader is already evaluating at a particular slot. Feed it the identity and it reveals the slot. There is no such reader on the empty shape. Even this very spare notion of reading carries a commitment. [1]
- **Mark.** One exhibited token gives us something to read. It supplies no second case. The difference between no presentation and a presentation with one possibility matters before we count anything else. [2]
- **Relation.** A comparison produces a result. A criterion says what counts as sameness. If two criteria disagree on that result, a single unqualified verdict cannot give both judgments. A witnessed difference requires actual endpoints and the relation that separates them. [3]
- **MinusOne.** Begin locally with an occurrence, two roles and a hit or miss. State which ports may be linked. Wiring two occurrences together and finding them indistinguishable under the available reports are different claims. A miss has a witness. Silence supplies neither verdict. [4]

These are complementary models. Lean supplies types, functions, equality and logic to express them. The deeper ambition of Aleph is to make every such commitment visible at the point where the mathematics needs it. A Lean proof can expose the price of an assumption even when Lean itself uses that assumption.

### What persists when the presentation changes?

A single occurrence can warrant a positive judgment. A separating witness needs two cases. Neither fact gives us a persistent bearer across encounters. Keep the occurrence, the role it plays, the criterion used to recognize it and the evidence linking it to a later role distinct. A criterion may be reusable even where no individual object can be tracked. Symmetry can preserve the fact that two roles differ while leaving open which one corresponds to which.

Call a proposed correspondence a **bridge**. Say who supplied it, which alternatives remain possible, what the engine can actually see and what the checker can establish. When two local accounts can be renamed independently, position in a file supplies a bridge only if the agreement protects position. Learning an arbitrary orientation by habit gives no warrant for carrying it across a renaming. [8]

## Presentation irreducibility

> Is the apparent necessity of performing a computation intrinsic to the demand, or is it an artifact of the presentation through which we have expressed that demand?

Call a presentation **irreducible for a demand under specified changes** if it is adequate and every permitted strict coarsening loses some required distinction. A strict coarsening merges at least one previously separated pair and splits none. Compare adequate proposals under the same demand, access rules and budget. To justify irreducibility, exhibit what would break under each possible further merge or give a proof covering them all. Failure to find a smaller presentation leaves the question open.

There may be several incomparable irreducible presentations. To claim a **least** one, show that every adequate alternative preserves all the distinctions it makes. To claim a **cheapest** one, also specify what is being charged. The fewest distinctions, the shortest description and the least work can give three different answers.

### What the system must preserve

Once a comparison domain has been supplied, let `P(x)` be the retained report. Let `D` contain the protected questions and `T` the allowed changes. In a deterministic setting, write `w` for any permitted finite sequence of changes, including doing nothing. Let `observe(d,w,x)` include every outcome the agreement protects, including refusal and, when required, its reason and cost.

```text
P(x) = P(y)  implies  observe(d,w,x) = observe(d,w,y)
                       for every d in D and every allowed w.
```

This is a design contract for one supplied setting. It makes the idea of a bad representation precise. **One pair, one demand and one continuation with incompatible answers identify exactly what the report erased.** This is a projection obstruction. Processing the same report again cannot recover the missing distinction. A repair must get it from somewhere. [4–6]

For fixed, exact observations the converse gives us a target. Group together precisely those cases that agree under every protected observation. In this setting that grouping gives the coarsest adequate distinction pattern. To run operations directly on these groups, also prove that replacing a representative preserves each operation’s availability and resulting group. For deterministic actions this follows when the tests observe availability and include each permitted action followed by every relevant continuation. For composition in several slots, check substitution in every slot. Describing the grouping leaves open how to discover it, realize it in the permitted language and reconstruct an answer efficiently. Even the existence proof for a decoder on realized reports in `SymbolGame.lean` uses classical choice. The file separately shows how to decode given a way to recover a representative. [5]

This comparison takes place in the mathematics used to audit a proposal. It supplies cases, domains, permitted changes and equality for the audit. None of those supplies Omega with a way to recognize a case at run time. A quotient can be exact and still be as hard to compute as the answer. A probe that reads the answer solves the separation condition by construction. Charge it as an answer source.

Three kinds of change have different obligations.

| Change | What survives | What Omega owes |
|---|---|---|
| A new presentation of the same demand | The original success criterion | A translation and replay that recover the required result under the original terms. |
| A new operation on an existing presentation | Every protected continuation | A preservation argument, or the first separating continuation found. Include the case where only one side refuses. |
| A new or revised demand | The record of what the previous answer established | Retain the old demand by name. Recheck the new demand, recover missing evidence or state exactly why the old representation is insufficient. |

A useful diagnostic is to ask which row a proposed simplification belongs to. If it succeeds only because the question got easier, record the new demand and leave the old one open. Preserve the ability to answer a changed question even when the answer itself must change.

When both presentation and demand change, keep both versions. Where meaningful, replay the old demand on the new presentation and the new demand on the old presentation. This separates a broken translation from a strengthened requirement. If either comparison is undefined, record the missing bridge. An improved score under successive criteria does not settle the exact demand. [3]

### When two reports help each other

The sixth round gives a precise example of the problem a learning system inherits. Read the three positions as roles local to each account. The first report reads `001`, the second `011`, and the demanded answers on the first side are `010`. A bridge `b` pairs role `i` with role `b(i)`. The reader receives the pair of reported bits. Here `102` means role 0 goes to 1, role 1 to 0 and role 2 to 2. [8]

| What the reader gets | What it can recover |
|---|---|
| One known bridge among `012, 021, 102, 201` | Each of these four allows exact recovery. |
| Even full knowledge of bridge `120` or `210` | Roles 0 and 1 still collide. The demand separates them. |
| The promise that one of the four good bridges was used | With `012` at role 0 and `102` at role 1 the report is `(0,0)` in both cases. The answers are 0 and 1. |
| That promise plus the single bit identifying which first-side role meets second-side role 0 | One decoder works for all four. If the first bit of the report is 1 return 0. Otherwise return the extra bit when the second report is 0, and its complement when it is 1. |

**The full correspondence is unnecessary. Its relevant part is indispensable.** Among fixed labels attached to the four bridges, one bit is sufficient and a constant label fails. The bit is a specification of what is missing. The engine still owes a source for it and evidence for the four-bridge promise. A system handed the bit and a system that discovers how to obtain it have accomplished different things.

**Here is a way to obtain it.** Suppose the first account can designate its own role 0, and the second account answers a query about its partner under the **same** bridge. Read the second report there. On the four good bridges this answer is exactly the missing bit. It asks for a local report, never the target answer. If the promise is unavailable, read the partners of roles 0 and 1. The outcomes `01` and `10` identify the two decoder settings. Outcome `11` exposes the local collision. Outcome `00` contradicts the assumed model. Losing the role labels or changing the bridge between calls can invalidate the receipt.

This gives a sharp cost for a reusable audit before any particular case arrives. Three outcomes must be distinguished, so one binary query cannot suffice in the worst case. Two suffice. Without a warranted way to address those roles and keep the bridge fixed, this construction is unavailable. **The thing to carry forward is the procedure for recovering the bit and checking its preconditions. Copying yesterday’s bit can give precisely the wrong answer.** [8]

More generally, two bridges conflict if they can yield the same visible report and require different exact answers, possibly at different roles. A visible label attached to a bridge suffices exactly when it separates every conflict. A bridge in conflict with itself needs a richer local report or a change in the agreement. For finitely many bridges with no self-conflicts, the fewest unrestricted labels equal the chromatic number of the conflict graph. Every successful labeling colors adjacent bridges differently and every such coloring permits a decoder. This counts labels. It says nothing about how to acquire them. [9]

### When several answers would be right

A demand for a checked proof usually admits many terms. For each possible case, specify which outputs the agreed checker accepts. Include the exact claim, permitted assumptions and any required evidence. Compare outputs in a supplied common language, such as reconstruction instructions with a specified local interpreter. Charge the interpreter and any local information it can see.

> **One answer can be chosen from the visible report exactly when all cases giving that report share at least one acceptable answer.** [9]

For exact answers this reduces to the pair test. For several answers it changes the foundation. Suppose three indistinguishable cases allow respectively `{1,2}`, `{0,2}` and `{0,1}`. Each pair has a common answer. The three together have none. A challenger must be able to return the entire incompatible group, with evidence that no answer works across it. For an infinite domain a finite witness may be unavailable.

The same example has three different irreducible partitions, each merging one pair. No adequate partition is coarser than all three. So even with **every** partition allowed, “the representation” need not be unique. For a finite family of acceptable answers this can be checked by intersection. A constructive solver must actually find and check the shared answer. If a case has no acceptable answer, exposing the entire case still cannot satisfy it. If there are no cases, correctness on realized reports is vacuous.

A refusal is a protected outcome when the agreement requires it, and an unresolved demand when the agreement requires a proof. Record which. A system that always refuses has learned nothing about reconstruction.

### The limit that gives the project its shape

The result that most directly constrains the design is `all_boolean_demands_iff_injective`. When equality on the input is decidable, a report supports **every** Boolean question exactly when it never identifies distinct inputs. For any two different inputs, asking “is this the first one?” separates them. [5]

That leaves enormous room for compression. A compact rule can regenerate thousands of distinct results. A shared derivation can replace thousands of copies. A representation can preserve every distinction while eliminating repeated work. But if we promise to answer arbitrary future questions, every distinction must remain recoverable somewhere. The decoder, retained sources, exceptions and outside services all count.

**What can we stop storing repeatedly because we have learned how to reconstruct it?** That is the engineering opportunity. It does not require a universal shortest-program algorithm or a claim that all computations admit shortcuts.

## What counts as learning?

The unit of learning is **a reusable change in what the system knows to distinguish**. The clearest evidence is a difference in its next decision.

Here is what a successful cycle would look like. The engine once accepted a representation that hid a distinction. It retained the original demand, the presentation, the operation that exposed the loss and the two incompatible outcomes. It learned how to obtain the missing distinction. Now a new problem arrives under different names, in a different order or through another formalism. The engine recognizes the same obstruction, applies the repair under matching terms, and checks the result. When the terms differ, it can explain why the old repair does not apply.

A reusable lesson must say **when to intervene and when to leave the next problem alone**. Retain the original conflict, the admissible source of extra evidence, the repair, its cost, its scope and a case where reuse would fail. Keep the prompt and the context that produced it. An antibody is useful when the next presentation activates the right condition without the original labels.

At every step, two cases with the same visible history must receive the same next decision from a deterministic policy. The policy can ask an allowed question, try a construction, return a checked answer or report a specific obstruction. A question can change the case. Account for the change, the response, the remaining budget and the obligations that survive. An answer may exist for each hidden case while no safe first move exists for the reader. [9]

Distinguish a witnessed failure of this report, a proof against every allowed repair, and a search that ran out of time. The first challenges one candidate. The second needs a reason covering the whole class, possibly a different witness for each competitor. The third leaves the case open. A successful check establishes only what was checked on the bound payload. Permission to use the result is a separate decision.

That gives each part of the project a specific job in one system.

| Part | Responsibility in the intended system |
|---|---|
| **Aleph and Witnessed Difference** | State what has been supplied, what can be distinguished and what justifies identifying two occurrences. |
| **Symbol Game and rewriting** | Give the system a language for changing its own presentations. Expose the meaning of each change through protected questions and possible future operations. |
| **AlephIR** | Retain the shared construction, the terms under which it works, its exceptions, provenance, credit and the means of reconstruction. |
| **Lift and Forget** | Enrich a representation from a named source when it lacks a distinction. Remove structure when replay shows the remaining representation suffices. Record the loss on any partial return. |
| **Discrete Deformation Calculus** | Describe what changed, what the change cost, what it repaired and which residuals remain. |
| **Operads and antibodies** | Compose operations whose inputs and outputs match. Turn failures into conditions on reuse, linked to the prompt, context and evidence that produced them. |
| **Woland and the Retinue** | Hella screens the request. Begemot proposes three candidates. Koroviev seeks merged cases with incompatible obligations and challenges the source of each repair. Woland weighs the challenge and routes the result to review. |
| **Omega Engine** | Execute the process, bind evidence to the original demand and candidate, preserve the history and submit changes to its own rules to the same scrutiny. |

This is the architecture we intend to finish. The seven files establish parts of it. The team may use a language model to propose a transformation. The system must be able to reject the proposal, remember why and replay a valid alternative without trusting its author.

This is why reconstruction matters more than classification or decomposition. Classifying a proof names its family. Decomposing it identifies its parts. Reconstructing it shows which parts the system can supply again, and varying the terms reveals where that construction stops working.

### Where the code already connects

In the integer triangle model, Omega proves a lower bound on the remaining error and constructs a potential attaining it. The Sieve recomputes the error against the original terms. This is the form of an answer we want at larger scales. **Show what cannot be removed, then exhibit a construction that leaves exactly that much.** The theorem concerns that model and its specified measure of error. [7]

There is also a direct connection between observation and repair. Omega's `Membrane.grow` adds an admitted observation to an existing report. The Symbol Game defines the pairs of cases a report confuses. Combining the two gives a precise answer to a development question.

> **When has an admitted observation fixed a report for one exact, deterministic question in a fixed world?** Exactly when it separates every pair the old report confused that needs different answers to that question.

I checked this implication in both directions in Lean using the supplied files. The proof appears below. It explains why repairing the pair that first exposed a failure can still leave the system wrong. It also gives the opponent a precise job. Find **another** pair the proposed repair still confuses. If the alignment is hidden, include it in the cases the challenger ranges over. If several answers are allowed, test the entire group sharing a report.

The Symbol Game supplies a model for how much a good lesson can accomplish. To count overlapping occurrences of a fixed nonempty pattern in any surrounding text, summarize a block by what it does to each possible incoming partial match. Store the outgoing partial match and the number of completions. If two summaries differ, a prefix reaches the differing row and a suffix can expose any difference in the outgoing match. The summary therefore retains exactly the distinctions required by this family of continuations. Change the counting rule or the protected pattern and the argument must be reopened. This is a mathematical example of the intended standard for a learned representation. [10]

The present boundary is visible in the source. Omega can retain prior errors and flag an unchanged candidate by hash. It also defines a threshold for recurring failure patterns. Neither result shows that an unfamiliar presentation will be recognized as the same mistake. In the attached `OmegaEngine.lean`, the observation extension is live code. The associated audit, probe proposal and recursive driver in that section are commented drafts. Discovering the right observation and reusing it safely across problems is the step that would turn those pieces into a learning system. [7]

## What should come out of a hundred thousand Lean files?

**A smaller body of mathematics from which the demanded results can be rebuilt, together with a precise account of what remains independent.**

Start with the whole corpus. Preserve its declarations, dependencies, assumptions, versions and attribution as the reference. Identify which conclusions the corpus actually supports. Where its authors had different aims, keep those aims separate. A dependency graph alone cannot tell us what all the authors meant to solve.

AlephIR should expose the common constructions behind differently presented proofs. For each shared construction, say which hypotheses it consumes, which conclusions it generates, which transformations preserve it and where it stops working. A proof that does not fit is valuable. It may be the only place the corpus uses a distinction the proposed reduction would erase.

The deliverable is a **reconstructible account of the corpus**. A reader can ask for the central mathematical result, expand it into its dependencies, recover a checked proof, or change a hypothesis and learn exactly which conclusions lose support. Recovering a proof of the original proposition, recovering the author's particular proof and recovering the original source bytes are three different demands. Report them separately.

Count the full cost of the shared rules, retained libraries, residual proofs, external lookups, search and replay. Keep every failed, skipped and unsupported declaration visible. An index that points back to the complete corpus is useful for retrieval. Its size alone tells us nothing about how much mathematics the system learned to regenerate.

### What the existing AlephIR can already expose

I tested the repository’s type-pattern code on three hand-built expression trees for the same question about a natural-number operation, `∀ n, op 0 n = n`. Substituting addition, maximum and multiplication produced **one shared pattern**. The retained names restored all three trees exactly. Yet Lean proved the law for addition and maximum and refuted it for multiplication at 1. [11]

There is useful mathematics inside that mismatch. A single proof that `op 0 (op 0 n) = n` can serve both addition and maximum if the caller supplies a checked witness of the first law. The Lean check does exactly this. Multiplication cannot supply that witness. The names are enough to reconstruct the syntax. The law tells us when the same reasoning applies. For another theorem, a different law may suffice.

**What we want Omega to learn from the failed substitution is the missing hypothesis.** In this check I supplied the hypothesis. The open question is whether the system can discover it, find a local witness in unfamiliar mathematics and avoid demanding it where a weaker condition would do.

### How a learned repair would change the next library

Suppose an earlier reconstruction failed because it silently reused a stronger assumption. Omega should retain the operation that exposed the dependency and the condition under which it matters. In a later library the relevant assumption may arrive through an instance, a different binder order or a differently named lemma. The reusable lesson is to recover the dependency and check its availability under the proposed translation. Two matching names cannot establish it. Two different proof terms need not defeat it.

Have AlephIR return a shared construction, the evidence matching each required role, the instances it regenerates and the remaining obligations. Replay the exact intended statements in a clean, versioned environment. Check universes, imports, allowed axioms, instances and provenance. Withhold original target proofs and routes that merely retrieve them. List any equivalent results intentionally exposed as inputs and account for what they supply. A failed translation invalidates that route. To conclude the theorem itself fails requires separate evidence.

When a previously hidden distinction becomes relevant, trace it back to the specific earlier merge. Refine the shared representation there and rerun the affected dependents. Keep the cases it still cannot handle in the denominator. This is how the corpus can teach the system what it should keep the next time.

## Will it be revolutionary?

**It could be. The decisive capability is transfer.** Can a failure in one body of mathematics teach the system a change of representation that makes a different body of mathematics easier to reconstruct?

The strongest demonstration would be a later corpus whose authors, vocabulary and proof structure differ from the first. Give the same engine the same inputs and resources with and without its accumulated repairs. Show which new proofs it recovers, which false identifications it prevents, what it costs and which earlier failure explains the improvement. Remove the relevant learned operation and show what advantage disappears. Include a case where applying the old lesson would be wrong.

If the benefit survives those changes and compounds as the system works, a mathematical library becomes a means of improving how the next library is understood. That would change what we get from formalizing mathematics. We would accumulate both checked results and **checked ways of reorganizing future problems**.

The supplied files give this ambition mathematical substance. They establish neither a universal minimum nor a demonstrated advantage across corpora. The question that decides the project is the one the system should be able to answer about itself.

> **What can you now reconstruct, under a change you have never seen, because of something you once got wrong?**

---

## Technical notes and evidence

**AuthorityEffect: None.** References 1–7 record the earlier review of the supplied Lean files. All seven compiled in a temporary workspace under Lean 4.35.0. The two large consolidations name 4.33.0 as their target. The review used 4.35.0 and encountered warnings, including deprecations and unused bindings. A separate check imported all seven together. Compilation checks active declarations. It cannot execute commented drafts, validate external services or establish that a declared policy has been deployed.

1. **`0.0.0.0.0.PreMark.lean`, lines 22–49.** `representation`, `possible`, `noAnonymousChoice` and `no_empty_reader`. The naturality requirement and the input shape are supplied.
2. **`0.0.0.0.0.Mark.lean`, lines 30–87.** `EmptyCarrier.no_witness`, `Mark.no_two_cases` and `Mark.only_read`.
3. **`0.0.0.0.1.Relation.lean`, lines 35–101, 150–199 and 220–245.** `criterion_disagreement_no_unindexed` and `mark_no_witnessed`. Progress through stricter criteria alone gives no completion certificate. `finite_nested_attains_infCriterion` supplies a classical existence result for nested stages with a survivor at each stage **on a fixed finite list**. It gives no stopping time.
4. **`0.0.0.0.0.MinusOne.lean`, lines 20–33, 74–97, 199–224, 501–508 and 687–700.** `LocusEq`, `primitive_obstruction_forces_distinct_loci`, the oriented Boolean bridge and `scope_not_decodable`. The host supplies token types, verdicts and the gluing relation.
5. **`SymbolGame.lean`, lines 119–160, 211–302, 420–451 and 693–726.** `DemandRewrite`, `LiftForget`, `unique_realized_decoder_iff`, `decode_with_section_correct`, `obstruction_survives_postprocessing`, `stable_preserves_word_report_and_cost`, `joint_coarsest` and `all_boolean_demands_iff_injective`. Round-trip recovery is required on the old image. The cost theorem assumes one-step stability. Neither assumption is automatic.
6. **`Rewriting.lean`, lines 70–81 and 699–754.** `forcedLift`, `replayNecessary`, `future_of_stable`, `refusal_separates` and `path_preserves_future`. The partial-action model observes failure versus success. Distinct refusal reasons require richer observations.
7. **`OmegaEngine.lean`, lines 65–143, 209–254, 303–355, 796–848, 10762–10830, 12762–12914 and 13076–13109.** The triangle result, scoped receipts, repair versus licensed extension, scars, membrane and antibody threshold. A receipt supplies no independent grant of authority. A search budget running out supplies no proof of impossibility.

8. **`v000.md`–`v006.md` and `aleph_and_witnessed_choice.md`.** See especially `v004` lines 195–223, `v005` lines 178–234 and `v006` lines 347–441. The hidden-bridge comparison, one-bit repair and conditional query procedure extend CM1 in this revision. [Independent finite checks](anomalon_checks.py).
9. **[AnomalonTransfer.lean](AnomalonTransfer.lean).** Lean 4.35.0 checked `uniform_iff_common`, `tagged_iff`, the three-case counterexample and the blind first-move obstruction. The general existence direction uses classical choice. The graph coloring corollary is a paper argument. These are specification results on supplied types. They establish no procedure for obtaining a tag or learning a strategy.
10. **`1_gemini_neon_xhigh.md`, lines 1543–1602.** The weighted pattern argument is a mathematical proof with independently rerun bounded checks. The [claim review](Anomalon-claim-review.md) covers all fourteen Markdown sources, the other candidate solutions, corrections and remaining limits. The [next prompt](Anomalon-frontier-prompt.md) asks how to obtain the missing evidence under change.
11. **Repository check at `b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a`.** [corpus.py](https://github.com/dbccpage/omega_codex/blob/b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a/omega_engine/alephir/aleph_ir/infrastructure/corpus.py) supplies `factor`, `restore` and `mine`. The [isolated Python check](anomalon_corpus_check.py) ran the first two using the tree convention from `fm/lean/AlephIR/ExportIR.lean`. The statements and conditional reuse were checked separately in `AnomalonTransfer.lean`. No export-to-kernel pipeline or corpus mining run is claimed.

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
