# The Anomalon Project
## The fundamental question

**How can a system learn, from its own failures, which distinctions a demand forces it to make and which distinctions its present way of asking the question has imposed?**

A hundred thousand Lean files can contain a proof many times over, in forms that conceal what the proofs have in common. A hundred thousand correct summaries can also lose the one condition that makes a proof work. **What should survive the reduction so that the next reader can reconstruct the result, challenge it and repair it when the terms change?**

We are building **a system that learns how to represent its own problems**. Its most valuable output may be a new way of asking a whole family of questions that makes their answers easier to construct and check.

A lesson has to survive a handoff. The next reader may have different evidence, a different vocabulary and a different question. What must Omega learn about the correspondence between the two presentations? Can it obtain just that much from evidence available before it knows the answer?

### Two perfect scores, two different memories

In a recorded Omega experiment, two ways of keeping a record each answered **80 of 80** questions correctly. At the end, one could still answer all seven questions in the test family from memory. The other could answer just one. [C6, R]

Three sources each supplied one bit. A question asked whether a chosen nonempty subset of those bits contained an odd number of ones. Across eight possible worlds and ten rounds, the question changed. After each round the system kept either the underlying evidence or just the latest answer and its dependencies. Before buying another observation, the evaluator asked which of the seven questions the retained record still settled.

| Clean run, at most two reads per round | Current answers correct | Questions still answerable after rounds 1, 2, 3 and 10 | Total reads |
|---|---:|---:|---:|
| Evidence retained by a checklist | 80/80 | 1, 3, 7, 7 | 24 |
| Evidence retained by a ledger | 80/80 | 1, 3, 7, 7 | 24 |
| Latest answer retained | 80/80 | 1, 1, 1, 1 | 104 |

With only one read per round, the last method left 16 questions unresolved. The checklist matched the ledger. What mattered here was which distinctions survived. The questions, observation rules and source relationships were supplied. The experiment demonstrates accumulation and loss of capability within that model. Discovering a useful new representation remains a further achievement.

**After the answer has been delivered and the working context is gone, what can the next reader still do, and what must they pay to do it again?**

## Where does the observer come from?

Before asking how much information a representation contains, ask **who can make which distinction, by what means, and on what terms?**

Anomalon starts with a demand and whatever presentation is actually available. A report is what a particular reading of that presentation makes available for use. The terms record what the parties allow to count and what each can check. Assuming a reader, a persistent object, a comparison, a shared clock or a common space can silently supply part of the answer. Whenever one does, the system owes an account of where it came from.

Four Lean developments show where these commitments enter.

- **PreMark.** Give a reader inputs indexed by a shape and require its reading to commute with every change of output type by a function. The reader is already evaluating at a particular slot. Feed it the identity and it reveals the slot. There is no such reader on the empty shape. Even this very spare notion of reading carries a commitment. [1]
- **Mark.** One exhibited token gives us something to read. It supplies no second case. The difference between no presentation and a presentation with one possibility matters before we count anything else. [2]
- **Relation.** A comparison produces a result. A criterion says what counts as sameness. If two criteria disagree on that result, a single unqualified verdict cannot give both judgments. A witnessed difference requires actual endpoints and the relation that separates them. [3]
- **MinusOne.** Begin locally with an occurrence, two roles and a hit or miss. State which ports may be linked. Wiring two occurrences together and finding them indistinguishable under the available reports are different claims. A miss has a witness. Silence supplies neither verdict. [4]

These are complementary models. Lean supplies types, functions, equality and logic to express them. The deeper ambition of Aleph is to make every such commitment visible at the point where the mathematics needs it. A Lean proof can expose the price of an assumption even when Lean itself uses that assumption.

### What persists when the presentation changes?

A single occurrence can warrant a positive judgment. A separating witness needs two cases. Neither fact gives us a persistent bearer across encounters. Keep the occurrence, the role it plays, the criterion used to recognize it and the evidence linking it to a later role distinct. A criterion may be reusable even where no individual object can be tracked. Symmetry can preserve the fact that two roles differ while leaving open which one corresponds to which.

Call a proposed correspondence a **bridge**. Say who supplied it, which alternatives remain possible, what the engine can actually see and what the checker can establish. When two local accounts can be renamed independently, position in a file supplies a bridge only if the agreement protects position. Learning an arbitrary orientation by habit gives no warrant for carrying it across a renaming. [8]

A sender may have encoded every required distinction and still lack evidence that the recipient can interpret the message. Even a correct interpretation may fail the recipient’s rules for applying an operation. Check the link between the records, the operation in the receiving context and the recipient’s acceptance separately. A forward transcript alone cannot settle a reverse question when the two directions can vary independently. [C4, C6]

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

For fixed, exact observations the converse gives us a target. Group together precisely those cases that agree under every protected observation. In this setting that grouping gives the coarsest adequate distinction pattern. To run operations directly on these groups, also prove that replacing a representative preserves each operation’s availability and resulting group. For deterministic actions this follows when the tests observe availability and include each permitted action followed by every relevant continuation. For composition in several slots, check substitution in every slot. Describing the grouping leaves open how to discover it, realize it in the permitted language and reconstruct an answer efficiently. Even the existence proof for a decoder on realized reports in `SymbolGame.lean` uses classical choice. The file separately shows how to decode given a way to recover a representative. [5] The price depends on what the decoder receives. The subtype used in the unified CODA paper records that a witness exists. Its decoder uses `Classical.choice` to select one. Give the decoder a point with the witness attached and it can simply read the query there. Fibre constancy makes that answer independent of the witness. This second construction supplies no way to obtain a witness from a bare label. [D0, D3]

What if the decoder must answer even on unused labels? For report type R and answer type Q, Aleph's `FiberWidth` gives the exact additional condition beyond recovery on realized reports. If R has an element, Q must have one too. With no cases, one label and no possible answers, fibre constancy holds and a total decoder is impossible. The Aleph equivalence uses `propext`, `Classical.choice` and `Quot.sound` (Lean 4.35.0, [rechecked](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean)).

This comparison takes place in the mathematics used to audit a proposal. It supplies cases, domains, permitted changes and equality for the audit. None of those supplies Omega with a way to recognize a case at run time. A quotient can be exact and still be as hard to compute as the answer. A probe that reads the answer solves the separation condition by construction. Charge it as an answer source.

**Memory has to survive the update itself.** Write `m` for the encoding, `d` for the decoder, `q` for the protected readout, `Fₐ` for a change to the source and `Uₐ` for the corresponding memory update. For deterministic total operations on a fixed domain, two checks suffice. [C0, C1]

```text
d(m(x)) = q(x)                  Read the right answer now.
Uₐ(m(x)) = m(Fₐ(x))             Updating memory agrees with encoding the changed source.
```

If both equalities hold for every case and allowed action, induction gives the right answer after every finite sequence. Imagine retaining just the first of two bits. It answers the first-bit question perfectly until swapping the bits becomes an allowed action. Changing what one may **do** forced an increase in what one must **remember**. For partial operations, protect availability and refusal as well. For approximate representations, carry forward earlier uncertainty and account for the error introduced at each change in comparable units.

For a single readout, suppose the task supplies a pseudometric on answers. If one report-only decoder stays within ε of the answer everywhere, two cases sharing a report have answers at most ε + ε apart. With real distances, half their distance is a lower bound on the uniform error. At zero error we can infer equality only if distance zero separates answers. This prices one decoder in answer-distance units. We still owe a rule for propagating error through updates and any conversion to reads, questions or budget. [D3]

Three kinds of change have different obligations.

| Change | What survives | What Omega owes |
|---|---|---|
| A new presentation of the same demand | The original success criterion | A translation and replay that recover the required result under the original terms. |
| A new operation on an existing presentation | Every protected continuation | A preservation argument, or the first separating continuation found. Include the case where only one side refuses. |
| A new or revised demand | The record of what the previous answer established | Retain the old demand by name. Recheck the new demand, recover missing evidence or state exactly why the old representation is insufficient. |

A useful diagnostic is to ask which row a proposed simplification belongs to. If it succeeds only because the question got easier, record the new demand and leave the old one open. Preserve the ability to answer a changed question even when the answer itself must change.

When both presentation and demand change, keep both versions. Where meaningful, replay the old demand on the new presentation and the new demand on the old presentation. This separates a broken translation from a strengthened requirement. If either comparison is undefined, record the missing bridge. An improved score under successive criteria does not settle the exact demand. [3]

To replay a failure across a change of presentation, carry the two cases that exposed it. If moving the cases and then reporting agrees with translating their old reports, the new reports still agree. Now check the two required answers. A translation that turns both into the same answer has removed the test that exposed the failure. It gives no evidence of repair under the old demand. [D6]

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

The same example has three different irreducible partitions, each merging one pair. No adequate partition is coarser than all three. So even with **every** partition allowed, “the representation” need not be unique. For explicitly listed finite cases and answers this can be checked by intersection. A constructive solver must actually find and check the shared answer. If a case has no acceptable answer, exposing the entire case still cannot satisfy it. With no cases, correctness on realized reports is vacuous. If new testimony eliminates every case in a live inquiry, report the inconsistency and reopen the evidence. An empty list of possibilities licenses no operational conclusion. [C6]

A refusal is a protected outcome when the agreement requires it, and an unresolved demand when the agreement requires a proof. Record which. A system that always refuses has learned nothing about reconstruction.

### What must be identified before we can proceed?

The common-answer condition already appears in the decisions program as a condition for choosing an action. It gives Omega a reason to stop investigating **before** it identifies the hidden case. [C6]

In the paper’s three cases the permitted choices are `{a,b}`, `{b,c}` and `{a,c}`. A test costing 1 isolates the first case from the other two. Choose `a` in the first branch and `c` in the second. No choice works before that test. A second test costing 10 isolates the third case. Identifying the exact case in the worst branch needs both tests, whichever comes first. The costs are **1 for a valid choice and 11 for identification**, in the specified observation units.

For a finite fixed family with deterministic tests and positive costs, stop when one choice works throughout the remaining nonempty family. Otherwise choose the informative test minimizing its price plus the worst remaining branch cost. If all available test results coincide on a group with no common choice, that group certifies impossibility with these instruments. A plan above budget, a search interrupted by a compute limit and a proved obstruction are different outcomes. Planning a branch does not supply its observation or authorize its action.

For AlephIR this asks whether one proof construction works under every remaining interpretation. If so, check it against the target. If the demand includes attribution or the exact history of the derivation, those obligations still require their own evidence. A successful proof can leave its historical origin unresolved.

### The limit that gives the project its shape

The result that most directly constrains the design is `all_boolean_demands_iff_injective`. When equality on the input is decidable, a report supports **every** Boolean question exactly when it never identifies distinct inputs. For any two different inputs, asking “is this the first one?” separates them. [5]

That leaves enormous room for compression. A compact rule can regenerate thousands of distinct results. A shared derivation can replace thousands of copies. A representation can preserve every distinction while eliminating repeated work. But if we promise to answer arbitrary future questions, every distinction must remain recoverable somewhere. The decoder, retained sources, exceptions and outside services all count.

**What can we stop storing repeatedly because we have learned how to reconstruct it?** That is the engineering opportunity. It does not require a universal shortest-program algorithm or a claim that all computations admit shortcuts.

## What counts as learning?

Distinguish four achievements. **Recall** brings back an earlier observation. **Accumulation** makes more questions answerable from retained evidence. **Repair** restores a lost capability or withdraws a conclusion whose support has failed. **Transfer** uses a lesson from one failure to improve reconstruction on a new problem. Measure each separately. The persistent-memory trials include both a successful reuse across process restarts and a failed calculation after correct recall. [C0]

For a fixed family of protected questions, name the ones the recipient can still answer correctly from the retained record under the agreed checks and compute budget, before any new observation. After each rewrite compare the two lists. Record gains, losses, wrong answers and unresolved cases by name. Two lists of equal length can have no question in common. If the question family changes, compare the shared obligations first, then report additions and retirements separately.

For AlephIR, compare two reductions of the same library. If the smaller one drops a protected proof that the larger one regenerates, report exactly which dependency it discarded. If both regenerate the same proofs but one needs a new search every time a hypothesis changes, count that work too. A useful reduction should tell the next reader both what survives without another observation and what can be recovered at a stated price.

Here is what a successful cycle would look like. The engine once accepted a representation that hid a distinction. It retained the original demand, the presentation, the operation that exposed the loss and the two incompatible outcomes. It learned how to obtain the missing distinction. Now a new problem arrives under different names, in a different order or through another formalism. The engine recognizes the same obstruction, applies the repair under matching terms, and checks the result. When the terms differ, it can explain why the old repair does not apply.

A reusable lesson must say **when to intervene and when to leave the next problem alone**. Retain the original conflict, the source of extra evidence allowed by the terms, the repair, its cost, its scope and a case where reuse would fail. Keep the prompt and the context that produced it. An antibody is useful when the next presentation activates the right condition without the original labels.

At every step, two cases with the same visible history must receive the same next decision from a deterministic policy. The policy can ask an allowed question, try a construction, return a checked answer or report a specific obstruction. A question can change the case. Account for the change, the response, the remaining budget and the obligations that survive. An answer may exist for each hidden case while no safe first move exists for the reader. [9]

Distinguish a witnessed failure of this report, a proof against every allowed repair, and a search that ran out of time. The first challenges one candidate. The second needs a reason covering the whole class, possibly a different witness for each competitor. The third leaves the case open. A successful check establishes the tested claim for the exact input it received. Permission to use the result is a separate decision.

### What the Retinue should hand over

Two seats can jointly answer a question neither can answer alone. One knows `x`, another knows `y`. When both bits vary freely, neither knows their parity alone. Link the two receipts to the same case and the answer follows. Ask each seat only for its verdict on parity and both can truthfully say “unknown.” If the next reader receives only those votes, the answer has been lost in the handoff. [C2, C6]

Woland should be able to close a review with a common construction supported for different reasons, a witnessed disagreement, a missing comparison or an unresolved question with a reopening condition. Make synthesis optional. Preserve the competing accounts, their shared sources, the evidence connecting them and the precise result that a receiving checker could reconstruct. Multiple models repeating one source still supply one source. This is a proposed use of the council work in the Retinue. The two role systems have different histories. [C2]

A failure can occur at the handoff even when every local check succeeds. If the final report merges cases requiring different judgments, no rule that sees only that report can recover both. Test the delivered record against the original demand. Keep available the evidence that would expose an error in the summary itself. [C7]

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

This is the architecture we intend to finish. The papers describe a bounded native action planner and a separate checker, with up to 12 states and 10 instruments. They leave deployment of the full system open. [C6] The team may use a language model to propose a transformation. The system must be able to reject the proposal, remember why and replay a valid alternative without trusting its author.

This is why reconstruction matters more than classification or decomposition. Classifying a proof names its family. Decomposing it identifies its parts. Reconstructing it shows which parts the system can supply again, and varying the terms reveals where that construction stops working.

### Where the code already connects

In the integer triangle model, Omega proves a lower bound on the remaining error and constructs a potential attaining it. The Sieve recomputes the error against the original terms. This is the form of an answer we want at larger scales. **Show what cannot be removed, then exhibit a construction that leaves exactly that much.** The theorem concerns that model and its specified measure of error. [7]

There is also a direct connection between observation and repair. Omega's `Membrane.grow` adds an allowed observation to an existing report. The Symbol Game defines the pairs of cases a report confuses. Combining the two gives a precise answer to a development question.

> **When has an allowed observation fixed a report for one exact, deterministic question in a fixed world?** Exactly when it separates every pair the old report confused that needs different answers to that question.

The original review checked this implication in both directions in Lean using the supplied files. The proof appears below. It explains why repairing the pair that first exposed a failure can still leave the system wrong. It also gives the opponent a precise job. Find **another** pair the proposed repair still confuses. If the alignment is hidden, include it in the cases the challenger ranges over. If several answers are allowed, test the entire group sharing a report.

The Symbol Game supplies a model for how much a good lesson can accomplish. To count overlapping occurrences of a fixed nonempty pattern in any surrounding text, summarize a block by what it does to each possible incoming partial match. Store the outgoing partial match and the number of completions. If two summaries differ, a prefix reaches the differing row and a suffix can expose any difference in the outgoing match. The summary therefore retains exactly the distinctions required by this family of continuations. Change the counting rule or the protected pattern and the argument must be reopened. This is a mathematical example of the intended standard for a learned representation. [10]

The present boundary is visible in the source. Omega can retain prior errors and flag an unchanged candidate by hash. It also defines a threshold for recurring failure patterns. Neither result shows that an unfamiliar presentation will be recognized as the same mistake. In the attached `OmegaEngine.lean`, the observation extension is live code. The associated audit, probe proposal and recursive driver in that section are commented drafts. Discovering the right observation and reusing it safely across problems is the step that would turn those pieces into a learning system. [7]

### What failed, and which repair fits?

In the opening three-bit experiment, losing the correspondence between one source and its case reduced retained capacity from seven questions to three. Restoring that link returned it to seven **without a new observation**. Withdrawing a source’s warrant produced a similar loss, but recovery required a replacement observation. In another condition a trusted source reported a false bit. The evidence-retaining methods each produced 16 internally checked wrong answers out of 80 at a cap of one read per round. An external comparison with the stipulated world exposed the error. The experiment supplied the source changes and restored links. It did not discover them autonomously. [R]

These failures call for different repairs.

| What the receiver finds | What Omega should do |
|---|---|
| A consequence follows from the record but the current procedure missed it | Change the representation or search and replay against the same evidence. |
| The evidence survives but the correspondence is uncertain | Quarantine the affected conclusions. Re-establish the link and replay before paying to collect the evidence again. |
| The source was withdrawn or contradicted | Trace affected dependencies, withdraw unsupported conclusions and obtain independent evidence where needed. Preserve the previous judgment and its grounds. |
| Every available report still permits incompatible answers | Name the obstruction and the additional observation or justified restriction that would resolve it, if one is known. |

A failed check can reveal an inadequate procedure. A passing check can still rest on a false premise. For a finite, nonempty group of cases with identical total evidence and a real target ranging from `L` to `H`, any single prediction incurs worst-case absolute error at least `(H−L)/2`. The midpoint attains that bound. Randomizing from the same evidence leaves the same lower bound on worst-case expected absolute error. This is a scalar result. For proof obligations, use the agreed checker and the common-answer test. [C3, C7]

A sharper representation may make a consequence of existing evidence dramatically cheaper to find. If the evidence leaves the target genuinely open, the most valuable result of computation may instead be the next question to ask.

## What should come out of a hundred thousand Lean files?

**A smaller body of mathematics from which the demanded results can be rebuilt, together with a precise account of what remains independent.**

Start with the whole corpus. Preserve its declarations, dependencies, assumptions, versions and attribution as the reference. Identify which conclusions the corpus actually supports. Where its authors had different aims, keep those aims separate. A dependency graph alone cannot tell us what all the authors meant to solve.

AlephIR should expose the common constructions behind differently presented proofs. For each shared construction, say which hypotheses it consumes, which conclusions it generates, which transformations preserve it and where it stops working. A proof that does not fit is valuable. It may be the only place the corpus uses a distinction the proposed reduction would erase.

The deliverable is a **reconstructible account of the corpus**. A reader can ask for the central mathematical result, expand it into its dependencies, recover a checked proof, or change a hypothesis and learn exactly which conclusions lose support. Recovering a proof of the original proposition, recovering the author's particular proof and recovering the original source bytes are three different demands. Report them separately.

Count the full cost of the shared rules, retained libraries, residual proofs, external lookups, search and replay. Keep every failed, skipped and unsupported declaration visible. An index that points back to the complete corpus is useful for retrieval. Its size alone tells us nothing about how much mathematics the system learned to regenerate.

### What the existing AlephIR can already expose

The earlier review tested the repository’s type-pattern code on three hand-built expression trees for the same question about a natural-number operation, `∀ n, op 0 n = n`. Substituting addition, maximum and multiplication produced **one shared pattern**. The retained names restored all three trees exactly. Yet Lean proved the law for addition and maximum and refuted it for multiplication at 1. [11]

### A checked repair can fail while the theorem survives

Write `f n = op 0 n`. The target `T` asks for `f (f n) = n` for every `n`. One repair asks for the law `H` that `f n = n` for every `n`. The proof uses that law at `f n` to reach `f n`, then at `n` to reach `n`. The reusable object is the premise together with the checked proof that it suffices. Given a new operation, bind it to that proof and check the premise in the receiving context.

| Evidence for the new operation | What Omega can conclude |
|---|---|
| A proof of the premise | Apply the transformer and check the instantiated target. |
| A refutation of the premise | Close this route and leave other routes available. |
| Neither within the declared budget | Carry the premise as unresolved and record what the search tried. |

Addition and maximum supply the premise. Multiplication refutes both the premise and the target at 1. A function that swaps 0 and 1 and fixes every other natural number refutes the premise at 0 but satisfies the target everywhere. **A failed premise belongs to a proof route. The target keeps its own status.** The follow-up to the DeepSeek review checked the transformer and both negative controls in Lean 4.35.0 using only Lean core. The five named statements reported no axiom dependencies.

The example shows that this premise can be stronger than the target. Under ordinary implication the target itself is a weakest sufficient premise. Using it as the premise leaves the original proof to be found. Any claim of a weakest useful premise needs a specified class of allowed premises, a rule excluding circular retrieval, and a comparison of what those premises cost to establish.

### What would count as discovering the premise?

Use a failed proof attempt to generate a candidate. For example, a rewrite can leave the open goal `f n = n` under a local binder. Omega would have to generalize that goal, record the terms under which it generalizes, and check that the resulting premise closes the whole proof. A failed substitution alone leaves open which premise, if any, would repair it. The example above supplied the law and the transformer by hand.

A matching type pattern can nominate the operation slots for comparison. When the receiver sees only that pattern, it lacks the evidence needed to decide the guard. It may be able to unfold the definition, use an allowed lemma, or find a checked counterexample. The cost depends on which of those routes is open. A claim of indistinguishability must cover the receiver’s available evidence, including any definition or proof it can inspect.

Retain the typed open goal, the checked transformer, its support and the per-instance guard result. Test discovery with the target statement visible and its proof withheld. At the inspected revision, `ReconstructIR.audit` requires the original declaration in the environment and checks the dependency path against its original name. A blind replay needs a fresh environment, the exact target statement, and a declared support set that excludes the original proof and known equivalent retrieval routes. Comparing dependency types can catch direct duplicates. The held-out corpus must still account for the rest of the available support. [11]

### How a learned repair would change the next library

Suppose an earlier reconstruction failed because it silently reused a stronger assumption. Omega should retain the operation that exposed the dependency and the condition under which it matters. In a later library the relevant assumption may arrive through an instance, a different binder order or a differently named lemma. The reusable lesson is to recover the dependency and check its availability under the proposed translation. Two matching names cannot establish it. Two different proof terms need not defeat it.

Have AlephIR return a shared construction, the evidence matching each required role, the instances it regenerates and the remaining obligations. Replay the exact intended statements in a clean, versioned environment. Check universes, imports, allowed axioms, instances and provenance. Withhold original target proofs and routes that merely retrieve them. List any equivalent results intentionally exposed as inputs and account for what they supply. A failed translation invalidates that route. To conclude the theorem itself fails requires separate evidence.

When a previously hidden distinction becomes relevant, trace it back to the specific earlier merge. Refine the shared representation there and rerun the affected dependents. Keep the cases it still cannot handle in the denominator. This is how the corpus can teach the system what it should keep the next time.

### How would we tell whether the library taught Omega anything?

Freeze a later library, the obligations under test and the resources allowed. First disconnect the original proof store and any equivalent retrieval route that the terms exclude. Measure what the receiving system can regenerate from the retained construction and permitted dependencies. Then reopen named evidence routes one at a time. Charge each read and record which obligations it restores. Distinguish the ability to recover a missing proof from the ability to recognize that its former hypotheses no longer hold.

Compare the learned procedure with the same engine without that repair and with a competent checklist given the same evidence. Include a case with the right lemma linked to the wrong declaration and another where a required hypothesis was withdrawn. The first may need only a corrected link. The second requires fresh justification or a narrower conclusion. A clean replay should expose the difference. This is the proposed test for transfer to Lean libraries. The three-bit result supplies a reason to run it. Its outcome remains open.

## Will it be revolutionary?

**It could be. The decisive capability is transfer.** Can a failure in one body of mathematics teach the system a change of representation that makes a different body of mathematics easier to reconstruct?

Require the gain to survive changes of vocabulary, authorship and proof structure. Trace it to the earlier failure and show which advantage disappears when the repair is removed. A shorter representation can discard a distinction that the scoring rule ignores. Even a procedure that improves its own successor can reach a fixed point after two improvements. Only measured gains on the protected obligations count. [C5]

If the benefit survives those changes and compounds as the system works, a mathematical library becomes a means of improving how the next library is understood. That would change what we get from formalizing mathematics. We would accumulate both checked results and **checked ways of reorganizing future problems**.

The papers give evidence that capability can accumulate under changing questions in a fixed model. Autonomous discovery of useful hypotheses across corpora and a general minimum for AlephIR remain open. The question that decides the project is the one the system should be able to answer about itself.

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

8. **`v000.md`–`v006.md` and `aleph_and_witnessed_choice.md`.** See especially `v004` lines 195–223, `v005` lines 178–234 and `v006` lines 347–441. The earlier transfer review extends CM1 with the hidden-bridge comparison, one-bit repair and conditional query procedure. [Independent finite checks](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/anomalon_checks.py).
9. **[AnomalonTransfer.lean](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/AnomalonTransfer.lean).** Lean 4.35.0 checked `uniform_iff_common`, `tagged_iff`, the three-case counterexample and the blind first-move obstruction. The general existence direction uses classical choice. The graph coloring corollary is a paper argument. These are specification results on supplied types. They establish no procedure for obtaining a tag or learning a strategy.
10. **`1_gemini_neon_xhigh.md`, lines 1543–1602.** The weighted pattern argument is a mathematical proof with independently rerun bounded checks. The [claim review](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/Anomalon-claim-review.md) covers all fourteen Markdown sources, the other candidate solutions, corrections and remaining limits. The [next prompt](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/Anomalon-frontier-prompt.md) asks how to obtain the missing evidence under change.
11. **Repository check at `b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a`.** [corpus.py](https://github.com/dbccpage/omega_codex/blob/b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a/omega_engine/alephir/aleph_ir/infrastructure/corpus.py) supplies `factor`, `restore` and `mine`. The [isolated Python check](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/anomalon_corpus_check.py) ran the first two using the tree convention from `fm/lean/AlephIR/ExportIR.lean`. The statements and conditional reuse were checked separately in `AnomalonTransfer.lean`. No export-to-kernel pipeline or corpus mining run is claimed.

### What the COGOPS papers add

The [original project text](https://github.com/dbccpage/omega_codex/blob/79f7f1375cb439463edca663074d48479becd400/experiments/.0_project_anomalon_codename_woland/the_anomalon_project_foundation_question.md) and the [subsequent transfer review](https://github.com/dbccpage/omega_codex/blob/12fc7bd2b9e456b9cf715c3539376a3b12c36876/experiments/.0_project_anomalon_codename_woland/review_000/the_anomalon_project_foundation_question.md) are preserved at their respective revisions. The references below use COGOPS at `f0d7eb89b99c4517adc67fe7592ad59a61632df9`. Evidence labels belong to the sources. This document adds a design interpretation for Anomalon. It does not certify an integrated deployment.

| Source | What bears on this foundation and where it stops |
|---|---|
| C0 · [000](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/paper.md#L60-L93) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/paper_claim_ledger.md#L1-L17) | Memory. Theorems 3–4 cover deterministic updates. The ledger redirects older claims to the current paper. The [restart trials](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/paper.md#L143-L169) separate recall from correct use. |
| C1 · [001](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/001_contextual_prediction_and_self_certification/paper.md#L158-L177) · [map](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/001_contextual_prediction_and_self_certification/docs/mechanization_map.md#L26-L33) | Contextual prediction. One-step preservation extends to finite words. Sections 3.3, 4.1, 5.2 and 6.3 separate uncertainty, completeness, sound decisions and query budgets. No `paper_claim_ledger.md` is present. The paper’s status definitions and the linked mechanization map supply the scope. |
| C2 · [002](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/002_institutions_that_can_know/paper.md#L325-L375) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/002_institutions_that_can_know/paper_claim_ledger.md#L5-L22) | Institutions. IK-03–07 cover questions, compatibility and common choices. IK-12–16 and section 6.7 frame the proposed handoff. Council performance remains a hypothesis. |
| C3 · [003](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/paper.md#L1145-L1190) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/003_bell_positive_extensions_and_projection_residuals/paper.claim_ledger.yaml#L36-L44) | Projection residuals. BELL-05 concerns fixed evidence and absolute scalar error. The YAML ledger says 0.12.0 and the paper 0.13.0. The shared argument carries no claim about intelligence from quantum behavior. |
| C4 · [004](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/paper.md#L33-L73) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/paper_claim_ledger.md#L26-L35) | First contact. Equal inscriptions can receive different readings. Claim C6 in this ledger separates interpretation from acceptance. Its C8 limits the proposed ordering to a protocol. |
| C5 · [005](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/005_what_a_claim_about_intelligence_has_to_carry/paper.md#L275-L303) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/005_what_a_claim_about_intelligence_has_to_carry/paper_claim_ledger.md#L64-L81) | Intelligence claims. Section 3 specifies the compression task. Appendix A gives the fixed point. L19 is supplied. M1–M6 identify missing material, including the original P-numbered ledger. |
| C6 · [006](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/paper.md#L68-L166) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/paper_claim_ledger.md#L20-L56) | Witnessed decisions. ACT-02–06 give common actions and acquisition costs. [INST-01](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/paper.md#L251-L259) concerns linked evidence. [Native v2](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/paper.md#L509-L529) reports bounded local integration. The earlier checker verifies feasibility and tree cost. V2 reports full Bellman rows for optimality in its bounded model. LEARN-01/02 are synthetic. |
| C7 · [007](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/007_institutional_vs_actor_perception_divergence/paper.md#L69-L110) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/007_institutional_vs_actor_perception_divergence/paper_claim_ledger.md#L9-L20) | Divergence. D1 gives the report obstruction and integer error bound. D3–6 use a stylized model. Local success does not establish the accuracy of a final aggregate. |
| C8 · [008](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/008_cognitive_warfare_exploit_matrix/paper.md#L517-L595) · [ledger](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/atlas/ANA-006-COGOPS/008_cognitive_warfare_exploit_matrix/paper_claim_ledger.md#L9-L25) | Exploit matrix. X1–8 are assertions. X9 supplies a transcript. X10 summarizes 002. None adds independent evidence of an Anomalon capability. |

**[R] Independent checks and reported results.** The [recorded results](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/dag/derivations/cw_migration/source/documentation/experiments/longitudinal.md#L13-L94) cover 360 synthetic episodes, 3,600 rounds. An independent Python enumeration using the [pinned question and observation schedule](https://github.com/dbccpage/omega_codex/blob/f0d7eb89b99c4517adc67fe7592ad59a61632df9/experiments/002_cognitive_warfare_and_asi/code/rust/src/longitudinal/producer.rs) reproduced the clean capacity and read counts at caps 0, 1 and 2 for evidence versus latest-answer retention. It also reproduced the separate 1 versus 11 decision example in C6. Checklist parity with the ledger, interference outcomes and native integration are source-reported. No new live trial, Rust suite or Lean build was run for this revision.

### What the CODA papers add

CODA is the Calculus of Obstruction, Descent, and Authority. CODA-19 fixes that expansion (`DECLARED_POLICY`). ANA-101, 104, 105 and 106 printed “Authorization” in their headers; pass III corrected the word in those four papers to the author-fixed expansion (register III, W-4(3)). The links use `771b2ebc224ea4cc260999410208d853e473ddef`. Each status below comes from the linked ledger and keeps its vocabulary. The 2026-12-15 alignment edits left historical deposits out of sync with the source.

**Verification**

Pass I reported ledger statuses without rerunning builds or tests. Pass II rebuilt D0 with Lean 4.33.0 and D1, D3–D7 and D9 with 4.34.0-rc1 and reran their named axiom checks. For D8 only the two standalone logical kernels were rechecked on 4.34.0-rc1. D2 remains ledger evidence. The [change register](CHANGE_REGISTER.md) gives the declarations, finite tests, missing sources and limits of these checks. A successful check leaves every supplied premise in place. Pass III returned to the sources. It rebuilt every CODA package on its own pin (ANA-100 on 4.33.0; ANA-101–109 on 4.34.0-rc1, including the full Mathlib builds of ANA-102 and ANA-108), and every fresh census matched its stored report. It reran the Python suites and both replay blocks, inspected ANA-102's theorems declaration by declaration, read ANA-110 in full and added row D10, and corrected demonstrated wording errors in five papers and two ledgers, each logged in the package's own change log. The register's third section gives the receipts, the per-item dispositions for passes I–II, and the items still open. After the 2027-01-01 merge, the Lean was rebuilt as one package on 4.35.0, the version `fm/lean` uses, with Mathlib. All 68 modules compiled, and 515 of the 522 stored axiom entries came out the same. Six belong to names removed in the merge, and one theorem now uses fewer axioms. The register's merge section gives the details.

**Where the packages are now**

On 2027-01-01 the eleven packages were merged into one, [ANA-100-CODA](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md): one paper, one claim ledger, one change log, one Lean package and one code folder. The folders ANA-101 to ANA-110 no longer exist. The links in the table below still open the revision that passes I–III read (`771b2ebc`), and the statuses quoted there are unchanged. This is where each row's material is at `95736c53ee`:

| Row | Was | Paper | Ledger | Lean |
|---|---|---|---|---|
| D0 | ANA-100 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#overview) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#overview) | [`Coda/Base`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Base) |
| D1 | ANA-101 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-a) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-a) | [`Coda/A`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/A) |
| D2 | ANA-102 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-q) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-q) | [`Coda/Q`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Q) |
| D3 | ANA-103 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-csq) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-csq) | [`Coda/CsQ`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/CsQ) |
| D4 | ANA-104 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-cs) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-cs) | [`Coda/Cs`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Cs) |
| D5 | ANA-105 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-or) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-or) | [`Coda/Or`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Or) |
| D6 | ANA-106 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-mur) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-mur) | [`Coda/Mur`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Mur) |
| D7 | ANA-107 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-fda) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-fda) | [`Coda/Fda`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Fda) |
| D8 | ANA-108 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-foc) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-foc) | [`Coda/Foc`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Foc) |
| D9 | ANA-109 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-gtla) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-gtla) | [`Coda/Gtla`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Gtla) |
| D10 | ANA-110 | [part](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper.md#part-prim) | [rows](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/paper_claim_ledger.md#part-prim) | [`Coda/Prim`](https://github.com/dbccpage/omega_codex/tree/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Prim) |

One warning governs every row. CODA separates at least six objects that its sources call an obstruction: a witnessed report collision, repair-menu exhaustion, a linear residual class, raw closure failure, repaired closure, and an operational refusal. They are related and not interchangeable. The obstruction this document is built on is the first of them, and CODA itself assigns its ownership to `Aleph.Obstruction.O` in `fm/lean/Aleph`: the unified paper defines no second obstruction calculus. A CODA result about one of the other five is not evidence about report collisions until a bridge is supplied.

Exhaustion is relative to the supplied repair menu (D0). A linear class depends on the repair image (D1, D8). A refusal belongs to an execution (D7, D9). Even the symbol Γ₂ asks two questions. [ANA-110 §1.3](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-110-CODA-PRIM-AXIOMATICS/paper.md) measures raw closure failure by ‖d₁x‖₁. D8 asks how much remains after the allowed second repairs. With unit weights, no first repairs, x = 1 and d₁ = a₂ = identity, raw closure is 1 (`ActiveClosureFailure`). Taking u = −1 leaves 0 at the second stage while the first distance stays 1 (`CoherentResidual`). Pass II replayed this rational example. The two diagnoses answer different questions.

| Source | What bears on this foundation and where it stops |
|---|---|
| D0 · [ANA-100-CODA](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-100-CODA/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-100-CODA/paper_claim_ledger.md) | The unified statement. Witnessed difference is separately supplied structure; One supplies none of it. Descent on the image, collision persistence, menu-relative exhaustion and tie behaviour are `PROVED_LOCAL` (CODA-01–04). Across the package, 17 of 20 audited declarations have no axiom dependencies. The image factor specification and equivalence use `Classical.choice`. Uniqueness uses `Quot.sound`. CODA-07 (`PROVED_LOCAL`) pulls a supplied target factor back along a commuting square. Norm preservation and transfer of standing do not follow. CODA-08 (`PROVED_LOCAL`) gives individually satisfiable Boolean constraints with no joint solution. The repair-quotient trichotomy and its dual certificate are `PROVED_PROSE` (CODA-05, 06); the general sampling argument is `PROVED_PROSE` (CODA-09). Only the polynomial pair was replayed here, with equal samples at 0, 5, 10 and integrals 50 and 4201/84. The authority separations (CODA-21–26) are `DECLARED_POLICY` with local logical models; no implementation enforcement is claimed. The faithful-representation target is `OPEN` (CODA-17), and the ledger reports a failed point-span candidate (CODA-12, `FINITE_COMPUTATION`). The current code sends e and g to identical point spans. Missing files block the historical replay. Lean checks only the abstract constant-map example. |
| D1 · [ANA-101-CODA-A](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-101-CODA-A/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-101-CODA-A/paper_claim_ledger.md) | Residuals of projections. A-T1–A-T7 are `LEAN-PROVED` over additive commutative groups; A-T7's scalar linearity is prose, and A-T6 identifies leftover classes with the cokernel. A class, its chosen representative and its least magnitude are three different things: A-T9 (`PROSE PROOF / FINITE CHECKS`, no single Lean declaration) concerns finite rational coordinates with the ℓ¹ norm. For C² = C and `im C = im d₀`, positive distance is equivalent to x − Cx being nonzero. Subtracting d₀f preserves both. At x = (0,1), C(a,b) = (a+2b,0) gives norm 3 against distance 1. With C(a,b) = (a,0) the norm is 1 for the same repair image. Pass II checked both examples. A-T8's partition `Real₀ = Diff ∪ Struct` is a retired historical commitment, not a theorem. In this paper “Anomalon” names only the `ClosedResidual` state of its finite taxonomy, a narrower use than this project's name. |
| D2 · [ANA-102-CODA-Q](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-102-CODA-Q/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-102-CODA-Q/paper_claim_ledger.md) | Completion and enclosure. The ledger reports Q-T1–T5 as `Mechanized` using Mathlib for metric completion, extension and real enclosure, with `propext`, `Classical.choice` and `Quot.sound` reported per declaration. That is admitted analytic mathematics, not a derivation of the continuum from witnessed difference, and it stands outside the Mathlib-free discipline of the Aleph developments above. The midpoint can equal the enclosed number, but the half-width bound alone does not establish equality. The ledger also records that an earlier implementation took the completion conclusions as structure fields and is withdrawn as evidence for Q-T1–T5. |
| D3 · [ANA-103-CODA-CS-Q](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-103-CODA-CS-Q/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-103-CODA-CS-Q/paper_claim_ledger.md) | Profile factorization and sampling limits. CSQ-T1 (`VERIFIED` in this ledger's vocabulary): a query factors on the realized image exactly when it is constant on the fibres, built from explicit witnesses without choice; the function on `ImagePoint` respects equal profile values. Its uniqueness uses `Quot.sound`. The total construction (CSQ-T5, `VERIFIED`) uses choice for realized labels and a supplied default elsewhere. CSQ-T2 and CSQ-T2-CNT (`VERIFIED`) concern a supplied answer pseudometric. With that distance, an ε-decoder leaves colliding answers at most 2ε apart, and the indiscrete-pseudometric countermodel (CSQ-T2-CNT) shows distance zero is not equality without a separation axiom. CSQ-T3 is `PROSE SPECIALIZATION / ABSTRACT LEAN SCHEMA`. CSQ-T4 is `REAL PROSE PROOF / BOOLEAN LEAN ANALOGUE / RATIONAL CHECKS`. Authorized glue of overlapping shadows is not proved here. |
| D4 · [ANA-104-CODA-CS](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-104-CODA-CS/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-104-CODA-CS/paper_claim_ledger.md) | Finite shadows. CS-T1–T4 are mechanized with no axiom dependencies except CS-T2 on `Quot.sound`: refinement preserves descent, family agreement is pointwise, the first coordinate does not determine the second, and a fine look can factor where a coarse one cannot. ANA-104 cites Aleph's `FiberDescent` owners. Pass II rebuilt that dependency with `FiberWidth` on 4.35.0. CS-T5 is an operational boundary, not a theorem about values: a missing terminalizer flag makes the paper's declared query-authority predicate false even for a query whose value is fully determined. A written limit is a name, not an extra sample. |
| D5 · [ANA-105-CODA-OR](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-105-CODA-OR/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-105-CODA-OR/paper_claim_ledger.md) | OR-T1–T3 (`THEOREM / MECHANIZED`) give one triple from (a,b) and (b′,c) exactly when b = b′. A false/true mismatch blocks it. Support for the resulting object is a separate question. An empty support sieve blocks standing (OR-T5, `THEOREM / MECHANIZED`). The bridge papers still need authorized glue for a whole cover (GTOR-21, H3′′, `OPEN / CONDITIONAL`). |
| D6 · [ANA-106-CODA-MUR](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-106-CODA-MUR/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-106-CODA-MUR/paper_claim_ledger.md) | Commuting squares compose and carry report agreement forward. Even a commuting square can lead to a target that never returns a terminal (MUR-T1–T3, T6, `LEAN-PROVED / PYTHON-TESTED INSTANCE`). To carry an obstruction, the demanded answers must also remain distinct. MUR-T8 (`BOOLEAN PART LEAN-PROVED; RATIONAL PART PAPER PROOF / PYTHON INSTANCE`) combines four flags by OR. Python adds charges in common units. The sum measures recorded charges. Two charges may concern the same lost distinction. |
| D7 · [ANA-107-CODA-FDA](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-107-CODA-FDA/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-107-CODA-FDA/paper_claim_ledger.md) | FDA-D2/D3 (`DEFINITION`) require an actual terminal path and all seven conditions from FDA's evidence record. The historical finite CODA app checklist and Aleph's `SevenGuards` test different things. An absent packet or a refusal rules out that witness. In the separate regime model, standing implies truth and entitlement given verifier and grant soundness. An untrusted verifier can accept a false claim (FDA-T2, C1, T7, T8, `PROVED in Lean 4 (0 axioms)`). Connecting an execution to that model and supplying a grant remain separate obligations. |
| D8 · [ANA-108-CODA-FOC](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-108-CODA-FOC/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-108-CODA-FOC/paper_claim_ledger.md) | For finite real linear packets with d₁d₀ = 0 and positive coordinate weights, minimize weighted ℓ¹ first over repairs d₀f, then for d₁x over repairs a₂u. FOC-T2 (`THEOREM (Python certificate; Lean duality open)`) pairs a feasible repair with a bounded dual witness annihilating the full repair image at equal value. FOC-T3 (`THEOREM`, numerical proof in prose) distinguishes exact repair, a positive residual with zero second distance, and a positive second distance. Lean checks an abstract partition and implications from supplied laws. Stabilization still needs the declared finite list of moves replayed (FOC-NC1, `SCOPE FENCE`). |
| D9 · [ANA-109-CODA-GTLA](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-109-CODA-GTLA/coda_gtla_monograph.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-109-CODA-GTLA/paper_claim_ledger.md) | GTLA-T9/T10 (GTLA-02, `PROVED-LEAN / POLICY`) give a collision in the declared evaluator. With the earlier checks satisfied, two records report (0,0). One carries the licence flag and takes the `authorized` branch. The other refuses. The numbers cannot recover that branch. The flag supplies no FDA path or external grant. The Lean record takes both distances as inputs. In Python, `functor_foc_sharp` reads raw closure when d₁ is supplied and has no a₂ input. On the same x and d₁ as above, with no second repair input, it returns (1,1) and the evaluator refuses. The architecture organizes the papers. These checks establish only the local routing rules. |
| D10 · [ANA-110-CODA-PRIM-AXIOMATICS](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-110-CODA-PRIM-AXIOMATICS/paper.md) · [ledger](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/atlas/ANA-110-CODA-PRIM-AXIOMATICS/paper_claim_ledger.md) | The degree-1 axiomatics in its own bracket vocabulary, kept untranslated: `[PROVEN]`, `[PROVEN, CONDITIONAL]`, `[STANDARD + citation]`, `[CONJECTURE]`, `[OPEN]`, `[DEFINITION]`, `[SCOPE FENCE]`, `[FRAMEWORK]`. Γ₂([h]) := ‖d₁h‖₁ is the *unweighted* raw closure on C² (the gauge J enters Φ₁ on C¹ only). The §1.3 classes are `ExactClass`, `ClosedResidual` ([h] ≠ 0 with Γ₂ = 0 — a third use of that name, distinct from D1's taxonomy state and from D8's `CoherentResidual`), `ActiveClosureFailure` and `NoRule`. Theorem E (six points) carries the paper's `[PROVEN]` tag; §1.3 gives its prose argument. The worked triangle (Φ₁ = 2, Γ₂ = 2, R_cl = 1) is replayed in exact rational arithmetic: pass III ran the package's 81 replay tests and reproduced the S6 countermodel search (216 systems, 192 witnesses, 0 valid increments, `INCONCLUSIVE`, no empirical support claimed). S6 / PL-000-1 (reflection initiality) remains `[CONJECTURE, CONDITIONAL]`; K2/K3 are conditional on it. The ledger maintains a withdrawn-claims register (W1–W3). The Lean modules the ledger and `docs/lean_claim_map.md` cite as package-local were absent when pass III read the package, which had no `lean4/` directory. Lean under the same eight names is now in the merged package as one file, [`Coda/Prim/Axiomatics.lean`](https://github.com/dbccpage/omega_codex/blob/95736c53ee151dc33a06f589481d7c06d5838204/atlas/ANA-100-CODA/lean4/Coda/Prim/Axiomatics.lean), and compiles on 4.35.0. Whether it is the same text as the external sealed derivation `3100c4e`, which the claim map names as its anchor, has not been checked. The ledger's passes are recorded against v2.5.1/v2.5.2 while the paper is v2.10.0. Sections 2.0–2.2 (higher degree, torsion and Bockstein classes, holonomy, gauge and quantum cocycles) are prose and `[STANDARD + citation]` extensions beyond the degree-1 core; this row certifies nothing about them. |

What CODA adds to what is known here is mostly prices and boundaries stated in its own packages: a colliding pair puts a lower bound on uniform decoding error in supplied answer units (D3), a factor's choice cost depends on how the image is built (D0, D3), and a projection can return a nonminimal ℓ¹ representative (D1). What remains owed is equally explicit: the faithful representation (CODA-17), the programme obligations collected as CODA-18, authorized gluing of overlapping shadows in both bridge papers, and any enforcement of the declared authority policies beyond their local models. The continuum results (D2) are admitted mathematics with a Mathlib dependency; they give completion and enclosure results under supplied analytic assumptions. A finite sample collision is a separate argument (D0). ANA-110 (D10) adds its own open obligation: reflection initiality (S6 / PL-000-1) remains a conditional conjecture. Lean for its finite core is now in this repository, and its match to the sealed derivation is unchecked.

There is one precise leastness result here. If every alternative report must decode both the old report and the required answer by total maps, the joint report is adequate. Whenever it distinguishes two cases, every such alternative must distinguish them too. [Aleph.Refinement](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/fm/lean/Aleph/0.0.0.0.4.Refinement.lean) checks this in `joint_adequate` and `joint_least` (Lean 4.35.0, replayed without axiom dependencies). Dropping the old report from the requirement changes the comparison class. The pair still costs us a source for the answer.

### Checked connection between Omega and the Symbol Game

This lemma comes from the first foundation review. It assumes a probe allowed by the terms and decidable equality on answers. It covers a single question over the supplied world. It neither searches for the probe nor certifies its cost or minimality. For future behavior, the question must include the protected continuations or be accompanied by a stability argument. Lean reported only `propext` for this lemma.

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
