# Anomalon | Can the system learn how to carry a correction across a change of presentation?

Work as the mathematical architect and adversarial reviewer of an existing system. Your deliverable is a defensible expansion of **The Anomalon Project** and the precise change that expansion would require in Omega. Write the replacement passages. Use the existing AlephIR. Keep stop conditions, failure evidence and cost visible. Do not launch another research program.

## The question

**Can a system learn from a failure which distinctions a demand requires, discover how to recover those distinctions in an unfamiliar presentation, and reconstruct a checked answer without being handed the correspondence or the answer?**

The long-range goal is to take a very large body of Lean mathematics, recover the common constructions behind differently presented proofs, and rebuild the demanded results under changed presentations and assumptions. A library should teach Omega something that improves its treatment of a later library. The strongest answer would explain when the procedure that finds the right distinction can itself be learned, compressed, composed and safely revised.

Challenge the premise that a unique minimal representation exists. Challenge the opposite premise that the work of solving a problem in its current form is inherently required by the demand. Give a specific reason for every boundary you assert. Spend your effort on what becomes possible once the boundary is known.

## What you inherit

A demand specifies what counts as satisfaction. A presentation makes something available. A report is what a particular reading of that presentation yields. An admission records what may count as evidence or as an allowed operation. A witnessed difference exhibits a distinction. A projection obstruction shows that a report erased a required distinction. Lift obtains additional structure from a named source. Forget removes structure under a preservation argument. Charge what cannot be recovered on the return trip.

Do not assume a persistent object, global observer, shared coordinates, common clock, or preexisting alignment of local roles. If you use cases, sets, types, maps, identity, order, probability, costs or computation in your analysis, say who supplies them and whether the running system can use them. The auditor may know more than the actor. A host-level proof cannot silently donate the auditor’s knowledge to the actor.

Use the following starting results. Attack their scope if needed. Repeating them earns no advance.

1. For visible report `V(x)` and acceptable outputs `A(x)`, a single decoder on realized reports exists exactly when every group of cases sharing a report has a common acceptable output. In the general mathematical statement choosing an answer can be nonconstructive. For exact answers a conflicting pair suffices. For `{1,2}`, `{0,2}` and `{0,1}` every pair agrees somewhere yet the full intersection is empty. Here a least adequate partition need not exist.
2. For a hidden bridge `b` with report `P_b(i)` and exact target `q_b(i)`, a visible bridge label works exactly when it separates every pair of bridges that can give the same report and demand different answers. A bridge can conflict with itself. A proof that every bridge has its own decoder does not supply one decoder for an unknown bridge.
3. Use this diagnostic. Reports on two local triples are `001` and `011`. A bijection `b` pairs first role `i` with second role `b(i)`. The target on the first side is `010`. Of the six permutations, `012,021,102,201` work individually. Pooled without a label, `012` at role 0 and `102` at role 1 both give `00` with different required answers. Among the four, the bit `b⁻¹(0)` suffices. If one may query the second report at the partner of a designated first role under the same bridge, querying role 0 yields that bit. With all six possible, query roles 0 and 1. Replies `01` and `10` select the two rules. Reply `11` exposes a local collision. Query access and stability are additional admissions. Yesterday’s bit can fail today.
4. For a fixed nonempty pattern and all two-sided concatenation contexts, the map sending each incoming proper-prefix match to the outgoing match and number of completions is exact and coarsest for overlapping counts. A left prefix reaches any row, a right completion distinguishes unequal states. That argument shows what a proof of sufficient and necessary distinctions looks like. It settles neither acquisition cost nor transfer to a different demand.
5. In the old fixed-world, exact-answer setting an admitted probe repairs a report exactly when it separates every conflicting pair. Appending the target itself always passes this test. A representation with two output classes can still require every coordinate read to compute parity.

## The work

### 1. Identify the information the learner can legitimately use

Give a precise account of a later problem in which a learned correction should apply. Give a competing interpretation of the very same observations in which that correction would fail. Include the origin of the first error and the earlier evidence available for reuse. State exactly what is available before a decision, what can be queried, what a query costs, what it may change and how the reply is bound to this case. Separate discovered structure from a convention chosen by a human. Remove every supposed source of alignment one at a time. Report which conclusions survive.

### 2. Move from a static observation to a policy that can obtain evidence

Supply a precise result for a declared class of changes. A deterministic strategy must make the same next decision on identical visible histories, including its accessible memory. It can ask an admitted question, attempt a reconstruction, or issue a justified terminal outcome. A question may alter the presentation, the available operations or the demand. Preserve the original obligation by name. State what would warrant transferring success to a revised one.

Start with a finite, explicitly costed host model if useful. At a given history test whether one checked reconstruction works across all cases still possible. Otherwise ask whether there is a single legal affordable move for which **every possible visible reply** admits a continuation within the remaining budget. Give both directions of any proposed equivalence, a terminating construction and a checkable losing certificate under your hypotheses. Handle unavailable moves, zero-cost loops, adversarial responses, empty support and contradictory demands explicitly. A model where every individual case has a winning strategy may have no shared first move.

Then attack the result. When do two histories merit the same reusable representation? Can their proposed identification survive every admitted next move, refusal, change of demand and substitution into a larger construction? Distinguish identical observed behavior, existence of some common strategy and the cost of the best admissible strategy. Decide which comparisons compose. If there is no least representation, identify the alternatives the engine must retain and the exact reason it cannot merge them. Avoid charging a stored solution table as a free rule.

### 3. Show what can actually be learned

The existence of a winning policy in a fully supplied model leaves the central question open. **Which parts of that model can the learner infer from previous failures and current probes?** Construct two possible histories of training that are indistinguishable to the learner but call for different treatment later, or prove why the declared evidence rules this out. Find the weakest additional admission you can justify within a named comparison class. Show how the system obtains it before the answer is known. Price any labels, observations, checker calls, stored advice and search. Distinguish a different presentation of one demand from a new demand on the same presentation and from simultaneous changes to both.

Your positive result must include a negative control where the same learned rule would damage an answer. Specify how Omega recognizes the danger. A rule that refuses every input earns zero reconstruction credit. A guard that requires an oracle for the conclusion is circular. A stored answer, a shorter expression and a faster checked reconstruction are different achievements.

### 4. Fit the result into the existing system

Use one end-to-end case from the actual mathematics of the project. If repository access is available, inspect the canonical owners first and cite paths, revision and symbols. Start with `OmegaEngine.lean`, `SymbolGame.lean`, `Rewriting.lean`, the Aleph foundations and the existing AlephIR implementation. Identify active definitions, commented proposals, admitted inputs and missing checks separately. If the checkout is unavailable, work from the supplied documents, state the missing access and give a conditional integration specification. Invent no API or claim of execution.

A concrete starting point exists in `dbccpage/omega_codex` at `b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a`. Inspect `omega_engine/alephir/aleph_ir/infrastructure/corpus.py` (`factor`, `restore`, `mine`) and `fm/lean/AlephIR/{ExportIR,ReconstructIR,DemandCheck}.lean`. Recheck paths if using another revision. Three hand-built type trees for `∀ n : Nat, op 0 n = n` share a pattern and restore exactly. The law holds for addition and maximum and fails for multiplication. Given the law, one proof handles `op 0 (op 0 n) = n`. A human supplied that intermediate law. **What evidence would let the engine itself discover a sufficient hypothesis from a failed substitution, without restating the target or memorizing the list of successful names?** Address this in the existing corpus pipeline. Repeating the three examples alone is insufficient.

Explain one failure as it moves through the system. Hella screens the prompt, Begemot offers three candidates, Koroviev challenges each, and Woland adjudicates toward review. The Symbol Game expresses the rewrites. AlephIR retains construction, provenance, credit and residuals. DDC accounts for the change and its cost. Operadic composition specifies where a repair may be substituted. An antibody retains the original context and the condition against unsafe reuse. Omega executes and records replay. External models can propose. A checker must judge the exact payload. Explain which actions are currently available and which are proposed.

Show how the procedure scales to many Lean declarations. State which proof obligations can share a construction, how dependency changes invalidate it and how a failed regeneration refines the shared representation. Distinguish recovering a proof of the intended proposition, recovering a particular proof and restoring source bytes. Require clean replay under declared imports, universes, instances and assumptions. Exclude accidental access to target proofs through renamed copies, caches or imported equivalents. Record intentional dependencies.

Compare the same engine with the learned repair enabled, removed and deliberately misapplied, under matched inputs and budget on a later independently chosen corpus. Include a strong ordinary baseline. Account for every eligible target, success, wrong acceptance, refusal, timeout and missing dependency. Include training, retrieval, memory, checking and replay costs. If no such run is available, give the exact evidence still owed. Never present a proposed measurement as a result.

## Return exactly these five sections

1. **The question after attack.** Give the strongest surviving formulation in plain English, with the most consequential false premise and its repair.
2. **The result beyond the starting facts.** State the precise claim, proof or counterexample, access assumptions, boundary and constructive content. Explain which part is existing mathematics and which part changes Anomalon.
3. **The repair Omega can reuse.** Trace one real failure into the next reconstruction, including a dangerous near-match, the check that catches it and what remains unresolved.
4. **Replacement text for the foundation.** Write the exact passages ready to insert, naming their positions and any sentence to remove. Keep the document legible to its author. Preserve claims that survive scrutiny.
5. **Evidence and stopping point.** Give executable checks where possible, commands actually run, dependencies, scope, counterexamples, untested claims and the smallest change required in the existing system. Use exact integers and rationals for finite certificates. If using Lean, use Lean 4 core with no placeholders, new axioms or Mathlib, and print theorem dependencies. Separate an author assertion, a finite check and a general proof.

Stop after one substantive advance and its limits. If the intended advance fails, deliver the strongest counterexample and the corrected statement suitable for the foundation. Do not replace this task with a survey, a new IR, an isolated puzzle or a follow-up prompt. Leave adoption and merge to the owner.

**AuthorityEffect: None.**

