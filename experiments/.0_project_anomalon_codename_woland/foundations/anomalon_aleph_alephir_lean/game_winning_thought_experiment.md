# Gemini, earn the free T-shirt

Imagine we have first dibs on building the most valuable technology humans have ever made. Its name is AlephIR. If we get it exactly right, the next mathematician can start where the last one stopped, even when the last one failed, changed models, or disappeared. The grand prize is one free T-shirt.

**Be delusional about the upside. Be merciless about what earns the shirt.**

Your job is to invent **one winning thought experiment**. What could we show a skeptical mathematician in one afternoon that would make them ask for AlephIR on their own hardest problem tomorrow? Give them control of the surprise. Give our strongest opponent a fair chance to win.

Start with the moment the skeptic sees the result. Write the two predictions we made before the reveal, what appears on screen, and what it means if we lose. Label the scene hypothetical. Then make it testable.

## Here is the premise I want you to attack

**Can we pay for a mathematical mistake once, preserve precisely why it failed, and let a stranger safely skip that work on a problem neither of us has seen?**

Imagine a second mathematician using a different model. The first team's chat, private reasoning, and original solver are gone. Both competing systems inherit the same public source material and checked history. A skeptic changes one hypothesis. Can the second mathematician find a proof, expose the nearest false variant with a countermodel, and point to the exact condition that determined which old work survived?

Maybe the whole advantage fits in twelve lines of ordinary code. Write those lines if you can. Think of two bolder rival experiments, including one that discards my premise. Choose exactly one winner and tell me in one sentence each why the others lost. You may conclude that AlephIR adds nothing.

## Solve this small puzzle before selling me the big idea

Use the same five atoms p, q, r, s, t throughout. Start with fact p, rules p → q and r → t, and demand “Does t follow?” The assignment with exactly p and q true is a countermodel. In two separate copies add one rule.

- In the first copy add q → r.
- In the second copy add q → s, where s was previously unused.

Both copies report “old countermodel invalid.” Work out both answers by hand. Exhibit the proof and the repaired countermodel. Identify the most tempting unsound shortcut. Give the cheapest ordinary algorithm that beats this demo. **This puzzle is public calibration. It can never count as the win.**

Use LGGR (Local Green, Global Red) and WDP (Witnessed Difference Programme) on your chosen experiment. Write the precise demand D and the report π. Show two cases with π(x) = π(y) and D(x) ≠ D(y), or explain why a better decoder already suffices. What additional observation m could separate them? How do you obtain it without asking for D or smuggling in the answer? Price the read. Show where it suffices and where it fails. Keep the question fixed. Separate detecting a failure from choosing a repair.

A collision defeats a particular report. If you claim to beat a whole class of competitors, define the class, fix one successful procedure, and supply a collision for each permitted competitor. The pairs may differ. Otherwise narrow the claim.

## Make the fight fair

Use these working labels for the experiment. They are independent of the EPIC phase numbers.

- **A₀** gets the best practical approach without AlephIR. Give it caching, search, ordinary dependency tracking, incremental reasoning, and the strongest domain-specific shortcut you can find.
- **A₁** gets the same inputs, model, tools, hardware, and budget plus AlephIR. Name the exact artifact it creates, what a stranger can recover from it, and the single operation you predict changes the outcome. Disable that operation and predict what disappears.
- **B — the transferable guard.** What are the weakest conditions under which a cheap rejection rule learned here can safely reject a candidate there? State the implication that protects every valid candidate. Show the smallest weakening that breaks it. When the source binding, mapping, or conditions fail, fall back to full checking. Compare A₁ with and without B. Let A₀ use the same rule if it can.

AlephIR can retrieve declarations and dependencies. Lean checks the formal claims. Distinguish discovering an answer from replaying a supplied certificate. A refusal is no countermodel. A missing proof is no disproof. Tell me what happens when an old artifact is stale, the goal changes, or the opponent replaces the model.

## Put numbers on perfection

Treat **100× faster, 50% cheaper, and four or five nines** as bets. Which one would actually change what a mathematician can afford to attempt? Pick one primary measure, a minimum worthwhile win, and a moonshot. Justify the numbers. Name a result that kills the idea.

Use the WDP guard calculation. For N candidates, h safe skips, verification cost v, setup C₀ and per-candidate guard cost g, compare N·v with C₀ + N·g + (N − h)·v. Derive break-even and the hit rate needed for 100×. Add unavoidable end-to-end work. Give a numerical example where the dream survives and one where it is impossible. Label assumptions. Calculate time and dollars separately.

Charge both sides for discovery, indexing, failed attempts, model calls, human help and final checking. Report cold and repeated use. Count every assigned pair, including timeouts and abstentions. At matched coverage, test whether A₁ takes at most 1/100 of A₀’s elapsed time and costs at most half as much per correctly completed pair. Keep the time limit fixed and score a timeout as an incomplete pair. A wrong accepted answer or a valid candidate silently discarded fails the run.

Which event deserves 99.99% or 99.999%? Separate uptime, coverage, and correctness. Define the denominator and estimate the evidence needed at 95% confidence, including the effect of related cases. Say what requires a proof. One striking pair can kill a universal claim. It cannot establish five nines.

## Give me a decision I can act on

1. **The reveal.** Open with the scene. Give the winning experiment a one-sentence wager and a T-shirt slogan.
2. **The attack.** For every load-bearing claim, including your favorite conclusion, give its hidden premise, strongest counterclaim, cheapest discriminating test, and the observation that changes your mind. Show the worked puzzle and arithmetic.
3. **The afternoon test.** Specify one local run without a swarm. Have an independent opponent freeze an unseen true/false pair, reference answers and scoring before tuning. Hide labels and solutions, randomize order, and exclude near-duplicates. Give the exact inputs each side sees, evidence saved, and predeclared win, tie, loss and inconclusive outcomes. Explain how a larger held-out family would test generality.
4. **The decision.** Choose build, revise, or stop. Name the cheapest reversible two-way door and the one-way commitment to defer. Give Muse the smallest next implementation step, a failing control and a pass condition. Keep one PR per phase. Every PR gets a reviewer from a different company and model family than the builder. Write that reviewer a five-line challenge to reproduce the result at the exact commit and break the strongest claim. Jeremy decides merges.

Use the current finite Horn proof and countermodel path when possible. If the winning experiment needs more, name the missing capability and give the smallest honest precursor. Keep governance cleanup separate. Mark what is proved, measured, assumed or proposed. Never invent a run, independent review, repository access or parity with OpenAI. A public comparison needs the same task, tools, budget and scoring.

**End with the sentence you would least like to hear from the opponent, then tell me how we can find out today whether they are right.** Finding the fatal flaw before we spend six months earns the shirt too.
