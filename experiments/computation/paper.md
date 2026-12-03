# From U0 to computation and its meaning

**Authoring workspace:** `experiments/computation/`

**Graph:** [dag/computation_dag.json](dag/computation_dag.json) (`computation-research-0.1`, status `SOURCE_REVIEW_IN_PROGRESS`)

**AuthorityEffect:** None

This file is the live manuscript for the local computation research map. Chapters 1 through 16 are in this edition. The node table remains the index of open obligations. Checked arguments stay on their cards and in the two historical manuscripts named below. This edition does not discharge the thirty-two nodes.

## 1. How to read

`CMP-G06`. This file is the only live manuscript. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) are historical editions. Their claim rows stay on those files. Citing a companion does not discharge a node on this map.

[monograph_disposition.jsonl](monograph_disposition.jsonl) records those three roles and one row for each tracked file under `experiments/computation` and `experiments/z_jhc`. [code/monograph_disposition.py](code/monograph_disposition.py) is the witness for that register. The row count is the tracked-file count at the revision under check. It is not a permanent census.

AuthorityEffect on this manuscript is None. A result here has force only on the terms named by its own row.

[code/check_live_manuscript.py](code/check_live_manuscript.py) checks this file against [paper_claim_ledger.md](paper_claim_ledger.md). The claim ids match one to one. Node rows `CMP-000` through `CMP-031` stay `OPEN`. Edition rows stay `RECORDED`.

## 2. A draft definition

`CMP-G07`. The draft [what_is_computation.md](intake/z_jhc/pfp_classical_computation/what_is_computation.md) is not accepted. Its opening wording is not a theorem. AuthorityEffect on that draft is None. Accepting the opening sentence would settle manuscript wording only. It would not move a CMP node.

The draft withdraws the previous four-slot form. That form said a computation exists only inside the form. The draft calls that a castle. The withdrawal stays. This edition does not restore the four-slot form.

The draft's opening wording, quoted and not accepted, is:

> Computation is foundational. From the two-ended floor upward, the cosmos proceeds by finite local rewrites of witnessed distinctions. That proceeding is a computation. It is not a machine added after the cosmos is already there, and it is not a status granted when a form is filled.

The draft's tape sentence, quoted and not accepted, is:

> A tape and a head are one priced computation, with a grammar and a supply of marks. They are not the foundation, and their absence is not the absence of computation.

A tape is one priced case in the draft. It is not a theorem of this edition.

The draft still names `experiments/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md` and section 1 of `experiments/z_jhc/gemini_carbon_high.md` as the source of the pressure. Those bytes are now at [chatgpt_vs_jeremy_what_is_a_computation.md](intake/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md) and [gemini_carbon_high.md](intake/z_jhc/gemini_carbon_high.md). They are wording pressure. They are not an authority.

Questions 2 through 5 in the draft stay closed until the opening sentence is accepted. This edition does not answer them.

Question 2. What is a quantum computation?

Question 3. What is computational irreducibility?

Question 4. Where does Wolfram overclaim?

Question 5. How do qubits and the QFT meet the Chalmers experiments?

## 3. Supplied U0, the witnessed step, naming, and a bit

`CMP-G08`. This chapter binds [CMP-001](dag/derivations/cmp-001.md) through [CMP-006](dag/derivations/cmp-006.md) to their open cards. Each of those nodes stays an open review obligation. A result here has force only on the terms named by the card it cites. Citing the card does not discharge the node.

`CMP-001`. The card states that recognizing the inscription `<>` records an event in a supplied frame, and that assigning an inhabited free two-ended orbit to that event is a further demand. The same two bytes can be paired with a one-point carrier or a two-point carrier. Their spelling does not decide two-ended coverage. `OWE-05` stays open: the mark does not by itself license the carrier or the orbit. The card also records that a Rust check covering this full obligation remains open.

`CMP-002`. The card states that, given a relation `R`, irreflexivity and an actual edge `R a b` give `a ≠ b` on the terms `HOST` and `REL`. The work remaining on the card asks what supplies the relation and the witness in each intended reading. A loop can sit beside a witnessed off-diagonal edge. Extending irreflexivity across a whole carrier needs further terms. This edition does not supply those terms.

`CMP-003`. The card states that a witnessed irreflexive edge and a connected free involution are different structures. Relating their presentations needs explicit coverage, symmetry, and extraction terms. A free involution that pairs 0 with 1 and 2 with 3 has two orbits. The one-edge pointed Boolean object is initial only among the relations and maps that preserve both designated endpoints. Which translations keep witnesses as data, and which give only an existential proposition, stays open on the card.

`CMP-004`. The card states that, on a single free orbit, the readout sends `x` to the decision that `x` differs from a chosen endpoint `a`, using decidable equality. Changing `a` to its partner complements the answer. The terms include `REFERENCE` and `ENDPOINT_READOUT`. Self-swap has no fixed endpoint. What supplies and transports the endpoint, or the path data used in the Agda construction, stays open on the card.

`CMP-005`. The card states that formula evaluation and rewriting use supplied resources. A repeated occurrence of a variable, and an available tape cell, each need a resource account before they model a computation in this program. A static list of marks supplies no transition rule. How repeated variables, blank cells, copying, erasure, and invocation are charged stays open on the card. The card also records that a Rust check covering this full obligation remains open.

`CMP-006`. The card states that, on the stated truth-function semantics, formulas made from variables, constants, and XOR do not express conjunction, and that a true constant together with binary NAND suffices for every finite-arity Boolean function on those semantics. The two-input XOR closure omits AND. The NAND closure contains all sixteen functions on two bits. How the gate, the shared reference, the constant, and the repeated inputs are realized and charged stays open on the card.

The bit in this chapter is that relative name. It is not a tape, and it is not a sentence about P versus NP. Cost and the comparison of P with NP are bound in chapter 5. Those nodes stay open.

## 4. Rewrites and one interpreter

`CMP-G09`. This chapter binds [CMP-007](dag/derivations/cmp-007.md) through [CMP-012](dag/derivations/cmp-012.md) to their open cards. The relative name on [CMP-004](dag/derivations/cmp-004.md) is a term those rewrites may hold on. That card stays open. Halting and the reading of an output stay separate. This edition does not close P versus NP.

`CMP-007`. The card states that, for a supplied relation between finite words, one step replaces an occurrence in context, and that reach is the reflexive-transitive closure of those steps. Every word reaches itself. An empty rule list has no successor step. An identity rule gives a self-step with the same visible word. What chooses the next match, provides storage, and charges the match and the replacement stays open on the card.

`CMP-008`. For deterministic partial updates, with disabled actions observable, the card states that a retained report determines the outcome of every finite continuation exactly when equal current reports agree on enabledness and, after each enabled action, on the next report. In the card's counterexample every state reports false, the action takes 0 to 1 and 1 to 2, and the action is disabled at 2. The starts at 0 and at 1 agree on the current report and on one step. A second action separates them. Which states, observable failures, and actions a program exposes stays open on the card.

`CMP-009`. The card states a minimum. The task is to reconstruct a task answer from a report. The comparison class is the exact encoders and decoders for a finite list of allowed states. The cost is the number of tag symbols. On those terms the least extra alphabet is the largest number of distinct answers at one report. The empty list requires zero symbols. Further code-sharing rules can raise that count. The card leaves the general execution-loop reachability, the decoder cost beyond this tag count, and the physical cost open.

`CMP-010`. A tape and a head are the simulation obligation on this card, and chapter 2 already records that, in the unaccepted draft, they are one priced case. The card states that fixed-width coding represents finite alphabets in binary, and that machine simulation also needs a blank convention, a head and state correspondence, transitions, and a cost relation. It records that a width-`w` injective letter code exists exactly when the alphabet size `N` satisfies `N ≤ 2^w`. The Lean decoder accepts a short zero block as letter zero. The Rust decoder rejects that block. Which bit streams may enter, who checks framing, and how each source step corresponds to target steps and tape growth stay open on the card.

`CMP-011`. The card states that one fixed machine in the pinned external host halts on the canonical encoding of a pair `(e, n)` exactly when the Kleene program `e` has a value at `n`. The local interpreter recovers each numerical value at a sufficient evaluation height. Reading that value from the compiled tape, and pricing the simulation, remain open on the card. The card also records two writers that share a halting domain and a one-transition clock and still write different bits on a common starting word.

`CMP-012`. The card states that the core Kleene language has no total Boolean program deciding self-halting, on the terms the card names. In the pinned external host, the card states that no Mathlib partial-recursive Boolean program decides normal-form reach for every word of the fixed machine in its faithful numbering. For one looping rewrite on a one-letter alphabet, the card states that normal-form reach is decided by testing whether the word is empty. That special case does not decide self-halting for the core language. How the faithful numbering and the supplied external evaluator enter the reconstruction from U0 stays open on the card.

Halting on `CMP-012` asks whether a run in the named class stops. The output reading left open on `CMP-011` asks whether the halted tape presents the value the local interpreter recovered. A halted run can still fail to present that value. This edition keeps those questions apart.

## 5. Cost, erasure, P and NP

`CMP-G10`. This chapter binds [CMP-013](dag/derivations/cmp-013.md) through [CMP-017](dag/derivations/cmp-017.md) to their open cards. Each of those nodes stays an open review obligation. A result here has force only on the terms named by the card it cites. Citing the card does not discharge the node. For a declared cost model and pairing, erasing a polynomially bounded second end leaves a polynomial-cost decision exactly when P equals NP in that model. `OWE-51`, the ordinary binary-tape question, stays open. External comparisons do not decide it. This edition does not close P versus NP.

`CMP-013`. The card states that a clean tape computation counts each enabled transition and composes in exactly `k₁ + 1 + k₂` steps on the intermediate word, and that pair encodings also charge their full bit length. The terms are `HOST`, `COST`, and `MACHINE_ENCODING`. The loose and clean projectors disagree on the one-bit word `1`. Agreement on canonical pairs does not license substitution on arbitrary words. The work remaining asks which prices transport to a different tape, arithmetic machine, or implemented host. For NAND on split one-bit inputs, the card states that Bob alone needs one transmitted bit, and that a labeled public leaf raises the minimum to two bits. The task is that NAND. The comparison class is those two output conventions. The cost is transmitted bits. The difference is the output convention. The factoring, Nash, log-rank, prophet-inequality, and sample-compression notes on the card are external comparisons. They do not decide `OWE-51`.

`CMP-014`. The card states that one finite machine and one polynomial clock decide a language on every binary word, and that clean-word acceptance and terminal-state acceptance define the same class on this tape. The cleanup estimate `|w| + 8t + 6` counts stack instructions. Using it directly as a tape bound skips compilation. TFQ-2603 is one uniform deterministic decider with a polynomial bound over all input lengths. A binary tape still needs an account of parsing and rejecting malformed strings. The work remaining asks what extra representation and overhead would identify this class with another declared host.

`CMP-015`. The card states that a single P verifier receives the encoded input and certificate, and that, for each input, membership is equivalent to existence of a certificate of polynomially bounded bit length. The extra term is `VERIFIER_INPUT`. The card charges verifier time on `2|x| + 2 + |y|` bits. Both `01` and `10` decode to the empty pair. Only `10` is its canonical encoding. Checking a proposed witness leaves the cost of finding it open. The discrete-log note stays a comparison. The uniform search bound and the cost of validating arbitrary encodings stay open. The work remaining asks which bit encoding, branching program, and tape simulation give equivalence with a polynomial-time nondeterministic machine.

`CMP-016`. The card leaves this work open: specify a uniform binary-tape program that emits the whole tableau from the original verifier input, give both directions of satisfiability, and bound the emitted bits and the actual tape transitions in the original input length. Local checks cover the guarded copy. For an enabled copy, the clauses `¬g ∨ ¬new ∨ old` and `¬g ∨ new ∨ ¬old` enforce `new = old`. With the guard enabled, the first clause alone allows a one to become a zero. The second alone allows a zero to become a one. A correct cell-copy constraint still needs start, transition, and acceptance constraints. Independent cell choices can give false acceptance. Emitting the formula on the binary tape remains open.

`CMP-017`. The card asks whether, for the same binary tape and pair encoding, every language with a polynomially bounded P verifier has a deterministic polynomial-time decider. The easy inclusion is separate from the open converse. Function programs charged by output length and finite bounded-query oracle programs satisfy the same four abstract structures and give opposite answers to their internal statements. The converse inclusion, or a language separating the declared ordinary tape classes, remains open. Oracles, nonuniform circuit statements, and the query bounds named on the card are not an ordinary tape-time separation. `OWE-51` is this ordinary open question.

The source [WitnessedOccurrenceCost.lean](../../fm/lean/math/Computation/WitnessedOccurrenceCost.lean) states `pequalsnp_iff_second_end_erasure`. For a declared calculus `(M, pair)`, erasing a polynomially bounded second end from any polynomially checkable binary relation leaves a relation decidable in polynomial cost exactly when P equals NP in that model. The file header says that equivalence does not settle `OWE-51`. The source comment records an empty axiom list on that equivalence. This edition did not re-elaborate the file. The same source states that `PEqualsNP` holds for `fnModel` with pairing `tpair`, and that it does not hold for `oOutLenModel` on `diagOracle`, under the same output-length charge and the same pairing. Those opposite answers are not the ordinary tape question. Grammar and run charge stay different. Specializing the declared calculus to the repository binary tape is the open question on `CMP-017`.

[CMP-028](dag/derivations/cmp-028.md), [CMP-029](dag/derivations/cmp-029.md), [CMP-030](dag/derivations/cmp_030.md), and [CMP-031](dag/derivations/cmp_031.md) stay open in the index. They do not decide `OWE-51`. A projection example, an external factorization runtime, and a quantum promise algorithm do not close P versus NP. A signed sum is a counting statement. Chapter 6 binds that obligation. The node stays open. An ETH consequence needs its own transfer. That comparison stays on `CMP-029`.

## 6. What is being summed?

`CMP-G11`. This chapter binds [CMP-018](dag/derivations/cmp-018.md) through [CMP-022](dag/derivations/cmp-022.md) to their open cards. The question is what a boundary sum is counting. Two checked examples are quoted below as the theorems named there. Citing a card or either theorem does not discharge a node. `OWE-51` stays open. This edition does not close P versus NP.

`CMP-018`. The card states that a signed sum counts a difference of two witness sets, and that connecting it to a SAT counter requires preserving each assignment's number of extensions and the original variable count. The terms include `ALGEBRA` and `COUNTING_DOMAIN`. Replacing a four-literal clause with a uniquely forced fresh bit preserves each fiber on the card's stated account. A decision-preserving split has 24 extensions across 15 satisfying assignments. Over the two-element field, two positive witnesses can sum to zero. The work remaining includes a complete CNF compiler, with duplicate and free-variable handling and a cost bound, and the cost of finding the involution that pairs opposite contributions.

`CMP-019`. The card states that a shortcut lower bound requires a specified prediction task, a comparison class of algorithms, and a cost measure. Two earlier uses quantify over different objects. One quantifies over compositions of declared unary operations. The other tests whether a word has a successor under a supplied rule relation. A constant operation can merge distinct endpoints. A word with an identity rule has an outgoing step. Neither example bounds the time needed to predict a trajectory. The work remaining asks for which family of inputs and required outputs every algorithm in a stated comparison class can be charged a lower bound. Question 3 in the draft stays closed. This chapter does not answer what computational irreducibility is.

`CMP-020`. The card states that an additive state-dependent charge is constant on equivalent finite histories exactly when the two orders around each generating commuting square have equal total charge. In the card's counterexample the word is `0101`, the swaps at positions 0 and 2 both fire, and both orders end at `1010`. With the card's prices, one order costs 3 and the other costs 2. The work remaining asks which independence, prices, and retained history records the program actually uses, and what terms would justify comparing histories across different seeds or observers.

`CMP-021`. The card states that, for a supplied rule dictionary, every successful finite run with natural-number codes appears in some enumerated finite stage. It records that the all-rule target is Wolfram's proposal and that the finite stages are a local construction. Rule code `B + 1` is missing at stage `B`. A Boolean dictionary with all seeds false and every transition disabled has exhaustive description coverage over the stages and never reaches true. The work remaining asks for an effective dictionary and seed coding from the earlier nodes, for equivalence across rule presentations, and for any intended infinite history, readout, and observer resources. Question 4 in the draft stays closed.

`CMP-022`. The card asks which later answers are recoverable from a retained boundary record and which require joint data, and what rule combines histories in each fiber. On a finite list of complex integer weights, the card states that the coherent weight differs from the separately summed weight by twice the sum of pairwise real cross terms. The two one-site marginals agree for the plus and minus Bell states. A joint Hadamard followed by parity distinguishes them. No function of those marginals alone returns that parity in both cases. The work remaining asks which history equivalences preserve the next permitted operation and its readout, and which scalar laws, preparations, and detector terms can be constructed along the path from U0.

The source [BoundaryProjectionBridge.lean](from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean) states `swap2_schedule_vs_history_class_counts`. On `swap2Sys`, the start word is `[false, true, false, true]` and the end word is `[true, false, true, false]`. The schedules `swap2Path02` and `swap2Path20` carry labels `[0, 2]` and `[2, 0]`. They are distinct schedules, and they are one `HistoryClass`. The descended length of that class is 2. Pushing weight 1 forward yields 2 on the schedules and 1 on the class. The same source states `signed_and_gi_cancellation_break_support`. On the carrier `[false, true]`, with both marks sent to one boundary point, the integer weights 1 and -1 sum to 0, and the support pushforward of those nonzero marks is true. The same split holds for the stated Gaussian-integer weights, the pair `GI.one` with `GI.negOne` and the pair `GI.imag` with its negative. The source text of the schedule theorem applies `Quotient.sound`. The file header states that the module's axioms lie among `propext` and `Quot.sound`. This edition did not re-elaborate the file. These two counts are not a normalized amplitude, a gate composition, or a Born readout.

## 7. Qubits as further terms

`CMP-G12`. This chapter binds [CMP-023](dag/derivations/cmp-023.md). Normalized amplitudes, gate composition, and Born readout are further terms. They are not a consequence of the classical sum in chapter 6. [CMP-024](dag/derivations/cmp-024.md) and [CMP-025](dag/derivations/cmp-025.md) stay open. Question 2 in the draft stays closed. This chapter does not answer what a quantum computation is.

`CMP-G22`. One exact ensemble in dimension six, the identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix, has order-2 frame potential 45. The ideal value for four mutually unbiased bases is 36, so the defect on this ensemble is 9. The same total lies above the Welch lower bound 192/7. The defect does not establish that no quartet exists. Replacing Tao's basis by a second Fourier basis, altering one identity entry, or reading the defect as a nonexistence proof is rejected. This calculation does not discharge CMP-023, CMP-024, or CMP-025, and it does not answer what a quantum computation is. [Frame potential](../../code/rust/math/mub/frame_potential.rs) · [Lean counts](../../fm/lean/mub/MUB/FramePotential.lean) · [MUB ledger](../noah_invariant_systems_mub/paper_claim_ledger.md)

`CMP-023`. The card compares the two-bit phase-oracle circuit with its three-bit ancilla realization, given a basis, a reversible oracle, phase operations, and a specified final readout. For each of the 16 two-bit truth tables, the card states that the two ancilla amplitudes at each output are the phase amplitude and its negative, and that summing their squared weights doubles both numerator and denominator. The eight off-promise tables each have zero-output squared weight 4 out of 16. The one-query classifier requires its promise and a supplied oracle. The work remaining asks where phase and tensor composition enter the path from the witnessed relation, and which preparation and measurement implement the squared-weight rule. The companion [From U0 to Computation](from_u0_to_computation/paper.md) records finite Deutsch–Jozsa cases on the two-bit promise and one Grover step for four targets. Citing that record does not discharge this node.

`CMP-024`. The card compares an exact all-width Fourier circuit over a cyclotomic ring with the resources needed to generate and approximate it in a fixed gate basis. It states that the unnormalized circuit equals the DFT entrywise for `n ≥ 1`, and that for `n ≥ 2` omitting the final swaps changes entry `(1, 1)`. The all-width algebraic gate count prices indexed phases at unit cost. The work remaining asks for the fixed gate basis, the approximation procedure, the generator running time, and any cost beyond the Fourier circuit. That uniform compilation stays open. A finite circuit receipt is not that compilation.

`CMP-025`. The card asks for a bounded-error circuit family on stated computational terms, and then which physical preparation, gates, readout, and recovery realize it at each input size. It records a polynomial-time uniform, polynomial-size family over a specified finite basis, with acceptance at least 2/3 on yes inputs and at most 1/3 on no inputs, and a per-gate operator-norm account. The card also records that a checked uniform-family realization and the fault-tolerance account remain open. A fixed-width query success and an algebraic Fourier gate count each leave the uniform bounded-error language decision open. A finite gate table is not a fault-tolerant quantum computer. The card's comparison of this model with NP stays open. This edition does not treat BQP as having swallowed NP.

## 8. Physical readout and the continuation loop

`CMP-G13`. This chapter binds [CMP-026](dag/derivations/cmp-026.md) and [CMP-027](dag/derivations/cmp-027.md). [CMP-026](dag/derivations/cmp-026.md) and [CMP-027](dag/derivations/cmp-027.md) stay open. A result here has force only on the terms the cards name: `PHYSICS`, `HOST`, `RULES`, `COST`, and `RESOURCE`. Citing a card does not discharge a node. This edition does not report a physical observation.

`CMP-026`. The card states that, for the specified global depolarizing model, the exact retained-distance product can stay above one half at all finite depths while every step adds noise. The catalog [catalog_limits.md](dag/derivations/catalog_limits.md) records the schedule `p_i = 1/(i+2)^2`. Each step diminishes contrast. After `t` steps the exact fraction of input trace distance retained is `(t+2)/(2(t+1))`. That fraction stays above one half and tends to one half. For a constant rate `1/4` the fraction is `(3/4)^t`. Per-step noise on this schedule does not force the retained-distance product under one half at every finite depth. The catalog records that a Lean check covers the finite-product identity and the strict lower bound at every depth, and that the matrix-channel product is credited to the source. This edition did not re-elaborate that check. The blanket inference from positive per-step noise to total forgetting fails for this schedule. Inferring that a machine's error exceeds a budget because a sufficient upper-bound test failed also needs further evidence. Carroll's correction-window calculation separately requires an independently justified enclosure for the actual trajectory. A named device still needs its own preparation, gate order, readout, and error model. The physical realization on the card remains open.

`CMP-027`. The card's task is to specify continuing on a report, completing it, or returning an obstruction with a charged cost. The continuation loop is that specification: continuing, completing, or returning an obstruction with a charged cost. The loop is not an agent. Individually compatible reports can lack a common execution. Lean and Rust receipts for the loop are pending. The work remaining on the card includes reading each bound source and recording line spans and hashes.

The note [report_verdicts.md](dag/derivations/report_verdicts.md) records one unresolved-report case. Four proposals produce two reports. The first occurs once on a valid proposal and once on an invalid proposal. The second occurs on two valid proposals. The note records that a procedure may authorize the second, and that it leaves the first unresolved when both authorization and rejection are required to be sound. Of nine two-report policies, the note records exactly two that meet those terms: `(unresolved, authorized)` or `(unresolved, unresolved)`. The note records that its site fixtures supply neither a physical observer nor a trust rule. Citing that note does not discharge `CMP-027`.

## 9. A short open question

`CMP-G14`. Nothing in this tree states string theory or M-theory as this proceeding. No theorem is written here. A later source inside the tree would have to state that question, or state the proceeding, and name a Lean or Rust host or the missing check. General relativity stays outside this chapter. The Chalmers experiments stay outside this chapter. Question 5 in the draft stays closed. This chapter does not answer questions 2 through 5.

The schedule of this question is [comp_merge_epic_plan.md](comp_merge_epic_plan.md). Citing that plan does not discharge a node.

## 10. Intelligence and ASI

`CMP-G15`. [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md) proposes a capability profile and a human-reference test. This edition does not accept that proposal as a theorem. AuthorityEffect stays None. This edition does not rank a system here as intelligent, as an ASI, or as beyond an ASI.

The review proposes these terms before a ranking: a family of tasks and environments, an observation channel, permitted actions, a feedback protocol, and budgets for time, memory, data, and tools. The cost measure is the declared budget. The comparison class is the set of agents scored on that same family. A scalar order needs published weights. Without those weights, two profiles can cross and the order is not total. A ranking that holds off the declared terms is not established by the review.

The review records two equally priced one-query policies on two independent fair hidden bits. One policy queries the first bit. The other queries the second. Scored on reporting each bit, with a fair guess for an unseen bit, their profiles are `(1, 1/2)` and `(1/2, 1)`. Those crossed profiles stay incomparable. If two equiprobable worlds give the same record and require opposite answers, any policy that sees only that record succeeds with probability at most 1/2. Giving the missing observation changes that ceiling. Faster postprocessing of the original record preserves the collision.

The review's proposal for ASI is measured performance that exceeds a predeclared human reference on a broad, explicitly specified family of domains. One proposal in the review takes `h_j` as a chosen expert-human quantile on domain `j` and asks that the agent's lower confidence bound in each domain exceed `h_j` by a specified margin, with human-baseline uncertainty, margins, and joint uncertainty fixed before testing. The quantile, the margins, and the domains are research choices in that review. A benchmark win on one task is that benchmark result. It does not meet the every-domain proposal.

This edition reports no system measured against the proposed human reference on the declared tasks and budgets.

A PFP campaign, the continuation loop, and a quantum circuit are not that measurement. The loop is not an agent.

The review separates what it calls beyond ASI into two distinct tests. One compares a candidate with a specified system that already meets the human-reference test, on shared tasks, observations, and resources, and asks for weak dominance on the predeclared domains together with a reproducible strict gain on at least one domain. Gains and losses on different domains leave the profiles incomparable. The other test changes the terms, by an additional observation, more time, or an oracle. Adding an observation or an oracle is a different test from exceeding a declared human quantile on shared terms. Calling a system beyond ASI supplies no evidence that it possesses a halting oracle.

The review, pinned at `e62b834471eaa85453fb23fa0e4a9fc5ec48e070`, states that none of the files in its own 144-file index measures the proposed human comparison. [comp_merge_epic_plan.md](comp_merge_epic_plan.md) records a later census of [comp_merge.jsonl](comp_merge.jsonl): 676 rows, written 2026-11-28. Those counts belong to those documents. They are not a permanent census. This edition did not re-count them.

The review lists priority 4 as future work: one explicit obstruction family, a held-out protocol, a measurable human reference, then three interventions kept separate, a missing observation, extra compute, and a changed task. This edition does not perform that test.

## 11. The node table

`CMP-G16`. The node table under Lean / Rust / Receipt Pointers is the index of `CMP-000` through `CMP-031`. Every one of those rows stays `OPEN`. This chapter does not change a status, and it does not print a second copy. Citing the table does not discharge a node. `CMP-000` stays in that table and stays open. No chapter in this edition moves it.

The chapters above bind spans of that same table and leave the buckets where they were.

| Chapters | Nodes | What this edition keeps open |
| --- | --- | --- |
| 3 | `CMP-001` through `CMP-006` | `OWE-05` |
| 4 | `CMP-007` through `CMP-012` | Halting and the reading of an output stay separate. |
| 5 | `CMP-013` through `CMP-017` | `OWE-51`. This edition does not close P versus NP. |
| 5, as comparisons | `CMP-028` through `CMP-031` | External comparisons do not decide `OWE-51`. |
| 6 | `CMP-018` through `CMP-022` | The classical sum does not supply the further quantum terms. |
| 7 | `CMP-023`, with `CMP-024` and `CMP-025` still open | The draft's quantum question stays open. |
| 8 | `CMP-026` and `CMP-027` | No physical observation is reported here. The loop is not an agent. |
| 9 and 10 | no added node | Chapter 9 writes no theorem. Chapter 10 records the measurement sentence. |

## 12. Support map and file guide

`CMP-G17`. [monograph_disposition.jsonl](monograph_disposition.jsonl) is the file register. [code/monograph_disposition.py](code/monograph_disposition.py) is its witness. [monograph_support.jsonl](monograph_support.jsonl) is the support map. [code/monograph_support.py](code/monograph_support.py) joins that map to [computation_vision_ledger.json](computation_vision_ledger.json) and [computation_vision_verification.md](computation_vision_verification.md). Each support row names a section, a declaration or test, a limit, and a register path. A file class and a chapter number do not make a support row. The support map is not the whole book. Where the vision ledger marks an entry open, the support row keeps that entry open. This chapter states no new theorem.

A chapter uses a register row when this manuscript cites that path and names a limit. The support map may join a declaration at that path. When the host lies outside the register, the row uses the verification note. Those joins are not a second narrative.

The register classes, and the rule for this edition, are these.

- `LIVE_MANUSCRIPT`. This file only.
- `HISTORICAL_MANUSCRIPT`. The two companion manuscripts. They stay linked. They are not pasted into this chapter.
- `CHAPTER_SOURCE`. A named source a chapter may restate only with a claim id, a host, and a limit. AuthorityEffect on that source stays None. The unaccepted draft and [COMPUTATION_REVIEW.md](COMPUTATION_REVIEW.md) are in this class.
- `CHECK`. Lean, Rust, and Python that recompute a stated finite witness. The axiom-audit files stay separate rows in this class. A shared filename is not byte-identity evidence. These files stay witnesses. They are not chapters.
- `FROZEN_EVIDENCE`. Cards, inventories, receipts, encyclopedia intake, PFP yaml, and evidence JSON. The register and the support map are in this class. Citing a frozen file does not discharge a node.
- `EXTERNAL_COMPARISON`. Cogentic sources and the ETH notes. They do not decide `OWE-51`.
- `WORDING_PRESSURE`. The model and textbook essays under the intake tree. They are not authorities.
- `DUPLICATE`. Admitted only with byte-identity evidence or a supersession record.
- `OUT_OF_TREE_RADAR`. A path outside the two directories. This edition does not make that path a chapter.

These trees stay appendices. A chapter may cite a witness in them. It does not absorb the tree.

- Lean witnesses under [lean](lean), [from_u0_to_computation/lean4](from_u0_to_computation/lean4), and [intake/z_jhc/pfp_classical_computation/lean4](intake/z_jhc/pfp_classical_computation/lean4), together with the repository host [lean4/Computation](../../lean4/Computation). That host stays cited and is not copied.
- Rust witnesses under [rust](rust).
- Python checks under [code](code).
- Cogentic comparison files under [sources/google_cogentic](sources/google_cogentic) and [sources/google_integer_factorization](sources/google_integer_factorization).
- PFP yaml and evidence under [intake/z_jhc/pfp_classical_computation](intake/z_jhc/pfp_classical_computation).

The named gap is the join this map does not finish. The support map does not join every register row. Chapter 13 cites the support seed through the program table. Chapter 14 records the register rows outside that map. This chapter does not fill that join.

## 13. What the support seed joins

`CMP-G18`. Chapter 12 left two lists. This chapter cites the support rows through the program table in [computation_vision_verification.md](computation_vision_verification.md). [monograph_support.jsonl](monograph_support.jsonl) is the map those rows join. The stored marks are read from [computation_vision_ledger.json](computation_vision_ledger.json). This chapter does not join the register rows that map leaves out. A stored mark is not a discharge of a CMP node. This chapter states no new theorem.

In the table below, the terms are the terms column of that program table. The stored mark is open, obstructed, or neither. Neither means the stored mark is neither open nor obstructed.

| Item | Ledger | Stored mark | Terms |
| --- | --- | --- | --- |
| 1 | `p2` | obstructed | Inscription alone, the accepted byte frame with receipt and supply event, and swap invariance on supplied `U0`. |
| 2 | `p4` | neither | Decidable equality, chosen reference, fixed-point freedom and two-slot coverage. |
| 3 | `p5` | obstructed | `XorForm` with constants and variables, and `MonoForm` with and/or. |
| 4 | `p6` | neither | True leaf, NAND, repeated formula variables and a false-initialized second slot. |
| 5 | `p8` | neither | One binary tape, blank cells, one enabled transition per tape step, clean output and four binary stacks. |
| 6 | `p9` | neither | A represented configuration `Rep c w`, with far-end blank equivalence and the machine's contextual rules. |
| 7 | `p10`, `p11` | `p10` neither; `p11` obstructed | Declared target and certificate, bounded rule sides and sizes, unit cost per mark, cell or write, and separate blind-search code/offset bounds. |
| 8 | `p12` | neither | Earlier-wire Boolean gates, gate count and finite representability at every length for prefix absorption. |
| 9 | `p13` | neither | Well-formed earlier-wire NAND straight-line circuits, a free output-wire choice and size counted in gates. |
| 10 | `p14` | obstructed | Half-count on the named finite reports, sealed interior for Fano compression and pole flip for the separate full-count identity. |
| 11 | `p16` | neither | Monotone fuel, self-delimiting programs, the declared simulation overhead and pointwise clock comparison. |
| 12 | `p17` | open | Cost model and pairing for `PEqualsNP`, the one-head standard model, and the output-length function model as a separate instance. |
| 13 | `p18` | neither | Finite CNF and a `LocalTableau` machine, input and supplied clock. |
| 14 | `p22` | neither | Retained Boolean mark, well-formed vertex indices, sealed patch and clocked local-machine compilation. |
| 15 | `p23` | open | The punctured Fano boundary, fresh interior, polynomial second-end length bound, declared model and pairing. |
| 16 | `p24` | neither | Finite Boolean carrier, true Toffoli ancilla, injective dilation and cleared Gaussian-integer basis encoding. |
| 17 | `p25` | neither | A primitive root in the declared cyclotomic ring, the fixed `Z[zeta_8]` circuit and its algebraic scale. |
| 18 | `p26` | obstructed | Integer three-bit crossing tables, degree ≤ 2, entrywise nonnegative pieces, and ordinary versus fermionic closure. |
| 19 | `p27` | open | Fixed-width gate encoding, normalized rational carrier for the telescope, and separate terms for a uniform generator, error and readout. |
| 20 | `p28` | obstructed | Supplied validity and report maps, and independently supplied terminal policies. |
| 21 | `p29` | neither | Unary `certModel`, concatenation, polynomial size bound and encoded rewrite reachability. |
| 22 | `p30` | open | Declared queue and squared-error sequences, supplied error decay and bounded backlog. |
| 23 | `p31` | obstructed | Commutative `Int` and Gaussian-integer weights, Boolean support and the declared two-bit projection fixture. |

The mark is the kind stored in the vision ledger. It is not a discharge of a CMP node. `p17`, `p23`, `p27`, and `p30` stay open. `OWE-51` stays open on item 12, and the output-length model stays a separate instance. On item 19, the verification note records that uniform compilation and a comparison of this model with NP stay open. On item 22, the verification note records that a physical threshold still needs its own noise, gadget, decoding, and scaling terms. The support row whose declaration is `p_iff` joins `p8` and `p17` and keeps `OWE-51` open. Dropped ledger ids stay out of the support map: `p0`, `p1`, `p3`, `p7`, `p15`, `p19`, `p20`, and `p21`. The checked-result column of the verification note is not restated here. Citing this table does not discharge a node. Chapter 14 records a register row the support map does not join. A file class and a chapter number do not make that row.

## 14. What the map leaves out

`CMP-G19`. Chapter 13 cited the support seed. This chapter records the register rows that seed does not join. [monograph_support.jsonl](monograph_support.jsonl) joins a declaration to one path. [monograph_disposition.jsonl](monograph_disposition.jsonl) is the register. [code/monograph_support.py](code/monograph_support.py) is the witness that a file class and a chapter number do not make a row. This chapter adds no support row. The register and the support map were not regenerated in this chapter. This chapter states no new theorem.

The path column names these files, and no other register path.

- [computation_vision_verification.md](computation_vision_verification.md). `FROZEN_EVIDENCE`.
- [dag/derivations/tape_classes.md](dag/derivations/tape_classes.md). `FROZEN_EVIDENCE`.
- [lean/ComputationReview/CircuitLengths.lean](lean/ComputationReview/CircuitLengths.lean). `CHECK`.
- [from_u0_to_computation/lean4/FromU0ToComputation/IrreducibilityAndHierarchy.lean](from_u0_to_computation/lean4/FromU0ToComputation/IrreducibilityAndHierarchy.lean). `CHECK`.
- [witnessed_difference_erasure/paper.md](witnessed_difference_erasure/paper.md). `HISTORICAL_MANUSCRIPT`.
- [from_u0_to_computation/lean4/FromU0ToComputation/CombinatorAndReversibleBasis.lean](from_u0_to_computation/lean4/FromU0ToComputation/CombinatorAndReversibleBasis.lean). `CHECK`.
- [from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean](from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean). `CHECK`.
- [from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean](from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean). `CHECK`.
- [from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean](from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean). `CHECK`.
- [from_u0_to_computation/paper.md](from_u0_to_computation/paper.md). `HISTORICAL_MANUSCRIPT`.
- [from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean](from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean). `CHECK`.

A register row whose path is absent from that column stays outside the map. Both historical manuscripts are in the column. That join does not paste either manuscript into this chapter and does not discharge a node. This file is in the register and is absent from the column.

`CHECK` and `FROZEN_EVIDENCE` each have rows in the column and rows outside it. A class does not move the outside rows in. The column names no `LIVE_MANUSCRIPT` row, no `CHAPTER_SOURCE` row, no `EXTERNAL_COMPARISON` row, and no `WORDING_PRESSURE` row. `WORDING_PRESSURE` is not an authority. External comparisons do not decide `OWE-51`. The register read with this chapter has no `DUPLICATE` row and no `OUT_OF_TREE_RADAR` row.

Chapter 15 records one declaration the first verification table omitted. This chapter does not add one. Open vision-ledger entries stay open. `OWE-51` stays open. Citing the path column does not discharge a node.

## 15. One declaration the audit already recorded

`CMP-G20`. Chapter 6 quotes `swap2_schedule_vs_history_class_counts` from [BoundaryProjectionBridge.lean](from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean). The first declaration table omitted that name. A later section of [computation_vision_verification.md](computation_vision_verification.md) records it as item 24 on ledger `p32`. The stored mark on `p32` is obstructed. Citing the row does not discharge a node. `CMP-018` through `CMP-022` stay open. `OWE-51` stays open.

The row's terms are `HOST`, `RULES`, and `COST`, the graph terms on [cmp-020.md](dag/derivations/cmp-020.md). Chapter 6 records that the two schedules are distinct and one history class, and that the pushed counts differ. This chapter does not restate that source as a new theorem.

The dependency list is the one stored for this declaration in [lean_axiom_audit.json](from_u0_to_computation/evidence/lean_axiom_audit.json): `Quot.sound` and `propext`. This edition did not re-elaborate the Lean file. [monograph_support.jsonl](monograph_support.jsonl) was regenerated from the verification tables, including this row. [monograph_disposition.jsonl](monograph_disposition.jsonl) was not regenerated. A file class and a chapter number do not make a support row.

Chapter 16 records one more declaration that same audit already stored. This chapter does not add it. This chapter states no new theorem. Open vision-ledger entries stay open.

## 16. One more declaration the audit already recorded

`CMP-G21`. Chapter 15 recorded `swap2_schedule_vs_history_class_counts`. The same From-U0 audit records `fibre_descent_vs_fibre_aggregation` in [BoundaryProjectionBridge.lean](from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean). A later section of [computation_vision_verification.md](computation_vision_verification.md) records it as item 25 on ledger `p33`. The stored mark on `p33` is obstructed. Citing the row does not discharge a node. `CMP-018` through `CMP-022` stay open. `OWE-51` stays open.

The row's terms are `HOST` and `ALGEBRA`, the graph terms on [cmp-022.md](dag/derivations/cmp-022.md). The source states that descent requires equal weights on a fibre, and that a fibre-constant weight pushes forward as the boundary value added once for each matching entry in the supplied carrier list. Repeated entries count separately. On the carrier `[false, true]`, with both points sent to one boundary point, the weights 1 and 2 do not descend, and the pushed total is 3. This chapter does not restate that source as a new theorem.

The dependency list is the one stored for this declaration in [lean_axiom_audit.json](from_u0_to_computation/evidence/lean_axiom_audit.json): `Quot.sound` and `propext`. This edition did not re-elaborate the Lean file. [monograph_support.jsonl](monograph_support.jsonl) was regenerated from the verification tables, including this row. [monograph_disposition.jsonl](monograph_disposition.jsonl) was not regenerated. A file class and a chapter number do not make a support row.

Further declarations in that same audit stay outside this table. Adding another is a later change. This chapter states no new theorem. Open vision-ledger entries stay open.

## Statement

Record the local route from a supplied U0 occurrence and a witnessed irreflexive relation through naming, rewriting, machines, cost, counting, multiway histories, quantum readout, and physical interpretation. Each node remains an open review obligation. An incoming edge is either a proposed research prerequisite or a comparison. Neither kind transfers a proof.

## Holds On (Terms)

The graph's term catalog supplies these names. A result on this map has force only on the terms named by its own card.

`CMP-G05` records the status marks below. The marks are stored. This edition does not construct a term.

Fifteen terms are marked `SUPPLIED_OR_TO_BE_CONSTRUCTED`: `HOST`, `REL`, `ORBIT`, `REFERENCE`, `RESOURCE`, `RULES`, `COST`, `ALGEBRA`, `PHYSICS`, `RANDOMNESS`, `ENDPOINT_READOUT`, `FORMAL_POLYNOMIAL`, `COUNTING_DOMAIN`, `MACHINE_ENCODING`, `VERIFIER_INPUT`.

Seven terms are marked `SUPPLIED_FOR_THIS_COMPARISON`: `TERM_UNORDERED_PAIR_WITH_REPETITION`, `TERM_DECIDABLE_EQUALITY_ON_H`, `TERM_DIRECTED_NONINJECTIVE_STEP`, `TERM_EQUAL_INITIAL_CONDITION`, `TWO_QUBIT_PRODUCT_RETRACTION`, `XX_QUARTER_TURN`, `COMPUTATIONAL_BASIS_READOUT`.

## Discharges / Extends

Review remains open. This edition records the graph census below and points at existing cards. It adds no proof edge and changes no node bucket.

On this checkout the graph file records:

- `CMP-G01`. 32 nodes, 73 edges, and 22 terms. Every bucket is `OWED`. Every `authority_effect` is `None`. The file status is `SOURCE_REVIEW_IN_PROGRESS`.
- `CMP-G02`. The only edge kinds are `requires_review_of` and `provides_comparison`.
- `CMP-G03`. Review totals are `inventory` 2529, `reviewed_in_full` 1808, `partially_reviewed` 4, and `pending` 717.
- guide path `dag/derivation_dag.json` at repository revision `25f6b6b2db89bb77b968e6746528e0d95a805cb0`

Those review totals are the numbers stored in the graph. This edition did not re-read the inventory row by row.

## Counterexamples / Excluded Scope

`countermodel:` none added in this edition.

`obstructs:` treating a `requires_review_of` edge, a `provides_comparison` edge, a source-file hash, or a full reading mark as a proof of the target node. The graph's own edge notes say a prerequisite carries no proof or authority transfer, and a comparison does not become part of the target definition.

`CMP-G04`. Companion manuscripts are separate ledgers. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) keep their own claim rows. This index does not import their rows as discharges of `CMP-000` through `CMP-031`. Citing them here does not move a node out of `OWED`. `OWE-51` stays open in those manuscripts.

Card prose was not rewritten. Relative links inside [dag/derivations](dag/derivations) that step up to `code/`, `rust/`, or the repository root are one directory short of those targets. A link to `../computation_dag.json` still reaches the graph.

## Lean / Rust / Receipt Pointers

The node table is the receipt index. Each card is the obligation. Local Lean and Rust checks named by a card stay on that card. This file does not replay them.

| Node | Obligation | Card |
| --- | --- | --- |
| `CMP-000` | Formal host and checks | [cmp-000.md](dag/derivations/cmp-000.md) |
| `CMP-001` | Inscription and supplied U0 | [cmp-001.md](dag/derivations/cmp-001.md) |
| `CMP-002` | Witnessed irreflexivity | [cmp-002.md](dag/derivations/cmp-002.md) |
| `CMP-003` | Relational and involution presentations | [cmp-003.md](dag/derivations/cmp-003.md) |
| `CMP-004` | Relative binary naming | [cmp-004.md](dag/derivations/cmp-004.md) |
| `CMP-005` | Supply copying and composition | [cmp-005.md](dag/derivations/cmp-005.md) |
| `CMP-006` | Boolean coupling and NAND | [cmp-006.md](dag/derivations/cmp-006.md) |
| `CMP-007` | Rewriting and reach | [cmp-007.md](dag/derivations/cmp-007.md) |
| `CMP-008` | Continuation sufficiency | [cmp-008.md](dag/derivations/cmp-008.md) |
| `CMP-009` | Completion retention and erasure | [cmp-009.md](dag/derivations/cmp-009.md) |
| `CMP-010` | Binary tape simulation | [cmp-010.md](dag/derivations/cmp-010.md) |
| `CMP-011` | Universal interpreter | [cmp-011.md](dag/derivations/cmp-011.md) |
| `CMP-012` | Halting and diagonalization | [cmp-012.md](dag/derivations/cmp-012.md) |
| `CMP-013` | Cost and encoding | [cmp-013.md](dag/derivations/cmp-013.md) |
| `CMP-014` | P on declared terms | [cmp-014.md](dag/derivations/cmp-014.md) |
| `CMP-015` | NP and verification | [cmp-015.md](dag/derivations/cmp-015.md) |
| `CMP-016` | Reductions and Cook Levin | [cmp-016.md](dag/derivations/cmp-016.md) |
| `CMP-017` | P versus NP | [cmp-017.md](dag/derivations/cmp-017.md) |
| `CMP-018` | Counting and cancellation | [cmp-018.md](dag/derivations/cmp-018.md) |
| `CMP-019` | Irreducibility | [cmp-019.md](dag/derivations/cmp-019.md) |
| `CMP-020` | Multiway histories | [cmp-020.md](dag/derivations/cmp-020.md) |
| `CMP-021` | Ruliad research target | [cmp-021.md](dag/derivations/cmp-021.md) |
| `CMP-022` | Boundary algebra and readout | [cmp-022.md](dag/derivations/cmp-022.md) |
| `CMP-023` | Quantum states and gates | [cmp-023.md](dag/derivations/cmp-023.md) |
| `CMP-024` | QFT and uniform algorithms | [cmp-024.md](dag/derivations/cmp-024.md) |
| `CMP-025` | BQP error and fault tolerance | [cmp-025.md](dag/derivations/cmp-025.md) |
| `CMP-026` | Physical meaning and realization | [cmp-026.md](dag/derivations/cmp-026.md) |
| `CMP-027` | Engine continuation loop | [cmp-027.md](dag/derivations/cmp-027.md) |
| `CMP-028` | External VP VNP | [cmp-028.md](dag/derivations/cmp-028.md) |
| `CMP-029` | External ETH | [cmp-029.md](dag/derivations/cmp-029.md) |
| `CMP-030` | Google Cogentic integer factorization | [cmp_030.md](dag/derivations/cmp_030.md) |
| `CMP-031` | Randomized computation and expected cost | [cmp_031.md](dag/derivations/cmp_031.md) |

The package [README](README.md) keeps the projection examples and the source-inventory reading rule. A full reading of a source file is not a discharge of the node that cites it.

Chapters 1 through 16 carry this edition from the register and the unaccepted draft through one more declaration the same audit already stored. The node table remains the index of open obligations. No node is discharged.

[Claim ledger](paper_claim_ledger.md) | [Change log](paper_change_log.md)
