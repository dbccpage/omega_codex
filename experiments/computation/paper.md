# From U0 to computation and its meaning

**Authoring workspace:** `experiments/computation/`

**Graph:** [dag/computation_dag.json](dag/computation_dag.json) (`computation-research-0.1`, status `SOURCE_REVIEW_IN_PROGRESS`)

**AuthorityEffect:** None

This file is the live manuscript for the local computation research map. Chapters 1 through 5 are in this edition. The node table remains the index of open obligations. Checked arguments stay on their cards and in the two historical manuscripts named below. This edition does not discharge the thirty-two nodes.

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

The source [WitnessedOccurrenceCost.lean](../../lean4/Computation/WitnessedOccurrenceCost.lean) states `pequalsnp_iff_second_end_erasure`. For a declared calculus `(M, pair)`, erasing a polynomially bounded second end from any polynomially checkable binary relation leaves a relation decidable in polynomial cost exactly when P equals NP in that model. The file header says that equivalence does not settle `OWE-51`. The source comment records an empty axiom list on that equivalence. This edition did not re-elaborate the file. The same source states that `PEqualsNP` holds for `fnModel` with pairing `tpair`, and that it does not hold for `oOutLenModel` on `diagOracle`, under the same output-length charge and the same pairing. Those opposite answers are not the ordinary tape question. Grammar and run charge stay different. Specializing the declared calculus to the repository binary tape is the open question on `CMP-017`.

[CMP-028](dag/derivations/cmp-028.md), [CMP-029](dag/derivations/cmp-029.md), [CMP-030](dag/derivations/cmp_030.md), and [CMP-031](dag/derivations/cmp_031.md) stay open in the index. They do not decide `OWE-51`. A projection example, an external factorization runtime, and a quantum promise algorithm do not close P versus NP. A signed sum is a counting statement. That obligation is [CMP-018](dag/derivations/cmp-018.md). This chapter does not write it. An ETH consequence needs its own transfer. That comparison stays on `CMP-029`.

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

Chapters 1 through 5 carry this edition from the register and the unaccepted draft through cost, erasure, and the open comparison of P with NP. The node table remains the index of open obligations. Later chapters stay scheduled in [comp_merge_epic_plan.md](comp_merge_epic_plan.md) and are not written in this edition. No node is discharged.

[Claim ledger](paper_claim_ledger.md) | [Change log](paper_change_log.md)
