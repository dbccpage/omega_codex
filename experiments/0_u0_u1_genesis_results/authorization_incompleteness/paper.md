# Authorization as an Incompleteness Boundary

Finite report erasure, replay evidence, and computability limits

Jeremy H. Carroll · Working manuscript for Atlas review · 4 December 2026

<!-- markdownlint-configure-file { "MD013": false } -->

## Abstract

An authorization procedure can decide a contract from a report exactly to the extent that the report preserves the distinctions used by that contract. We make this statement precise as a factorization problem. A report shared by a valid and an invalid proposal rules out every exact report-only decision. When validity is constant on report fibers, a supplied section gives a decision on the reports it covers. We recover this argument from Paper 0, show how it specializes to the zero relation of a supplied Primitive Difference structure, and apply it to finite evaluation, tape control, and replay. The finite models exhibit both successful authorization and failures of adequacy, with physical location varied independently. For computable decisions, a second result transports a no-decider theorem along an effective validity-preserving reduction. The Lean Mathlib bridge supplies a concrete halting instance on program codes. An arbitrary proposal language, a deployed LLM, and independent replay custody each require additional evidence. This paper identifies those terms and gives the Lean and executable records for the claims presently supported.

## 1. The question

A proposal generator produces a packet, an evaluator reports a score, a replay checks a retained run, and a policy issues a decision. In a simple system these operations can run in one process. They answer different questions. Does the proposal meet the supplied contract? What did the evaluator measure? Which input and checker produced the reported result? What may the policy authorize on that evidence?

Consider two runs that both report **halted**. In one the tape cell contains blank and in the other it contains a mark. If the contract accepts exactly when the cell is blank, a policy that reads only the word *halted* cannot correctly classify both runs. Evaluating the full cell contents would answer this particular contract. A separate computer that receives only *halted* still has the original problem. The question is which distinctions a decision can read, and who fixes the terms on which the decision counts.

This question appears in the August 2026 [authorization prospectus](../../authorization_incompleteness/authorization_incompleteness_theory.md) and in the later Anomalon book **EA:000.001.001 / F000.S001.B001**. The former develops the finite proof and controlled machine program. The latter makes the separation of proposal, evaluation, policy, replay, and report erasure explicit in six chapters. [Recovery record](../../authorization_incompleteness/RECOVERY_NOTES.md) · [Stage 04 source records](../../../dag/derivations/04_authorization/README.md)

We distinguish two obstructions. With a fixed report, the **information obstruction** applies to every function of that report, even on two proposals and with unlimited computation. With full access to codes, the **computability obstruction** applies under a declared decision class and a proved reduction. An adequate report addresses the first. A bounded task, an independently checked certificate, or a policy with unresolved cases can be appropriate under the second.

## 2. Report adequacy and evaluation

Let $X$ be a proposal type, $R$ a report type, $p : X \to R$ the report map, and $v : X \to \mathrm{Bool}$ a validity bit for the chosen contract. These are supplied data. An exact report-only decision is a function $d : R \to \mathrm{Bool}$ satisfying

$$
d(p(x)) = v(x) \qquad (x \in X).
$$

A fiber $p^{-1}(r)$ consists of every proposal giving the same report $r$.

**Proposition 1 (report erasure).** If $p(x)=p(y)$ and $v(x)\ne v(y)$ for some $x,y$, there is no exact report-only decision.

**Proof.** Exactness and the shared report give $v(x)=d(p(x))=d(p(y))=v(y)$, a contradiction. The proof needs only one pair. In particular, an expensive algorithm reading the same report faces the same obstruction. [Paper 0, `no_report_decision`](../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean#L18) · [Recovered Lean core](../../../fm/lean/Authorization/AuthIncompleteness/Core.lean#L53) · [Native DER-189](../../../dag/derivations/29_computation/der_189_authorization_boundary.md)

There is a constructive positive result on explicit terms. Suppose $v$ is constant on every $p$-fiber and a section $s : R \to X$ satisfies $p(s(r))=r$ for every $r$ in the stated report domain. Define $d=v\circ s$. For each $x$, the points $s(p(x))$ and $x$ lie in one fiber, so $d(p(x))=v(x)$. A section over the image suffices for decisions on attainable reports. A total implementation on a larger report type also needs a rule for off-image values. For example, $p:\mathrm{Bool}\to\mathrm{Unit}$ erases the bit when $v$ is identity. An identity report or an added field carrying the bit recovers this finite case. [Section theorem and positive controls](../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean#L35)

Evaluation extends the factorization question. Let $e : X \to \mathbb N$ be a measured residual and let $E(x)$ be the bit for $e(x)=0$. Joint recovery asks for a report function with output $(E(x),v(x))$. The pair must be constant on every fiber. If either coordinate splits a fiber, equality of outputs fails in that coordinate. If both are constant and the same report section is supplied, compose the section with the pair. Only the exactness bit participates in this formulation. Recovering the full residual would impose a stronger condition.

Paper 0 tests three cases. In Model A every evaluation is exact while validity varies within one report. In Model B every proposal is valid while exactness varies within one report. In Model C the report retains the needed information and a joint decision exists. The cases show exactly when an evaluation can be carried forward as evidence for a named bit. A test-pass count, confidence score, or residual still needs a stated terminal rule. [Joint factorization and models A–C](../../../fm/lean/Math/ProjectionObstruction/Factorization/EvalAuthFactor.lean) · [Residual and authorization](../../../fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean#L53) · [Recovered Ch02 dossier](../../../dag/derivations/04_authorization/tfq_0328_evaluate_a_proposal_against_a_reporting_alphabet_as_a_separate_measurement_with.md)

## 3. What Primitive Difference supplies

A finite Primitive Difference interface can support a comparison once its structural terms are stated. It leaves the selection of a proposal language, validity predicate, and terminal policy as separate work. The finite model in `PDModels.lean` puts two authorization extensions on the same Boolean carrier and the same marked comparison. One extension accepts the marked proposal and the other refuses it. Their policy values also differ. The primitive structure is held fixed throughout the comparison. [Two extensions of one primitive interface](../../../fm/lean/Authorization/AuthIncompleteness/PDModels.lean#L54)

For the supplied J011 structure $P$ on $X$, write $x\sim_P y$ for the declared zero relation `ZeroRel`. The quotient report $q_P : X \to X/{\sim_P}$ has the exact correspondence

$$
q_P(x)=q_P(y) \quad\Longleftrightarrow\quad x\sim_P y.
$$

Thus Proposition 1 specializes directly. A validity bit that splits a zero class cannot descend to $q_P$. When a supplied bit is constant on zero classes, quotient elimination defines a bit on those classes and yields the required equality when composed with $q_P$. The positive construction here uses the quotient eliminator and the supplied constancy proof. It acts directly on the classes. [Quotient correspondence, obstruction, and construction](../../../fm/lean/Authorization/AuthIncompleteness/PDBridge.lean) · [Stage 04 report-erasure record](../../../dag/derivations/04_authorization/tfq_0332_hold_the_paper_0_report_erasure_boundary_as_a_supplied_factorization_and_leave.md)

The specialization uses a setoid quotient and a supplied validity bit. No cochain complex, geometric residual, or physical observer is required in this proof. A full reconstruction from the frozen Genesis source to Paper 0 would need to identify the terms under which its marks, comparisons, and derived report correspond to the inputs of the finite theorem. EA:000.001.001 records that source-level correspondence as an open obligation. [Genesis evidence crosswalk](../../../atlas/archive/000_genesis/docs/evidence_crosswalk.md)

## 4. Decision policy and replay

### 4.1 Logical control and physical location

The finite externality experiment gives two systems. A co-located source and evaluator share the complete Boolean report, so the evaluator can decide the toy contract. Separate source and evaluator sites receive a constant report in the second system, and the two validity values split its fiber. These models vary site labels separately from information access. They exclude both the necessity and sufficiency of physical separation for the toy decision. [Externality models](../../../fm/lean/Authorization/AuthIncompleteness/Externality.lean#L63) · [Recovered Ch03 dossier](../../../dag/derivations/04_authorization/tfq_0329_keep_authorization_free_of_a_forced_external_host_and_keep_the_seven_flag.md)

Independence in the replay specification is a condition on control. The contract, checker version, trust root, and terminal policy are supplied to the verifier. A proposal can carry a claimed version or a passing flag, and the verifier compares that claim with the supplied data. In the Lean model, a self-reported pass on invalid content is refused, checker, contract-version, and schema-version substitutions fail binding, and a receipt replay requires equality with the bound submission. The same verified outcome yields `authorized` or `open` under the two explicitly given policies. Exact replay and terminal selection are therefore distinct operations in the formal model. [Binding and terminal theorems](../../../fm/lean/Authorization/AuthIncompleteness/Replay.lean#L244)

### 4.2 What a bounded receipt certifies

The recovered executable packet binds its proposal, contract, policy, evaluator, Lean model, and toolchain by SHA-256, then runs its retained checker. The recorded recomputation reports `verified` with terminal `open` and a same-control/different-content pair. In this packet, retaining only the control report leaves the content decision open. The digest binds the retained bytes under the stated verification procedure. Correctness of the checker for a broader contract, custody independent of the producer, and a later policy decision have their own terms. [Bounded packet documentation](../../authorization_incompleteness/evidence/original/code/replay_packet/README.md) · [Recorded recomputation](../../authorization_incompleteness/evidence/replay_results/recompute_report.json) · [Stage 04 replay record](../../../dag/derivations/04_authorization/tfq_0331_attach_a_replay_packet_to_a_named_terminal_without_letting_the_packet.md)

The recovered book also examines decisions over a collection of replays. Identical outputs attributed to one family do not establish the outcome for two specified families. A report that drops a failed replay or the rule under which a replay counts may join a case that qualifies with a case that remains open. A cohort may itself be complete while its ground-checker relation is absent from the report. Each of these is a new factorization question with a separately supplied target. A claim of laboratory independence requires evidence about the actual origins of the replays.

The book distinguishes three other objects. Its seven-flag `HaltGuards` model proves a finite Boolean conjunction fact. The separate finite descent authorization interface specifies a descent packet with its own guards. The categorical assertion about natural transformations requires its own hypotheses and bridge. A derivation of the conjunction supplies no implementation of the descent packet or proof of the categorical assertion. [Recovered Stage 04 policy records](../../../dag/derivations/04_authorization/README.md)

### 4.3 Closed and unresolved decisions

In the Lean terminal model, a total procedure $t$ returns `authorized`, `rejected`, or `unresolved`. Let $a_t(x)$ be the Boolean test that $t(x)$ returned `authorized`. Acceptance soundness gives $a_t(x)=1\Rightarrow v(x)=1$. Acceptance completeness gives $v(x)=1\Rightarrow a_t(x)=1$. Together they make $a_t$ a decider.

If rejection is also sound and the procedure never returns unresolved, every valid case must be authorized. Thus a closed, two-sided sound terminalizer would be acceptance-complete. Under a no-decider premise for the contract and the additional term $a_t\in\mathcal D$ for the allowed decision class $\mathcal D$, such terminalization is ruled out. The finite Boolean fixture supplies a closed, sound terminalizer on a domain where that premise is absent. The source registry also distinguishes `refused` and `not admitted` as routing outcomes. Neither adds an accepting case to the three-terminal theorem. [Terminalization theorem and Boolean fixture](../../../fm/lean/Authorization/AuthIncompleteness/Terminal.lean#L106) · [Recovered Ch04 dossier](../../../dag/derivations/04_authorization/tfq_0330_terminalize_only_as_authorized_rejected_unresolved_refused_or_not_admitted_and_do.md)

## 5. Controlled machines and computability

### 5.1 A finite rule list

The direct model specifies a left-biased list of rules, a halt state, and a configuration with a state, an integer head position, and a total two-symbol tape. One step returns `halted` exactly when the state is the declared halt state. A nonhalting state with no applicable rule returns `stuck`. A bounded execution can return `fuelExhausted` with its residual configuration. The examples include a writing rule leading to halt, an empty list leaving a configuration stuck, and a loop exhausting the supplied budget. An unread report is a separate constructor from an observed blank. Syntactic halt leaves the choice of content contract and policy open. [Direct machine](../../../fm/lean/Authorization/AuthIncompleteness/DirectTM.lean#L199) · [Read and halt controls](../../../fm/lean/Authorization/AuthIncompleteness/TapeControl.lean#L131)

The token codec sends a halt-state tag followed by five natural-number fields per rule. The fields give the current state, scanned symbol, next state, written symbol, and movement. The round trip reconstructs the declared halt state and ordered rule list. Empty input, an incomplete frame, an invalid symbol, and an invalid motion tag are separately refused. An encoded input request needs a further framing rule, a specified initial state and tape, and an agreement theorem between executing the parsed request and executing the declared machine. The retained DTM2 sample checks a header fixture. The current token round trip supports syntax for the finite-rule machine. [Token codec](../../../fm/lean/Authorization/AuthIncompleteness/TokenCode.lean#L108) · [DTM2 source status](../../../dag/derivations/integration/tfqm/computation_authorization.md)

One transition experiment varies the validity contract while holding the transition table fixed. A clean-terminal contract is preserved. The marked-cell contract has the named countertrace from `runningMarked` to the post-step configuration with a blank cell. The two halted configurations can both report `stay` even though the marked-cell contract has different values on them. A full configuration report decides that contract. These controls let us attribute the failure to the report and contract supplied in the model. [Transition invariant and countertrace](../../../fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean#L129) · [Native DER-190](../../../dag/derivations/29_computation/der_190_authorization_machines.md)

### 5.2 Transport of a no-decider result

Let $H$ be a hard-input carrier with predicate $h$, and let $X$ carry the target predicate $V$. Suppose a map $f:H\to X$ satisfies

$$
h(u)\quad\Longleftrightarrow\quad V(f(u)).
$$

Let $\mathcal D_H$ and $\mathcal D_X$ be the declared decision classes. Suppose every $d\in\mathcal D_X$ yields $d\circ f\in\mathcal D_H$. A total $d\in\mathcal D_X$ deciding $V$ would give a total source decider via $d\circ f$. Hence a no-total-decider result for $h$ in $\mathcal D_H$ rules out the proposed $d$. The source and target predicates, both directions of preservation, and class closure all appear in the Lean terms. [Class-relative transport](../../../fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean#L47)

The Mathlib bridge supplies an instance with ordinary computability. For a fixed input $n$ and program code $c:\mathrm{Nat.Partrec.Code}$, the predicate is $(\mathrm{Code.eval}\ c\ n).\mathrm{Dom}$. The bridge uses Mathlib's halting theorem to exclude a total computable Boolean decider on those codes. It derives closure under precomposition for a computable map between the stated `Primcodable` carriers. The identity reduction recovers the halting instance. To apply this proof to some other language or validity rule, the effective map and predicate equivalence for that target must be supplied. [Mathlib bridge](../../../fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean#L32) · [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Computability/Halting.lean)

Omega's core diagonal theorem uses a declared program system, code quotation, row realization, and closure of the allowed class under the flipped diagonal. It explains which terms the diagonal argument spends. The retained `GenesisCompUniv.lean` results use a different, concrete route. A fixed TM0 and paired encoding give halting equivalence for the represented inputs, and the normal-form reachability result applies to that encoded family. These results can inform a reduction into the direct rule-list model. The direct model and the encoded family need a representation theorem before the same result can be used there. [Native DER-188](../../../dag/derivations/29_computation/der_188_diagonal_halting.md) · [Fixed-machine and normal-form proofs](../../../dag/derivations/integration/tfqm/computation.md)

### 5.3 Semantic properties and the Rice boundary

For an effective numbering of partial computable functions, an extensional property depends on the partial function computed by a code. The same partial function must get the same verdict under every program name. Nontriviality supplies a partial computable function with the opposite membership from the everywhere-undefined function $\bot$. Call it $g$. Given a source code $c$ and fixed test input $n$, construct a program that, on input $x$, waits for $c(n)$ to halt and then evaluates $g(x)$. Under effective parameterization, its code is a computable function of $c$. The resulting partial function is $\bot$ on a nonhalting source input and $g$ on a halting one. A computable exact decision of the property on those encoded targets would distinguish the two and decide source halting. This is the reduction shape behind the semantic application. [Rice's original result](https://doi.org/10.1090/S0002-9947-1953-0053041-6)

The recovered book attributes its specific semantic result to a separate Mathlib lab as **MHC2** and cites Rice for the external theorem. The maintained bridge supplies the halting instance and the generic transport lemma. The book-local `TuringBarrier.lean` builds a flipped diagonal of a supplied table of Boolean values. The finite `ComputabilityRiceTheoremImport.lean` examples compare computations on selected codes. A code construction for a newly nominated proposal language remains a separate obligation. The paper uses the external reduction as an explicit mathematical argument on its stated carrier, leaving the corresponding target-language implementation and replay as open work. [Recovered computation records](../../../dag/derivations/integration/tfqm/computation_authorization.md) · [Historical computability scope sheet](../../authorization_incompleteness/computability_lift_admission.md)

## 6. Consequences for bounded authorization systems

The finite results give a testable architecture. Choose the validity predicate first. Define what the evaluator and report retain. Try to construct one valid and one invalid proposal with the same report. A counterexample identifies the missing distinction. The options within the stated interface are to refine the report, supply a checked additional input, or permit an unresolved decision. The toy positive cases show why the adequacy check should precede a general verdict about self-authorization.

An LLM may generate proposed code, select a certificate, call a checker, or format a receipt. For a bounded certificate language, a trusted checker can decide the specified validity condition when its information is adequate. An output field that claims success has the status of a report until a fixed checker verifies it on the bound submission. A stronger claim about all LLM proposals would need the actual language, effective encoding, allowed class for the complete decision path, and independently checked replay boundary. Stochastic proposals, tool handoffs, and mutable policies have to be included in that description when they change what the decision can observe or compute.

The distinction between checking a supplied witness and finding one likewise needs a specified encoding and resource measure. A decision on an unbounded search problem needs a separate algorithm and justification. Complexity-theoretic claims such as P versus NP require a uniform problem and resource bounds. Gödel-style statements about self-reference require a named formal theory, its representability terms, and a precise consistency or soundness premise. Here the proved boundaries come from report factorization, specified terminal rules, and explicit computability reductions.

## 7. Evidence and open obligations

| Claim used in this paper | Held terms and scope | Evidence |
| --- | --- | --- |
| A split fiber defeats exact report-only classification | Declared proposals, report, and validity bit. One witnessed split suffices. | [Paper 0](../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean) · [AIT core](../../../fm/lean/Authorization/AuthIncompleteness/Core.lean) |
| On a supplied zero quotient a constant validity bit descends | J011 zero relation and quotient equality. Validity remains an input. | [PDBridge](../../../fm/lean/Authorization/AuthIncompleteness/PDBridge.lean) |
| Exactness and validity can split different report fibers | Exactness bit of a supplied evaluation and separately supplied validity. Models A–C. | [EvalAuthFactor](../../../fm/lean/Math/ProjectionObstruction/Factorization/EvalAuthFactor.lean) |
| Replay and policy remain separate | Declared trust root, checker, contract, bound submission, and policy. | [Replay](../../../fm/lean/Authorization/AuthIncompleteness/Replay.lean) · [Executable record](../../authorization_incompleteness/evidence/replay_results/recompute_report.json) |
| Closed two-sided terminalization can induce a forbidden decider | Both soundness requirements, closure, allowed acceptance bit, and supplied no-decider premise. | [Terminal](../../../fm/lean/Authorization/AuthIncompleteness/Terminal.lean) |
| Halting can obstruct a target validity problem | Ordinary computability on the specified codes or a supplied validity-preserving computable map into a different target. | [MathlibBridge](../../../fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean) · [DER-188 terms](../../../dag/derivations/29_computation/der_188_diagonal_halting.md) |

Three bridges remain material for the original research program.

1. **Proposal coverage.** Give the intended proposal and input encoding, evaluator, malformed cases, equality on denotations, and satisfying and failing inputs. For the direct rule machine, connect parsed requests to the executed initial configuration and establish the required expressive coverage. This is the coverage obligation MHC3 in the recovered book.
2. **Decision-class correspondence.** Supply the computable map from the hard inputs to that proposal language, both directions of predicate preservation, and evidence that the full accepted decision path belongs to the declared class. The identity map accounts for the special case where both domains are Mathlib codes. This is MHC4.
3. **Replay and custody.** Bind the proposal, checker, contract, policy, execution and acceptance to evidence a reviewer can inspect. Include declined, failed, and unresolved runs when their omission could change a terminal. A useful control changes only the checker or the policy while keeping the claimed result fixed. This is MHC5.

The finite propositions expose their falsifiers directly. An exact report-only decision for a genuinely split fiber would contradict the equality chain in Proposition 1. A target-language no-decider claim can be challenged at its encoding, equivalence, or class closure. A claimed replay can be challenged by changing a bound input while holding the receipt and verifier fixed. Each challenge selects the premise it tests.

## 8. Source editions and reproduction

The authored source is the [August v0.14 prospectus](../../authorization_incompleteness/authorization_incompleteness_theory.md), with its [claim ledger](../../authorization_incompleteness/authorization_incompleteness_theory_claim_ledger.md) and [proof program](../../authorization_incompleteness/proof_program.md). The numbered book **EA:000.001.001 / F000.S001.B001** is a later source edition from the recovered Anomalon library. The table gives chapter locators relative to that book and the SHA-256 of each recovered file read for this manuscript. The Stage 04 cards preserve the corresponding TFQM records. These identifiers allow the recovered shelf edition to be cited independently from the early prospectus and the live Lean ports.

| Recovered chapter | SHA-256 | Repository counterpart |
| --- | --- | --- |
| `book/ch01_proposal_spaces_and_reporting_alphabets.md` | `a7b5c5f2391f004bb5795c2c963dcee771783c5f5ee2a71a71b78564f9349973` | [TFQ-0327](../../../dag/derivations/04_authorization/tfq_0327_keep_proposal_spaces_and_reporting_alphabets_separate_from_the_unjoined.md) |
| `book/ch02_evaluation_as_a_separate_measurement.md` | `84b903171dd0621f2fb34d58ef26ee2648dde4cca3e8fea8e49b81b5ab8de15d` | [TFQ-0328](../../../dag/derivations/04_authorization/tfq_0328_evaluate_a_proposal_against_a_reporting_alphabet_as_a_separate_measurement_with.md) |
| `book/ch03_authorization_without_forced_externality.md` | `1844db3b745e2d94a14c01b34dca08a5e8b100a7527545a2dabb466a4eeb2969` | [TFQ-0329](../../../dag/derivations/04_authorization/tfq_0329_keep_authorization_free_of_a_forced_external_host_and_keep_the_seven_flag.md) |
| `book/ch04_terminalization_and_unresolved.md` | `ebae154a89fdb2b1c9bc2be1491d461e79237b77740372fb4200522f8d57f6fa` | [TFQ-0330](../../../dag/derivations/04_authorization/tfq_0330_terminalize_only_as_authorized_rejected_unresolved_refused_or_not_admitted_and_do.md) |
| `book/ch05_replay_certification_and_receipts.md` | `bccabbfd326cd8520e6253160d7677429dac774008464a5412391db5b924400a` | [TFQ-0331](../../../dag/derivations/04_authorization/tfq_0331_attach_a_replay_packet_to_a_named_terminal_without_letting_the_packet.md) |
| `book/ch06_report_erasure_and_the_p0_boundary.md` | `b75b40c0e3fcb4dbcfbbdf710b671b99474a5e5de4d0ab5fe78fbd31a229717b` | [TFQ-0332](../../../dag/derivations/04_authorization/tfq_0332_hold_the_paper_0_report_erasure_boundary_as_a_supplied_factorization_and_leave.md) |

The book's `claims/claim_evidence_map.md` has digest `f925a809ecd6b0341387cb30d3a10c9023ba5f5c22544b0f785b7b30fcb289de`. It distinguishes formal results, executable controls, scaffolds, and open gaps. The `claims/p0_and_walk_boundary.md` note has digest `1efbe664be5b5fa103e756ca5868abb3b597ad437aa375b703abebfedc6cef02` and records the distinction between the Paper 0 results and the candidate Primitive Difference walk.

The maintained Lean modules live under [`fm/lean/Authorization/AuthIncompleteness`](../../../fm/lean/Authorization/AuthIncompleteness). Both existing Lake entry points select these source bytes. The earlier Lean 4.35.0 evidence checked 84 authorization declarations and one quotient theorem. Of those 85, 55 have empty axiom lists, 21 list `propext`, five list `propext` and `Quot.sound`, and the four Mathlib declarations also list `Classical.choice`. The earlier Lean 4.33.0 comparison checked ten declarations, nine with empty axiom lists and one with `propext` and `Quot.sound`. The relocation ledger records each former path and Git blob. [Proof and build crosswalk](../../../dag/derivations/integration/tfqm/authorization_formal.md) · [Theorem-level receipt](../../../dag/derivations/integration/tfqm/authorization_formal_verification.json) · [Relocation ledger](../../../dag/derivation_layout.tsv)

The relocation replay built both profiles and checked every axiom list again. All 95 lists matched the recorded evidence. The Mathlib profile uses the dependency revisions in its checked-in lock. Start each block from the repository root in a separate shell. The cache command runs from the Mathlib project directory, where Lake reads that project's toolchain pin.

```text
cd lean4/TfqmAuth
elan run leanprover/lean4:v4.35.0 lake exe cache --repo=leanprover-community/mathlib4 get Mathlib.Computability.Halting
elan run leanprover/lean4:v4.35.0 lake build AuthIncompleteness
```

```text
cd lean4/TfqmAuth/Omega
elan run leanprover/lean4:v4.33.0 lake build AuthorizationComparison
```

## 9. Conclusion

Report erasure gives a precise obstruction to issuing a correct decision on a fixed contract. A finite implementation can repair a specific collision by retaining the distinction it needs and proving the resulting decision correct. Replay can establish what the declared checker did on the bound input, and a separately supplied policy can say which terminal follows. The stronger computability boundary takes effect when an explicit reduction and decision class connect the target to an undecidable source. Together these results explain why reliable bounded authorization is possible and why a terminal label, a passing receipt, or a successful bounded run cannot be promoted to arbitrary semantic finality on its own.

## References

- Carroll, J. H. (2026). [Authorization as an Incompleteness Boundary, v0.14](../../authorization_incompleteness/authorization_incompleteness_theory.md).
- Carroll, J. H. (2026). [Projection Obstruction](../../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md), with the [finite authorization case](../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean).
- Anomalon. *Authorization: An Incompleteness Theory*. Recovered book EA:000.001.001, chapters 1–6. See the source edition table and [Stage 04 records](../../../dag/derivations/04_authorization/README.md).
- Turing, A. M. (1936–37). [On Computable Numbers, with an Application to the Entscheidungsproblem](https://doi.org/10.1112/plms/s2-42.1.230). *Proceedings of the London Mathematical Society*, s2-42, 230–265.
- Rice, H. G. (1953). [Classes of Recursively Enumerable Sets and Their Decision Problems](https://doi.org/10.1090/S0002-9947-1953-0053041-6). *Transactions of the American Mathematical Society*, 74(2), 358–366.
