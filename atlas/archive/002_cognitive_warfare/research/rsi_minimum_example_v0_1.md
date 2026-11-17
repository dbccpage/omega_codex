# Recursive self-improvement can reach stasis

Jeremy H. Carroll · November 15, 2026 · Working paper v0.1

## Abstract

A procedure can improve the machinery that performs its next improvement and then reach a fixed point. A pencil-and-paper interpreter exhibits two strictly cheaper successors with identical output behavior on every finite input card. The example separates a feedback loop from the resources, evaluation, and horizon needed to establish sustained or more general gains. An evidence ledger distinguishes the exact result from empirical measurements, attributed comparisons, and proposed experiments.

## The comparison contract

A state transition is an improvement only relative to a task, preserved obligations, a set of permitted changes, and a measurement rule. A fixed SQL workload illustrates the distinction. A faster query can reduce latency under one schema and measurement setup. An optimizer revision enters the feedback loop when it participates in producing the next optimizer revision. To compare such revisions, hold the schema, workload, data, and hardware fixed, bound the mutable component, and charge search, validation, and execution against the same contract. An independent correctness check and a frozen predecessor would make this a reproducible experiment. That experiment remains proposed.

The office example gives a different boundary. Two people may share paper and writing tools while relying on learned interpretation, informal coordination, relationships, and exception handling. Reproducing their visible documents leaves the transfer of those capabilities to be tested. Record which capacities belong to the people, the procedure, and the environment before drawing an inference about replacing a component.

## The minimum card and its fixed point

The interpreter follows the running card literally. A separately supplied target card is fixed for the duration of a run. **T** taps the pencil once and leaves the returned result unchanged. **D** returns a copy of the target with its first T removed, or leaves it intact when no T occurs. D ends the run. A running card with no D returns the target intact after executing all its taps. Count one unit per executed instruction, including D. Physical copying, checking, and installation costs fall outside this abstract count.

For any finite target card \(x\), let \(d(x)\) delete the first T. Write \(P_n=T^nD\). Direct induction on \(n\) gives
\[
\operatorname{run}(P_n,x)=(d(x),n+1).
\]
Thus all \(P_n\) have the same output behavior. On its own representation, \(P_{n+1}\) returns \(P_n\). Adopt that output as the next running card, so it performs the next revision.

| Running card | Returned successor on its own card | Executed instructions |
| --- | --- | --- |
| TTD | TD | 3 |
| TD | D | 2 |
| D | D | 1 |

Each of the first two replacements preserves the transformation and reduces the executed count by one. D is a fixed point of adoption. Lean proves the output equivalence for arbitrary finite cards and the strict cost decrease on each nontrivial step. The Rust replay checks all \(2^0+\cdots+2^8=511\) input cards of length at most eight and repeats the fixed point.

The interpreter, alphabet, deletion primitive, starting inefficiency, installation rule, and definition of improvement are supplied. The running card is the mutable component. The interpreter, pencil, and evaluation contract remain outside it. Execution requires no fresh choice by the person.

## Operational definition and evidence ledger

For this paper, recursive self-improvement means that a system produces and adopts a change to its operative machinery, the changed machinery participates in producing a later revision, and the change improves performance under a declared comparison contract. This definition admits the card and exposes where stronger requirements would enter. For an empirical use, record the mutable state, task obligations, permitted changes, costs, feedback path, external assistance, and measured horizon.

| Claim | Evidence required |
| --- | --- |
| Faster execution | Comparable obligations, resources and measured cost |
| Beneficial replacement | A trace from the old procedure to a valid, measurably cheaper or better successor |
| Feedback through the successor | A later revision that uses the changed component |
| Autonomous research | A declared boundary and an account of interventions and remaining external decisions |
| Sustained compounding | Successive gains measured against elapsed time, resources and remaining opportunities |
| General competence | Performance beyond the chosen task family and contract |

METR reports that the fitted improvement rate of AECI, Anthropic's aggregate benchmark index, was 1.9 times the pre-October 2025 rate, with a reported 95% interval of 1.5–2.8. METR separately judges that AI probably accounts for most current acceleration. That judgment relies in part on an estimated counterfactual and evidence that was redacted. The fitted rate leaves multiple future trajectories open, including sustained acceleration, saturation, and reversal. [METR assessment](https://metr.org/blog/2026-11-05-anthropic-ai-rd-acceleration-assessment/)

Anthropic uses a stronger definition centered on fully autonomous successor design and development. Its August 2026 measurement reported AI leading 26% of its AI R&D work with human supervision, with no measured subset at full autonomy. These are dated measurements with their own classification scheme. [Anthropic terminology](https://www.anthropic.com/institute/recursive-self-improvement) · [Anthropic measurement](https://www.anthropic.com/institute/measuring-pace-of-ai-development)

The discussion attributed a July QR-kernel comparison and a November AMD porting report to Sakeeb Rahman's screenshots. Their tasks and baselines differ. The 60× and \$100,000 figures, and the porting comparison, remain attributed claims from that discussion. The participant's QR write-up supplies an example of a pre-existing numerical correctness checker. The investor landing page alone does not verify the reported porting comparison. The reactor parameter remains illustrative. [Participant's QR write-up](https://sankalp.bearblog.dev/autoresearch/) · [Investor materials landing page](https://ipo.anthropic.com/us/)

Dwarkesh Patel considers transfer from verifiable tasks into AI research, including potential bottlenecks and both temporary and sustained gains. Ajeya Cotra explores a feedback scenario with shorter successive doubling times under further assumptions. A measured change in one slope on its own gives no quantitative law for those future gains. [Patel's essay](https://www.dwarkesh.com/p/rsi) · [Cotra's forecast argument](https://www.planned-obsolescence.org/p/ai-is-dramatically-accelerating-ai)

## Open empirical questions

Which change tasks require strategy discovery beyond supplied simplification? Which evaluation obligations establish transfer to a broader task family? Which bounds and interventions permit comparison across revisions? The paper establishes a mechanical baseline with a fixed point. Its SQL and office examples specify what a stronger experiment would have to observe.
