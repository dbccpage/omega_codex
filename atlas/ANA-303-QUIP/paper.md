# QUIP: a density-state measure of prompt ambiguity, and what it cannot do

**AuthorityEffect:** None. **Version:** 0.1.6 (draft). **Date:** 2026-12-31.

Claims are labelled in [paper_claim_ledger.md](paper_claim_ledger.md). Edits are recorded in [paper_change_log.md](paper_change_log.md).

## Abstract

One prompt can be read in several ways. We collect a weighted set of sampled readings, build a small density matrix from them, and use its entropy to measure how far the readings spread. We then ask what quantum methods can and cannot do with that state. Rotations and sign flips cannot reduce its entropy. A pure state can be wrong. What does reduce expected entropy is a reply to a question, so the state can rank clarifying questions. Contradictions between claims need two different tests, one for yes/no claims and one for open answers. Compression keeps a fact only if no two texts with the same compression differ in that fact. Twelve finite statements are proved in Lean 4, and the procedures are implemented and tested in Rust. A pilot on 48 prompts with one live model found no gain: on the 44 measured, density entropy scored 0.575 AUROC, its two ordinary twins 0.585 and 0.584, and a direct rating 0.708. The pilot is too small to settle the question, which stays open.

Nothing here claims that language or a language model is physically quantum. The mathematics is finite linear algebra on an ordinary computer.

## 1. One prompt, several readings

"When did they win?" may ask about a team, a person, or one of several years. A model that answers at once has picked a reading without saying so. Three separate questions follow.

1. How far apart are the plausible readings?
2. Which single question to the person would narrow them most?
3. When text is shortened, which facts must survive?

A QUIP is the record used to answer them: readings $r_1,\dots,r_k$ with weights $p_i>0$, $\sum_i p_i=1$, and unit feature vectors $v_i$. Entropy of the readings measures ambiguity. It does not measure correctness, which still needs a checker or a person.

**Terms.** Two QUIPs can be compared only when both sides used the same reading sampler, feature map, pair checker and number of readings. The code stores these rows as `Terms` and refuses a comparison when they differ.

## 2. Related work

Several sources were read only as abstracts or in part. [Section 10](#10-sources) marks this, and a full read is needed before a novelty claim.

- **Density matrices for text.** Sordoni and Nie [1] use density matrices for retrieval, with classical models as special cases. Piedeleu and others [2] represent ambiguous words as mixed states.
- **Entropy of model outputs.** Kernel Language Entropy [3] already takes the von Neumann entropy of a kernel built from sampled answers. Embedding Graph Kernel Entropy [4] is close to it. The state in Section 3 is therefore not new.
- **Readings instead of answers.** Sampling interpretations scored 63.34 AUROC against 60.85 for the best answer-based method in [5]. A separate study [6] reports 61.31 F1 for a logical-conflict test against 49.67 for an entropy baseline, under the title "Diversity is Not Ambiguity".
- **Choosing a question.** Information gain has been used to select clarifying questions [7].
- **Contradictions.** ConCoRD [8] combines contradiction detection with a constraint solver.
- **Ablation.** ContextCite [9] attributes a response to context sentences with about 32 ablations.
- **A caution.** An audit of question-order tests [10] found near-deterministic outputs in 17 of 18 pairs, which left its quantum test unable to identify a mechanism. Any test of this kind must first show that outputs vary.

The combination of these parts with protected facts may be new. We have not established that.

## 3. The state and its ordinary twins

$$
\rho=\sum_{i=1}^{k}p_i\,|v_i\rangle\langle v_i|,\qquad
G_{ij}=\sqrt{p_ip_j}\,\langle v_i|v_j\rangle,\qquad
S(\rho)=-\operatorname{Tr}\rho\log_2\rho .
$$

Write $A$ for the matrix with columns $\sqrt{p_i}\,v_i$. Then $\rho=AA^\dagger$ and $G=A^\dagger A$, so for every $n\ge1$

$$
\operatorname{Tr}\rho^{\,n}=\operatorname{Tr}G^{\,n}.
$$

This is `trace_pow_gram`. All nonzero eigenvalues agree, so entropy can be computed from the $k\times k$ matrix $G$. The size of the problem is the number of readings. A fixed 28 or 364 dimensions is not needed.

Three ordinary-probability measures use the same samples:

| Measure | Definition | What it ignores |
| --- | --- | --- |
| Frequency entropy | $-\sum_i p_i\log_2p_i$ over distinct wordings | Any similarity between wordings |
| Diagonal entropy | $-\sum_j\rho_{jj}\log_2\rho_{jj}$ in the chosen features | Off-diagonal terms |
| Cluster entropy | Entropy of group sizes after grouping readings that agree | Partial overlap |

With no off-diagonal terms, purity is the collision probability, $\operatorname{Tr}\rho^2=\sum_ip_i^2$ (`purity_diagonal`). If all vectors are orthogonal or equal, $S(\rho)$ equals cluster entropy. The density state can differ from cluster entropy only through **partial overlap**. This makes the comparison testable: if partial overlap carries no useful signal, the density matrix adds nothing.

**Example.** Two equally weighted readings with overlap $\langle v_1|v_2\rangle=c$ have eigenvalues $(1\pm c)/2$. The entropy is 1 bit at $c=0$, 0.811 bits at $c=1/2$ and 0 at $c=1$. Hard clusters give only 1 or 0.

### 3.1 The archived 28 and 364 dimensional state

The project's earlier Symmetry Breaking Engine (SBE) also built a density matrix from a prompt. Its 28-dimensional recipe is in `experiments/omega_engine/textbook_sbe_density_matrix_demo_worked_example.py`. We did not find the 364-dimensional source, so we recovered the recipe from saved runs. Each letter gets one of 26 bins, a space gets bin 26, and any other character with code $c$ gets bin $28+(2654435761\,c \bmod 336)$. The 28-dimensional version puts all those other characters in one bin. With $F_{ij}$ the number of times bin $j$ follows bin $i$,

$$
M=\tfrac12(F+F^{T})+\tfrac i2(F-F^{T}),\qquad \rho=\frac{M^\dagger M}{\operatorname{Tr}M^\dagger M}.
$$

On the eight distinct saved prompts that were stored in full, this gives the saved purity and coherence to four decimals or better. [code/letter_pair_state.py](code/letter_pair_state.py) repeats every number below.

- **The saved entropy is that of a different matrix.** It matches the entropy of the real part of $\rho$ alone, and is up to 0.34 bits above the entropy of $\rho$. The saved purity uses the full matrix. The imaginary part, which carries letter order, was lost before the eigenvalues were computed.
- **It cannot see who does what.** The state depends only on letter-pair counts. "Please keep alpha and delete beta now" and "Please keep beta and delete alpha now" give the same matrix. "Delete the file" and "Erase the document" are 0.658 apart, on a scale where 1 is fully distinguishable.
- **Its purity follows layout.** Over the 49 Rust files of `omega_engine_v0` longer than 1,000 characters, median purity is 0.832. Removing indentation alone lowers it to 0.210. The old acceptance gate required 0.85, which 20 files pass as written and none pass without indentation.
- **It does not find ambiguous prompts.** On the 3,202 CLAMBER questions its AUROC is between 0.466 and 0.510, where 0.5 is chance. Counting words, with fewer words as more ambiguous, gives 0.594.

A larger dimension does not help, because the input is still letter pairs. What changes the measure is what the vectors stand for: here they are sampled readings.

## 4. What cannot heal a mixed state

**Rotations and sign flips.** If $VU=I$ then

$$
\det(xI-U\rho V)=\det(xI-\rho).
$$

This is `charpoly_conj`. The eigenvalues do not move, so no function of them can improve. Flipping the sign of a branch does less still: $(-v)(-v)^{\mathsf T}=vv^{\mathsf T}$ (`branch_sign_invisible`), so the state is unchanged.

**Purifying.** Let three of five answers be wrong and two right, on orthogonal vectors. Then $\rho=\operatorname{diag}(3/5,2/5)$. Keeping the top eigenvector raises purity from $13/25$ to 1 and drops the weight of the right answer from $2/5$ to 0 (`pure_and_wrong`). Purity must therefore never decide acceptance.

**Branching.** Separate model calls do not interfere. A list of branches from separate calls is a weighted list, and an Everettian description adds no measurable quantity to it.

**The earlier engine.** The archived 28-dimensional state counts letter pairs, and all digits share one bin. Changing 15359 to 99999 moves it by exactly 0. The 54 saved runs cover 17 prompts, and all ended in "Diamond" with quality 0 and 28-dimensional purity 1. They contain no variation, so they cannot support a claim that healing worked.

## 5. What does narrow the state: a question

Reply $a$ to question $q$ reweights the readings:

$$
p(i\mid a)=\frac{p_i\,p(a\mid i)}{p(a)},\qquad
\rho_a=\sum_i p(i\mid a)\,|v_i\rangle\langle v_i|,\qquad
\rho=\sum_a p(a)\rho_a .
$$

The expected drop in entropy is a Holevo quantity [11]:

$$
\chi(q)=S(\rho)-\sum_ap(a)\,S(\rho_a)\ \ge\ 0,\qquad
q^\star=\arg\max_q\,[\chi(q)-\operatorname{cost}(q)].
$$

Its sign follows from concavity of $S$, which we cite. The purity version is proved here (`expected_purity_ge`):

$$
\operatorname{Tr}\rho^2\le\sum_ap(a)\operatorname{Tr}\rho_a^2 .
$$

The bound concerns the average. One surprising reply can raise entropy. When no question has a drop above its cost, `best_question` returns nothing and the person is not interrupted. The reply table $p(a\mid i)$ must come from a model or a person, and errors in it pass directly into the ranking.

## 6. Contradictions: two tests, not one

**Yes/no claims.** Give an edge the sign $s_{uv}=1$ for a contradiction and $0$ for an agreement. The claims split into two consistent camps exactly when every closed walk has an even number of contradictions (`two_camps_iff`):

$$
\exists g:\ s_{uv}=g_u+g_v\pmod2\iff\sum_{e\in W}s_e=0\pmod2\ \text{ for every closed walk }W .
$$

This is Harary's balance theorem [12]. Here a sign flip has a real job: changing $g_u$ moves one claim to the other camp.

**Open answers.** The same test fails when there are more than two possible answers. "Paris", "Rome" and "Oslo" contradict each other in pairs. That triangle is odd, yet nothing is wrong with the verdicts (`exclusive_triangle`). The right condition, due to Davis [13], is that no contradiction joins two answers linked by a chain of agreements (`groups_iff`):

$$
\exists\text{ consistent grouping}\iff\bigl(C(u,v)\Rightarrow u,v\text{ not linked by agreements}\bigr).
$$

A broken chain is a fault in the verdicts. It names the claims to check again. It does not say which verdict is wrong. Pairs that are merely unrelated carry no edge.

## 7. Compression with protected facts

Let $\Phi$ shorten a text and let $d$ be a fact, such as a number, a negation or a permission. Then $d$ can be read from the short text exactly when (`fact_survives_iff`)

$$
\Phi(x)=\Phi(x')\ \Rightarrow\ d(x)=d(x').
$$

If $\Phi$ drops a negation, no reader can recover it (`dropped_negation_unreadable`). This is the useful content of the renormalization analogy: coarse-graining can merge distinctions and cannot restore them. For quantum states, data processing gives $D_{JS}(\Phi(\rho),\Phi(\sigma))\le D_{JS}(\rho,\sigma)$, which we cite.

The Rust procedure checks each level against the protected facts and refuses a level that lost one. The built-in fact reader protects whole statements. Any statement that holds a number, a negation or a limiting word must survive in order and word for word, apart from articles and "please". Counting such words is not enough: "Do not publish report 14. Publish report 27." and "Publish 14. Do not publish 27." have the same numbers and one negation each, and opposite meanings. The reader refuses harmless paraphrases such as "fourteen" for 14. It does not protect a statement without any of these words, or what a pronoun in a protected statement refers to.

## 8. Implementation

| Part | File | Checked by |
| --- | --- | --- |
| State, entropy, twins, divergence | `src/omega_engine_v0/src/domain/quip/state.rs` | `tests/quip.rs` |
| Contradiction tests | `.../quip/conflict.rs` | same |
| Question ranking | `.../quip/ask.rs` | same |
| Protected compression | `.../quip/coarse.rs` | same |
| Leave-one-out ablation | `.../quip/ablate.rs` | same |
| Ask, recheck or proceed | `.../quip/report.rs` | same |
| Pilot runner | `src/omega_engine_v0_runtime/src/quip_pilot.rs` | unit tests with a fake model |
| Proofs | `lean4/Quip.lean` | Lean 4.35.0, Mathlib v4.35.0 |

The route "proceed" accepts nothing. It means only that this stage has no question to ask. The stage is not yet called by the Symbol Game run loop.

Leave-one-out ablation has a known blind spot: two parts that say the same thing each score zero, because either covers for the other.

**Build and mutation checks (2026-12-31).** `lake build` from the committed `lean4/` files succeeds, and the reported axioms are only `propext`, `Classical.choice` and `Quot.sound`. `cargo mutants` made 320 changes to `domain/quip` and `quip_pilot.rs`: 285 were caught, 2 caused a timeout, 17 did not compile and 16 went unnoticed. The 16 are boundary and arithmetic changes in code that returns floating-point values (`state.rs`, `ask.rs`, and one in `measure`). Tests for them would add floating-point use beyond the approved counts.

## 9. Experiment: pilot run, full test not run

**Pilot.** The pilot takes 48 items from CLAMBER [14], 24 marked ambiguous and 24 clear. The published file has 3,202 rows. For each item it draws five readings at temperature 1, makes one pairwise judgement and one direct rating of ambiguity at temperature 0. Same, partly overlapping and different pairs get similarity 1, 1/2 and 0. A reading's features are its mean similarities to each group. Four measures are scored by AUROC: density entropy, diagonal entropy, cluster entropy and the direct rating. Question length is scored beside them, because short questions are more often marked ambiguous in this set (Section 3.1).

If the pairwise verdicts contradict each other (Section 6), the item is recorded as failed and is not scored, because grouping would count the contradiction as agreement. Failures are reported separately for ambiguous and clear items. Each item may have only one row.

Before each paid call the runner reserves the most that call can cost, and it refuses the call if that does not fit under the cap. The reported cost then replaces the reservation.

The pilot answers two questions: do outputs vary enough to measure, and how many items would a real test need? With 48 items it cannot settle the main question.

**What was run (2026-12-30).** Model `deepseek/deepseek-v4.1-flash-1214` on OpenRouter, five readings, at most 3,000 output tokens per call. Total spend was about $0.10, including the diagnostic calls.

In the first run, 23 of 48 items failed, 14 ambiguous and 9 clear. Probes showed the judge spending its whole token limit on hidden reasoning when the readings differed, so the failures removed the items the measure is meant to find. For the second run, hidden reasoning was switched off for the judge call only. This change was made after seeing the first run; the rules below were not changed.

| Measure, AUROC | First run, 25 items | Second run, 44 items |
| --- | --- | --- |
| Density entropy | 0.563 | 0.575 |
| Diagonal entropy | 0.563 | 0.585 |
| Cluster entropy | 0.563 | 0.584 |
| Direct rating | 0.593 | 0.708 |
| Fewer words in the question | 0.630 | 0.560 |

In the second run, density entropy minus diagonal entropy had a 95% interval of -0.054 to +0.021, minus cluster entropy -0.040 to +0.010, and minus the direct rating -0.287 to +0.022. All five readings fell in one group for 30 of 44 items, so the three entropies were zero for most items. No two sets of readings were identical in wording. Four items failed at the token limit (three on a reading, one on the rating), three of them ambiguous.

**Size of a full test.** Scaling the pilot's interval widths, detecting a true gain of 2 AUROC points with 80% power would take roughly 150 to 350 items. This is a rough estimate from 44 items.

**Rules fixed before the data.**

- Drop the quantum wording if density entropy does not beat both cluster and diagonal entropy by at least 2 AUROC points, with a 95% interval above zero, in the full test.
- Drop any part whose removal does not lower the result of the whole loop.
- Stop using the loop as a solver if repeated sampling finds as many verified solutions for the same tokens.

**Parked ideas.**

- *Maurer–Cartan.* The archived brackets are antisymmetric on ordinary elements, so the self-bracket is always zero and the equation has no content. A useful version needs matrix-valued maps between texts. Open this only if round trips between texts fail in ways the contradiction tests miss.
- *Lefschetz thimbles.* These need continuous variables and an action to deform [15]. Text supplies neither.
- *Coherent prompt combination.* Diffusion language models may allow real superposition [16], with access to model internals. That is a separate study.

**Limits.** All samples can share one mistake and give low entropy. The pair checker's errors create false contradictions. Results may depend on the model and the feature map.

### 9.1 A second set: code-construction prompts

The author supplied ten older prompts, each asking for a Rust module about one mathematical topic (L021 to L030). Nine are short templates that differ only in the topic. L021 fixes an architecture. None has a label saying it is ambiguous, so this run measures something else: how much the answers to one prompt differ in design.

**Run.** `deepseek/deepseek-v4.1-flash-1214`, eight answers per prompt at temperature 1, at most 32,000 output tokens. The same model then answered eight closed questions about each answer's design (points, cover, coefficient field, coboundary, obstruction rule, role of the Lie generators, matrix size, use of the topic). The score is the plain Shannon entropy of each question over the answers. No density matrix is used here. Each answer was checked with `cargo check`. The run cost about $0.73.

**Sharpened prompts.** For L022 to L030, the decisions of L021 were appended with a fixed public API (`code/ladder_spec.md`). Three points of L021 had to be changed to make it definite: the threshold rule was kept and the top-k wording dropped; a Lie generator, which cannot act on a finite set of points, conjugates the density matrix and the cover is rebuilt; and the first cohomology may have dimension above one.

| | Original, 10 prompts | Sharpened, 9 prompts |
| --- | --- | --- |
| Answers | 80 | 72 |
| Cut off at the token limit | 4 (all L021) | 1 |
| Compiled | 71 | 68 |
| Mean design entropy, bits per question | 0.61 | under 0.01 |
| Passed all four known-answer tests | not testable, no common API | 68 of the 68 that compiled |

The four tests use 28-point matrices with a known answer: no coherence (rank 0), all coherences equal (rank 0), one ring of coherences (rank 1) and two separate rings (rank 2). They are in `code/ladder_known.rs`. `code/ladder_run.py` compiles answers and runs the tests only inside a `bwrap` sandbox; a rerun of the 72 saved answers there again compiled 68 and passed all four tests on all 68.

In the original answers the obstruction was a number compared with a tolerance in 55 of 76 complete answers and the rank of the first cohomology in 5. The Lie generators were only checked among themselves in 70. The topic appeared only in names and comments in 60.

**Limits.** The agreement after sharpening is expected, since the appended text states the choices the questions ask about; the known-answer tests are the separate check. The same model wrote and classified the answers, and only two classifications were spot-checked by hand. The sharpened prompts say the topic adds no requirement, so the nine modules are the same module under nine names. What a topic such as symplectic geometry should compute is a decision the prompts do not make.

### 9.2 A third set: two long, unstructured prompts

The author wrote two prompts on the fermion sign problem in a deliberately rambling style, one on the Hubbard model (1,090 words) and one on worldlines (1,399 words). We listed 21 separate asks in each.

**Run.** Same model, eight answers per prompt at up to 64,000 output tokens, and eight more with the list of asks appended. The same model graded each ask as worked out, only asserted, or missing, and answered closed questions on stated claims. The run cost about $0.32.

| | As written, 16 answers | With the list, 16 answers |
| --- | --- | --- |
| Asks graded as worked out, of 336 | 306 | 335 |
| Hubbard answers with a Python block of 15 lines or more, of 8 | 0 | 6 (3 ran) |

The gain in graded asks is partly expected, since the grader used the same list.

**Where the answers agreed and were right.** All 16 worldline answers said that with one hop at a time the full occupation history determines the permutation, that equal occupations and equal move counts with opposite signs need four vertices, that a ring gives the negative sign for even particle number, and that a parity bit does not solve the sampling problem. All 16 explicit pairs of histories pass `code/worldline_check.py`. The four-vertex bound has a short argument for two hard-core particles on simple graphs: three vertices form a path, where particles cannot pass, or a triangle, where the parity of a closed history equals the parity of its number of hops. On a square, four hops give either sign.

**Where all answers fell short and spread showed nothing.** None of the 16 Hubbard answers gave a finite sign obstruction made of actual Hubbard determinants. Each used a made-up signed graph, and 15 said so. The grader still marked that ask as worked out. This is the limit stated in Section 8: agreement between samples is not correctness.

**Where spread helped.** Six of the eight answers as written related the two half-filling determinants by a positive factor and two were classed as calling them equal. Reading the two found one error: it takes the determinant of the time-ordered propagator to be 1, which already fails for one site with no hopping. The other was about equal signs and was correct.

**Limits.** One model wrote, graded and classified the answers. A first, cheaper transcription of the history pairs miscopied several of them and was replaced. The claims were checked by hand only where the answers disagreed.

## 10. Sources

Items marked † were read only as an abstract or in part. Items marked ‡ are standard results cited from general knowledge and not re-read for this draft.

1. A. Sordoni, J.-Y. Nie. Looking at Vector Space and Language Models for IR using Density Matrices. [arXiv:1401.1732](https://arxiv.org/abs/1401.1732) †
2. R. Piedeleu et al. Open System Categorical Quantum Semantics in Natural Language Processing. [arXiv:1502.00831](https://arxiv.org/abs/1502.00831) †
3. Kernel Language Entropy. [arXiv:2405.20003](https://arxiv.org/abs/2405.20003) †
4. Embedding Graph Kernel Entropy. [arXiv:2610.14214](https://arxiv.org/abs/2610.14214) †
5. From Answers to Interpretations. [arXiv:2609.04543](https://arxiv.org/abs/2609.04543) †
6. Diversity is Not Ambiguity. [arXiv:2608.03177](https://arxiv.org/abs/2608.03177) †
7. Clarification with Information Gain. [arXiv:2606.03135](https://arxiv.org/abs/2606.03135) †
8. ConCoRD. [EMNLP 2022, main 115](https://aclanthology.org/2022.emnlp-main.115.pdf) †
9. ContextCite. [arXiv:2409.00729](https://arxiv.org/abs/2409.00729) †
10. QQ equality audit for LLMs. [arXiv:2607.17219](https://arxiv.org/abs/2607.17219) †
11. A. S. Holevo. Bounds for the quantity of information transmitted by a quantum communication channel, 1973 ‡
12. F. Harary. On the notion of balance of a signed graph, 1953 ‡
13. J. A. Davis. Clustering and structural balance in graphs, 1967 ‡
14. CLAMBER. [arXiv:2405.12063](https://arxiv.org/abs/2405.12063) †
15. Complex paths around the sign problem. [arXiv:2007.05436](https://arxiv.org/abs/2007.05436) †
16. Diffusion Language Models as Open Quantum Systems. [arXiv:2610.21672](https://arxiv.org/abs/2610.21672) †
