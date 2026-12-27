<!-- markdownlint-disable MD013 -->

# Hector's box: what the code-golf result measures

Collection CG-01–CG-05 — 30 November 2026

Use [HTC](../../220_circulation_and_shared_warrant/sources/htc_rubric.md): collect the result, its terms, and the missing receipts before assembling a verdict. Jeremy supplied [these ChatGPT notes](htc_codegolf_supplied_notes.md) as starting material. They are preserved verbatim; their inclusion does not make every suggested objection Jeremy's settled position.

The notes' central numerical claims reproduce. Their strongest contribution is the distinction between the contest's objective and a broader interpretation. Two additions matter: the human comparator is a collection of records, and an inspected winning program contains both a mathematical insight and a concrete boundary.

## Source register

| Source | Date and version | Role |
| --- | --- | --- |
| George Hotz, “AI is Now Smarter than Me” | Publication: 30 November 2026 | The post under discussion; the code-golf link accompanies its opening personal comparison. |
| Bin Jin / bjin, go/codegolf benchmark | Repository revision e962571532c03f4ef4d64d9f371e0770216f7975; commit dated 22 November 2026, 16:46:39 UTC | Frozen data, methods, and examples for this collection. This is a revision date, not a verified first-publication date. |
| Benchmark data.json | Last modifying commit 3ffefcee18830f3419a08a9de3ad3bbbcdcfcba7; 22 November 2026, 14:44:54 UTC | Published byte counts and displayed aggregates. |
| Tim Urban, “The AI Revolution: The Road to Superintelligence” | Publisher date: 22 January 2015; accessed 30 November 2026 | A separate historical source relevant to the intelligence cartoon. It is not Hotz's post. |

Sources: [Hotz](https://geohot.github.io/blog/jekyll/update/2026/11/30/ai-is-smarter-than-me.html), [frozen benchmark edition](https://github.com/bjin/go-codegolf-benchmark/tree/e962571532c03f4ef4d64d9f371e0770216f7975), [Urban's signed article](https://waitbutwhy.com/2015/01/artificial-intelligence-revolution-1.html).

The author signature verifies Urban's article attribution. This pass does not establish a byte-for-byte provenance chain for the cartoon as reproduced by Hotz. Yudkowsky's historical essay has its own [collector](../../200_recursive_improvement_and_forecasts/sources/htc_singularity_collector.md); keep those authors and arguments separate.

## CG-01 — The measured task

**Source:** Bin Jin, pinned benchmark edition, About sections on origin, model sessions, and technical rules. [Methods, lines 45–286](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/index.html#L45-L286).

**Claim:** An operational definition and reported protocol: optimize accepted source-byte length for each problem/language cell.

**Evidence:** The source describes 32 problems, eight languages, visible tests, and 30-minute model sessions. It permits runtime tricks and hardcoding. The supplied function's bytes count; the surrounding wrapper is excluded. The human reference includes archived challenge improvements. These are author-reported procedures, not a harness execution performed in this collection.

**Bridge:** A comparative score requires the same objective, reference, runtime, and selected cells. A statement about general correctness, maintenance, productivity, or intelligence needs additional measurements.

Here is the task in compact form:

\[
\underset{g}{\operatorname{minimize}}\; B(g)
\quad\text{subject to}\quad
g(x_j)=y_j\ \text{for each disclosed test }j,
\]

together with the contest's runtime and determinism rules. Here \(B(g)\) is the counted source length. This optimization problem is not automatically the same as satisfying a specification for every permitted input.

**Question or counterexample:** Which task does a later interpretation require? A portable implementation, an explanation a maintainer can use, or a shortest accepted function can be different deliverables. Conversely, finite tests and permissive rules do not erase the craft needed to excel at the stated competition.

**Receipt needed:** For acceptance replay, the exact submission bytes, tests, judge, wrapper, runtime, flags, and limits. For productivity, record search resources, interventions, failures, and the human comparison procedure.

**Status:** SOURCE-VERIFIED DESCRIPTION; EXECUTION OPEN. The benchmark's name comes from an internal go/codegolf address. It is not a contest limited to the Go language. Historical origin and old acceptance remain the author's testimony here.

## CG-02 — The percentage and the comparison class

**Source:** Pinned data.json, About scoring, and the separate JS/PY/C++ summary. [Dataset](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/data.json), [scoring and language selection](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/index.html#L180-L219).

**Claim:** A relative compactness score, averaged over designated cells.

**Evidence:** Independent calculation from the published integer lengths, using exact rational arithmetic before formatting. Stored score strings are used only for the final comparison with the recalculation.

For cell \(i\), let \(b_i\) be the best-known accepted byte count and \(a_i\) the competitor's accepted count. Then

\[
s_i=(b_i/a_i)^2.
\]

An unsolved cell receives zero. The displayed percentage for the 96-cell subset is

\[
100S=\frac{100}{96}\sum_{i=1}^{96}s_i.
\]

If the reference is 80 bytes, an 80-byte entry scores 100%, 100 bytes scores 64%, and 160 bytes scores 25%. Those values describe compactness relative to that reference.

The fresh results are:

| Language subset | Astra score | Human-record score | Astra shorter / tied / human shorter |
| --- | ---: | ---: | ---: |
| JavaScript, 32 cells | 90.554870% | 80.980322% | 22 / 2 / 8 |
| Python, 32 cells | 93.048913% | 90.578983% | 14 / 10 / 8 |
| C++, 32 cells | 93.190251% | 91.039353% | 17 / 5 / 10 |
| All three, 96 cells | **92.264678%** | **87.532886%** | **53 / 17 / 26** |

The totals round to **92.265%** and **87.533%**, matching the supplied notes and published displays. The difference is **4.731792 percentage points on this metric**.

**Bridge:** “Humans” means the best archived human entry separately in each cell. It is a composite record, not one person's 96-task run. Beating that archive is a definite achievement on its stated terms. It does not establish an equal-time productivity comparison or a universal human capability ranking.

The denominator also matters. This human comparison covers three languages, not all eight. Haskell has human records but is omitted from this particular summary. Four added languages have no corresponding 2015 human record. Do not turn those absent records into 128 human failures or report a human all-eight-language score.

**Question or counterexample:** A 92% score is neither 92% of tasks solved nor 92% intelligence. Both compared entries have lengths recorded in all 96 selected cells. The win/tie/loss count answers a different question from the weighted compactness aggregate.

A further complication is the reference. An unranked, more generously resourced oracle can lower \(b_i\). Even without changing either competitor's code,

\[
S_A-S_H
=\frac{1}{96}\sum_i b_i^2(a_i^{-2}-h_i^{-2})
\]

depends on those reference lengths. A changed reference can alter the aggregate comparison while leaving each direct byte comparison intact. Freeze the data when making a numerical claim.

These 96 cells also repeat 32 problems across languages. They are not 96 independently sampled trials from all programming. No population confidence interval or general intelligence scale is estimated here.

**Receipt needed:** The pinned dataset and extraction for this arithmetic; repeated, suitably matched trials for claims about time, cost, reliability, or broader task populations.

**Status:** VERIFIED RECALCULATION — all quoted totals and counts. OPEN — original submission acceptance, archival authenticity, run-to-run variation, and transfer to other tasks. The factual values and labels are preserved in [the audit package](codegolf_audit/source_manifest.json).

## CG-03 — A winning program contains something worth understanding

**Source:** Problem 04, Game of Life; Python submission labeled GPT-6.2 Astra (max). Published source length: **103 bytes**; archived human length: **123 bytes**. The human program itself is not published in this source. [Problem and counts](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/data.json), [model programs](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/solutions/04.json).

**Claim:** Recorded contest result: the model's entry is shorter. Mathematical interpretation: one compact arithmetic condition encodes the local Life rule.

**Evidence:** The selected source's UTF-8 length is 103 bytes, matching the published length. A separately written model of its method agrees with the public outputs and small exhaustive controls. This does not independently replay the original Python 2 program.

**Bridge:** The byte advantage alone does not explain the method. Work through what it computes.

The center \(c\) is 0 or 1. Its eight neighbors contain \(N\) live cells. First try the following neighborhood:

~~~text
0 1 0
1 c 0
0 0 0
~~~

There are two live neighbors. Predict what happens when \(c=0\), then when \(c=1\).

The program's counting arrangement gives

\[
q=2N+c,
\qquad
\text{next center is live exactly when }4<q<8.
\]

For this neighborhood:

| Current center | \(N\) | \(q=2N+c\) | Next center |
| --- | ---: | ---: | --- |
| 0, dead | 2 | 4 | Dead |
| 1, live | 2 | 5 | Live |

Now check the general case. For \(c=0\), the strict inequalities allow only \(N=3\). For \(c=1\), they allow \(N=2\) or \(N=3\). That is precisely the local survival-and-birth rule.

The source obtains the count from a duplicated representation of a neighborhood, omitting the center from one copy. It also uses Python 2 ordering and representation behavior. Those details are part of why this particular expression can be short.

**Question or counterexample:** What has the model found: a mathematical reformulation, a runtime-specific expression, a shortcut tied to test bounds, or a mixture? In this example, several ingredients coexist. Calling it “just memorization” would discard the actual local-rule simplification without evidence.

**Receipt needed:** Readable derivation, exact source bytes, independent local checks, and a replay in the original runtime for a claim about the exact executable submission. The human source would be needed to compare the competing techniques.

**Status:** VERIFIED — byte length and local algebra. FINITE CHECKS PASS — all 512 binary 3×3 neighborhoods; all 682 binary rectangular boards whose height and width are each 1–3; all 11 published test cases. The board comparisons execute the handwritten Python 3 model and an independent direct implementation, not the original PyPy 2.3.1 sandbox.

## CG-04 — Keep the boundary beside the achievement

**Source:** The same selected program, its fixed 99-character padding, the [11 published cases](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/tests/04.jsonl), and the author's own [discussion of the width limit](https://github.com/bjin/go-codegolf-benchmark/blob/e962571532c03f4ef4d64d9f371e0770216f7975/index.html#L466-L489).

**Claim:** Bounded success does not establish unrestricted board handling.

**Evidence:** The public cases have maximum width 66. The padding has width 99. For a one-row, 100-column all-dead board, the reference method returns 100 cells; the modeled submitted method returns 99.

**Bridge:** The local formula can be correct while the surrounding traversal drops part of the input. A correct component is not a correctness argument for every use of the whole program.

| Check | Direct Life implementation | Modeled submitted method |
| --- | --- | --- |
| Eleven published cases | Matches published outputs | Matches published outputs |
| All binary boards up to 3×3 | Reference | Agrees in all 682 cases |
| One all-dead row, width 100 | One row of 100 zeros | One row of 99 zeros |

The reason is concrete: transposition uses zip, which stops at the shortest input. At an outer boundary, the fixed padding is shorter than the 100-column row.

**Question or counterexample:** What input domain is being claimed? The printed problem statement specifies rectangular binary boards without stating a maximum width. This particular probe is outside the published test set. It shows a limit of the modeled method when extended to wider boards. It does not rescind acceptance under the contest rule.

The author already discloses the limitation. It should be carried into interpretation, rather than presented as a concealed defect newly uncovered here. The example also preserves a favorable result: the local arithmetic insight survives the traversal problem.

**Receipt needed:** Reproduce the wider-board probe in the exact original runtime and wrapper. For a general-correctness claim, specify the complete input domain and establish the traversal and output properties as well as the local rule.

**Status:** VERIFIED PUBLIC-CASE WIDTH; REPRODUCED MODELED COUNTEREXAMPLE. Original-runtime execution remains OPEN. Neither a general proof of the program nor a general dismissal of the model follows.

## CG-05 — Locate the bridge in Hotz's actual argument

**Source:** Hotz, opening paragraph, separate course-assignment report, and later capability and safety discussion. The [citation inventory](cited_links.md) separates those references.

**Claim:** Personal observation: a model often exceeds his work on small blocks of code. His course-assignment report is a separate experiment.

**Evidence:** The inspected benchmark supports a bounded compactness comparison. The assignment result is the writer's report; this collection has no prompts, submissions, hidden-test record, or independent execution for it.

**Bridge:** To connect these sources, identify the common task, comparison class, and resources. Do not transfer hidden tests from the assignment report to the code-golf contest, whose tests are disclosed. Do not silently replace Hotz's bounded opening judgment with a claim that the leaderboard measures every aspect of intelligence.

**Question or counterexample:** Which further conclusion actually depends on this benchmark? Confidence that models can improve short programs has a different evidential burden from a prediction of general self-improvement, an account of institutional power, or a development-policy recommendation.

The favorable reading deserves its full force: strong archived records in a demanding craft have been surpassed on an explicit aggregate, and the inspected example offers an intelligible arrangement. The remaining inquiry concerns how broadly and reliably that performance transfers.

Under the Omega Codex lens, specify the shared terms and bind the receipt to the performed check. Under the Anomalon lens, distinguish a stored report from an executed operation and a functioning correction path. These are proposed methods for our reading; the benchmark authors are not being assigned those frameworks.

For the literary readings, keep the questions open: Barzun on a craft's institutional setting; Ortega on the reach of specialized judgment; Trilling on goods an aggregate leaves in tension; Updike on the practitioner's particular experience; Pynchon on who controls the oracle, test environment, and accumulated records. These are our applications, not statements attributed to those writers.

**Receipt needed:** The assignment's own experimental record; selected program analyses; repeated and resource-accounted runs; evidence for each later causal or policy transition.

**Status:** VERIFIED DISTINCTION BETWEEN EXPERIMENTS; BROADER INFERENCES OPEN. Nothing in this collection establishes that Hotz confused the two test protocols.

## Reproduction and what remains in the box

The [small audit package](codegolf_audit/source_manifest.json) contains a 96-cell numerical extract, the selected 103-byte source as text, the public Life vectors, a readable reproducer, [results](codegolf_audit/results.json), and a [verification record](codegolf_audit/verification.json). Full source-page copies remain in the working cache rather than being republished in this folder.

Run the local arithmetic and modeled-Life checks from any directory:

~~~powershell
python C:\Users\a343o\source\repos\_genesis_lean\single\codegolf_audit\reproduce.py
~~~

To re-fetch the pinned source files, verify their Git blob IDs and SHA-256 values, and check the extraction as well:

~~~powershell
python C:\Users\a343o\source\repos\_genesis_lean\single\codegolf_audit\reproduce.py --verify-upstream
~~~

The upstream check uses public fixed-revision URLs. It reads the programs as data. The original submitted program is never evaluated by the reproducer. The recorded run verified the exact source bytes using the existing cache; the same command's download mode is checked separately.

What to carry forward: the aggregate result holds for the published records; one winning method rewards close mathematical attention; the same method illustrates a boundary that the aggregate does not express. The unresolved work is to collect the next specific program, run, or inferential bridge.
