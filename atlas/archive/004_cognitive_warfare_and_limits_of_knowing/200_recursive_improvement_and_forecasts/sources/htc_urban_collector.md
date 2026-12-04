<!-- markdownlint-disable MD013 -->

# Hector's box: Urban's graph, forecast, and worm

Collection J-01 and U-01–U-08 — 30 November 2026

The [supplied note](htc_urban_supplied_notes.md) is preserved verbatim. Its proposed findings are checked below under the [seven-field HTC rubric](../../220_circulation_and_shared_warrant/sources/htc_rubric.md). The [collection index](../../220_circulation_and_shared_warrant/collectors.md) locates the earlier Hotz, code-golf, scope, and Yudkowsky readings.

The most useful issues are the graph's measurement basis, the survey target, and the worm demonstration's validation scope. Two boundaries qualify the supplied note: the screenshot it describes is absent from this request, and Urban's survey footnote runs through a book passage that has not been checked here.

## Source register

| Source | Date/version and inspected scope |
| --- | --- |
| [SignalFire biography](https://www.signalfire.com/team/josh-constine) | Current professional page accessed 30 November 2026. |
| [Techmeme historical page](https://www.techmeme.com/230708/p9) | July 2023 context; its Threads section associates Josh Constine with @joshsc. Web reader accessible; native retrieval returned 403. |
| [Urban's article](https://waitbutwhy.com/2015/01/artificial-intelligence-revolution-1.html) | Publication heading: 22 January 2015. Current page captured 30 November 2026. Its worm paragraph visibly contains an edit whose date is not established. |
| [Faculty-hosted reproduction](https://users.manchester.edu/Facstaff/SSNaragon/Online/100-FYS-F16/Readings/Urban,%20AIRevolution1.pdf#page=13) | Fourteen pages; graph pair on PDF p.13. File metadata reports creation on 17 November 2016. Metadata does not authenticate a publication-day version. |
| [Müller–Bostrom survey manuscript](https://nickbostrom.com/papers/survey.pdf) | Questionnaire distributed in 2012/2013; consulted file labels the chapter “forthcoming 2014.” Relevant printed pages: 3–4 and 10–12. |
| [Gordon E. Moore, original paper](https://web.stanford.edu/class/cs114/readings/moore.pdf) | Electronics, 19 April 1965; target and extrapolation checked on PDF pp.1–2. |
| [Timothy Busbice, The Robotic Worm](https://www.oreilly.com/library/view/biocoder-5/9781098105525/ch04.html) | BioCoder #5; publisher lists October 2014. Introductory preview read; full chapter not accessible. |
| [Szigeti et al., OpenWorm](https://www.frontiersin.org/journals/computational-neuroscience/articles/10.3389/fncom.2014.00137/full) | Published 3 November 2014; sections 3 and 4 on model limits and validation read. This is distinct from the Lego controller account. |

The [source manifest](urban_audit/source_manifest.json) retains capture hashes, access limits, exact passages, and file metadata. Original source pages and PDFs remain in the private working cache. Publication, later edits, file creation, and access dates are kept separate.

## J-01 — Identify the speaker without assigning an unverified post

**Source:** SignalFire's professional biography, the historical Techmeme attribution, the [public Threads URL](https://www.threads.com/@joshsc), and the [newsletter URL](https://constine.substack.com/).

**Claim:** Public identity and account association, followed by a separate proposed attribution of a particular post.

**Evidence:** SignalFire identifies Constine as a consumer-focused Venture Partner and former TechCrunch editor-at-large. Its biography reports the Stanford educational background described in the note. Techmeme corroborates a historical association with the handle. The current Threads profile returned 429; the newsletter exposed no readable body in this check.

**Bridge:** Identifying a professional and a historical handle does not authenticate a particular later post, its wording, or how a graphic appeared.

**Question or counterexample:** The attachment refers to a screenshot, but supplies text rather than that screenshot. This review therefore cannot verify its quoted wording or distinguish an attached picture from an automatically generated preview. The public biography also does not determine whether any technical argument is correct.

**Receipt needed:** The exact post permalink or the original screenshot with its visible context; stronger current account confirmation if ownership is disputed. Keep authorship, reposting, endorsement, and preview generation distinct.

**Status:** PROFESSIONAL BIO READ; HISTORICAL HANDLE CORROBORATED. EXACT POST, SCREENSHOT, AND IMAGE-ATTACHMENT METHOD UNVERIFIED. No character or competence judgment is inferred from the biography.

## U-01 — An ordering does not supply a calibrated graph

**Source:** Urban's paired intelligence diagrams, including the panel labeled “Reality”; article and reproduction p.13.

**Claim:** A proposed representation places animals and human variation on one axis, with a steep trajectory crossing a narrow human band.

**Evidence:** The matching illustration appears on the publisher page and in the reproduction. Hotz's cached copy is visually the same at 688×562 pixels; the publisher asset is 1376×1124. They are not byte-identical files. No numerical calibration or fitted equation is supplied by the drawing.

**Bridge:** Quantitative use would require a common observable, scale, distances or ratios, thresholds, and a time law. An ordinal ranking, even if established, would supply less.

**Question or counterexample:** Take the hypothetical trajectory \(I(t)=e^t\). Three increasing transformations preserve its order:

| Vertical coordinate | Curve | Curvature |
| --- | --- | --- |
| \(I\) | \(e^t\) | Steepening |
| \(\log I\) | \(t\) | Straight |
| \(1-1/I\) | \(1-e^{-t}\) | Flattening |

![Own mathematical illustration: three increasing coordinate choices preserve the same threshold times while changing curvature.](urban_audit/coordinate_transforms.png)

This changes only the vertical coordinate. Consistently transformed thresholds still cross at the same times: A at t=1 and B at t=2. Thus this example does not erase measured crossing times or refute acceleration in an independently justified physical quantity. It shows why ordering alone cannot establish curvature.

The charitable reading is a diagram of a hypothesis. Its usefulness as an illustration and its adequacy as measurement evidence are different questions. Large intelligence multipliers would additionally need a justified ratio scale.

**Receipt needed:** Operational measures and calibration, plus observations or a model supporting the trajectory. If it remains schematic, identify which qualitative proposition the sketch illustrates.

**Status:** GRAPHIC PROVENANCE CORROBORATED; MEASUREMENT BASIS OPEN. The counterexample is conditional mathematics, not a fitted AI curve. No exact function can be identified from the red sketch alone.

## U-02 — Historical astonishment and aggregate progress

**Source:** Urban's opening time-traveler comparison and progress discussion.

**Claim:** An imagined sequence of increasingly compressed historical transformations motivates an acceleration expectation.

**Evidence:** A narrative thought experiment rather than observations of controlled time-travel encounters.

**Bridge:** Astonishment would need a repeatable operationalization before serving as a quantitative unit. Aggregate progress also needs a rule for combining different changes.

**Question or counterexample:** Surprise depends on prior knowledge, expectations, presentation, and which examples are selected. Changing those terms can change the reaction without changing the historical interval.

Likewise, faster communication, better health, more expensive housing, greater surveillance, and declining trust are different coordinates. A scalar verdict requires choices about their weights. Some individual trajectories may be measured well even when this overall aggregation remains disputed.

A favorable reading treats the story as an invitation to examine specific trends. A stronger reading that derives a universal growth law needs evidence beyond the imagined reactions.

**Receipt needed:** Named observable, historical sample, aggregation rule, uncertainty, alternatives, and a prospective discriminator.

**Status:** ANALOGY IDENTIFIED; GENERAL RATE LAW OPEN. Real acceleration in a specified technology remains compatible with this objection.

## U-03 — Preserve the quantity through the hardware argument

**Source:** Urban's hardware discussion; Moore's 1965 paper, especially PDF p.2.

**Claim:** Computing trends are used in an argument about the route to general capability.

**Evidence:** Moore's original extrapolation concerns component complexity at minimum component cost, with roughly annual doubling and a ten-year horizon. This is a different quantity from a general intelligence score. Urban also acknowledges that sufficient hardware alone would not finish the task.

**Bridge:** Component count must connect to usable throughput, algorithm performance, task capability, and transfer. A frequency ratio between processors and neurons is not automatically a ratio of reasoning speeds.

**Question or counterexample:** Two equal-frequency machines can differ in architecture, communication overhead, and work per event. Two equally successful implementations on one workload can differ on another. These observations identify additional terms for comparison, rather than showing that hardware is irrelevant.

The original paper is used here to contrast defined quantities. This is not a claim that every later formulation of Moore's law must retain the exact 1965 target or doubling interval.

**Receipt needed:** Workload, accuracy, resources, architecture, and the justified mapping between successive quantities.

**Status:** ORIGINAL TARGET VERIFIED; CAPABILITY BRIDGES OPEN. No general cognitive conclusion follows from the component trend alone.

## U-04 — The survey's target and its conditional probabilities

**Source:** Urban's definitions and survey paragraph; Müller–Bostrom manuscript pp.3–4 and 10–12.

**Claim:** A date summary is carried into a discussion of broader AGI and rapid subsequent development.

**Evidence:** The survey's target concerns matching typical human performance across most professions. Urban's introductory AGI definition is broader. The manuscript reports:

| Reported summary | Value |
| --- | ---: |
| Tabulated response count / invitation count | 170 / 549, about 31% |
| Overall median date for the 50% HLMI question | 2040 |
| Median elicited probability of the survey's stronger target within two years after HLMI | 10% |
| Corresponding median probability within thirty years | 75% |

Its date summaries exclude “never” responses. The methodology notes overlapping group membership and counting responses by group; do not silently relabel the table as 170 independently sampled, unique people.

**Bridge:** A forecast travels intact only if its event, conditioning, population, and statistic remain intact. Typical performance across most occupations is not the same target as every human intellectual task.

**Question or counterexample:** A 2040 date for one event does not supply a probability for an hours-scale transition to another. The two conditional probabilities are medians of assigned probabilities, not percentages of people predicting those outcomes. Neither is a measured physical transition rate.

Two qualifications protect the criticism itself. Urban introduces the rapid vignette as a possibility, so the survey does not refute it merely by assigning limited confidence to rapid development. Also, his footnote 12 cites Bostrom's book at location 660, not this PDF directly. The endpoint definitions differ; the intervening book passage remains unverified here. Do not label that entire citation chain a demonstrated misquotation yet.

**Receipt needed:** Check the book passage and its source, retain the exact target through the retelling, and examine respondent-level data and calibration before making stronger statistical claims.

**Status:** TABLES AND DEFINITION MISMATCH VERIFIED AT THE INSPECTED ENDPOINTS. BOOK-LINK AUDIT AND PREDICTIVE VALIDITY OPEN. Summary values were transcribed from the manuscript, not reconstructed from individual responses.

## U-05 — What the worm controller demonstrates

**Source:** Urban's edited worm paragraph; Busbice's introductory account; Szigeti et al. sections 3–4.

**Claim:** A limited modeling demonstration enters a discussion of comprehensive emulation and its possible extension.

**Evidence:** Busbice describes an artificial connectome receiving robot sensory input and reducing simulated muscle outputs to left/right motor commands. He reports worm-like behavior. The accessible preview supports that narrower description; the full chapter, code, and experimental record were not reviewed here.

The separate OpenWorm paper explicitly discusses validation domains. Its then-current Geppetto models omitted dopamine signaling and consequently could not reproduce the described food-dependent speed adjustment.

**Bridge:** Selected sensorimotor resemblance needs an extension argument before becoming comprehensive equivalence, and another before becoming a human-emulation roadmap.

**Question or counterexample:** Which behaviors and interventions were tested? Which relevant states are represented? What observations discriminate model and organism?

Abstraction can be legitimate. A controller need not reproduce every molecule to meet a deliberately limited behavioral target. The target must stay visible. Conversely, matching some outputs would not by itself validate a model for arbitrary interventions or physiological research.

The dopamine limitation belongs to the 2014 OpenWorm/Geppetto discussion, not automatically to Busbice's Lego artifact. Neither historical source establishes the present state of those projects. The current Urban page visibly strikes earlier wording and inserts a newer claim; its publication heading does not date that edit.

**Receipt needed:** Separate artifact/version records and a validation matrix for each model: stimuli, outputs, physiological observables, interventions, discrepancies, and intended use.

**Status:** LIMITED PRIMARY ACCOUNT VERIFIED; BROADER EMULATION INFERENCE OPEN. No new robot or organism experiment was performed. The historical models are not conflated.

## U-06 — Feedback leaves the growth law to be established

**Source:** Urban's recursive-improvement discussion; compare the earlier [fixed-work analysis](htc_singularity_collector.md).

**Claim:** Improvements could help produce further improvements.

**Evidence:** A proposed mechanism. No particular measured rate law is supplied by the recursion alone.

**Bridge:** Successive useful changes must be found, evaluated, implemented, and resourced. Their costs and gains determine the trajectory.

**Question or counterexample:** With \(I(0)=1\), consider our idealized examples:

| Assumed law | Solution | Behavior |
| --- | --- | --- |
| \(I'=\sqrt I\) | \(I=(1+t/2)^2\) | Subexponential growth |
| \(I'=I\) | \(I=e^t\) | Exponential growth |
| \(I'=I^2\) | \(I=1/(1-t)\), \(0\le t<1\) | Finite-time divergence |
| \(I'=I(1-I/10)\) | \(I=10/(1+9e^{-t})\) | Saturation |

These are mathematical countermodels to an inference from feedback alone. They are not candidate fits to empirical AI data. Practically decisive improvement also does not require literal infinity.

**Receipt needed:** Measured improvement cycles, evaluation and search costs, constraints, and evidence supporting persistence over the finite horizon being forecast.

**Status:** CONDITIONAL SOLUTIONS CHECKED SYMBOLICALLY. EMPIRICAL RATE LAW OPEN. No Lean kernel proof or live self-improvement run is claimed.

## U-07 — Reasoning and available control are different inputs

**Source:** Urban's concluding extension from intelligence to physical power.

**Claim:** Extremely capable cognition is associated with extraordinarily broad control.

**Evidence:** A proposed extrapolation, not an engineering construction inspected in this review.

**Bridge:** Observations, actuators, energy, materials, dynamics, access, and opposition belong in the causal account. An agent might acquire or build more of them, but that acquisition needs an argument.

**Question or counterexample:** In our fixed toy system,

\[
\dot x=Ax+Bu,\qquad
A=\begin{pmatrix}0&0\\0&0\end{pmatrix},
\quad B=\begin{pmatrix}1\\0\end{pmatrix},
\quad x(0)=\begin{pmatrix}0\\0\end{pmatrix}.
\]

Whatever policy chooses u, the second coordinate satisfies \(\dot x_2=0\), hence \(x_2(t)=0\). The target \(x_2=1\) is unreachable under these terms. More computation in the policy does not alter B.

This does not show that a real agent could never change its actuators or environment. It makes explicit the extra achievement such a change would require.

**Receipt needed:** A causal path from design or inference to obtaining and operating the required physical capabilities.

**Status:** CONDITIONAL CONTROL COUNTEREXAMPLE; REAL-WORLD PATH OPEN. It refutes an unconditional logical implication, not the possibility of enormous practical power.

## U-08 — Performance, power, and political standing

**Source:** The supplied note's human-dignity concern, considered alongside Urban's forecast of dominance.

**Claim:** Proposed normative distinction: task superiority and practical power do not alone establish a right to govern or a hierarchy of human worth.

**Evidence:** A performance ranking and a political entitlement have different content. A normative premise is needed to connect them.

**Bridge:** Any argument for authority must state its account of rights, consent, representation, accountability, and affected parties. It cannot obtain those premises just by increasing a capability score.

**Question or counterexample:** If moral standing tracked competitive cognitive performance, it would fluctuate with illness, age, disability, and the arrival of a stronger competitor. Is that the principle being defended, and why should the affected parties accept it?

This is an ethical argument to develop. Urban's prediction of possible domination must not be reported as though he thereby asserted that domination was deserved. Similarly, a person's biography cannot settle this normative question.

**Receipt needed:** Explicit normative reasoning and institutional proposals, including terms for challenge, correction, and refusal. An additional benchmark would not supply the missing ethical premise.

**Status:** NORMATIVE LINE PRESERVED FOR INQUIRY. No empirical score is treated as a dignity measure, and no unquoted moral endorsement is assigned to Urban or Constine.

## Keeping the proposed Codex fields on the existing rubric

The supplied comparison notation can be retained as a working aid:

\[
C(M;T,E,B),
\]

with system M, task family T, evaluation E, and budget B. The result need not be a scalar. For example, capability vectors \(A=(10,1)\) and \(B=(1,10)\) do not dominate one another. With first-coordinate weight w, their weighted-score difference is \(18w-9\); changing priorities changes the ranking.

Likewise, establishing a property on tested T does not deductively establish it on a larger U. Statistical generalization can be useful, but its sampling and transport assumptions must accompany it.

The proposed extra details fit inside HTC without replacing its seven fields:

| Proposed detail | Existing home |
| --- | --- |
| Operational target | Claim |
| Tested domain | Evidence |
| Extension premise | Bridge |
| Discriminator | Question or counterexample; Receipt needed |
| Source assertion and provenance | Source; Claim |

The [math script](urban_audit/illustrate.py), [symbolic checks](urban_audit/math_checks.json), and [verification record](urban_audit/verification.json) make these illustrations inspectable. They supply neither an empirical intelligence scale nor a survey or worm replication. No DAG schema or database migration is implied by this proposed notation.
