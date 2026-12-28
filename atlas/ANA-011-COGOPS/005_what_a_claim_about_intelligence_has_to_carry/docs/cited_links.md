<!-- markdownlint-disable MD013 -->

# Cited links and their work in the argument

First review — 30 November 2026

Source: [George Hotz, “AI is Now Smarter than Me”](https://geohot.github.io/blog/jekyll/update/2026/11/30/ai-is-smarter-than-me.html).

The inventory below follows the article’s HTML order. It contains **17 body
hyperlinks**, followed by **two embedded image assets** and **six site links**.
The body list was extracted from the post-content element rather than guessed
from a text rendering. These are first-level references; a linked page’s own
bibliography is a further research layer.

The provisional literary reading is
[first_draft.md](../../210_technological_choice_and_authority/sources/first_draft.md).
The reading path that walks these links, then the manifesto, then the Codex ledger is
[paper.md](../edition.md).
Descriptions distinguish what was accessible from what a link can establish.
Benchmarks were inspected as published records and methods, without an
independent rerun.

## 1. Code-golf benchmark

**Article destination:** [bjin’s go/codegolf leaderboard](https://bjin.github.io/go-codegolf-benchmark/#leaderboard).

**What it contains.** A benchmark derived from an older programming contest:
32 problems across eight languages, with models operating under a fixed
30-minute budget for each problem/language cell. Published methods specify
visible tests, tools, runtime versions, byte scoring, human reference records,
and a separate, more generously resourced oracle.

**Connection.** This supplies an intelligible operational comparison for
small-program improvement. It also shows why the comparison’s terms matter.
The historical human competition and a timed model run are different
experimental arrangements. Correctness on the supplied tests, source length,
and production maintainability are distinct properties.

**Assessment.** Useful evidence for a defined competition. The site itself
limits what its score says about intelligence. A particular headline comparison
still needs exact run identifiers, resource accounting, and the relevant
language subset.

**Initial access:** methodology read; dynamic scores were not independently reproduced.

**HTC follow-up, 30 November 2026:** the [code-golf collector](htc_codegolf_collector.md)
independently recalculates the pinned 96-cell comparison and examines one
winning program's method and boundary. This supplies arithmetic and modeled
algorithm checks; the original benchmark runtime remains unexecuted here.

## 2. Compiler course

**Destination:** [10-411: Compilers for Machine Learning](https://10-411.com/).

**What it contains.** A course and assignment sequence involving compiler
construction, intermediate representations, GPU execution, optimization,
and formal verification.

**Connection.** It identifies a task setting for the reported assignment
comparison. The public curriculum is useful context, but the course page
does not itself document that experiment’s prompts, submissions, hidden
tests, or comparison procedure.

**Assessment.** A valid task reference. The particular result remains
the writer’s reported experiment until its evaluation record is available.

**Access:** public curriculum read; the experiment was not replayed.

## 3. Kernel optimization work

**Destination:** [tinygrad pull request 19665](https://github.com/tinygrad/tinygrad/pull/19665).

**What it contains.** A merged change series covering RDNA3/RDNA4 kernels,
quantized matrix operations, attention, and related work. Commit summaries
report checks and speed measurements on specified GPUs. Later commits also
record corrected bugs and regressions.

**Connection.** This is a more inspectable artifact than a bare performance
claim: it gives a reader code changes, named devices, and a history of repair.
It makes the claim of useful engineering assistance concrete.

**Assessment.** Strong material for a focused replication. The reported
measurements still need their hardware, shapes, precision rules, baselines,
and search costs. The development record also demonstrates that successful
optimization includes detecting and repairing errors.

**Access:** merge record and commit summaries inspected; GPU results were
not rerun.

## 4. Public chat service

**Destination:** [freegpt.party](https://freegpt.party/).

**What it contains.** A tinygrad-branded chat application. The text reader
exposed very little of its dynamic interface.

**Connection.** An operational endpoint for the server-development example.
A functioning service can be relevant evidence of delivery while leaving
the process and comparative performance largely invisible.

**Assessment.** The endpoint supplies no complete record of human instructions,
agent coordination, benchmark selection, cost, or failed attempts. Those
would be needed to assess the stronger comparison.

**Access:** landing endpoint identified; dynamic operation and performance
were not tested.

## 5. Pokémon evaluation

**Destination:** [PokéBench’s linked category](https://pokebench.tv/?category=rvb).

**What it contains.** A game-playing evaluation interface with progress
rankings. Its published description says scores are taken from game memory,
and points to public rules, a harness, and turn logs.

**Connection.** The example concerns persistence and action across a sequence,
rather than a single generated answer. Those are relevant capabilities
that a short-program comparison does not measure.

**Assessment.** The appropriate evidence is a run under specified rules:
observations, controls, resets, tools, intervention, and resources. A result
in that environment does not by itself measure every kind of judgment.

**Access:** interface description and links to methods inspected; run logs
were not exhaustively audited.

## 6. Compression contest

**Article destination:** [original Hutter Prize address](http://prize.hutter1.net/).

**Accessible organizer page:** [Hutter’s alternate prize site](https://www.hutter1.net/prize/).

**What it contains.** A lossless text-compression task with exact reconstruction
and resource constraints. Its accounting includes the compressor and the
self-extracting archive, rather than treating a short output as a free-standing
achievement.

**Connection.** This gives the compression claim a concrete technical setting.

**Assessment.** The rules establish a reproducible comparison. Moving from
that task to a general account of understanding requires an additional
argument about the information and uses that matter. The contest does not
itself supply a moral or political ranking.

**Access:** the linked host timed out in the reader; the organizer’s alternate
page was read.

## 7. First optimization post

**Destination:** [LH’s X post](https://x.com/LH/status/2124247270824812710).

**What was accessible.** The exact destination was recovered from the article.
X returned HTTP 403. Searches for the exact post identifier did not recover
a reliable text.

**Connection.** Its placement presents it as support for software optimization
headroom. That is a statement about the article’s use of the link, rather
than an independently checked description of the post.

**Assessment.** No quantitative speedup or technical result is adopted from it
in this draft. A later pass needs the post, its context, and any underlying
measurement.

**Access:** blocked; contents unverified.

## 8. Second optimization post

**Destination:** [spicey_lemonade’s X post](https://x.com/spicey_lemonade/status/2126853222648406305).

**What was accessible.** The destination is known; its text could not be
retrieved. X returned HTTP 403.

**Connection.** It contributes to the possibility of large gains from existing
hardware. Its precise evidential contribution remains unsettled.

**Assessment.** The draft makes no claim about its actual example. Possibility,
demonstrated speedup, generality, and a sustained improvement loop would
each need to be distinguished.

**Access:** blocked; contents unverified.

## 9. Cyberbullying meme

**Destination:** [Reddit’s “Best tweet of the decade” thread](https://www.reddit.com/r/tylerthecreator/comments/e5c33q/best_tweet_of_the_decade/).

**What it contains.** A thread around the familiar Tyler, the Creator meme
that treats leaving a screen as an answer to online abuse. The thread and
its comments identify and reproduce the joke; this review does not repeat
its offensive wording.

**Connection.** The reference lightens the cyber-risk discussion by invoking
a familiar act of withdrawal.

**Assessment.** A joke about an individual’s response to online speech supplies
no account of dependence on digital infrastructure. Whether an interruption
can be escaped by switching off a device depends on the activity and its
connections to other people and material services.

**Access:** thread and identifying comment text read; the original tweet’s
provenance was not independently authenticated.

## 10. Vitalik Buterin’s institutional argument

**Destination:** [“Contra Scott on SURA”](https://vitalik.eth.limo/general/2026/11/28/contra_scott_on_sura.html).

**What it contains.** Buterin challenges the strategy of a favored coalition
racing toward overwhelming AI capability in order to secure the opportunity
to make it safe. He relates that strategy to a contraction of moral concern
and argues from a wider coalition perspective. The essay states uncertainty
about the future explicitly.

**Connection.** It supplies a political and institutional argument, rather
than a capability measurement. It also makes the blog’s account of its
preferred alternatives richer than a simple rejection of institutions.

**Assessment.** This is a central reference. A fair criticism should credit
its presence and ask which arrangements would make the proposed moral
symmetry effective.

**Access:** argument and structure read. Incidental current-event claims
within Buterin’s essay were not independently investigated for this review.

## 11. Archived singularity essay

**Destination:** [Eliezer Yudkowsky, “Staring into the Singularity,” version 1.2.5](https://web.archive.org/web/20070613184827/http://yudkowsky.net/singularity.html).

**What it contains.** A historical argument for recursively accelerated
intelligence and a future difficult for present minds to represent.
The page dates its creation to 1996 and update to 2001; the cited capture
is from 2007.

**Connection.** This is an intellectual and autobiographical antecedent.
It helps explain the interpretive frame through which later capabilities
become meaningful.

**Assessment.** The capture does not establish the exact version encountered
earlier in life. Its old forecasts should be read historically. The Campbell
anecdote is a rejection letter reported by Vernor Vinge and reproduced by
Yudkowsky, rather than a letter supplied directly by the linked page.
This historical text also does not establish Yudkowsky’s current views.

**Access:** archived text read.

## 12. Kimi technical report

**Destination:** [Kimi Team, “Kimi K3: Open Frontier Intelligence”](https://arxiv.org/abs/2607.24653).

**What it contains.** The report’s abstract describes a mixture-of-experts
model, attention and training changes, reinforcement learning, system design,
evaluations, and a release of K3 weights. The inspected arXiv record identifies
version 2, revised August 7, 2026.

**Connection.** It supports a technically informed account of the model family
and the possibility of working with available weights.

**Assessment.** The paper names K3; the running model named in the essay is
K3.1. This link is therefore not an exact-version technical record on its own.
An architecture description also has a different evidential role from a
guarantee of behavior in every deployment.

**Access:** abstract, bibliographic record, and version history inspected;
training claims and full evaluations were not independently replicated.

## 13. Kimi product site

**Destination:** [Kimi’s official site](https://www.kimi.ai/).

**What it contains.** An official product entry point. The reader exposed
the page title but no substantial body text.

**Connection.** Identifies one of the organizations and products associated
with the preference for accessible models.

**Assessment.** A product homepage alone does not establish a particular
weights release, license, or reproducible local installation. Those rights
and artifacts should be checked for the actual model version.

**Access:** limited landing-page visibility.

## 14. Z.ai product site

**Destination:** [Z.ai](https://z.ai/), redirecting to [its chat application](https://chat.z.ai/).

**What it contains.** A dynamic application entry point associated with GLM.
The text reader returned little usable content.

**Connection.** Another institutional reference in the openness argument.

**Assessment.** App access, downloadable weights, and permission to modify
or redistribute a model are different forms of access. The landing page
does not settle all of them.

**Access:** redirect and page identity observed; model-specific release terms
were not audited.

## 15. Thinking Machines Lab

**Destination:** [Thinking Machines Lab](https://thinkingmachines.ai/).

**What it contains.** A company statement emphasizing collaboration,
customization, infrastructure, research sharing, and the choice of meaningful
objectives. It includes a commitment to publishing technical material.

**Connection.** It supplies an example of an institutional aspiration toward
broader participation in AI.

**Assessment.** The site’s attention to choosing objectives is itself relevant
to this review’s concern about metrics. A statement of aims remains a
different source from a license or a tested distribution of a particular
system.

**Access:** company statement read; specific model-release terms not audited.

## 16. DeepSeek

**Destination:** [DeepSeek’s English homepage](https://www.deepseek.com/en/).

**What it contains.** Product, download, API, and research entry points.

**Connection.** Part of the case for having more than one center of model
development and distribution.

**Assessment.** The homepage is a useful route to the relevant artifacts.
Claims about practical independence still require the selected weights,
software, license, hardware requirements, and maintenance path.

**Access:** public homepage read; individual releases not downloaded or tested.

## 17. Liang Wenfeng biography

**Destination:** [Wikipedia’s Liang Wenfeng biography](https://en.wikipedia.org/wiki/Liang_Wenfeng).

**What it contains.** Secondary biographical background on DeepSeek’s founder.

**Connection.** Gives the institutional preference a human figure and an
historical narrative of contribution.

**Assessment.** A biography can establish context. It cannot by itself warrant
a forecast about an organization’s future public role or the durability of
the freedoms its releases enable.

**Access:** biography inspected; this draft relies only on its basic identifying
role, not its financial estimates or every biographical detail.

## Embedded visual references

### V1. Model-loss and capability forecast

**Asset:** [base_model_log_perplexity.jpg](https://geohot.github.io/blog/assets/images/base_model_log_perplexity.jpg).

**Observed.** The graphic combines a series labeled as measured historical
progress with future scenarios. It associates loss levels with increasingly
extraordinary abilities, extending to cryptographic secrets, inaccessible
events, and individual quantum outcomes. An OpenAI logo appears on it.

**Connection.** It pictures a continuous route from an observed technical
quantity toward very general power.

**Assessment.** The image supplies no dataset, evaluation protocol, tokenization,
provenance, or derivation connecting its loss values to those abilities.
The logo does not authenticate its origin. It should be treated as an
illustration of a speculative narrative unless its source and methods are
established. This review does not identify it as an official research result
or determine who made it.

**Access:** image visually inspected. No source data were recovered.

### V2. Single-scale intelligence diagram

**Asset:** [intelligence2.png](https://geohot.github.io/blog/assets/images/intelligence2.png).

**Observed.** An accelerating AI curve crosses horizontal labels for animals
and humans. The diagram bears a Wait But Why attribution.

**Connection.** It makes a sudden change of relative position easy to imagine.

**Assessment.** The vertical scale has no operational units or common test.
The illustration assumes the commensurability that the argument needs
to examine. It can express a possibility and a feeling without measuring
either a trajectory or the full set of abilities it places on the scale.

**Access:** image visually inspected; attribution transcribed from the asset,
not independently traced to its first publication.

## Site links outside the article’s argument

These six HTML anchors are accounted for as navigation or author identification.
Their placement does not make them technical evidence for the essay.

| Destination | Function |
| --- | --- |
| [Blog homepage](https://geohot.github.io/blog/) | Site title and navigation |
| [About page](https://geohot.github.io/blog/about/) | Author/site context |
| [This article’s permalink](https://geohot.github.io/blog/jekyll/update/2026/11/30/ai-is-smarter-than-me.html) | Canonical/self link |
| [Public email link](mailto:geohot@gmail.com) | Contact destination; no message sent |
| [Author’s GitHub profile](https://github.com/geohot) | Author identification |
| [Author’s X profile](https://www.twitter.com/realgeorgehotz) | Author identification |

## What the reference structure establishes

The first group offers tasks and engineering artifacts that can support
bounded comparisons. The compression link offers a formalized task and
an argument about a broader research program. The social references and
images help carry the transition toward possibility, risk, and political
judgment. The archived essay supplies a genealogy; the paper and company
links supply technical and institutional context.

Each source type has its own force. A demonstration, a benchmark method,
a commit history, a meme, an institutional argument, a historical essay,
a technical report, and a company homepage cannot be substituted for one
another without changing the claim.

The most consequential unresolved items are the two X posts, the first
graphic’s provenance and methods, the exact assignment-evaluation record,
the server-development comparison, and the model-specific rights and
resources needed for durable local operation.

## Capture note

Source HTML SHA-256: f5defc13527acd8c4384eb03f7cb8ba0c4c634ed4d014515ee38a8add6060007.

The source HTML and extraction inventory are retained in the current Codex
worktree’s ignored research scratch directory. This document records the
extracted destinations and critical assessments without reproducing the
article in full. Live sites may change after this observation.

## HTC continuation — 30 November 2026

The [HTC collector](../../200_recursive_improvement_and_forecasts/sources/htc_singularity_collector.md) follows the Yudkowsky
reference in entry 11. It preserves the supplied questions, checks the captured
version, and distinguishes verified corrections from conditional arguments and
open requests for evidence. The [rubric](../../220_circulation_and_shared_warrant/sources/htc_rubric.md) governs this continuation.

## Scope and receipts follow-up — 30 November 2026

The [new collector](htc_scope_and_receipts.md) checks the assignment
reference and distinguishes it from the unlocated original comparison.
Its Shannon, Internet history, monetary history, and digital-capital
references were introduced by the supplied discussion. They are a
separate research layer, not additions to Hotz's 17 body hyperlinks.

## Urban graph and survey follow-up — 30 November 2026

The [Urban collector](../../200_recursive_improvement_and_forecasts/sources/htc_urban_collector.md) identifies the publisher's
matching graph and checks the survey manuscript and historical worm accounts.
It distinguishes the unverified exact social post from corroborated identity,
and the surveyed occupational target from a broader AGI definition. Its
additional sources are a research layer beyond Hotz's own link inventory.

## Circulation and Barzun follow-up — 30 November 2026

The [new collector](../../220_circulation_and_shared_warrant/sources/htc_circulation_and_purpose.md) records a dated Techmeme
item and an attributed reaction, while leaving the unidentified trend open.
It distinguishes a 1999 Barzun interview from its first excerpt publication
in 2019. These are additional research sources, not new body links in Hotz's
original article. The support map counts publication lineage separately
from experimental replication.
