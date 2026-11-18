# State of documentation: detail, clarity, and accessible delivery

Later census: [029_state_of_documentaion.md](029_state_of_documentaion.md) (2026-11-16). This file stays the 2026-11-02 record. Its file counts omit strands the entry page already linked.

Review date: 2026-11-02, America/New_York. AuthorityEffect: None.
The filename retains the requested `state_of_documentaion` spelling.
Source baseline: `ec9130572e5887b0fad9cb716aab31b76c512b8d`, with existing
uncommitted changes included. This is a current-working-tree editorial review,
not a clean-commit release or an assessment of learner outcomes.

The branch advanced to `1add6752b1e9d40f2912f40691fbe184e4495e87` during final
validation through a separate library-catalog addition. The documentation
counts below remain the explicitly dated review census, not a claim that every
external repository or later working-tree change was revalidated.

## Current assessment

**Prose readiness: C-. Laboratory completeness: D. Recording-script readiness:
C-. Delivered multimodal readiness: D.** These are separate judgments from the
repository code-quality grade. The material contains useful architecture,
careful distinctions between proposals and authority, and several good finite
examples. A newcomer still encounters broken routes, unimplemented exercises,
contradictory answer keys, and scripts that promise demonstrations absent from
their notebooks.

The next improvement should be one complete, trustworthy learner journey for
each retained strand. Additional detail should explain inputs, intermediate
states, decisions, failures and assumptions. Length and invariant-name lists
are poor substitutes for that explanation.

Two dedicated reviewers produced the
[prose assessment](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_ppo/architecture_review/review_2026_11_02/13_documentation_prose.md)
and [audio/video assessment](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_ppo/architecture_review/review_2026_11_02/14_documentation_media.md).
They inventoried the whole local estate, inspected all ten notebook sources
and all four storyboards, and deeply read selected lessons from every strand.
Long specifications were surveyed rather than semantically verified line by
line. Neither reviewer ran a learner trial or evaluated media playback.

Use the [documentation entry page](README.md) to choose a strand and the
[single architecture reading guide](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_ppo/architecture_review/19_review_toc_and_grade.md)
for code findings and the next ten engineering projects.

## What exists now

The pre-update census counted 164 physical files: 140 substantive assets and
24 `.gitkeep` placeholders. Its 116 Markdown files, ten notebooks, eight JPEGs,
five JSON files and one text file exclude this new state report and new entry
page. Those two additions bring the substantive count to 142, subject to other
concurrent workspace changes.

| Strand | Markdown before this update | Notebooks | What it explains | Most useful next addition |
| --- | ---: | ---: | --- | --- |
| [011 Woland](011_oewoland/README.md) | 41 | 2 | Retinue roles, execution, provider mediation, and evidence | One real bounded bout, with a candidate, independent check, refusal and replay |
| [012 Cognitive operations](012_oecogops/README.md) | 22 | 4 | Bureaus, declared traits, observations, memory and defensive evaluation | One lesson separating validated declarations from unmeasured behavioral effects |
| [013 Governance](013_oegov/README.md) | 17 | 4 | Councils, contracts and type boundaries | A working contract lesson with wrong-type and ambiguous-key counterexamples |
| [018 Operating system](018_oeos/README.md) | 17 | 0 | Requests, artifact storage, ownership and execution boundaries | A small content-addressed-storage tamper/recovery lab |
| [019 Operations](019_oeops/README.md) | 19 | 0 | Result routing, packaging, claim tracking and verification | An evidence-freshness example that distinguishes committed and working bytes |

No MP3, WAV, M4A, OGG, MP4, WebM, MOV, SRT or VTT file was found under this
documentation root. This says nothing about material hosted elsewhere. A
`videos/` directory is not evidence of a recording, and a storyboard is not
evidence of playback, captions or accessibility.

Eight notebooks contain an introduction and a single code cell whose preflight
prints a message, returns `True`, and is asserted. They are scaffolds. The two
more substantial cognitive notebooks each contain five code cells and use local
illustrative implementations. Preserve that model label until their comparison
with a named production implementation is demonstrated.

## Correct these content defects first

| Finding | Why it matters | Concrete update | Acceptance evidence |
| --- | --- | --- | --- |
| 907 missing local-link occurrences among 1,289 scanned occurrences, across 28 pages | Readers cannot reliably reach prerequisites, code or planning sources | Repair five primary routes first; regenerate the large component catalog; keep verified migration records | All primary-route file targets resolve; historical unresolved links are labeled separately |
| Eight initialization-only notebooks | A successful cell does not exercise the advertised lesson | Mark them scaffold; replace each with a worked case, prediction, meaningful check and negative control | A fresh process executes the named behavior; breaking that behavior makes the check fail |
| Boolean lesson uses `assert` as a runtime guard | Optimized Python removes the check | Use an explicit conditional and typed exception/refusal; explain the role of notebook assertions separately | `True` and `False` accepted; `1`, `0`, strings and null refused in normal and optimized execution |
| Array equality and hashing use incompatible policies | Equal values can survive twice in a set; mutable backing storage can change identity | Declare dtype/shape/value identity and normalize or freeze storage consistently | Equal pairs hash equally; mutation cannot alter identity; signed-zero and NaN policies are explicit |
| Trait and polygraph answer keys claim unmeasured effects | The assessment contradicts the main text's stated scope | Ask what is validated and what would require an experiment | Every answer preserves the exposition's assumptions and claim status |
| Generic storyboards mark absent falsifiers as tested | A recording would repeat unsupported claims | Write the exact demonstration and source binding for each scene, or label it planned | Every recorded check maps to an executed cell and retained result |
| Local toys print production-verification language | Clips can lose the qualification on the surrounding page | Label the local exercise in the result, narration and frame | A standalone clip remains clear about what ran and what did not |

The link count is a triage result, not 907 distinct missing pages. Of the missing
occurrences, 821 are in `019_oeops/_design_docs/omega_engine_components.md`.
The scan strips fences and checks decoded local inline-link file targets; it
does not validate anchors, reference links, remote pages or the truth of a
linked document. Source locations and reproductions are in the two reports.

The supplied legacy `the_symbol_game` root and local `004_oepfp` path no longer
exist. Do not recreate deleted curricula from these reviews. A relocation entry
should name the old path, current owner, verified destination, source revision,
last check and unresolved status where applicable. The curriculum manifest's
ownership declarations do not substitute for verifying the destination bytes.

## Three reading paths

| Reader | First experience | Detail to provide next | Completion task |
| --- | --- | --- | --- |
| Newcomer | Predict whether a small input is accepted, then inspect the observed result | Plain-language terms, one complete worked trace, one failure, short glossary | Explain a new input without copying the example |
| Implementation contributor | Follow a concrete request through the owning API and its test | Types, state transitions, persistence, errors, source locations and exact commands | Reproduce a refusal and identify the module that owns the decision |
| Researcher | Inspect the exact statement and its assumptions | Formal declaration, finite example, executable bridge and unresolved obligations | State precisely which stronger conclusion the evidence does not establish |

Use progressive disclosure: a short first explanation, a complete worked example,
then optional derivation and implementation detail. Keep a stable glossary for
terms such as candidate, admitted, executed, verified, receipt and authority.
Expand acronyms on first use. Do not silently use different meanings in the
audio, video and technical reference.

## A reusable lesson package

Each pilot should have one stable lesson ID and a small source record:
owner, intended audience, prerequisites, learning objective, claim status,
implementation path and digest, environment, last execution and derivative
versions. Planned, authored, executed, recorded, published and learner-evaluated
are different states. None should imply the next automatically.

| Component | Required content | Quality check |
| --- | --- | --- |
| Prose concept | Concrete opening problem, three observable objectives, worked trace, failed alternative, explanation, transfer question, answer key, source card | A newcomer can identify the input, result and reason before reading the abstract terminology |
| Notebook | Runtime preflight, chosen prediction, positive case, negative control, meaningful assertions, source binding or explicit toy label | Run from a fresh process; inspect output; perturb the behavior being taught |
| Spoken script | Self-contained explanation, pronounced terms, spoken equations where needed, pauses, descriptions of decisive changes | Listen without the screen and still answer the checkpoint |
| Storyboard | Time, learning purpose, exact visual asset, action, narration, caption text and evidence for each scene | Every screen event exists in the executable demonstration |
| Recording | Audible speech, legible examples, deliberate pacing and chapter boundaries | Play the final encoded file and check for missing/cut content |
| Accessible companions | Full transcript, reviewed timed captions, descriptive diagrams, selectable formulas, keyboard controls, downloadable prose/lab | Check captions against speech and test the actual player with keyboard and assistive technology |
| Publication record | Source/lab/script/diagram/caption/media versions and known stale derivatives | Changing the source flags downstream assets for review; timestamps alone do not establish consistency |
| Learning observation | Prediction, explanation and transfer responses from an invited pilot audience | Record errors and revise; do not report planned targets as measured gains |

The existing pedagogy guidance supplies useful four-directory conventions for
registered numbered lessons. It is not a reason to reshape every reference or
design folder. Keep concepts, laboratories, narration and media connected by
lesson identity; make any supplemental page's role explicit.

## Proposed seven-minute pilot: why text false is not a Boolean verdict

This lesson uses a real reproduced defect as motivation. The corrective example
below is illustrative; it does not mean the production reader has been fixed.

```python
def require_boolean(value):
    if type(value) is not bool:
        raise TypeError("Expected an actual boolean")
    return value
```

| Time | Prose and lab | Audio-only wording and activity | Video action |
| --- | --- | --- | --- |
| 0:00-0:45 | Show actual Boolean false and text containing the word false | "A saved trial contains the text false. Should this count as a success? Pause and choose." | Two labeled input cards; distinguish type using text as well as colour |
| 0:45-1:30 | Commit predictions for `False`, `"false"`, `0`, `True` | "What does the word mean, and what type did the program receive? These are separate questions." | Hide results until the prediction is recorded |
| 1:30-2:30 | Evaluate `bool("false")` and explain nonempty-string truthiness | "The conversion checks whether the string is empty. It does not interpret the word false." | One expression and its actual output |
| 2:30-3:30 | Inspect the pinned `Trial.from_dict` reader and its review evidence | "This demonstrates one conversion and one inspected reader. It is not a verdict about every engine path." | Source/version card and the relevant conversion |
| 3:30-4:30 | Run explicit validation on valid and malformed values | "Predict the result for the integer one. A strict reader refuses it even though one is truthy." | Show the exact refusal beside the unchanged input |
| 4:30-5:30 | Transfer the rule to a field named `enabled` | "Does naming a field enabled guarantee that its value is Boolean? Explain which check is missing." | Completion exercise with the condition initially omitted |
| 5:30-6:15 | Separate type validity from task success | "A correctly typed verdict still needs independent evidence that the task succeeded." | Two boxes: valid representation and independently checked result |
| 6:15-7:00 | Retrieve the explanation and preview evidence binding | "Explain why the text false became true, and where it should have been refused." | Checkpoint, transcript and next-lesson links |

Use the exact observed implementation state at recording time. If it has been
repaired, show the old defect as a dated regression fixture and the current
refusal separately. Never narrate a proposed correction as a shipped behavior.

## Proposed delivery sequence

These are proposed work packages, not promised completion dates. Dependencies
are explicit so media production does not get ahead of a working lesson.

| Order | Owner role | Deliverable | Depends on | Done when |
| --- | --- | --- | --- | --- |
| 1 | Documentation maintainer | Current entry routes and verified relocation register | Current file inventory | Five strand routes work; unavailable destinations are explicit |
| 2 | Subject editor plus implementation reviewer | Correct unsafe examples and contradictory answer keys | Source review | Normal/optimized guards, value identity and claim status agree |
| 3 | Governance lesson author | Complete Boolean-verdict pilot in prose and notebook | 2 | Positive, negative and transfer cases are executable and explained |
| 4 | Media producer plus accessibility reviewer | Pilot audio, video, transcript and captions | 3 | Final files play; captions and visual descriptions match the lesson |
| 5 | Operations maintainer | Working-tree versus committed-receipt lesson | 2 | A changed relevant source file produces the appropriately scoped result |
| 6 | OEOS maintainer | CAS write/read/tamper lesson | 2 | Known bytes round-trip and tampering refuses in the declared implementation |
| 7 | Woland maintainer | One complete bounded bout | 2 | Concrete candidate, checker, refusal and replay trace are shown without provider spending |
| 8 | Cognitive-operations editor | Declaration-versus-behavior lesson | 2 | Trait validation is demonstrated; psychological effects remain unmeasured unless actually studied |
| 9 | Curriculum maintainer | Replace remaining stubs and refresh generated catalogs | 3, 5, 6, 7, 8 | Each retained lesson has a substantive example and current source/status card |
| 10 | Learning researcher/editor | Small invited comprehension pilot and revision log | 4 and at least one other complete lesson | Record prediction, explanation, transfer failures and resulting revisions |

Start with one pilot per strand before scaling to all lessons. Recording every
current page would multiply existing ambiguities. Every subsequent episode
should have a distinct concrete problem and source-bound result.

## Validation and remaining work

The separate [education runtime review](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_ppo/architecture_review/review_2026_11_02/12_education_runtime.md)
shows why a green documentation tool cannot stand in for a learning assessment.
Its current parity scan reports ten passing pairs even though eight companion
notebooks are scaffolds. The selected tests still expect at least 260 pairs,
producing two failures and seven passes. Changing that number alone would not
define complete coverage of the relocated curriculum.

Repair three verifier boundaries before using their labels as publication
evidence: check a media-completion claim even when its videos directory is
absent; turn malformed notebook cells into structured findings; and eliminate
the historical audit helper's shortcut that treats a `system_integration`
pathname as proof of execution. That helper accepted a never-executed
`assert 1 == 2`. It belongs to a historical fixture suite; no current production
publication bypass is inferred. Bind execution claims to actual source-bound
runner results rather than a path, AST assertion, or stored status word.

The reviewers' inventories and focused counterexamples ran on Python 3.13.11;
the array example used NumPy 2.5.3. Their exact scope and commands are in the
linked reports. These checks are not the repository's Python 3.12 gate. No full
notebook execution, media generation, playback, external publication, learner
study, Cargo build or Lean build was performed.

This update adds the documentation entry page and this detailed improvement
plan. It does not claim that the 907 missing-link occurrences, notebook stubs,
unsafe teaching examples or answer keys have all been repaired. Those remain
explicit work items with acceptance criteria above. The architecture review
records the implementation defects that the proposed lessons must describe
truthfully until their code is repaired.
