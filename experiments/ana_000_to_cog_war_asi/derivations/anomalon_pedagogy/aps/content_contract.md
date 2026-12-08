# APS authoring contract v1

`site/content.json` is the canonical content. `site/build.py` validates it and generates the browser payload plus two Markdown downloads. Edit the JSON, not generated `dist/content.js`, `dist/explanation.md` or `dist/mathematics.md`.

## Minimum editorial record

| Field | Required meaning |
|---|---|
| Audience | English-speaking curious adults without prior physics training; change this in the author brief if needed |
| Intended takeaway | One distinction the reader should be able to use |
| Prerequisites | Earlier beat IDs or explicitly declared everyday knowledge |
| Exact public text | The `threads[].body` values; count final links and numbering |
| Source references | Source ID, stable file/version/hash, and precise section/paragraph locator |
| Claim status | Definition, theorem, computed example, empirical finding, admitted assumption, interpretation, open claim or illustrative demo |
| Supplement reference | Matching beat ID in the generated math companion |
| Comprehension check | A prediction or transfer choice with an answer and informative feedback |

The prototype keeps the audience in the brief, the takeaway in each beat's `reveal`, prerequisites in `prerequisites`, references in `claims`/`source_documents`, and the matched supplement in `math`. A live version can add fields without changing these meanings. No approval flag constitutes a proof: it records the author's review decision.

## JSON shape

The supplied file is a complete working example. Top-level fields:

- `schema_version: 1`, stable `id`, `version`, and `status` (`illustrative`, `draft`, `approved`).
- `title`, `eyebrow`, `promise`, `boundary`: a truthful reader promise and scope.
- `source_documents[]`: unique `id`, `title`, `location`, `sha256`, `approved`. A source can be a local document in authoring; use an accessible reader-facing source URL or clear citation before release. Hash the exact approved source bytes, not a prose summary.
- `claims[]`: unique `id`, `statement`, `status`, `source_id`, `locator`, `approved`, `boundary`.
- `threads[]`: unique `id`, exact `body`, `claim_ids`, `target_beat`. One to five posts. `i/n ` numbering is part of the body. A landing URL belongs inside that body and its count.
- `beats[]`: unique `id`, `label`, `kicker`, `title`, `setup`, `type`, `reveal`, `explanation`, `math`, `boundary`, `claim_ids`, `prerequisites`, `next`. Ordering, references and next links must agree.

Supported interactions:

| Type | Additional fields | Behavior and limitation |
|---|---|---|
| `choice` | `options` containing unique `id`, `label`, `feedback`; `answer_id`; optional `visual` | A prediction or transfer question, with optional immediate reveal. Current `boxes` visual belongs only to the supplied arithmetic example. |
| `allocation` | Integer `total` in1..100, integer `initial` in0..total | Moves tokens between two compartments while preserving the total. Arithmetic only; do not relabel it a physics simulation. |
| `read` | None | A short explanation without a required interaction |

Plain text fields render as text, not HTML. Clickable source links use HTTPS; local draft citations may remain plain text. The `boxes` visual is the fixed (2,8)/(8,2) arithmetic fixture, not a generic renderer. No content-supplied executable code is evaluated. An additional simulation needs an explicitly implemented renderer, an approved source calculation, boundary conditions and fixture tests. Unsupported interaction types fail validation.

## Adaptation rules

Keep definitions distinct from metaphors. Put an essential assumption in the public explanation even if it reduces dramatic effect. A source that says “assuming” cannot become “therefore.” A source-reported proof cannot become a proof replayed by this project. Do not use the old corpus's numbering to map a new source without checking its current headings.

The first public route should contain3–5 beats. The schema permits deeper paths, but add them only when readers ask for depth. Do not turn S0–S10 into an enforced syllabus merely because the source has eleven conceptual steps. Reader-facing interaction is useful only when its consequence advances understanding.

## Review rubric

Score each item0 (missing),1 (needs revision),2 (ready). Scores organize review; they do not validate effectiveness. Any unsupported scientific claim, missing essential boundary, fabricated result, unapproved source or broken control blocks publication regardless of the total.

| Criterion | Evidence for2 |
|---|---|
| Promise | Threads and the destination describe the same concrete experience |
| First payoff | Reader can predict and see a meaningful result before a long explanation |
| Conceptual load | One main move, familiar objects, terms introduced when needed |
| Source agreement | Claim and math trace to the exact approved source passage |
| Interaction | Control has a named input, fixed assumptions and checked output |
| Qualification | The relevant limit appears beside the claim |
| Transfer | A new case distinguishes understanding from slogan repetition |
| Choice and accessibility | Skip/read/stop paths, keyboard control, readable mobile layout |
| Publication format | Actual finished post bodies meet the500-character ceiling |
| Honest evidence | Implemented, checked, assumed, proposed and unresolved remain distinct |

For the initial public release, run `build.py --publication`; it requires approved sources, claims and course status. This is a local content check, not a deployment tool. Human source review and scientific correctness cannot be automated by a character counter.

## Validation boundaries

Malformed JSON structures, duplicate IDs, invalid reference lists, unsupported claim
statuses, boolean numeric bounds, unsafe source URLs and invalid Unicode fail validation.
Publication requires course status, source/claim attestations, SHA-256 syntax and
reader-facing HTTPS source locations. These checks do not fetch sources, compare
external source bytes, establish truth, or supply the author's approval.

Normal builds always retain `noindex` and the draft banner, even for structurally
approved content. Only an explicit validated `--publication` build changes them;
that command still does not upload, host, post or contact anyone. Generated receipts
hash the canonical JSON payload and each output asset. Read-only `--check` writes
nothing. Use `--output` for an isolated validation build.
