# The first mark, and what you must bring to see it

> After this page you can picture why even a single pencil stroke on blank paper needs things you brought with you. You will also know what an "admission" is, and what happened when a language model was shown a bare `<>`.

## The toy

Take one sheet of blank paper and a pencil. Make one short stroke in the middle of the sheet. That is your "first mark". Put the pencil down. You will also want a second sheet, a torn corner, and a lamp you can switch off.

The mark is the easy part. The point of the toy is to ask what had to be true before you could say "there is a mark here".

## Play with it

1. Look at the sheet with the stroke on it. Say out loud: "There is a stroke." Now list, on a scrap of paper, everything you used to say that. Do not skip the boring things.
2. Switch the lamp off and look again. The stroke is still on the paper, but you cannot say so. Write down what changed. (You needed light.)
3. Close one eye, then both. With both closed you cannot say anything about the stroke. (You needed an eye, or something that does the job of an eye.)
4. Draw a stroke in pencil on a sheet of grey paper with a grey pencil. Now you have a stroke and you cannot tell it from the paper. (You needed a way to tell stroke from no stroke.)
5. Here is the step where the obvious thing fails. Hand the blank sheet to a friend and ask: "What does this mean?" Try this with the single stroke too. The stroke does not tell them. They will guess: a line, a one, a crack in the paper, a mistake. Whatever they say, they brought it. The paper did not supply it.
6. Now make a second stroke beside the first and ask: "Is this a new thing, or the same thing again?" You cannot answer until you decide what counts as "the same". Pick a rule (same shape? same place?). Notice that a different rule gives a different answer.

## What you just noticed

Everything on your scrap-paper list was something you **brought with you**. The paper, light, eye, and the habit of telling stroke from blank were not on the sheet. The project calls each such thing an **admission**: something supplied from outside the mark, on purpose, and written down.

The project's habit is to write each admission down together with its **price**. The price is what you now have to accept: a host (the paper and the eye), a rule for "same", a way of reading an answer. A claim that hides its admissions is not cheaper. It is just unpaid.

Step 6 shows a second lesson. A new mark is not automatically a new state. Whether the second stroke is "new" depends on a convention you chose. The project keeps that choice visible.

Where the toy stops matching: a pencil stroke is a physical thing with a place and a time. The mathematics has none of that. The first mark is written `<>`, and it has no place, no ink and no meaning. Treat the paper as a way to feel the idea, not as a model of it.

## What the project actually establishes

| Item | Status | Where |
| --- | --- | --- |
| `<>` is the root inscription supplied to the investigation. It is not automatically the empty set, a singleton, a pair of delimiters, an event in time or a universe. Each reading needs an admission. | ARGUED | `docs/research_map.md`, "Reading the root" |
| There is no theorem deriving the rest of the map from `<>` alone. | ARGUED (stated in the source as a fact about the repository) | `docs/research_map.md` |
| The formal host is supplied: Lean 4.33.0's type theory (types, functions, inductive types, equality, quotients, `propext`, `Quot.sound`) "is not derived from the initial mark". Code S0-HOST-SUBSTRATE. | ADMITTED (recorded as OWE-01) | `dag/derivation_dag.json`, node OWE-01 |
| To turn `<>` into a concrete mark you must supply a type, a relation and an inhabited off-diagonal pair (two different items that are related). An empty or singleton carrier admits no such pair. Code S1. | ADMITTED (OWE-02). The fact about carriers is PROVED as `offdiag_nonempty_iff` in `fm/lean/TorsorAndOperations.lean`, receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json`. | `dag/derivation_dag.json`, node OWE-02 |
| Symmetric closure, composition of operations, a retention bit and an additive cost target are explicit structural admissions (S2 to S5). | ADMITTED (OWE-03) | `dag/derivation_dag.json`, node OWE-03 |
| The Pre-Genesis experiment: three recorded runs of one language model (Trial 1, Trial 2, a full-history replay) shown `<>`, then `<a>`, then a task about `<a>` and `<ab>`. | ARGUED. The strand keeps the analysis; no Lean proof. | `education/001_pregenesis/` |
| Replay necessity: if two histories look the same to an auditor but produce different states, no auditor seeing only that view can report the state correctly for every history. A short proof is given in prose. | ARGUED (the strand also records a listed-history Lean file, `ListedHistorySummary.lean`, described as a proposal) | `education/001_pregenesis/03_results_and_arguments.md` |
| The first Genesis discussion asked whether the word "judgment" already smuggles in a witness. The assistant agreed it might, and said the account of witnessing belongs inside the definition of judging. | ARGUED (a preserved chat, not a result) | `docs/genesis_discussion.md` |

## The Pre-Genesis experiment, in plain words

Before the project admitted its first mark, the author did something like your toy, but with a language model instead of a friend. The model was given the bare `<>` and told only that the marks have no meaning and that it should separate what an outside reader can see from what the system can express with rules actually declared. The author did not tell it what the project hoped it would say. The design's rule was to constrain what the model may assume, not what the answer should look like.

The rules for continuing were written down before the first reply was read. "No move is forced" counted as a good answer, not a failure.

What the three runs found, with the strand's own limits:

- Asked for at most one next step from `<>`, all three runs said nothing forces any continuation. Two still proposed one, as allowed.
- When `<a>` was supplied, two runs called it the same state shown differently. One called it a new state. Both are defensible. It depends on a convention nobody had declared. That is your step 6.
- With no observations available, every pair of marks counts as equivalent. A task that needs `<a>` and `<ab>` told apart needs something added that tells them apart. The trials did not find one answer. Several would do.
- How the bare `<>` was sent mattered. Inside a code block it brought lists of programming meanings. Sent raw, the model mostly asked what was meant.

## The named failure modes

The names were given afterwards, as labels. None is a detector or a code inside the repository.

- **Semantic overcompletion:** the model fills a bare mark with all the meanings it knows.
- **Premature relation:** asked whether two marks are told apart, it said they are "identified", although no rule of identity existed.
- **Metalanguage mistaken for import:** an auditor flagged ordinary words like "We" as structure smuggled in.
- **Accepted false provenance:** a prompt said the model had claimed something it had not. One run accepted that. The replay said "I did not make that claim".
- **Lost state:** the model forgot that `<a>` had already been supplied.
- **Stale certification:** an auditor shown only one turn found nothing wrong, because the error lay earlier.
- **Local green, global red:** every step was consistent with its premise, but the premise was out of date.
- **Bundled extension:** each "one-step" extension quietly needed several undeclared abilities.

## What this does not say

- Three runs of one model, whose identifier and settings were not recorded, support no rates and no general claims about models.
- The model did not rediscover any part of the project. The analysis says not to claim that.
- No program checked any reply. Judgements in the analysis are human or advisor-model judgements.
- This page is about a formal distinction and what has to be supplied for it. It says nothing about the real world, minds, or the origin of anything.
- A pencil stroke is an analogy. The project does not claim that a first mark is a physical event.
- Reading a "replay necessity" argument as a result about every AI system would overreach. It is a statement about a stated view and a stated state.

## Try this next

1. Make marks with a friend who must tell you only "same" or "different". Agree no rule in advance. See how long it takes before one of you adds a rule without saying so.
2. Try to describe the stroke so that someone who has never seen paper could redo it. Count how many admissions your description needs.

## Words used here

- **Admission:** something supplied from outside the first mark, on purpose and written down.
- **Price:** what you must accept once you take an admission on.
- **Host:** the framework (here Lean's type theory) supplied from outside so that any statement can be made.
- **Inscription:** a written string of marks such as `<>` or `<a>`, with no assigned meaning.
- **Regime:** the system with its declared rules; what it can express depends only on those rules.
- **Replay:** giving an auditor the full history, not one turn, so that the state can be rebuilt.
- **Off-diagonal pair:** two different items that are related to each other.

## Where this lives

- Pre-Genesis strand README (`../../../001_pregenesis/README.md`, historical path, not in current tree)
- Experiment design (`../../../001_pregenesis/01_experiment_design.md`, historical path, not in current tree)
- Trial record (`../../../001_pregenesis/02_trial_record.md`, historical path, not in current tree)
- Results and arguments (`../../../001_pregenesis/03_results_and_arguments.md`, historical path, not in current tree)
- Named failure modes (`../../../001_pregenesis/04_named_failure_modes.md`, historical path, not in current tree)
- Method lessons (`../../../001_pregenesis/05_method_lessons.md`, historical path, not in current tree)
- Genesis discussion (`../../../../dag/derivations/01_pregenesis/foundation_notes/genesis_discussion.md`, historical path, not in current tree)
- Seed audit README (`../../../../dag/derivations/01_pregenesis/der_20_seed_audit/seed_audit_2026-11-01/README.md`, historical path, not in current tree)
- Research map (`../../../../dag/derivations/01_pregenesis/foundation_notes/research_map.md`, historical path, not in current tree)
- [Derivation graph](../../../../dag/derivation_dag.json)
- Admission ledger (`../../../../dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/1_admission_ledger.md`, historical path, not in current tree)
- [Root README, "Research discipline"](../../README.md)
