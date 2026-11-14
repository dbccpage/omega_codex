# A language for saying only what you have

> After this page you can picture a card game where you may only use words already on the table, and where adding a new card means saying what it costs. You will see what a small formal language called "Admit" lets you say, and what it refuses.

## The toy

Take a pack of index cards, a pen and a small bag. Some cards carry a number (0, 1, 2) and sit on the table: those are the things you have. A few cards carry a pair, like "0 and 1", meaning "0 is told apart from 1". The bag holds scraps of paper with words on them that you have only heard of. The game rule: you may only say a sentence if every word in it is on a card on the table. To put a new card on the table you must say what it costs. The cards have a heads side as paper does; the mathematics has no such thing, so ignore the back of the card.

## Play with it

1. Start with an empty table. Say: "Zero and one are told apart." You cannot. Nothing is on the table yet.
2. Put a card "0" on the table, then a card "1". Now say it again. Still not allowed: two cards sitting there are not yet a "told apart" card.
3. Write a pair card "0 and 1" and place it, which is allowed because both numbers are on the table. Now the sentence "0 and 1 are told apart" can be said.
4. Try the pair "1 and 1". The table refuses it. A card cannot be told apart from itself.
5. Try to say "1 and 0 are told apart". Only the pair "0 and 1" was placed, so the reverse is not on the table. It is not given for free.
6. Pick a scrap from the bag, for example a word for a bigger theory, and write a label card for it with three lines: its name, the words you must take on trust, and its price. Slide it next to the table, not onto it. Does the table now allow more sentences? No. A label beside the table does not change what can be said on it.

## What you just noticed

A thing is **admitted** only when it is on the table. A sentence is **typed** (allowed) only if every part of it is admitted. A pair card is called a **cut** in Admit, and a cut can never join a thing to itself. The sentence "0 and 1 are told apart" is the **apart** judgment, and in Admit it says exactly the same as "the cut 0 to 1 is on the table". Your label card is an **import record**: a note that names what you took on trust, its price, and whether you have shown it changes nothing else.

Showing a word (**supply**) does not put it on the table. And a **token**, the written word itself, is never a thing on the table. It can be shown, but it is never typed as a datum.

## What the project actually establishes

Folder 7 is one file, written in this repository. It describes a Lean fragment and lists theorem names. I looked for the Lean modules it names (`AdmitCore`, `AdmitReflect`, `AdmitInterpret`, `AdmitImport`) and found no such `.lean` file in this repository. So the statements below are the specification as written, not checked here.

| Plain statement | Status | Where it lives |
| --- | --- | --- |
| The language has data, forms (a name and an arity) and cuts. Supply returns the same regime; admitting a cut needs both ends admitted and distinct. | ARGUED (specified in the SPEC; the Lean modules are not in this repository) | [SPEC.md](../../7_genesis_language/SPEC.md) |
| In `Regime.empty`, admit data 0, admit data 1, then admit cut 0 1 gives a regime where `apart 0 1` holds; in the empty regime it does not (`empty_not_apart`). | NOT YET IN THE REPOSITORY (named Lean theorems `reaches_example`, `example_apart`, `empty_not_apart`) | [SPEC.md](../../7_genesis_language/SPEC.md) |
| Writing an import record does not change which judgments hold (`write_import_iff`, `import_is_not_a_core_derivation`). | NOT YET IN THE REPOSITORY (named in the SPEC) | [SPEC.md](../../7_genesis_language/SPEC.md) |
| The named imports (`snImport`, `mssnImport`, `rulesImport`) each have conservativity left open. | OWED | [SPEC.md](../../7_genesis_language/SPEC.md) |
| The core allows arity 0 and repeated admission of data, and `impose` has no step rule, unlike Omega's positive-arity model. | ADMITTED (stated as extra clauses by the SPEC and by the route plan) | [SPEC.md](../../7_genesis_language/SPEC.md), [route plan](../../../dag/derivations/06_wdp/route/2026-11-06-mark-to-cosmos-plan.md) |

## What this does not say

- It does not derive later mathematics or physics from the core. The SPEC says so itself: a later theory can only be written as an import record naming axioms and cost.
- "Absorb" an import means only that the record was written. It does not mean the core derives those axioms, that they are true, or that nothing new becomes derivable.
- The reflection layer quotes expressions and shows quote and unquote are inverses. It does not build a truth predicate or a Goedel sentence.
- The cost-two floor of Genesis is not a theorem of Admit. It belongs to one declared response grammar in the first study.
- The three interpretations (a two-atom identity, finite one-dimensional data, small hereditarily finite terms) are each narrow. The SPEC proves conservativity only for the conjunction it states for the identity reading and calls the others open.
- A formal distinction (cuts) is not an operational spec or a performed witnessing. Nothing here was run on a real system.

## Try this next

Add a card type for forms: a name plus how many numbers it wants. Write one with arity 0, then try to use it with one argument and see the table refuse (the SPEC's example is a form `(0, 0)` and the application `form 0 [1]`). Then change the rules so a repeated card is refused and ask what else must change.

## Words used here

- **Datum**: a number-card that is on the table, admitted.
- **Token**: the written word before admission; never typed as data.
- **Form**: a card naming a kind of sentence and how many arguments it takes.
- **Cut**: a pair card joining two different data.
- **Apart**: the judgment that a cut is on the table.
- **Import record**: a note with a name, the axioms set aside, a cost name and a conservativity status.
- **Conservativity**: whether adding the import changes what the core could already say.

## Where this lives

- [SPEC.md](../../7_genesis_language/SPEC.md), folder 7, written in this repository.
- Foundations, folder 6, also written in this repository: [this_repo.md](../../6_genesis_foundations/this_repo.md), [genesis_19L57G1.md](../../6_genesis_foundations/genesis_19L57G1.md), [genesis_ongoing.md](../../6_genesis_foundations/genesis_ongoing.md). They sort claims into proved in Lean, computed, prose only and imported.
- The [Genesis ladder](12_the_genesis_ladder.md) page.
- The [education README](../../README.md) for the limits: folders 4 and 5 are a reference import; 6 and 7 are not.
- The [mark to Cosmos route plan](../../../dag/derivations/06_wdp/route/2026-11-06-mark-to-cosmos-plan.md), which calls folder 7 a comparison model.
