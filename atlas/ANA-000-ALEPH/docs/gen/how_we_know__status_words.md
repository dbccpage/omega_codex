# The six status words

> After this page you will know how sure the project is about any sentence in this wiki,
> just by looking at the word printed next to it.

## The toy

Take six sticky notes and write one word on each: PROVED, COUNTERMODEL, ADMITTED, OWED,
ARGUED, NOT YET IN THE REPOSITORY. You are going to sort everyday sentences under them.

## Play with it

1. Write "7 x 8 = 56" on a card. You can check it with pebbles, and so can anyone else.
   Put it under PROVED.
2. Write "every odd number is prime". Find one odd number that is not prime (9 will do).
   That single example sinks the sentence. Put the example, not the sentence, under
   COUNTERMODEL.
3. Write "we will measure in centimetres". Nobody proved that. You chose it, and the price
   is that inch rulers are now useless to you. Put it under ADMITTED and write the price
   on the card.
4. Write "I still have to return the library book". It is not done, but it is written
   down so it cannot be quietly forgotten. Put it under OWED.
5. Write "the bus is usually late on Fridays, so leave early". A sensible argument, not a
   checked fact. Put it under ARGUED.
6. Write "the recipe is in grandma's notebook, not yet copied into ours". It exists, and
   you know where, but it is not on your shelf. Put it under NOT YET IN THE REPOSITORY.
7. Now try to move the bus card under PROVED. You cannot do it honestly. That small
   refusal is the habit this whole project is built on.

## What you just noticed

Sentences are not all the same kind of thing. Some were **checked**. Some were sunk by
**one example**. Some were **chosen**. Some are **debts**. Mixing the piles is how people
fool themselves, so every page of this wiki prints the pile next to the sentence.

## What the words mean here

| Word | Plain meaning | What to look for next to it |
|---|---|---|
| PROVED | A strict proof-checking program (Lean 4) accepted the written statement. | A theorem name and a file under `lean4/`. *(historical path, retired/not in current tree)* |
| COUNTERMODEL | A small, fully written example shows that something does not follow. | The name of the example and its file. |
| ADMITTED | An assumption taken on purpose. | Its price: what you had to bring to get it. |
| OWED | An open obligation the project has written down. | Often an id such as `OWE-20` in the derivation graph. |
| ARGUED | Reasoned in prose. No machine checked it. | The document that makes the argument. |
| NOT YET IN THE REPOSITORY | Lives in the project Library or a neighbouring repository. | Where it lives and its date. |

The claim ledger (`../../../../atlas/atlas_claim_ledger.md`, historical path, not in current tree) uses the DAG buckets DERIVED, OWED and IMAGINED. An OWED node may record a supplied assumption or an open obligation. A DERIVED node may carry a conditional Lean theorem, finite Rust evidence, or a historical custody record. [Reading the map](how_we_know__reading_the_map.md) shows how to tell which evidence supports an entry.

## What this does not say

- PROVED does not mean "true about the world". It means the written statement follows
  from its written assumptions. If the assumptions do not fit your situation, the proof
  tells you nothing about your situation.
- A COUNTERMODEL does not say a thing is false everywhere. It says the thing is not
  guaranteed.
- ADMITTED is not a weakness to hide. The project treats an unlisted assumption as the
  real fault.
- None of the six words is a claim about physics, minds or experiments.

The project also keeps four kinds of statement apart, and so does this wiki:

| Kind | Everyday picture |
|---|---|
| Formal distinction | Two entries in a table are different entries. |
| Structural obstruction | The jigsaw cannot be finished, whoever tries. |
| Operational specification | The written rules of a game. |
| Performed witnessing | Somebody actually played the game and a record exists. |

A proof about the rules of a game is not a played game. Most results in this repository
are of the first two kinds.

One more rule. Whenever a page says "the minimum" or "at least", it must also say the
**task**, the **class of alternatives** it was compared with, and **how cost was counted**.
"The cheapest" means nothing until you say cheapest among what, for doing what, counted how.

## Try this next

Open any page in `toys` (historical path, retired/not in current tree) and cover the status column with your hand. Guess the
status of each row from the wording alone, then look. Sentences that sound certain are
sometimes ARGUED, and modest ones are sometimes PROVED.

## Words used here

- **Lean**: a programming language in which a proof is a program, and a checker accepts
  it only if every step is justified.
- **Theorem**: a statement the checker accepted.
- **Admission**: something assumed on purpose and written down with its price.
- **Receipt**: a small file recording exactly which source text and which theorems were
  checked, so a later change cannot pass unnoticed.

## Where this lives

- [AGENTS.md](../../../../AGENTS.md), the working rules that require these distinctions
- [README.md](../../README.md), section "Research discipline"
- [dag/README.md](../../../../dag/README.md), the derivation graph
