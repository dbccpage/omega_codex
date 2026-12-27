# The Mirror

> After this page you can picture two different worlds that hand you exactly the same observations. You will see why no observer limited to those observations can always answer "which world is this?", and what one extra supplied observation does.

## The toy

Take a small hand mirror and one bead. Stand the mirror upright on a table and put the bead in front of it. Looking in, you see two beads: the real one and its reflection. Now picture a second setup that is built so the view is identical. This time there is no mirror, only a clear pane, and behind it sits a second real bead. From where you stand, you see two beads in both setups. If you do not have a mirror, use two sealed envelopes with the same printed front. In one envelope the two things you see are secretly one thing. In the other they are two things.

The toy has a limit. In a real room you could walk around, touch the glass, or move the bead. In the mathematics below you may not. You get one fixed table of answers and nothing else.

## Play with it

1. Set up the mirror and the one bead. Write down everything you can say from a fixed spot: "I see two beads. They are in two places. They look the same." Keep that list short and fixed.
2. Ask a friend to swap the two setups behind your back (mirror with one bead, or clear pane with two beads). Look again and try to say which setup you are looking at, using only your list. You cannot. The list is the same for both.
3. Try a clever rule: "If I see two beads, say it is two things." Test it on the mirror setup. It says two. It is wrong there, because there is one bead. Try the opposite rule: "say it is one thing." It is wrong on the pane setup. Both rules fail somewhere. This is the step where the obvious thing breaks.
4. Try every rule you can think of that depends only on your list. Since your list is the same in both setups, any rule gives the same answer in both setups. But the right answers differ. So no rule works for both.
5. Now allow one extra thing: a friend whispers one yes-or-no fact, such as "was a mirror used?" Add it to your list. Now the two setups give different lists, so a rule can tell them apart: say "one thing" when the whisper is yes, "two things" when no.
6. Try a useless whisper: one that is the same in both setups, such as "is it daytime?" Add it to the list. The two setups still give identical lists, so you still fail.
7. Count the whispers. There are four ways to assign a yes or no to the two setups: yes/yes, yes/no, no/yes, no/no. Two of them separate the setups. Two do not.

## What you just noticed

The two setups are different **worlds** in the sense that one bead is behind both views in one, and two beads in the other. They give the same **observation**: the fixed list you were allowed to use. A **decoder** is any rule that turns the observation into an answer. When two worlds give the same observation, a decoder must answer the same for both, so it cannot be right in both if the true answers differ. That is **non-identification**: the observation does not identify the world.

A whisper that separates the two worlds is an **extra observation**. It works exactly when it differs between the worlds. A whisper that is the same in both does nothing.

## What the project actually establishes

The project builds two small models, with the same two presentations in each. In one model both presentations point to a single referent (a "thing"). In the other they point to two. The accessible observation is a table of four same-or-different answers for the pairs of presentations, and the project proves it is the same table in both.

| Plain statement | Status | Name and file |
|---|---|---|
| In one model the two presentations share a referent. In the other they do not. | PROVED | `one_referent_assignment`, `two_referent_assignment`, `identity_answer_correct`, `fm/lean/MirrorNonIdentification.lean` |
| The two models give identical observations. | COUNTERMODEL | `same_accessible_relation`, `identical_observations`, `fm/lean/MirrorNonIdentification.lean` |
| The correct answers differ between the models. | PROVED | `different_identity_answers`, same file |
| No function of the observation alone answers correctly in both models. | PROVED | `mirror_non_identification`, same file |
| Presentation difference cannot be recovered from the shared-referent projection alone. | PROVED | `presentation_difference_does_not_descend`, same file |
| Swapping the two presentations does not change the question "do they share a referent?". | PROVED | `target_answer_has_no_preferred_presentation`, same file |
| If an interface can decode, it must give equal answers whenever it gives equal observations. | PROVED | `decoding_requires_fiber_constancy`, same file |
| With an extra observation (needs decidable equality on its values), decoding works exactly when the extra differs between the models. | PROVED | `extra_observation_completion`, `decodes_iff_fiber_constant`, same file |
| A constant extra observation fails. Supplying the target answer itself works, as an oracle. | PROVED | `constant_extra_fails`, `target_bit_extra_suffices`, same file |
| For the four yes/no extras, two separate the models. The finite enumeration agrees. | ARGUED | Rust enumeration (`../../../../code/rust/checks/checks_g10/mirror_models.rs`, historical path, not in current tree) |
| Decidable equality on observations, and the extra channel handed over as data, are taken on purpose. | ADMITTED | `dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md` |
| What permitted interaction could supply the extra observation, and what would count as "obtained internally". | OWED | stated as the next discussion in `dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md`; no OWE id read |

The source records 19 checked theorems in the Lean module. The core impossibility and non-descent results need no axioms. Five constructive completion proofs use Lean's standard `propext`.

## What this does not say

- The theorem is about deterministic, total decoders whose only input is this one observation. It says nothing about extra interactions, random guessing, or a larger set of worlds.
- It is not a discovery about real mirrors, and no participant is assumed to be aware, to have a viewpoint, or to recognise itself.
- Supplying the target answer as an extra observation is an oracle. It does not build a sensor, and it does not show the information can be obtained from inside.
- The four-row enumeration covers the four yes/no extras for these two models only. It is a finite count, not a claim about every possible interaction.
- Sharing a referent is not declared unlawful. The source notes that the earlier collapse obstruction applies only when an irreflexive relation must be preserved, and it is not required here.
- The mirror apparatus, a story of appearance from nothing, four-step lifts and any spin reading remain outside this slice, per the source.

## Try this next

- Make a third envelope with the same front. Ask what extra observation separates all three worlds. How many yes/no whispers do you need?
- Put the same bead behind a mirror twice (two mirrors facing). The picture gets richer. Ask what, if anything, the extra reflections add beyond the first one, and compare with a whisper that is constant.

## Words used here

- **World (model)**: a full description of what the two presentations point to.
- **Presentation**: one of the two interchangeable things you are shown.
- **Referent**: what a presentation points to.
- **Observation**: the fixed set of answers you are allowed to use.
- **Decoder**: a rule that turns an observation into an answer.
- **Non-identification**: two worlds give the same observation, so the observation cannot tell them apart.
- **Extra observation**: one more supplied piece of data added to the observation.
- **Oracle**: an extra observation that simply hands you the answer, with no account of how it was obtained.

## Where this lives

Read the current DER-04 entry (`../../../../atlas/atlas_claim_ledger.md#der-04`, historical path, not in current tree) for the model, theorem and receipts.

- Mirror non-identification (`../../../../dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md`, historical path, not in current tree)
- `MirrorNonIdentification.lean` (historical path, retired/not in current tree)
- Finite Rust enumeration (`../../../../code/rust/checks/checks_g10/mirror_models.rs`, historical path, not in current tree)
- Receipt (`../../../../dag/derivations/01_pregenesis/lean_receipts/mirror_non_identification_verification.json`, historical path, not in current tree)
- [Derivation graph (DER-04)](../../../../dag/derivation_dag.json)
- Previous page: [Two things, no names](02_two_things_no_names.md)
