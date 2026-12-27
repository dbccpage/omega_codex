# 02 — Experience Reports, Collapsed Records, and Hidden Contributions (Exercises 01–06)

<!-- markdownlint-configure-file { "MD013": false, "MD033": { "allowed_elements": ["details", "summary"] } } -->

**AuthorityEffect:** None.  
**Sources Integrated:** Teaching exercises `01_two_touches.md` through `06_whose_stroke_reached_me.md` (integrated from exercises `01`–`06`; prior filenames listed in [`README.md`](README.md)); `../../../../../fm/lean/Aleph/0.2.4.0.22.Beginning.lean` (historical path, retired/not in current tree); `../../../../../fm/lean/Aleph/0.2.5.0.0.BypassContact.lean` (historical path, retired/not in current tree); [`https://github.com/dbccpage/omega_codex/blob/4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4/fm/lean/AnomalonCosmos/Genesis/WORK_QUEUE.md#can-my-grip-tell-that-you-answered-this-choice-here`](https://github.com/dbccpage/omega_codex/blob/4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4/fm/lean/AnomalonCosmos/Genesis/WORK_QUEUE.md#can-my-grip-tell-that-you-answered-this-choice-here).

This chapter collects the six perceptual and interactive-report exercises. Across all six, the same structural pattern recurs: a compressed report, an uncalibrated reading, a single scoring rule, or a saturated physical channel can match across two distinct histories, leaving a downstream reader unable to separate them without explicitly supplied `Terms`.

---

## Two touches, one word

A participant touches two pieces of cloth. For each touch they say “wet.” Imagine you kept only those two words. **Could you now tell a friend which touch the participant described as a spreading film?**

Pick an answer before opening either slip. The slips give two possible histories of the same little record.

<details>
<summary>Open the two slips</summary>

| Possible history | First touch, in the participant’s words | Second touch, in the participant’s words | Words you saved |
| --- | --- | --- | --- |
| A | “A film spreading” | “A dampness that clings” | wet, wet |
| B | “A dampness that clings” | “A film spreading” | wet, wet |

Point to the spreading touch in each row. Your friend needs different answers. A reader holding just “wet, wet” receives the same input both times.

</details>

You have just tested a **comparison**. If the question was “Did both get the label *wet*?”, your record was enough. If it was “Which description came first?”, you needed the participant’s wording tied to each touch. The two histories are invented. They show how the loss can happen even when a person is speaking accurately. Lean’s `oneWordTwoDescriptions` checks the smaller step that two distinct descriptions (`Description.spreadingFilm` and `Description.clingingDamp`) yield the same word (`saysWet .spreadingFilm = saysWet .clingingDamp ∧ Description.spreadingFilm ≠ Description.clingingDamp`, where both evaluate to `true` by `saysWet`'s definition). Teaching proof (`Beginning.lean`) (`../../../../../fm/lean/Aleph/0.2.4.0.22.Beginning.lean`, historical path, not in current tree) · [Pre-Genesis paper (`paper.md`)](../../paper.md) · [Genesis paper (`ANA-003-GEN/paper.md`)](../../paper.md)

You can write the whole test on one line. Let $r$ be the saved words and $q$ the answer to “Which touch was spreading?” The slips give $r(A)=r(B)$ and $q(A)\ne q(B)$. Any reader given only $r$ would have to give the same answer on both slips. That is why even an exact reader of this record would sometimes be wrong.

**Try it in the rehearsal.** Both takes earn a laugh. In one, Liv says she sounded like a heckler. In the other, she says the machine sounded baffled. What would you write down so that tomorrow Tom can tell which take she wanted to change?

<details>
<summary>Compare your answer</summary>

Give each take an identifier. Keep Liv’s description and her answer to “Would you change it?” under her name. She might like the heckling take. Inferring a decision from your own reading of *heckling* would put words on her sheet. If she passes, leave the question open.

</details>

---

## One seeing, two readings

Picture the model’s scene. One shootless cylindrical carrot, 25 cm long and 5 cm across, sits on a white table in a white room without windows. Alice and Bob stand beside it. The model supplies light and stipulates an orange carrot. Alice says, “The carrot looks orange to me.”

**Read Alice’s sentence twice.** Keep Alice, the carrot and this one look fixed. First point to the thing as it appears to her. Then point to what Alice is doing.

| What you pointed to | What *orange* qualifies |
| --- | --- |
| The carrot as it appears to Alice | Its apparent quality. This is the **adjectival** reading. |
| Alice seeing this carrot on this occasion | The manner of her seeing. This is the **adverbial** reading. |

A useful way to hear the second reading is “I am seeing this carrot in an orange way.” It sounds odd because English more readily puts the colour on the thing. Changing the grammar here costs no second carrot, person or event. Nor does it tell us how many phenomenal facts there are.

Now Bob says, “It looks orange to me too. Does it look to you the way it looks to me?” Give both speakers accurate reports. Also grant that on each look the two readings agree about **whether the word applies**. Predict which rows you can cross out on the strength of the exchange alone.

| Possible answer about Alice and Bob | Same manner of seeing | Different manners of seeing |
| --- | --- | --- |
| Same apparent quality | A | B |
| Different apparent qualities | C | D |

<details>
<summary>Check the four cells</summary>

All four survive. In the source carrot model, the four interpretations for A, B, C and D are named `Isame`, `Icoarse`, `Icross` and `Idiff`. In B the model assigns the same apparent quality to the two looks and different manners that both qualify as orange. In C it makes the opposite assignments. The transcripts are identical. An accurate word can cover more than one value.

</details>

The first carrot model gives Alice and Bob separate experience types. The second lets us ask equality questions by giving both speakers a common type for qualities and another for manners. A reader may explore what follows from that choice. To use a comparison between people, Alice and Bob would still need grounds for the proposed matching rule (`Terms`). Even two matchings that preserve the word *orange* can give opposite verdicts. [Genesis study overview (`ANA-003-GEN/paper.md`)](../../paper.md) · `Pre-Genesis teaching record (`../docs/pre_genesis_teaching.md`)` (historical path, retired/not in current tree)

**Check yourself.** Bob adds, “I’m sure it looks exactly the same.” What new entry can Alice make?

<details>
<summary>Compare your answer</summary>

She can accurately record Bob’s stronger assertion and ask how he made the comparison. The extra sentence alone gives her no way to choose between cells A and D.

</details>

---

## What did hearing change?

Alice says “orange.” Bob hears her and says “orange.” The carrot looks orange to Bob in both of the following models. Predict what each Bob would say if Alice changed just one word.

| Alice’s word about this carrot | Bob names what he sees | Bob repeats what he hears |
| --- | --- | --- |
| Orange (the original exchange) | Orange | Orange |
| White (try this instead) | **Your prediction** | **Your prediction** |

<details>
<summary>Reveal the replies</summary>

| Alice’s word | Bob names what he sees | Bob repeats what he hears |
| --- | --- | --- |
| Orange | Orange | Orange |
| White | Orange | White |

On the first row both replies accurately name the colour Bob sees. On the second row only the first does. The second Bob changes his answer while his seeing is fixed throughout. The two rows compare rules for a model. Nobody changed the colour of the carrot or measured a person’s experience.

</details>

**Give Bob a memory.** Before Alice spoke, he planned to say “orange.” He remembers that plan accurately. Does his memory tell him which answer he would give in the second row?

<details>
<summary>Test the memory</summary>

Give both Bobs the same plan. One keeps it, and the other lets Alice’s word guide him. Both remember correctly and both say “orange” in the original exchange. To predict the second row from memory you need grounds for believing Bob keeps his plan when the cue changes. If Bob could inspect his complete response rule, he could distinguish the cases. Remembering the intention supplies only the earlier intention.

</details>

**Take the question back to the room.** Before hearing Alice, Bob might choose two unlabelled samples and point to whichever comes closer to how the carrot looks to him. Imagine his spoken answer follows Alice’s word on later takes while his private sample match stays steady. Which of his answers moved? What would you ask him before treating the choice of a sample as evidence about his seeing?

<details>
<summary>Compare your answer</summary>

His spoken colour word moved. His answer on the chosen appearance comparison stayed steady. Ask what the samples let him distinguish, whether the offered comparison still fits, and what he would change. Even if both answers had moved, he might have taken Alice’s word as advice on which sample to choose. Keep that explanation available. Distinct takes give fresh occasions that he may describe differently.

</details>

The first model of the room required agreement. The third lets Bob dissent. As noted in the source exercise (`03_what_did_hearing_change.md`), its original submission failed three Lean steps and the repaired study checked 87 statements, including the model separation named `reply_can_vary_while_appearance_is_fixed`, while `AppearanceFixesReply` names the reverse rule requiring equal appearances to give equal replies across the allowed hearings (which the Bob who repeats Alice violates). [Genesis overview (`ANA-003-GEN/paper.md`)](../../paper.md) · `Pre-Genesis teaching record (`../docs/pre_genesis_teaching.md`)` (historical path, retired/not in current tree)

---

## Follow the swatch

Put two paper squares on the table. Mark one **A** on its back and the other **B**. Imagine that Bob chose these orange swatches himself. In the first take Alice says “orange.” Bob touches A on the left and says “orange.” Now swap the squares.

| Take | Left | Right | Alice says | Bob touches | Bob says |
| --- | --- | --- | --- | --- | --- |
| 1 | A | B | orange | Left (A) | orange |
| 2 | B | A | orange | Predict | Predict |
| 3 | B | A | white | Predict | Predict |
| 4 | A | B | white | Predict | Predict |

**Try three rules.** Touch A every time. Then always touch the left square. Finally, let your spoken answer follow Alice. Which rules can the very same Bob follow together?

<details>
<summary>Turn the squares over</summary>

Following A gives **left, right, right, left**. Following the left position gives **left four times**. Echoing Alice gives **orange, orange, white, white**. Echoing decides what Bob says. He can echo while following either touch rule. Only the crossed takes let you tell the two touch rules apart.

</details>

Imagine Bob adds, “The color stayed put, but I looked again, doubtfully.” The swatch gives him one way to pick how the carrot appeared. His sentence gives him another way to describe how he was looking. Nobody has yet supplied Alice’s version of that experience. Even a stable swatch match could come from memorizing A.

**Give Bob the last word.** Before showing him the table, ask, “Did comparing the squares help you show me what mattered, or did it make you look differently?” Keep his wording with his take. “Neither swatch carries the difference” tells you something about the instrument he was offered. “I’ll pass” leaves his judgment open. Give those answers separate spaces on the sheet.

---

## Six frames of waiting

Imagine Liv begins “Who?” at frame 106. Tom leans at frame 100. Draw the seven frame marks from 100 through 106 and count the gaps. Now imagine making the same entrance twice. The first time Tom turns toward you. The second time he keeps reading his script.

**Predict.** Which facts can you recover from the frame numbers alone? Could Liv feel invited on one take and left waiting on the other?

<details>
<summary>Read the film sheet</summary>

The lean comes first and the frame difference is six. At a steady 24 frames per second that takes a quarter of a second. At 30 it takes a fifth. The arithmetic gives you time on a specified clock. Liv can tell you whether she felt invited. Tom can separately tell you when he thought he handed her the line. Their two answers can differ while both frame entries stay fixed.

</details>

**Score the clips yourself.** A director measures two entrances against two cue marks. Take A misses by 2 frames and 0 frames. Take B misses by 1 frame and 1 frame. First add the absolute misses ($\ell_1$). Then square each miss, add them ($\ell_2^2$), and prefer the smaller total. Which take would you keep under each rule?

<details>
<summary>Compare the two scores</summary>

Adding gives $2 + 0 = 2$ against $1 + 1 = 2$ (a tie). Squaring gives $2^2 + 0^2 = 4$ against $1^2 + 1^2 = 2$, so the second rule prefers B. Rescoring the same footage changed the ranking. Making a new take in which Tom changes his handover cue would ask a different question. The first clip on its own scores 2 either way. To see the change of ranking, score both clips under each rule. Ask Liv separately how the take felt while playing it and what she prefers when watching it later.

</details>

**Ask before playback.** “What, if anything, were you waiting for?” Liv can reject the word *waiting*. Preserve her answer and Tom’s separately before they discuss the clip. The takes and replies above are teaching examples.

---

## Whose stroke reached me?

Imagine holding a grip. You make a choice and feel the expected answering pressure. A second contact on a bypass stays quiet. Your partner can pull the selected strand. A motor attached to that same strand can pull it too.

| Possible take | What your grip feels | Bypass |
| --- | --- | --- |
| Your partner alone pulls | Pressure | Quiet |
| The motor alone pulls | Pressure | Quiet |

**Make a prediction.** Disconnect just your partner’s path. Leave the motor able to load the strand. What will you feel now in each row? How would you catch a switch that accidentally disconnected both paths?

<details>
<summary>Try the switch</summary>

In the first row the pressure goes away. In the second it stays. With the partner disconnected, run a motor-only control and check that pressure reaches the grip. If this control fails, silence after disconnection can mean either source was cut off. A switch label alone cannot distinguish the two cases.

</details>

**Let both pull.** Suppose the motor alone already produces the maximum reading, “pressure.” Compare two histories. In one the motor pulls alone, in the other your partner pulls too. What does your grip record before and after disconnecting your partner?

<details>
<summary>Look for the hidden contribution</summary>

Both histories give pressure and a quiet bypass in both positions. Your partner may have contributed even though the reading stays the same. Exchange roles and record what each grip can distinguish before pooling the accounts. To credit someone with answering *this choice*, also check which choice released their stroke. Moving together on a common cue could feel responsive to both of you. If the same choice occurs twice, answering the previous choice can even look correct. Try a reversal. A partner pressing the motor switch raises another question: who chose the answer, and what produced the force?

</details>

**Ask the person at the other grip.** “Which choice, if any, did you feel you were answering?” They can correct the question or pass. A mechanical link, a remembered intention and an answer tied to this occasion each need their own evidence.

- **Lean 4 companion modules:** `BypassContact.lean` (`../../../../../fm/lean/Aleph/0.2.5.0.0.BypassContact.lean`, historical path, not in current tree) (defining `Trial`, `Stroke`, `Source.hand` vs. `Source.motor`, `Release`, `Terms`, and `quiet_sound`) and [`Genesis/WORK_QUEUE.md`](https://github.com/dbccpage/omega_codex/blob/4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4/fm/lean/AnomalonCosmos/Genesis/WORK_QUEUE.md#can-my-grip-tell-that-you-answered-this-choice-here).

---

## Claim-Hygiene Summary

1. **What this chapter supports:** Six finite comparison exercises demonstrating how compressed word reports, ambiguous adjectival/adverbial grammar, echoing response rules, uncrossed swatches, competing frame-scoring metrics, and saturated physical channels fail to separate distinct underlying histories unless explicit `Terms` and controls are supplied.
2. **What it does not support:** Empirical psychological findings about real human subjects, or claims that the `Isame`/`Icoarse`/`Icross`/`Idiff`/`reply_can_vary_while_appearance_is_fixed`/`AppearanceFixesReply` labels from the source exercises are declarations of the linked files (`oneWordTwoDescriptions` in `Beginning.lean` and `quiet_sound` in `BypassContact.lean`).
3. **Narrowest defensible claim:** Whenever two distinct histories $A$ and $B$ yield equal recorded outputs $r(A) = r(B)$ while requiring different target answers $q(A) \neq q(B)$, any decision rule reading only $r$ collides on at least one history.
4. **Next test needed:** Cross-check `oneWordTwoDescriptions` in `Beginning.lean` and `quiet_sound` in `BypassContact.lean` alongside the symmetry and cut constructions in [Chapter 03](03_primitive_difference_cut_and_non_transitivity.md).

---

[Previous: Chapter 01 — Containerless Ground and Grammar](01_containerless_ground_and_grammar.md) · [Index](README.md) · [Next: Chapter 03 — Primitive Difference, Cut, and Non-Transitivity](03_primitive_difference_cut_and_non_transitivity.md)
