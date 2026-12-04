# U0 — what can we learn from a zero?

<!-- markdownlint-configure-file { "MD013": false } -->

Jeremy asks for an account of the world as he experiences it while typing.
Felt qualities are central to what he wants explained. He also questions
whether he can verify his own telling and whether calling the experience
“mine” already adds too much. Begin by asking what he wants retained. A
description may concern how something seems or how he experiences or does
something. Its adjectives and adverbs offer clues he can correct. We have
no supplied sensation to insert on his behalf. His doubt about time and
place remains a question.

For the current result, read [what the carrot exchanges establish](#what-the-archive-establishes-about-first-person-experience) and [the comparison Bob could try next](#the-next-question-and-the-receipt-it-needs).

Someone tells you, “I was present. It was meaningful. I remained silent.”
Take them at their word. What does their silence settle about the
encounter? That question matters to U0, our working name for whatever, if
anything, has to hold for there to be anything at all. Keep the listener
in mind as you try the comparisons below.

## Primitive Difference

The [U0 teaching proofs](../../../../fm/lean/U0/U0Beginning.lean) work through denial on an occasion, reciprocal marks and two descriptions called wet. The [participation model](../../../../fm/lean/U0/Participation.lean) follows the twins through a change of question.

**Primitive Difference ($\Delta$) is one cut, “this and that,” with neither
side privileged. Exchanging its two sides preserves the cut. Identifying
them erases it.**

We write `<>` to point to that distinction. The two places in its
description can concern the same person. You heard the line before the
joke landed, and you heard it when it did. The difference in how you heard
it can matter even though there was one listener throughout. Your telling
supplies which hearing came first and what brought about the change.

Give the two places temporary labels, 0 and 1. Give the answer 0 when a
place is compared with itself and 1 when it is compared with its
counterpart. Those choices fix the entire table.

| $\Delta$ | 0 | 1 |
| --- | --- | --- |
| **0** | 0 | 1 |
| **1** | 1 | 0 |

This is exclusive OR, written `Bool.xor` in Lean. You can swap the names
0 and 1 on both inputs and get the same four verdicts. The directionless
Lean model supplies the two places and a way to exchange them. Whether
the written sign licenses such an occurrence is a separate, open claim.
[Binary comparison][pd-xor] · [Directionless model][pd-model] ·
[Open occurrence question][pd-bridge]

**Which Delta do we use in an encounter?** The participants supply the
terms $T$ for the question they are asking. Write $D_T(a,b)$ for what
their comparison returns and $Z_T$ for what counts as zero. A completed
check gives $\Delta_T(a,b)=0$ when $Z_T(D_T(a,b))$ holds and
$\Delta_T(a,b)=1$ when it establishes $\neg Z_T(D_T(a,b))$. A missing
answer or an inconclusive check leaves the value open. These are pairwise
verdicts. To realize **one common cut** across the presentations, we need
a label $q_T(a)\in\{0,1\}$ for each presentation such that
$\Delta_T(a,b)=q_T(a)\operatorname{xor}q_T(b)$ wherever the comparison is
settled. Such a cut gives zero on self-comparison and preserves its verdict
when the inputs trade places. Those two properties alone do not establish
a common cut. The sandcastle tolerance example below shows why.

Take two touches. The participant calls both “wet,” so the word comparison
gives 0. Asked during contact whether a film seems to spread, they answer
yes at one fingertip and no at the other. That comparison gives 1. Both
results can hold for the very same touches. Each answer has the scope of
the question the participant answered.

This fixes the meaning of Primitive Difference throughout the U0 inquiry.
The quiet “I am” supplies no pair for this test. Writing 0 there would
already add a comparison. Whether awareness itself requires a cut, or
whether every occurrence does, remains open.

[pd-xor]: ../../../../lean4/PrimitiveDifference.lean
[pd-model]: ../../../../lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean
[pd-bridge]: ../../../../dag/derivations/owe_05_occurrence_license/README.md

## Which box can you cross off?

A friend opens a box and sends you one word, `EMPTY` or `NONEMPTY`.
Suppose the inspection would find a passport anywhere in this box. Which
message lets you cross the box off your search list?

| What your friend finds | What you receive | Passport actually there? |
| --- | --- | --- |
| Nothing | `EMPTY` | No |
| Keys only | `NONEMPTY` | No |
| Passport only | `NONEMPTY` | Yes |
| Keys and passport | `NONEMPTY` | Yes |

**Cross it off on `EMPTY`.** A passport would have produced `NONEMPTY`.
The keys-only row explains why `NONEMPTY` leaves the passport question
open. It also shows how an absent passport can go with a positive mark.
What if your friend only read an old label on the lid? You would want a
receipt of the inspection, including whether they checked the hidden pocket.

Here is the notation. A case $a$ is a box with particular contents under
this inspection. $R(a)$ is the claim “the passport is in that box.”
$\pi(a)$ is the report. $Z(\pi(a))$ says the report counts as zero, here
`EMPTY`. **“Zero excludes the passport” and “a passport rules out zero”
both cross out the very same row** — passport present, report `EMPTY`.

$$
\bigl(\forall a,\; Z(\pi(a)) \Rightarrow \neg R(a)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall a,\; R(a) \Rightarrow \neg Z(\pi(a))\bigr).
$$

“For every case” ranges over the inspections our terms cover. Reversing
the wording costs no new evidence. To cross out that row you need grounds
that the inspection would detect a passport whenever one was there.

## Did Alice attend?

1. The attendance sheet never reached you. You have no result for Alice.
2. You checked her cell on the right sheet and found it blank. That is a
   **checked zero** for her mark. Could Alice have arrived without signing?
3. You also established that everybody who came that day was marked.
   **Now the blank excludes her attendance.** A notice saying everyone
   *should* sign tells you the policy. You need grounds that it worked.

Let $R$ mean Alice attended and $M$ mean she was marked. A sheet that
covers every attendee gives $R \Rightarrow M$. It could still contain an
extra name. A sheet on which every name is genuine gives $M \Rightarrow R$.
It could still omit Alice. Which guarantee do you need to trust a blank?
The first. A checked blank gives $\neg M$, and coverage then gives
$\neg R$. Which guarantee lets you trust a positive mark? The second.

## Can you hear a rhythm in the number three?

Tap these patterns. Each column is one beat. `X` means tap and a dot means
wait. Which gap is longer in each row?

```text
X X . . X
X . . X X
```

A friend in another room receives only the count, **3** both times. The
longer gap comes second in the top row and first in the bottom row. Any
single choice of “first” or “second” based on that count fails on one row.

A **decoder** is a rule for recovering a particular answer from a report.
Two cases with the **same whole report and different correct answers**
defeat any exact decoder for that question. You can find such a pair in
the passport table. With only `NONEMPTY` in hand, which two rows would you
choose? Keys only and passport only will do.

A **fibre**, written $\pi^{-1}(y)$, is the group of all cases giving report
$y$. Rereading “3” might reveal something you missed, such as the fact
that the count is odd. Printing “3” larger still leaves both rhythms in
one group. Send the beat positions and your friend can recover the longer
gap. An accurate itemized list does the corresponding job for the passport.

Try the same question with a live partner. A note that says “later” can fit a reply on the lean and a reply on the beat. Mark both cues and the entrance frame, and keep what each of you felt before playback. The older Genesis proofs ask exactly which questions survive when a record is shortened. [Printable split-cue retake](U0_TWIN_COMIC_TIMING.md#split-cue-retake) · [Genesis examples, sources and replay](genesis/README.md)

## When do two sandcastles count as the same?

Compare two castles by width. Let $D(A,B)$ be their absolute difference
in width and let $Z$ select a difference of zero. We write $A \sim_Z B$
exactly when $Z(D(A,B))$ holds. Two 10 cm castles agree under this rule
even if one has a tower and the other has a moat. Seeing the agreement is
already recognition. Here we compare a pair of widths. In the box example
we classified a single inspection report.

Change just the rule. Count widths **within 1 cm**, including exactly
1 cm, as zero difference. Line up castles measuring **10, 11, and 12 cm**.
The first two pass. The last two pass. Do the end two pass? They differ by
2 cm. Put all three in one group and “every pair in here counts as the
same” would give a wrong answer.

To put the castles into disjoint classes whose label equality reproduces
every verdict, each item must match itself (*reflexivity*), a match must
work in reverse (*symmetry*), and matches must carry along a chain
(*transitivity*). The tolerance rule fails the third test. It still gives
a verdict for each pair. You could never recover all three verdicts by assigning a single label to each castle and
checking labels for equality. The first two matches would force all three
labels to agree. Equality of reports does pass all three tests. Its
classes are the fibres, and together they form a *quotient*.

Try a different relation on mailboxes 0 and 1. The entire delivery record
has one entry, from 0 to itself. “Every mailbox sent to itself” fails at 1.
“No mailbox sent to itself” fails at 0. This relation is **neither reflexive
nor irreflexive**. Each word makes a claim about the whole set. To infer
that a sender and a recipient are distinct, one sufficient extra rule is
that nobody can send to themselves. You would need grounds for that rule.

## Does every job require the same tool?

A work card requires only a key for opening a drawer and only a pen for
signing a form. Every job requires *some* tool. Can you name *one fixed
tool* required by both? Now imagine a card with two signatures, both
requiring the same pen. “Each job requires some tool” fits both cards.
In $\forall j\,\exists t\,\mathrm{Required}(j,t)$ you may choose a tool
for each job. In $\exists t\,\forall j\,\mathrm{Required}(j,t)$ the one
tool you choose must be required for every job.

Say, “This job needs no hammer.” Speaking supplies an utterance. Your hand
can still be empty. Now say, “Nothing is happening here, including my saying
this.” The very act supplies one happening on the occasion you called empty.
Whether that occasion had to occur is open. The sentence “that card is
blank” offers another test. There’s ink in the sentence. Is there ink on
the card it describes? You would have to look at the card.

Lean can check the local step in one line.

```lean
example {A : Type} (a : A) : Nonempty A := ⟨a⟩
```

Read `(a : A)` as “give me an example of this type.” The proof `⟨a⟩`
holds up the example you supplied. If $A$ stands for acts on this occasion,
connecting that example to an actual act is part of the interpretation.

## What did the listener’s silence settle?

On the terms of the truthful testimony, **the listener gave no spoken reply
during the encounter**. They could have felt relief at the last chord and
noticed that relief in silence. To use silence to exclude such noticing,
you would need grounds that every instance of it would have produced
speech. Which part of the testimony gives you that guarantee? All three
sentences fit someone who quietly noticed.

Here *meaning* includes what the last chord signifies for the listener.
Its arrival might bring relief after a phrase that kept them in suspense.
Two listeners can recognize the same note and have different things to
say about its arrival. What each brings to the exchange, perhaps a hummed
phrase or a few words about the relief, is a *presentation* to the other.
Which distinctions it carries depends on the comparison they make. A
*receipt* records what the participants actually checked on those terms.

### “I am” and “I was and now am”

Jeremy describes what he means by presence in his own words.

> What it feels like to be present without internal dialog or external
> stimulus is a state of awareness alone. I am.

For Jeremy, *self-witness* means awareness is already present to him in
the quiet. “I am” gives him words for it. He can be aware without saying
that sentence inwardly or turning to watch himself be aware.

His words for a felt encounter are **“I was and now am.”** The same “I”
lives through a change. We can write his telling as $S \xrightarrow{E} S'$.
He is saying how he was, how he finds himself now, and what he takes to
have brought about the change. Think of hearing a line as ordinary words
and suddenly catching the joke. You may already be grinning by the time
you can explain what happened.

If Jeremy uses a comparison $D$, it has a job here. It can articulate
what changed for him. The quiet he calls “I am” can be lived without making
that comparison. For Jeremy, his story is the most faithful account he
can give of what happened to him. Whether U0 itself requires
a before and an after stays open.

### Getting the airport joke together

Jeremy’s identical twin hears the airport story afterward. Given the
history they share, Jeremy generally expects his brother to get the whole
meaning if he knows Russian, and to miss something essential if he doesn’t.
His brother might supply an association Jeremy was about to explain.
Jeremy hears that his brother has caught the joke, and his brother hears
in Jeremy’s reply that he has understood him too. They decide between
them when their understandings are, in Jeremy’s words, “equal or close
enough to equal.”

The ChatGPT reading Jeremy shared calls the way the conversation ends
*closure*. The brothers might get bored because they both got the joke ten
minutes ago. They might also get bored while they still disagree, or get
distracted before finding out. *Equanimity* names how they can feel about
leaving the matter there. They can be at ease with a difference still
open. Jeremy can be satisfied that his brother got the whole point of the
story. As he puts it, “We never establish equality of stories or shared
feelings.”

### When did his brother get the joke?

Suppose Jeremy’s twin starts to grin halfway through the airport story.
He lets Jeremy finish. A second goes by before he speaks. How long did it
take him to get the joke? We can time the second between Jeremy’s last
word and his brother’s first. If we start with the Russian phrase and stop
at the grin, we measure a different interval. His brother might tell him,
“I knew where you were going before you said it.” That adds something the
clock could never tell us on its own.

Jeremy says the two of them often come to a shared understanding quickly.
They have years of common references to draw on, and each can supply a
connection the other leaves unspoken. Their inner monologues may differ.
One way Jeremy can tell that his brother gets *this* joke is to hear what
his brother changes in retelling it and what he knows to keep. That gives
the brothers more to go on than the length of the pause.

### How do you learn where to stand?

Jeremy remembers conversations in Russia close enough to call “nose to
nose.” At a distance that felt ordinary there, he would have expected
someone to step back in many of his American conversations. He also recalls
standing closer at a funeral than at church on Sunday or at home. Even
with the same relative in the same church, what feels right can change.

Imagine a child beside his aunt at a funeral. She steps inside the circle
of people by the door. He follows. She turns a shoulder toward him and he
takes her arm. Next Sunday she stops at the same door to listen to someone
across the aisle. This time he waits beside her. What could anyone have
told him to memorize in inches? At the funeral, moving within reach let
them hold on to each other. On Sunday, leaving room let someone else join
in. By watching, trying a place, and feeling how others make room or draw
back, a child can learn what to do without anyone giving a lesson.

A 4E account invites several questions about that moment. What can the
child feel through the arm he takes (*embodied*)? What does the gathering
at the door make possible (*embedded*)? How do the aunt’s turn and his
answering movement become an offer of comfort between them (*enactive*)?
The fourth question, about *extended* cognition, asks more. Imagine the
aunt regularly marking the order of service and tracing the entries with
her finger to keep her place. Does that practice make the marked page part
of how she remembers what comes next? We would need to know how she uses
it. Simply finding a booklet in the pew tells us little.
[Newen, de Bruin, and Gallagher on 4E cognition][four-e]

Bring that back to the twins. Up close Jeremy might catch his brother’s
grin and skip the explanation he was about to give. On the phone he might
continue until his brother speaks. The setting can change how they come
to understand each other, as well as which part anyone can time. In a
study of conversation in ten languages, replies with a visible component
began earlier on average than replies given by voice alone. For U0, a
timing receipt should say what started the clock, what stopped it, and
what the participants could see or hear. The further question *when did
it click for him?* calls for his account, too.
[Stivers and colleagues’ turn-taking study][turn-taking]

[four-e]: https://academic.oup.com/edited-volume/28083/chapter-abstract/212118698
[turn-taking]: https://pmc.ncbi.nlm.nih.gov/articles/PMC2705608/

### Where the inquiry stands through Round 9a

Round 3 left two readings of U0 in play. One starts with occurrence. The
other proposes a difference that belongs to an occurrence and makes it
*this* occurrence. The denial gives an occurrence here. For its meaning
to establish the second reading even locally, the contrast in what was
said must belong to the act itself. U0’s identity, minimality, and
unconditional necessity remain open. The clocks, people, and comparisons
we supply for these exercises would need their own grounds at the beginning.
[Round 3](prompt_3.md)

Round 4 gave two models of the same truthful account. Both grant that the
listening was present to the listener. One includes further noticing
directed at the listening itself. The other permits the listening to be
felt without that further act. A test of whether the act is required also
needs grounds for preserving the felt encounter. A listener might recognize
the notes both times and feel suspense only once.
[Round 4 review](prompt_4.md#review-summary)

Round 5 asks about two fingertips that both earn the word “wet.” While
the pads are touching, does one feel more like a spreading film? Suppose
the person learns that a cooler pad usually holds less water, and their
estimates of actual water reverse. On equally damp test pads, does the
spreading feel still follow the cooled side? That split would support a
contribution of cooling to this person’s felt dampness. Both answers
proposed experiments. Why the contact feels wet remains open.
[Round 5 review](prompt_5.md#review-summary)

Round 6’s imagined exchanges give the brothers ways to use and correct a
telling together. Astra’s twin proposes holding a menu as the passport;
Jeremy accepts and adds a cue for returning it. Fugu’s brothers accept a
distinction concerning the recipient’s opportunity to answer back and
use it in several imagined cases. These are shared uses established or
renewed in the exchange. They do not date either brother’s first private
insight or establish that getting it felt the same to both.
[Round 6 review](prompt_6.md#round-6-review)

Round 7 follows a cue into the telling. In Astra’s hypothetical video call,
Jeremy takes his twin’s grin as readiness to finish the point. The twin
says he was laughing at the pun and treats a returned passport as permission
to leave. Jeremy adds that the official has not waved him through. That
supplies a missing premise in the imagined scene; the earlier answer was
not refuted on an already settled description. The twin then varies the
wave while keeping the passport returned, and Jeremy accepts the variation.
A misread cue can help expose what the brothers need to say to one another.

Remove the grin from a later transcript and the completed encounter still
includes what Jeremy saw and did. Withhold it during the telling and his
next move can differ, given the assumed plan to explain unless his twin
seems ready to continue. The existing language can relate the available
presentation to the next move under those assumptions; this example needs
no new primitive. The possible continuations can be compared as descriptions
of what Jeremy says next. They are not observations of a controlled
experiment or the before and after of one person’s experience.

Fugu’s imagined glasses performance agrees with the window account on one
question: the held object has not been returned at the punch line. That
zero does not establish that who controls release, or permission to leave,
has also been preserved. Later words and actions can give the brothers
grounds to continue or correct a telling without making an earlier grin
meaningless until it is explained. What the moment felt like remains part
of each participant’s account.
[Round 7 and both answers](prompt_7.md)

Round 8 gives the twin two reasons to say “go back.” In Astra’s kitchen,
“I gave you the look” gets him a turn Jeremy agrees he cut off. Later they
agree that a grin leaves a breath in which the twin can say “mine.” He misses
his chance to say “mine,” then asks to try again. This time Jeremy grants a fresh
turn. The difference is audible in how they put things right. Granting
either turn lets the twin work out when the traveler can move.

Fugu’s brothers also use *whom* they look at to distinguish a laugh from
a bid to speak. Fugu wants to record who owes a reply. Astra uses the exchange and assumes the brothers carry their agreement
into the next telling. Both scenes are imagined. A missed grin in a new story,
followed by what the brothers actually say about it, would help settle how
far their practice travels. How recognition felt remains theirs to tell.
[Round 8 review](prompt_8.md#round-8-review)

Round 9 brings the inquiry back to quiet presence. Putting the quiet on one
side of a later comparison with reflection gives a distinction in the
telling. What in the original presence, if anything, requires two sides?
An act of distinguishing is something that occurs. No argument yet takes
us from that example to an intrinsic cut in every occurrence. A history
can have no first member and still have temporal order and a first change
of some property. [Round 9 review](prompt_9.md#round-9-review)

Round 9a asks three questions: did someone owe a turn, did two recorded
signs agree, and what did the encounter feel like? A hidden sign can
settle agreement once restored. The imagined brothers may still need to
discuss the other questions. Their first rehearsal leaves the earlier
right to complain unknown. In the invented table all sixteen four-sign
assignments fit the possible outcomes. No mixture reproduces the four
probability rows. A copied-row control permits such a mixture while
hiding one sign still loses agreement. No such observations were made
of the brothers. The passport and wave sequence belongs to the invented
telling. [Round 9a review](prompt_9a.md#round-9a-review)

Our instructions repeatedly elicited cues, corrections and missed turns.
The aunt’s question about whether the traveler went reveals something
a perfectly kept turn-taking record could miss. Let a participant set
the subject or refuse it before defining a measurement. A model of a
whole organism acting with others can give substance to that question.
Its behavioral success alone leaves the felt manner of acting open.
[Campaign plan and all 50 completed rounds](U0_PLAN_10_59.md#completed-round-index)

### What the lab adds in Rounds 10–59

Jeremy chose two local observers discussing comedy and supervisors who later
try to certify what happened. “It seemed barbed” can stand even if a
speaker withdraws “I laughed invitingly.” A ruling can settle who was owed
a reply under an agreed practice. It cannot settle whether the reply was
welcome. The examples are invented, and Jeremy supplied no particular
typing sensation. The later question he supplied is reproduced after the
original answers in [Round 10](prompt_10.md).

Consider three readings. A felt occurrence might ground the words and the
later correction. Relations among the joke, the laugh, the response and the
correction might suffice for the selected public question. Or “underneath”
might still require a criterion of what counts as the same occurrence
across two descriptions. A recorder can answer all the agreed handover
questions in more than one of these models. That agreement alone leaves
the matter open. Calling the feel “mine,” or denying it any bearer, would
add a commitment a participant may decline.

A classical conversation permits cues to pass between the speakers. A Bell
test adds independently chosen settings and tests a specified class of
local responses. An outside observer's interference test requires control
of the records that distinguish the two branches. In Lean one can choose a
carrier, event identity and a report map, then prove what that map retains.
Why those choices fit this encounter is still a question for the people
and the evidence. [Classical and quantum records](prompt_40.md) ·
[Choosing a carrier](prompt_58.md) · [Both closing answers](prompt_59.md)

### Which pause did Liv mean?

Liv can ask whether her “Who?” came after the first pause or the second. Tom offers two ways to play it. The first retake can tell the cue predictions apart on the first question. The second can tell them apart on the second question. With this menu and one take, Tom needs to hear which pause she means to guarantee a useful timing comparison. If he can offer one take that crosses both marks, that need disappears. Liv can hear the result, dislike the delivery and change what she wants to try. Her reason for caring about the pause is still hers to offer.

The model gives her a vocabulary and a choice. A next question is whether a distinction either twin introduces in their own words leads them to design a different comparison together. Keep the wording even if they never settle on a timing test. [Worked rehearsal, proof and controls](participation/README.md#4-which-pause-did-liv-mean) · [Round 60, including both full reviews](prompt_60.md)

## What the archive establishes about first-person experience

**Two records can agree on every word and still leave open a distinction that changes what a participant wants to do next.** In the imagined rehearsal the audience laughs. Liv asks to do the line again because she wanted the machine to sound baffled and heard herself heckling. A laugh counter has answered its question correctly. It gives Tom no way to recover the correction Liv just offered. Once she offers it, he can try a different delivery with her. If she later revises her account, the old wording, its author and its occasion still matter. The twins have a protocol and printable sheets for a real retake. The rehearsal in the campaign is an invented case. [Fifty-round review](U0_REVIEW_10_59.md) · [Later review on revisions](U0_REVIEW_61_65.md) · [Timing protocol](U0_TWIN_COMIC_TIMING.md)

The same issue appears in touch. A participant might call two contacts *wet* yet distinguish a spreading film from clinging damp. The Lean example proves that its two distinct descriptions can map to one word. Round 5 gives the same yes/no answers under two explanations. Cooling could affect the evidence for wetness, or it could change the threshold for saying “wet.” Astra proposed asking for a live fingertip comparison. Fugu proposed matching the cooled pad against a pad with adjustable moisture. Either result would need a control for using cold itself as a cue. We have those proposals and the finite example. What makes a touch feel wet to a participant remains open. [Wetness review](prompt_5.md#review-summary) · [Teaching proof](../../../../fm/lean/U0/U0Beginning.lean)

### What the three carrot exchanges changed

**1. Build the room.** Each speaker has a person-specific experience type, a seeing function and a naming rule. The original discussion requires both people to say *orange*. Agreement follows by construction. There is no comparison here for how alike their seeings are. Giving the two types different names supplies no evidence that the seeings differ either. [First exchange and model](carrot/01-scene/CarrotRoom.lean)

**2. Read Alice’s sentence twice.** Hold Alice, the carrot and her episode fixed. On the adjectival reading *orange* qualifies the carrot as it appears to her. On the adverbial reading it qualifies her manner of seeing it. Bob’s “too” gives Alice his public commitment. Grant accurate reports and a rule under which the two readings agree on whether *orange* applies. Even then, the same exchange fits all four combinations of same or different apparent quality and same or different manner across the speakers. Asking whether two values are equal already uses a common scale. Whether the two descriptions pick out independently varying aspects of an actual seeing remains open. [Second exchange and four finite interpretations](carrot/02-two-readings/CarrotTwoReadings.lean)

**3. Change what Bob hears.** The third model lets Bob dissent. When Alice says “orange,” Bob hears her and accurately replies “orange.” One rule names his own visual state. Another repeats Alice. If she says “white” about the same carrot, the first rule still gives “orange” and the second gives “white,” with Bob’s seeing held fixed. Even accurate recall of planning to say “orange” fits either outcome. To predict his answer from his plan, we also need grounds that he keeps it. [Third exchange and checked reply rules](carrot/03-hearing/BobHearingChecked.lean)

These are claims about specified comparisons. The second exchange has an [archived theorem audit](carrot/02-two-readings/All-theorem-axioms.txt). The third submission had [three failing proof steps](carrot/03-hearing/Lean-check.txt). Its [repaired audit](carrot/03-hearing/Checked-theorem-audit.txt) covers the original 87 statements. The [memory example](carrot/03-hearing/PriorIntention.lean) checks a further claim. None of these files contains an observation of a human seeing orange.

For U0, the distinction is immediate. A person can offer a contrast that makes a particular description inadequate. In the models we can show exactly which question that description loses. In a life we also need the person’s words, the occasion, and room for the person to correct our question. From the existence of a contrast in a later telling we cannot infer that quiet awareness already contained that cut, that every occurrence requires one, or that reality began at some time or place. [Quiet presence and the denial case](prompt_9.md#round-9-review) · [U0 and the frozen Genesis starting terms](reviews/u0-frozen-genesis-review.md)

### The next question and the receipt it needs

**When Alice changes her word, can Bob keep track of a difference in how the carrot looks to him even on takes where his spoken answer follows hers?** This asks about one person across several occasions. It gives us a comparison to try before asking two people whether orange feels identical to them.

1. Before hearing Alice, let Bob choose a comparison he finds meaningful. For instance, he might introduce two unlabelled orange samples and match one to the carrot. Adding the samples makes this a new task. Let him describe what he attends to in his own words, change the comparison, or pass.
2. Keep the carrot and illumination steady. Across new takes, vary whether Alice says “orange,” says “white” about the carrot as an agreed cue, or stays silent. Set the cue order before seeing Bob’s choices, mix it across takes, and swap the sample positions. For each take keep the cue, Bob’s initial match, his spoken answer, and his second private match and description before any discussion. Keep a later correction alongside the first account. These are successive looks at the same object.
3. Suppose his spoken answer follows Alice while his matches and wording stay stable. That would distinguish speech from his chosen appearance comparison on those takes. If the matches move as well, ask whether the word changed what he attended to, how he chose the sample, or how the carrot appeared. A matching choice can also be influenced by the cue. If both accounts still fit, keep both. A pass leaves the comparison unanswered.

The receipt owed is a set of attributed takes, including repeats, misses and revisions, with the comparison and the rival predictions recorded before looking at the results. We have no such takes in this archive. Even a repeatable match would tell us what Bob can distinguish under these terms. Explaining why seeing has a felt character, or comparing it with Alice’s on a scale both can defend, requires further evidence. [Work the two-rule example](../../../../education/000_u0_eschaton/levels/03_what_did_hearing_change.md)

### After the ten comparison tests

Bob can reach for the same physical swatch after it moves and repeat whichever word Alice says. Those two actions can coexist. If he adds “I looked again, doubtfully,” the adverb is his. Asking whether it concerned the tip of the carrot or his readiness to answer is a distinction the investigator has offered. Bob can use it, change it or pass. Even a perfect prediction of his reach and his word leaves that question unanswered. [Follow the swatch](../../../../education/000_u0_eschaton/levels/04_follow_the_swatch.md)

Liv and Tom can put numbers on a recorded handover. Six frames measure a quarter of a second at 24 frames per second. Tom can already be offering the line throughout a beat that Liv experiences as waiting. Likewise, both grips can register pressure while a motor supplies the force. Whose stroke arrived, which choice prompted it, and what the movement felt like have different possible sources of evidence. The campaign contains model responses and checked examples. Actual takes, separate accounts before playback or pooling, and routing checks on a working apparatus remain owed. [Work the grip case](../../../../education/000_u0_eschaton/levels/06_whose_stroke_reached_me.md)

Jeremy supplies the words “I was, and now I am.” The contrast is available in his telling. It could express a difference he had already felt, or the later telling could first have drawn this particular division. His wording also permits continuity without naming a changed quality. A retained mark would give him something to revisit. A second mark, a way to order them and a calibrated interval would each add something further. None of those additions supplies the original feeling. The handoff to Genesis is the question of what **each party** can use to credit one another with responding here. [Round 75](prompt_75.md) · [Ten-round review and Genesis handoff](U0_REVIEW_66_75.md)

## U0 prompt queue

**Rounds 66–75 are complete.** The [ten prompts](U0_PLAN_66_75.md), [twenty full answers, grouped by round](README.md#numbered-prompts-and-responses), and [review with independent checks](U0_REVIEW_66_75.md) close this U0 campaign. The entries below record earlier rounds.

**Rounds 61–65 are complete.** Astra 6.2 max and Fugu Ultra V2 each answered every prompt independently. The GRM replay shows what happens when two independently writable numeric inputs share one storage location. Round 62 uses the twins to ask what that error would do to authorship. In the [worked rehearsal record](participation/README.md#if-liv-withdraws-her-keep-tomorrow), Liv can retract her own dated endorsement. Tom’s last recorded words are still his. Whether either twin hears the take differently today is a question for that person. [Read the five-round review and replay receipts](U0_REVIEW_61_65.md)

| Round | Research question |
| --- | --- |
| [61](prompt_61.md) | When Liv says “rushed,” what would let the twins identify the take and devise a comparison she accepts? |
| [62](prompt_62.md) | When can two matching reports support a joint decision while leaving each speaker able to revise it? GRM supplies the aliasing case. |
| [63](prompt_63.md) | When does an update give the same result for every representative of a class? Compare GRM with Voigt’s preorder quotient. |
| [64](prompt_64.md) | Which alternatives did the participant give the entropy calculation? Use TRPG’s two partitions of the same weights. |
| [65](prompt_65.md) | What operation produced the zero? Test ISE’s self-comparison alongside the adjacency and distance examples. |

**Round 61 as queued and answered.** When one twin introduces a word the rehearsal did not anticipate, what lets the two of them agree on what to try? Start with Liv saying, “It felt rushed.” Tom thinks she means the frame where “Who?” began. Liv might mean how she *said* it. Let her correct him, accept his reading, offer another word, or drop the comparison. Preserve each twin’s words before playback. [Round 60 and its two reviews](prompt_60.md)

- [x] **What makes this the same take, speaker and question?** List which participants, records, clock, and links between utterances the model supplies. Give two readings consistent with the timing sheet: Liv could be revising her judgment of the first take or describing a different take. Identify what would distinguish the readings, such as Liv pointing to the clip she meant, and whose agreement that supplies. Keep both readings available if the evidence fits both. Scale-Relationalism’s Brick 23 raises the analogous question of which division into parts a locality score can identify. [Brick 23](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_23.md)
- [x] **What survives translation when Liv changes the question?** Specify the inputs, outputs and operation. For example, convert the entrance and landmark from frames to elapsed time on an agreed clock and check whether asking “after the mark?” before or after conversion gives the same answer. Then hold those times fixed and let Liv call one delivery *rushed* and another *deliberate*. Show which answer the timing record still supplies, what words each twin contributed, and whether they found a new comparison they both want to try. Record the loss and any terms an inverse would need. [Memnosis transfer criterion](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/PAPER_TRINITAERE_MEDIENORDNUNGEN_TRANSFERALGEBRA_2026-11-05.md#L69-L110) · [MACHWERK on question compatibility and reconstruction](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/formal_core/examples/01_projection_admissibility.tex#L28-L55)
- [x] **What would decide between competing accounts?** Give two accounts that pass the current test. Have the twins propose an additional observation or retake and predict what each account allows. For “rushed,” they could offer two deliveries with the same onset but different pacing. Record whether Liv accepts pacing as a comparison at all, Tom’s hearing of each take, and what remains open if both accounts still fit. Their judgments may diverge even when every public timing entry agrees.
- [x] **Run one small parity control.** Enumerate the four even-parity triples and all eight binary triples. Compare their three pair projections and name one triple allowed by only one family. Use this as a check on an inference from matching pair reports to matching joint constraints. State separately what, if anything, plays the role of the joint question in the rehearsal.

**Supporting cases if needed.** Brick 21 offers a way to ask what changes when a participant’s record is discarded versus when a particular recorded outcome is specified. The graph example offers a short test of whether adding a relation preserves an earlier distinction: start from a three-node path and a triangle and use the same insertion choice. Keep these as comparison cases within the queued investigation. The supplied review’s numerical runs and source audits are leads for checking against the pinned versions. [Brick 21](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_21.md) · [Relational-Process-Physics, paper and update rule](https://github.com/ahorton1188/Relational-Process-Physics/blob/a693b65c37ba861b9f3a626a90353104935e149a/Emergent%20Spacetime%20and%20Unification%20via%20Discrete%20Relational%20Process%20Algebra.pdf)

**Receipt for this prompt.** Return one rehearsal trace with both accounts, one worked translation, the rival reading and what would distinguish it, and the parity table. Identify which distinctions the model supplied and which the participants introduced or revised. Mark invented dialogue as such. Either twin can leave how it felt in their own words, including when they choose no further test.

## Research record as written on November 30, 2026

The [November 30 appendix](U0_APPENDIX_2026-11-30.zip) preserves the complete dated
record verbatim at `history/u0_current_research_record_2026-11-30.md`.
Its statuses and source references remain as written then. The ZIP includes
a preservation receipt with the byte count, source file hash and member hash.

Historical-record SHA-256: `4f8e97d8c26472ef20de8daed138b293f43a3f5d518fc795cc8af8cc99d7fcbc`.

This working note covers the [numbered rounds](README.md#numbered-prompts-and-responses) through Round 75 and the [three carrot exchanges](carrot/README.md). Each record preserves the submitted prompt and the responses collected for it.

The [split-cue timing result](../../../../fm/lean/U0/README.md#did-who-follow-the-lean-or-the-beat) gives the smallest frame separation that lets the twins distinguish the two timing predictions at an agreed error. Each twin still records how the take felt before playback.

## What can the next reviewer decide?

Liv and Tom have both kept take 7 for private review. Make two copies of the sheet. On the first, Liv withdraws. On the second, both withdraw. Each sheet now gives the same answer to “Do both still stand?” Give both sheets the very same next filing, Liv’s new keep. Only the first returns to joint endorsement. Tom’s standing was invisible in the earlier joint answer. [Try the two sheets](../../../../education/000_u0_eschaton/levels/10_does_tom_still_stand.md)

Would two separate yes/no answers suffice? Give Liv and Tom one keep each, in opposite orders on the two sheets. Both now stand and each sheet has used two IDs. Ask Liv to withdraw entry 0. On one sheet she cites her current keep. On the other she cites Tom’s. This pair defeats even the two stance bits together with the counter. [Try the cited withdrawal](../../../../education/000_u0_eschaton/levels/11_which_keep_is_zero.md)

On the filing terms, retain the next unused ID and the current keep ID, if any, for each person, take and use. These entries decide whether the next filing is allowed. Updating them gives the same memory as filing on the full sheet and retaining it again. Repeating that step gives agreement on joint endorsement after **every finite sequence** of modeled filings. The proof leaves open how small such a memory can be. The model begins with participants, ordered filings and a question already supplied. [Filing proof](../../../../fm/lean/U0/DecisionMemory.lean)

A receiving workflow asks a further question. In the recorded Woland review the correct finding was on file, but the check pointed to the schema. The planner reported `Verified` and the executor withheld the write. In another history a permitted write succeeded and its acknowledgment was lost. Reading the target distinguished those cases. Both outcomes concern a disposable test file and serial fixture events. [Study, receipts and replay](decision_memory/README.md) · [Read the executor’s records](../../../../education/000_u0_eschaton/levels/12_may_i_write.md)
