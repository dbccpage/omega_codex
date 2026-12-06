U0 — what can we learn from a zero?
<!-- markdownlint-configure-file { "MD013": { "tables": false } } -->Someone tells you, “I was present. It was meaningful. I remained silent.”
Take them at their word. What does their silence settle about the
encounter? That question matters to U0, our working name for whatever, if
anything, has to hold for there to be anything at all. Keep the listener
in mind as you try the comparisons below.
Primitive Difference
Primitive Difference ($\Delta$) is one cut, “this and that,” with neither
side privileged. Exchanging its two sides preserves the cut. Identifying
them erases it.

We write <> to point to that distinction. The two places in its
description can concern the same person. You heard the line before the
joke landed, and you heard it when it did. The difference in how you heard
it can matter even though there was one listener throughout. Your telling
supplies which hearing came first and what brought about the change.

Give the two places temporary labels, 0 and 1. Give the answer 0 when a
place is compared with itself and 1 when it is compared with its
counterpart. Those choices fix the entire table.
$\Delta$	0	1
0	0	1
1	1	0


This is exclusive OR, written Bool.xor in Lean. You can swap the names
0 and 1 on both inputs and get the same four verdicts. The directionless
Lean model supplies the two places and a way to exchange them. Whether
the written sign licenses such an occurrence is a separate, open claim.
[Binary comparison](../../omega_codex/lean4/PrimitiveDifference.lean) · [Directionless model](../../omega_codex/lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean) ·
[Open occurrence question](../../omega_codex/dag/derivations/owe_05_occurrence_license/README.md)

Which Delta do we use in an encounter? The participants supply the
terms $T$ for the question they are asking. Write $D_T(a,b)$ for what
their comparison returns and $Z_T$ for what counts as zero. A completed
check gives $\Delta_T(a,b)=0$ when $Z_T(D_T(a,b))$ holds and
$\Delta_T(a,b)=1$ when it establishes $\neg Z_T(D_T(a,b))$. A missing
answer or an inconclusive check leaves the value open. These are pairwise
verdicts. To realize one common cut across the presentations, we need
a label $q_T(a)\in{0,1}$ for each presentation such that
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
Which box can you cross off?
A friend opens a box and sends you one word, EMPTY or NONEMPTY.
Suppose the inspection would find a passport anywhere in this box. Which
message lets you cross the box off your search list?
What your friend finds	What you receive	Passport actually there?
Nothing	EMPTY	No
Keys only	NONEMPTY	No
Passport only	NONEMPTY	Yes
Keys and passport	NONEMPTY	Yes


Cross it off on EMPTY. A passport would have produced NONEMPTY.
The keys-only row explains why NONEMPTY leaves the passport question
open. It also shows how an absent passport can go with a positive mark.
What if your friend only read an old label on the lid? You would want a
receipt of the inspection, including whether they checked the hidden pocket.

Here is the notation. A case $a$ is a box with particular contents under
this inspection. $R(a)$ is the claim “the passport is in that box.”
$\pi(a)$ is the report. $Z(\pi(a))$ says the report counts as zero, here
EMPTY. “Zero excludes the passport” and “a passport rules out zero”
both cross out the very same row — passport present, report EMPTY.
\[
\bigl(\forall a,\; Z(\pi(a)) \Rightarrow \neg R(a)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall a,\; R(a) \Rightarrow \neg Z(\pi(a))\bigr).
\]
“For every case” ranges over the inspections our terms cover. Reversing
the wording costs no new evidence. To cross out that row you need grounds
that the inspection would detect a passport whenever one was there.
Did Alice attend?
1. The attendance sheet never reached you. You have no result for Alice.
2. You checked her cell on the right sheet and found it blank. That is a
   checked zero for her mark. Could Alice have arrived without signing?
3. You also established that everybody who came that day was marked.
   Now the blank excludes her attendance. A notice saying everyone
   should sign tells you the policy. You need grounds that it worked.
Let $R$ mean Alice attended and $M$ mean she was marked. A sheet that
covers every attendee gives $R \Rightarrow M$. It could still contain an
extra name. A sheet on which every name is genuine gives $M \Rightarrow R$.
It could still omit Alice. Which guarantee do you need to trust a blank?
The first. A checked blank gives $\neg M$, and coverage then gives
$\neg R$. Which guarantee lets you trust a positive mark? The second.
Can you hear a rhythm in the number three?
Tap these patterns. Each column is one beat. X means tap and a dot means
wait. Which gap is longer in each row?
X X . . X
X . . X X
A friend in another room receives only the count, 3 both times. The
longer gap comes second in the top row and first in the bottom row. Any
single choice of “first” or “second” based on that count fails on one row.

A decoder is a rule for recovering a particular answer from a report.
Two cases with the same whole report and different correct answers
defeat any exact decoder for that question. You can find such a pair in
the passport table. With only NONEMPTY in hand, which two rows would you
choose? Keys only and passport only will do.

A fibre, written $\pi^{-1}(y)$, is the group of all cases giving report
$y$. Rereading “3” might reveal something you missed, such as the fact
that the count is odd. Printing “3” larger still leaves both rhythms in
one group. Send the beat positions and your friend can recover the longer
gap. An accurate itemized list does the corresponding job for the passport.
When do two sandcastles count as the same?
Compare two castles by width. Let $D(A,B)$ be their absolute difference
in width and let $Z$ select a difference of zero. We write $A \sim_Z B$
exactly when $Z(D(A,B))$ holds. Two 10 cm castles agree under this rule
even if one has a tower and the other has a moat. Seeing the agreement is
already recognition. Here we compare a pair of widths. In the box example
we classified a single inspection report.

Change just the rule. Count widths within 1 cm, including exactly
1 cm, as zero difference. Line up castles measuring 10, 11, and 12 cm.
The first two pass. The last two pass. Do the end two pass? They differ by
2 cm. Put all three in one group and “every pair in here counts as the
same” would give a wrong answer.

To put the castles into disjoint classes whose label equality reproduces
every verdict, each item must match itself (reflexivity), a match must
work in reverse (symmetry), and matches must carry along a chain
(transitivity). The tolerance rule fails the third test. It still gives
a verdict for each pair. You could never
recover all three verdicts by assigning a single label to each castle and
checking labels for equality. The first two matches would force all three
labels to agree. Equality of reports does pass all three tests. Its
classes are the fibres, and together they form a quotient.

Try a different relation on mailboxes 0 and 1. The entire delivery record
has one entry, from 0 to itself. “Every mailbox sent to itself” fails at 1.
“No mailbox sent to itself” fails at 0. This relation is neither reflexive
nor irreflexive. Each word makes a claim about the whole set. To infer
that a sender and a recipient are distinct, one sufficient extra rule is
that nobody can send to themselves. You would need grounds for that rule.
Does every job require the same tool?
A work card requires only a key for opening a drawer and only a pen for
signing a form. Every job requires some tool. Can you name one fixed
tool required by both? Now imagine a card with two signatures, both
requiring the same pen. “Each job requires some tool” fits both cards.
In $\forall j,\exists t,\mathrm{Required}(j,t)$ you may choose a tool
for each job. In $\exists t,\forall j,\mathrm{Required}(j,t)$ the one
tool you choose must be required for every job.

Say, “This job needs no hammer.” Speaking supplies an utterance. Your hand
can still be empty. Now say, “Nothing is happening here, including my saying
this.” The very act supplies one happening on the occasion you called empty.
Whether that occasion had to occur is open. The sentence “that card is
blank” offers another test. There’s ink in the sentence. Is there ink on
the card it describes? You would have to look at the card.

Lean can check the local step in one line.
example {A : Type} (a : A) : Nonempty A := ⟨a⟩
Read (a : A) as “give me an example of this type.” The proof ⟨a⟩
holds up the example you supplied. If $A$ stands for acts on this occasion,
connecting that example to an actual act is part of the interpretation.
What did the listener’s silence settle?
On the terms of the truthful testimony, the listener gave no spoken reply
during the encounter. They could have felt relief at the last chord and
noticed that relief in silence. To use silence to exclude such noticing,
you would need grounds that every instance of it would have produced
speech. Which part of the testimony gives you that guarantee? All three
sentences fit someone who quietly noticed.

Here meaning includes what the last chord signifies for the listener.
Its arrival might bring relief after a phrase that kept them in suspense.
Two listeners can recognize the same note and have different things to
say about its arrival. What each brings to the exchange, perhaps a hummed
phrase or a few words about the relief, is a presentation to the other.
Which distinctions it carries depends on the comparison they make. A
receipt records what the participants actually checked on those terms.
“I am” and “I was and now am”
Jeremy describes what he means by presence in his own words.
What it feels like to be present without internal dialog or external
stimulus is a state of awareness alone. I am.

For Jeremy, self-witness means awareness is already present to him in
the quiet. “I am” gives him words for it. He can be aware without saying
that sentence inwardly or turning to watch himself be aware.

His words for a felt encounter are “I was and now am.” The same “I”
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
Getting the airport joke together
Jeremy’s identical twin hears the airport story afterward. Given the
history they share, Jeremy generally expects his brother to get the whole
meaning if he knows Russian, and to miss something essential if he doesn’t.
His brother might supply an association Jeremy was about to explain.
Jeremy hears that his brother has caught the joke, and his brother hears
in Jeremy’s reply that he has understood him too. They decide between
them when their understandings are, in Jeremy’s words, “equal or close
enough to equal.”

The ChatGPT reading Jeremy shared calls the way the conversation ends
closure. The brothers might get bored because they both got the joke ten
minutes ago. They might also get bored while they still disagree, or get
distracted before finding out. Equanimity names how they can feel about
leaving the matter there. They can be at ease with a difference still
open. Jeremy can be satisfied that his brother got the whole point of the
story. As he puts it, “We never establish equality of stories or shared
feelings.”
When did his brother get the joke?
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
One way Jeremy can tell that his brother gets this joke is to hear what
his brother changes in retelling it and what he knows to keep. That gives
the brothers more to go on than the length of the pause.
How do you learn where to stand?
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
child feel through the arm he takes (embodied)? What does the gathering
at the door make possible (embedded)? How do the aunt’s turn and his
answering movement become an offer of comfort between them (enactive)?
The fourth question, about extended cognition, asks more. Imagine the
aunt regularly marking the order of service and tracing the entries with
her finger to keep her place. Does that practice make the marked page part
of how she remembers what comes next? We would need to know how she uses
it. Simply finding a booklet in the pew tells us little.
Newen, de Bruin, and Gallagher on 4E cognition

Bring that back to the twins. Up close Jeremy might catch his brother’s
grin and skip the explanation he was about to give. On the phone he might
continue until his brother speaks. The setting can change how they come
to understand each other, as well as which part anyone can time. In a
study of conversation in ten languages, replies with a visible component
began earlier on average than replies given by voice alone. For U0, a
timing receipt should say what started the clock, what stopped it, and
what the participants could see or hear. The further question when did
it click for him? calls for his account, too.
Stivers and colleagues’ turn-taking study
Where the inquiry stands after seven rounds
Round 3 left two readings of U0 in play. One starts with occurrence. The
other proposes a difference that belongs to an occurrence and makes it
this occurrence. The denial gives an occurrence here. For its meaning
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
Round 4 review

Round 5 asks about two fingertips that both earn the word “wet.” While
the pads are touching, does one feel more like a spreading film? Suppose
the person learns that a cooler pad usually holds less water, and their
estimates of actual water reverse. On equally damp test pads, does the
spreading feel still follow the cooled side? That split would support a
contribution of cooling to this person’s felt dampness. Both answers
proposed experiments. Why the contact feels wet remains open.
Round 5 review

Round 6’s imagined exchanges give the brothers ways to use and correct a
telling together. Astra’s twin proposes holding a menu as the passport;
Jeremy accepts and adds a cue for returning it. Fugu’s brothers accept a
distinction concerning the recipient’s opportunity to answer back and
use it in several imagined cases. These are shared uses established or
renewed in the exchange. They do not date either brother’s first private
insight or establish that getting it felt the same to both.
Round 6 review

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
Research record as written on November 30, 2026
The complete dated record is preserved verbatim in
U0_SNAPSHOT_2026-11-30.zip,
under history/u0_current_research_record_2026-11-30.md. Its original
statuses and source references remain as written then. The archive also
contains its preservation receipt and the prior archive manifest.

Historical-record SHA-256:
4f8e97d8c26472ef20de8daed138b293f43a3f5d518fc795cc8af8cc99d7fcbc.

This working note carries the current account through Round 7. Exact sent
prompts and full answers remain in the corresponding round records.