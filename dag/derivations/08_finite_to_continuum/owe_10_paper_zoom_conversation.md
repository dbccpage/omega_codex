# OWE-10 discussion — What shrinks when you zoom?

21 November 2026. The CODA discussion is transcribed below, starting with the question about Pontryagin. The source reading and paper calculation here answer the closing question. Source revision for the checked-in Omega Codex texts is 447152ae177badf34cf890346231051eee4df7b0.

## From a witnessed difference to an error bound

Put two marks on the paper. In the primitive Lean statement, if the relation used to witness a difference is irreflexive, a witness between the marks proves they are distinct. To measure an *answer gap* we must also say what reading the parties share, which question they want answered, and how they compare its answers. A fixed pair keeps its two answers as the paper is refined. What can shrink is the spread among answers **still compatible with one reading**. [Primitive witness theorem](../../../lean4/PrimitiveDifference.lean#L19)

| Original term | What it gives on the paper |
| --- | --- |
| CS-D3 and CS-T1 | Forgetting a fine reading recovers the coarse one. Each fine cell lies in a coarse cell. Its answer spread can stay exactly as large. A question already determined coarsely is determined finely. [Refinement](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs/coda_cs.md#L117) · [Descent](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs/coda_cs.md#L156) |
| CSQ-T1 and CSQ-T2 | Equal readings give a well-defined answer on the observed image if the query is constant there on each fibre. More generally, if a decoder answers this query with error at most $e_n$ everywhere at level $n$, two marks with the same reading have answers at distance at most $2e_n$, by the triangle inequality. A rate $e_n\to0$ for **one fixed query** forces these same-cell gaps to vanish. [Exact factor](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L119) · [Collision bound](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156) |
| CSQ-T3 and PC | A Lipschitz bound in the source metric helps when zoom also bounds that distance. The required control for metric completion is in the **presentation metric**. For every answer tolerance there must be a presentation tolerance that works for all pairs. This also tests close pairs across cell boundaries. [Source-metric theorem](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L202) · [Presentation criterion and converse](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L15) |
| Q-T4 and Q-T5 | For the square-root question the test at the midpoint preserves the bracket and each step halves its width. The midpoint error is at most half that width. This is an original, query-specific shrinking bound. [Midpoint bound](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L243) · [Bisection rule](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L275) |

## Two questions on the very same paper

Take the dyadic marks in the unit interval. On the same sheet, write either their square or the answer to “Is three times this mark greater than one?” All comparisons below can be done with integers.

**Square.** In a cell of width $2^{-n}$, any two marks $x,y$ satisfy $|y^2-x^2|=|y-x|(x+y)\le 2|y-x|\le 2^{1-n}$. Eleven bisections guarantee a gap at most $1/1024<1/1000$. The first inequality also controls pairs on opposite sides of a cell boundary. It provides PC directly with $\delta=\varepsilon/2$.

**Threshold.** At any level $n$, write $N=2^n$ and $k=\lfloor N/3\rfloor$. Mark the two quarter points of cell $k$,
$$
x=\frac{4k+1}{4N},\qquad y=\frac{4k+3}{4N}.
$$
Since $N-3k$ is 1 or 2, $3x<1<3y$. These two **interior** marks share the level-$n$ reading. They are $1/(2N)$ apart and their answers differ by 1. Thus refinement, shrinking cell width, and exact evaluation at every dyadic mark are compatible with an answer gap of 1 at every level. CSQ-T2 even gives an obstruction to decoding: any real-valued same-cell estimate for these two answers has worst error at least $1/2$.

To see why PC also tests **across cell boundaries**, move the threshold to $1/2$ and assign the boundary to the right-hand cell. One binary digit now answers the query exactly. Yet $1/2-2^{-m}$ and $1/2$ give opposite answers while their ordinary distance tends to zero. Exact decoding at finite resolution and continuity for the usual distance are different requirements on this same paper.

## Where the continuum enters

1. **Finite precision.** A rational inequality such as the square bound, with a finite zoom depth for each requested tolerance, already answers a finite-precision question. The proof quantifies over depths. It requires no state carrying an infinite reading.
2. **A completed mathematical answer.** Declaring the answers real-valued already supplies a continuum as the target. The rational paper example lets us defer that choice. Choose the metric on the actual presentation image. Form its metric completion by including all Cauchy names and identifying names whose distance tends to zero. Under PC the answers of any such name are Cauchy, and equivalent names give the same limit in a complete answer space. PC-1 and Q-T3 then give the unique uniformly continuous extension. An effective zoom procedure also needs a usable modulus. [PC-1](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L27) · [Archived Lean statement](../../../atlas/archive/070_witnessed_difference_programme/lean4/WitnessedDifference/PresentationCompletion.lean#L120) · [Q-T3](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L206)
3. **Which continuum and whose states?** Completing dyadic marks on the unit segment in ordinary distance gives the closed unit interval. To obtain the whole real line, Q-T2 completes all rationals in their usual metric and identifies that completion with $\mathbb R$. Changing the presentation or metric can change the object. To say that every resulting point is an original state requires a further realization term. The integer-thread example realizes every finite prefix and misses a prefix limit. [Q-T2](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L170) · [OWE-10 realization test](owe_10_tower_selection.md#L36)

The answer bound and the threshold obstruction above are proofs for all depths. An independent integer-arithmetic check verified both threshold readings and their shared cell for levels 0–127, and the square endpoint bound for all 4,095 cells at levels 0–11. These calculations exercise the examples. The archived theorem statements were read at the revision above. This discussion adds a written derivation.

## Where the decoder error comes from

**What a witness prices.** CSQ-T2 takes a decoder and a bound on its error at every possible state as inputs. Its original example uses the reading “even” for answers 2 and 4. A common estimate $z$ must miss at least one by 1, since $2\le |2-z|+|z-4|$. If those are all the possible answers in that fibre, the estimate 3 attains error 1. Another state answering 100 could carry the same reading. The observed pair would still prove the lower bound, but 3 would lose its upper guarantee. [Original theorem and worked fibre](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L190) · [Bound as an explicit Lean argument](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/lean4/Algebra.lean#L103)

For an exhaustive nonempty finite fibre with rational answers, rational estimates, and absolute error, the best worst-case decoder error is exactly $(\max q-\min q)/2$. The extreme answers prove the lower bound. Their rational midpoint proves the upper bound for every member. Over a finite sheet use this midpoint separately for each realized reading and take the largest fibre error. This conclusion uses the permitted estimates: if the answer and estimate must both be Boolean with unit disagreement loss, a mixed fibre has optimal error 1. A list of witnessed pairs gives an upper bound only with a coverage argument or a law applying to all other possibilities.

**When finite distinctions suffice.** On an exhaustive finite sheet suppose every pair with unequal answers is eventually separated. Take the largest of the first separating levels of those pairs, or level zero if the query is constant. Refinement preserves each separation, so every fibre at that depth has a single answer. This derives zero decoding error. On indefinitely many marks, pair-by-pair separation still permits a new bad pair at every depth. The threshold at $1/3$ above does exactly that. Choosing the query and metrics specifies how to test convergence. The separation or arithmetic proof supplies the guarantee.

### An exact bound from CODA's dyadic pairing

Fix a primal mark $k$ at level $j$. Its representative at level $m\ge j$ is $2^{m-j}k$. A fine probe $b$ reads it as
$$
\left[\frac{b\,2^{m-j}k}{2^m}\right]=\left[\frac{(b\bmod 2^j)k}{2^j}\right]
$$
in turns modulo one. Thus knowing the level-$j$ residue already gives **zero** answer gap for this question at every later finite stage. No infinite carrier is used. For $j=2$, the two fine probes 1 and 5 at order 8 both return $1/4$ on the transported mark 2. On the new fine generator 1 their answers are $1/8$ and $5/8$. That half-turn survives because we changed the mark being probed. [Original inclusion and pairing laws](../../../lean4/WitnessedDifference/DyadicPresentation.lean#L28) · [Two distinct lifts](../../../lean4/WitnessedDifference/DyadicPresentation.lean#L47)

### What changes when one question keeps every reading?

Here is a finite-horizon deduction. Take integer states, observe $m\bmod 2^n$, and ask one list-valued question with entries $v_j(m)=[m/2^j]$ for $1\le j\le H$. Fix $H>n$. For each coordinate choose a positive rational weight $w_j\le1$ and measure list differences by the largest weighted shorter-arc distance in turns. The exact largest answer gap in **each** level-$n$ fibre is
$$
D_{n,H}=\tfrac12\max_{n<j\le H} w_j.
$$
All coordinates through $n$ agree and no circle distance exceeds half a turn. For the opposite bound choose a maximizing $j$ and take the two integers $a$ and $a+2^{j-1}$ for any residue representative $a$ in the fibre. They agree modulo $2^n$, and their $j$th readings are half a turn apart. These are original integer states at finite levels.

For one schedule used at every horizon, this gives a criterion entirely about finite experiments. The pairwise gaps tend to zero uniformly in $H>n$ **if and only if** $w_j\to0$. With equal weights the gap is always $1/2$. With $w_j=2^{-j}$ it is exactly $2^{-n-2}$. The query entries and witnessed differences are identical. Only their contribution to the answer distance has changed. For an actual decoder, returning the list of the observed residue representative has worst error at most $D_{n,H}$, and any decoder in the given metric has worst error at least $D_{n,H}/2$. This proves the same vanishing criterion for decoder error without claiming its exact optimum. DER-67 supplies the finite arithmetic; the chosen list and its weights are terms of this comparison. Whether an original operational rule selects any such loss for a required query family remains an OWE-10 research question.

The scalar minimax argument was checked on all 31 nonempty subsets of five integer answers, searching half-integer estimates across their range. Exact finite enumeration checked the pairing identity in 10,795 cases through level 6 and the weighted list formula in 63 horizon/depth/schedule combinations, including nonmonotone weights. The displayed arguments prove the general statements. The [Fugu Ultra V2 prompt sequence](owe_10_fugu_ultra_v2_prompts.md) turns the remaining source and realization questions into separate proof tasks.

The [completed Fugu Ultra V2 run and independent review](evidence/owe_10_fugu_ultra_v2/README.md) records all ten replies, the exact finite character criterion, the decoder errors, and the countermodels that keep OWE-10 open.

## Conversation

The following exchange preserves the wording from the Pontryagin question through the follow-up about the origin of the error bound and the Fugu prompt sequence. Repository links are relative to this file. The answer to the last turn is documented above.

<details>
<summary>Read the conversation</summary>

### User

where does Pontryagin's ideas fit here?

### Assistant

Pontryagin’s idea enters OWE-10 at the passage from **a probe at one finite stage** to **one probe that works at every stage**. A *character* is a continuous homomorphism from a group to the circle $\mathbb T=\mathbb R/\mathbb Z$. It assigns each element a phase, and adding two elements adds their phases. The group of all such probes is the *dual*. Pontryagin duality says that for a locally compact Hausdorff abelian group, evaluating every probe at a point recovers the original group as its double dual. [Pontryagin duality theorem](https://people.math.harvard.edu/~elkies/M55b.02/pontrjagin.html)

**You can see the idea in the step from four slots to eight.** At stage $4$, probe $1$ reads $k/4$ turns. The inclusion sends $k$ to $2k$ at stage $8$. Both probe $1$ and probe $5$ at stage $8$ give the old reading on every included point, since $5(2k)/8=k/4+k$. The points map **forward** into the finer stage. The probes restrict **backward** to the coarser stage. A thread is one compatible choice of probe all the way up. [Original finite pairing](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L38)

The two OWE-10 models show what topology contributes to that picture.

| Topology on the same dyadic group $D$ | Which threads give continuous probes? | What does the double dual recover? |
|---|---|---|
| Discrete | Every compatible thread, giving the compact group $\mathbb Z_2$ | The original discrete $D$ |
| Inherited from the circle | Exactly the integer threads $x\mapsto mx$ | The circle. Evaluation embeds $D$ densely in it. |

The second row works because every continuous character on circle-topologized $D$ extends uniquely to its circle completion. The characters of the circle are precisely its integer frequencies. Here $D$ itself fails local compactness, so the dense embedding in the last column comes from the extension argument. [The reconstruction’s two duality calculations](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/lane_e_character_duality_completion.md#L163)

**The distinction for OWE-10 is between an available probe and a realized state.** With discrete $D$, the inverse-of-three thread is a genuine character. A system whose states are ordinary integers can reproduce every finite prefix of that character and still have no state realizing the whole thread. To exclude that system, the reconstruction needs a term identifying its states with the **full dual**, or requiring its state readings to contain their prefix limits. Pontryagin tells us exactly what the full dual contains once the group, topology, and circle-valued probes are supplied. Whether the reconstruction itself supplies those terms is the open bridge. [Integer-thread countermodel](../../../lean4/FiniteToContinuum/Owe10TowerSelection.lean#L167)

### User

Yeah, so I said search, obviously can free transforms and I was explaining Heisenberg's uncertainty principle on tweet last night. So I was thinking K and X. Made me laugh there for a second. Sometimes physics and math is easier than you think. Now I was trying to figure out, I have this Coda system. I call it the calculus of obstruction to sentence authority and it was like the level, the third time I tried to do this a few months ago, seven, eight months ago. And I have this, I have the continuum shadow and then a bridge from the continuum shadow to the continuum. And I have the continuum. And I had Punch Dragon for like a month or two, about three, four months ago trying to figure out how to close my, these presentations I have, like how to close them into it. And I still don't know. I can't see it in my head, like how to close what looks like a map, which like a piece of paper. How does it close to infinity? Or the real number system? And so I thought, well maybe the real, maybe finite is all there is. And the shadow, I have the shadow going the wrong way

### Assistant

I think you’re seeing two arrows, and CODA has a place for both. **A shadow goes from a finer reading to a coarser one.** Both readings can be finite. A street map can forget which side of the street you’re on without either map having infinitely many points. That’s already how your Continuum Shadow layer defines *forgetting*. [CODA-CS definition](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs/coda_cs.md#L80)

**Completion starts with a different question.** Here’s how I’d draw it on your piece of paper. Mark $1$ and $2$. Bisect the interval. Square the midpoint. Keep the half whose endpoints have squares on opposite sides of $2$. The first few marks give you

$$
[1,2]\ \supset\ [1,\tfrac32]\ \supset\ [\tfrac54,\tfrac32]\ \supset\ [\tfrac{11}{8},\tfrac32]\ \supset\ [\tfrac{11}{8},\tfrac{23}{16}].
$$

Every decision uses integer arithmetic. You can make every cut without already having $\sqrt2$ on the paper. After $n$ cuts, the width is $2^{-n}$. **The paper never has to grow. The uncertainty in the location shrinks.**

In the usual metric, completion treats two sequences of marks as naming the same point when the distance between them tends to zero. This sequence names the positive number whose square is $2$. Allow **all** rational Cauchy sequences on the whole line, with that same rule of agreement, and the resulting space is $\mathbb R$. The word *all* is where the infinite mathematical commitment enters. [CODA-Q on completing the rationals](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L170) · [MIT notes on metric completion](https://math.mit.edu/classes/18.785/2018fa/LectureNotes8.pdf)

Your **CS-to-Q bridge** asks something more specific: *What answer do you want the map to preserve?* If I want the location within a millimeter, can you tell me how fine a reading suffices to guarantee it? If you can do that for every requested tolerance, the answer extends uniquely to the completed presentation when its answer space is complete. OWE-10 asks the further question of whether every resulting point corresponds to an actual state. The integer-thread example shows how the extension can work while that identification still fails. [Your presentation-completion criterion](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L15)

And your $x,k$ laugh makes sense. On a ring of **eight sites**, $x$ labels a site and $k$ labels a phase pattern around the ring. Put all the amplitude on one site and its Fourier transform has equal magnitude in all eight $k$-modes. Pontryagin’s idea is already there on those eight sites. [Finite character pairing](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L38)

So I’d keep your shadow arrow. What I’d leave open is **what casts it**. A finer finite observation is enough to cast a coarser shadow. Your bridge can then establish which answers survive refinement. Whether the world realizes every point of the resulting continuum is a separate claim, and CODA lets you say exactly where that claim would enter.

### User

This is where I look at, haven't done it for a while, but the idea of a presentation or even a witnessed difference. And I'm like, how can I take a presentation and get it to close? I guess it's this, you know, I always struggled with the idea of the limit. I almost dropped out of calculus because they started with the limit. And now I teach calculus. I just, I literally teach calculus in like four minutes. I teach, I say, okay, zoom in on this line. There's a nonlinear part, call it R of h. Put an h over that. Put m of h divide that by. Then the other, you know, you know what I'm saying? F, there's f of x, there's a point, move it h, blah, blah, blah, blah, blah. Then so I go, when you, very local linear is what you're looking for. And the rest of it's shit if you want to, if you want to get it back, you're going to get the function plus you're getting a bunch of Cs, right? So then you take, then the limit's easy, right? And then the fundamental theorem of calculus is the f of b minus f of a, blah, blah, blah. Simple, simple, simple. My point is no matter how much you zoom in, the human brain's like, nah, I didn't get that, nah, I didn't get that. So I never studied topology in like graduate school. So I still don't know how you can say it absolutely gets to some two to the L f naught. How to say? Set? Like how does it become a continuous function? That would be the opposite of calculus. I always hated Zeno. Zeno is like, well, the rabbit only half and then half again. I was like, well, how does the rabbit even fucking move, right? Because he's got to go half of the distance that he's going to go. I'm not the first person to ask that, but when I think about presentation as a piece of paper, a map, right? I just can't figure out how in the fuck to close it unless I just turn it into calculus and just say, aha! And that's what I usually do. I just say there's a linear part, yeah, throw the rest out. Okay, now let's go on with our life

### Assistant

I’d start exactly where you start your calculus lesson. You write $f(x+h)=f(x)+mh+R(h)$. The move that earns you the right to throw away $R(h)$ is that you can tell me **how far to zoom** to make $R(h)/h$ smaller than any error I name. I say “one thousandth,” and you owe me a finite answer. That’s the part of a limit you can actually put on the board.

Now take your piece of paper. Mark $0$ and $1$, and keep bisecting. On every mark $x$, write the answer $x^2$. So far you’ve only ever written on finite grids. **How can those readings define a continuous function between the marks?**

Your own algebra does it. For any two marks on the page,
$$
|y^2-x^2|=|y-x|(x+y)\le 2|y-x|.
$$
Say I want the answer to within one thousandth. Eleven bisections give a cell of width $1/2048$. Any two marks inside it, **including any marks you’ll add tomorrow**, have squared readings less than $1/1000$ apart. That last part is what a proof gives you that staring harder at the paper never could.

Now imagine two people refining toward the same location using different marks. The inequality forces their answers together. In the completed number system, their readings therefore name **one answer for that location**. That makes the rule a function. The same inequality still holds between completed locations. That makes the function continuous. There’s no final zoom where the ink turns into a real number. The completed point is defined by treating approximations whose distance tends to zero as names for the same point. [CODA’s presentation-completion theorem](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L15)

Here’s where **witnessed difference** comes back in. On the *same paper*, change the question to “Am I past $1/3$?” Write $0$ below it and $1$ above it. Every finite mark has a perfectly definite answer. Yet however tightly you bracket $1/3$, you can exhibit two marks inside the bracket whose answers differ by **one whole unit**. That pair witnesses the obstruction. The grid supports a continuous extension of the square reading. It cannot support a continuous extension of this yes-or-no reading across $1/3$.

And if the phrase you were reaching for was **“two to the aleph-naught,”** $2^{\aleph_0}$ counts the possible infinite left/right paths when you allow *all* of them. Each finite path is printable on your paper. Taking the whole family is a mathematical choice. Whether the world realizes every one of those paths is still open in OWE-10.

So the question I’d put on your board is **“What difference in the answer can still survive this zoom?”** For the square, you can bound it before you draw the next mark. For the threshold, you can keep exhibiting it forever. That’s your bridge in terms you already teach.

### User

Okay, take that back to CODA. Start with a witnessed difference on my paper. What in the original terms actually forces the answer gap to shrink as I zoom, and where would I have to put the continuum in myself? But we need to record this conversation somwehere

### Assistant

I saved our conversation from the Pontryagin question through your paper-and-calculus example, together with the source references and the proof. It’s linked from OWE-10 in the local checkout. [Read the conversation](#conversation) · [Read the derivation](#from-a-witnessed-difference-to-an-error-bound)

**Start with two marks.** You witness that they differ. Zooming can let you tell which mark you’re looking at. Their answers haven’t changed. What can shrink is **the range of answers still possible given what you can see**.

CODA has an exact result for that. Suppose that at zoom level $n$, you can answer one fixed question from the visible reading with error at most $e_n$. If two marks still look the same, your decoder gives them the same estimate. Each true answer is within $e_n$ of it, so their gap is at most $2e_n$. **If you prove $e_n\to0$, you force the gap to shrink.** Refinement alone only puts you in a smaller cell. [Original CSQ-T2 collision theorem](../../../atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156)

You can see the distinction on one sheet. Ask for $x^2$ on the unit interval, and eleven bisections force the answer gap below one thousandth because $|y^2-x^2|\le 2|y-x|$. Ask instead “Am I past $1/3$?” and at **every** zoom you can put two dyadic marks strictly inside the same cell, one on either side of $1/3$. Their answers stay a full unit apart. The paper and the zoom are identical. The question determines which bound you can prove. [Both paper calculations](#two-questions-on-the-very-same-paper)

**You put the continuum in when you choose what counts as close and take all Cauchy approximations in that metric as names for completed points.** CODA’s PC-1 then asks whether sufficiently close presentations give sufficiently close answers, including across cell boundaries. If they do, and the answer space is complete, the answer extends uniquely. Declaring the answers real-valued supplies a continuum on the answer side from the outset. Claiming that **every completed point is a state you could actually witness** takes one further term. That is the step OWE-10 still owes. [Original PC-1 statement](../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L27)

### User

Okay, go one step earlier. Where does CODA get that error bound from? Can the witnessed differences on my paper force it to go to zero, or am I putting that in when I choose the metric and the question? Add that to the record too. And if they're struggling to close OWE dash ten, is create a a set of prompts that are small enough but grow towards the answer. And I can send them to Fubo, what's it, Fubo whatever, Ultra V2. I've got a lot of API credit over there. I want to use that. Fugu, not Fubo. I think you could help us solve this while we're looking at this thing

</details>
