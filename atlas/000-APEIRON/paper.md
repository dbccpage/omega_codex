# Apeiron I · When does a distinction become necessary?

*First working paper · Omega Codex*

## Abstract

A lamp is dark after one press and dark after two. Press once more from each position and the answers differ. What must a record keep if it is to stand in for the history of the experiment?

We begin with instructions that two parties can repeat and reports they can compare. We construct a predictive object as the answers that survive every permitted continuation. We give exact conditions for forgetting a distinction, adding a test or operation, and multiplying the resulting objects. For a lamp that flashes every third press we quantify how much memory it takes to imitate the pattern and then depart from it. If the first disagreement is a missed flash at index $N\ge 3$, the smallest deterministic rival has exactly $N-1$ reachable records. Finally, two different translations of a single instruction agree on the entire infinite trace. A further test distinguishes them after one use.

The construction uses classical ideas from automata theory. Its purpose in Apeiron is to locate the point at which a representation becomes necessary **on stated terms**, and to tell that point apart from the choice of a name, a language or a foundation.

## 1. A mark, a return, a demand

One party presses. Another writes down whether the lamp lights. They agree where to start, what counts as another press, and how to compare two reports. They can repeat a history from the start. Here is their log, with the initial report at position zero.

$$
1\quad 0\quad 0\quad 1\quad 0\quad 0
$$

Suppose the writer hands over just the latest mark. For the task “report the lamp now”, that is enough. For “report the lamp after one more press without consulting the device”, a handover of $0$ can demand either answer. Nothing about the mark has changed. The demand has.

Write $a$ for a press and $\epsilon$ for the empty history. Rearrange the same six readings into overlapping windows.

| History | Now | After $a$ | After $aa$ |
|---|---:|---:|---:|
| $\epsilon$ | 1 | 0 | 0 |
| $a$ | 0 | 0 | 1 |
| $aa$ | 0 | 1 | 0 |
| $aaa$ | 1 | 0 | 0 |

The middle two rows give a **witness against a merger**. A receiver given the same record for both histories must answer the same way on the same instruction. One answer will be wrong. In contrast, equality of the first and fourth rows on this page gives permission to merge them only for the displayed questions. Their unprinted columns may differ.

This asymmetry is the starting point of Apeiron. One witnessed disagreement can rule out an identification. To license one, we must say which further questions count and why the agreement covers them.

### In what sense is this before types?

Before we introduce a mathematical object called a *phase*, the parties can already expose the failure of a one-mark handover. Neither party has to name a state space, an identity type, a morphism or a higher cell to perform that comparison. They do need registration, a way of comparing marks, repeatable instructions, an order of performance and enough retention to put two trials side by side. Even the distinction between a press and a report costs something here.

“Before” designates this order of justification. Our account of the trials uses ordinary mathematics. Lean uses types, equality, induction and, in some proofs, quotients to check that account. We have supplied a language in which to discuss the formation of another language. The origin of comparison and the ability to repeat an instruction remain open.

The working thought behind Apeiron is that mathematical necessity arises where our distinctions prove insufficient for further distinction. The lamp gives that thought a precise limit. If the parties give up prediction, the need for a third record disappears. If they keep prediction, no change of notation makes two records enough. The necessity belongs to what they have undertaken to do together.

## 2. From a history to an object

Let $A$ be the permitted instructions. In the simplest presentation a history is a finite word $h$ over $A$, and $o(h)$ is the report. We assume a definite answer after every permitted finite word. Several tests can be packaged as a tuple of reports. The six marks in Section 1 alone do not supply such a total rule.

A **row** records the answers to all future questions. Put

$$
R_h(w)=o(hw),\qquad
h\sim k \quad\Longleftrightarrow\quad
\forall w\in A^*,\ R_h(w)=R_k(w).
$$

We call the row an object for this task and write $[h]$ for the class of histories with row $R_h$. The two entries in the log at $h$ and $k$ remain separately addressable even when their rows coincide. This respects the distinction between an index and an observation profile in [TFQ-0452](../../dag/derivations/02_genesis/tfq_0452_identity_is_index_not_profile.md#L9-L14).

**Proposition 1 (formation and elimination).** Equality of rows is the coarsest equivalence that preserves the current report and survives each instruction. A handover $c(h)$ suffices to recover every future answer exactly if and only if

$$
c(h)=c(k)\ \Longrightarrow\ h\sim k.
$$

**Proof.** Equality of functions is an equivalence. The column $\epsilon$ gives the current report. Reading column $aw$ gives $R_{ha}(w)$, so equal rows have equal successors. Conversely, take any relation preserving the current report and surviving each instruction. Induction along $w$ leaves the two final histories related, hence their reports agree. For the handover, a decoder gives a single answer for a given record and continuation. Conversely, assign to each attained record the row of any history producing it. The implication makes the assignment independent of the history. This also proves uniqueness on attained records. $\square$

The operation induced by $a$ is now forced on the rows.

$$
D_a(R_h)=R_{ha},\qquad (D_aR_h)(w)=R_h(aw).
$$

The raw press was supplied. Its action on predictive objects has been derived. Counting attained records, every exact handover needs at least as many values as there are distinct rows. The rows attain this bound. We have priced neither the work of finding a row nor the length of a proof of row equality.

There is a subtlety if the receiver must **update the very same encoding**. Then $c(h)=c(k)$ must also imply $c(ha)=c(ka)$ for each $a$. For a constant lamp, a record that singles out exactly length two decodes every answer. Lengths zero and one share a record but their successors do not. Dropping the length flag entirely gives an updatable one-record system. Thus a redundant distinction can itself make updating harder.

### When can two objects be composed?

Appending a given word acts on rows. It takes a further argument to use a *row* in place of that word.

**Proposition 2 (product).** The rule $[h]\cdot[k]=[hk]$ is well defined precisely when

$$
x\sim y\ \Longrightarrow\ px\sim py \quad\text{for every prefix }p.
$$

**Proof.** A product permits substitution in its second argument, giving the condition. For sufficiency, replacing $h$ by an equivalent history preserves the row after $k$ by Proposition 1. Replacing $k$ then uses the prefix condition. Associativity and the unit $[\epsilon]$ follow from concatenation. $\square$

For a report that says whether a word ends in $ab$, the histories $\epsilon$ and $b$ have identical futures. A one-letter continuation cannot complete $ab$ from either, and a longer continuation supplies its own last two letters. Yet prefixing $a$ gives $a$ and $ab$, with different reports. Prediction has given us objects and actions, while the proposed product fails. This is a concrete reason to justify composition separately. There is no claim here that higher coherence follows from observation.

## 3. Revision of the terms

Use a more general presentation for this section. A raw position $x$ can be a history, a log entry with private notes, or a state of a supplied machine. Write $x\cdot w$ for the result of executing $w$ from it. The same proof as in Proposition 1 works with $R_x(w)=o(x\cdot w)$.

Keep the old instructions and report. Offer a new instruction $b$ and a further reading $t$. Let $\sim_+$ compare the paired report $(o,t)$ after every finite mixture of old and new instructions.

**Theorem 3 (revision).** If $x\sim_+ y$ then $x\sim y$. The two relations coincide exactly when both conditions below hold for every old pair $x\sim y$.

1. The readings agree, $t(x)=t(y)$.
2. The proposed successors agree on the old terms, $b(x)\sim b(y)$.

**Proof.** Restrict to old words and project to $o$ to get the inclusion. If the relations coincide, the empty word forces the first condition and the word $b$ followed by any old word forces the second. Conversely, the old relation already survives old steps. The two conditions make it exact for the paired report and stable under the new step. Proposition 1 applies to every mixed word. $\square$

A failure tells us what to do. If a test disagrees, keep the two records apart or withdraw the test. If two successors disagree on an old column $w$, the new column $bw$ exposes the defect. When neither fails, both additions can be implemented on the old rows. Reading the theorem backwards gives a deletion test. Compute sameness using the reduced vocabulary and check the removed operations and tests against that relation.

For example, suppose the lamp also has a concealed switch. Ordinary presses leave the switch untouched and the visible cycle ignores it. A new instruction sets the phase to a flash or to darkness according to that switch. Two copies of the same old phase now demand different answers. A name for the switch is optional. Some way of carrying its effect is compulsory if the instruction stays.

For a finite, completely given transition table, one can start with blocks of equal reports and repeatedly split a block when successors under a letter lie in different blocks. Every strict split increases the block count, bounded by the number of positions. At stability Proposition 1 certifies the result, since no split ever separates equal full rows. On a partial log a missing successor is a missing measurement. Treating it as an ordinary output would change the experiment.

## 4. How long can a rival agree?

Let $f_n$ be the lamp after $n$ presses and $r_n$ the record at that point. Our comparison class consists of deterministic devices started once, with one input letter, a fixed report for each record and a fixed successor for each record. Equivalently,

$$
r_i=r_j\quad\Longrightarrow\quad
f_i=f_j\ \text{ and }\ r_{i+1}=r_{j+1}.
$$

We count **distinct reachable records**. An external clock that can change the answer would have to be included in the record.

**Proposition 4 (the four-mark constraint).** The prefix $1001$ requires at least three records. With at most three, it forces $r_{n+3}=r_n$ for all $n$.

**Proof.** The first report separates $r_0$ from $r_1$ and $r_2$. If $r_1=r_2$, then $r_2=r_3$, contradicting the last two reports. The fourth report is bright, so the only possible return among these three records is $r_3=r_0$. Repeating the same instruction propagates this equality. $\square$

Let $P$ denote the resulting pulse $100100100\ldots$. The three rows are realised by a cycle with one bright position. For a one-letter alphabet every prefix can be moved to the end, so Proposition 2 applies. The row product is addition of press counts modulo three. This is where $\mathbb Z/3\mathbb Z$ enters the construction. The record bound, or another justification of periodicity, does real work.

For the log in Section 1, keeping “now” and either future column preserves all three displayed distinctions. Keeping “now” alone loses one. Without a bound on memory, even all three columns together permit a lamp that never lights again after the second flash. How much extra memory would that explanation cost?

### A bound from the first failed prediction

**Lemma 5.** Fix a rule $F$ predicting a bit from the preceding $d$ bits. Write $W_i=(f_i,\ldots,f_{i+d-1})$. Suppose $F(W_i)=f_{i+d}$ for every $i<k$, and $F(W_k)\ne f_{k+d}$. Then $r_0,\ldots,r_k$ are pairwise distinct.

**Proof.** Suppose $r_i=r_j$ with $i<j\le k$. Advance both copies by $k-j$ steps. The record at $s=i+k-j<k$ now equals the record at $k$. Determinism makes the next $d$ reports equal in pairs and also equates the reports at offset $d$. Hence $W_s=W_k$ and $f_{s+d}=f_{k+d}$. The same prediction would have to succeed and fail on the same input and target. $\square$

**Theorem 6 (cost of missing a flash).** Suppose a rival agrees with $P$ at every index below $N\ge 3$ and disagrees at $N$. It needs at least $N-1$ reachable records. If $P_N=1$, the minimum is exactly $N-1$.

**Proof.** The pulse obeys the two-bit rule

$$
F(u,v)=\neg(u\lor v).
$$

Indeed its successive input pairs are $10,00,01$, with outputs $0,1,0$. The first failed window of the rival starts at $k=N-2$. Lemma 5 forces $k+1=N-1$ records.

For sharpness, a flash at $N$ has two dark predecessors. Take records $0,\ldots,k$, report $P_i$ at record $i$, advance by one until $k$, then stay there. The record at time $n$ is $\min(n,k)$. It reports both dark predecessors correctly and stays dark at $N$. All $k+1$ records are reached. $\square$

At $N=6$ the rival can use the path $0\to1\to2\to3\to4\to4$ with labels $1,0,0,1,0$. This gives a finer answer than fitting the shortest cycle. **Every fitting device with at most four reachable records must flash next. With five, both answers are possible.**

As an independent finite check, name records in order of first visit. With $n$ reachable records the first repeat must return from $n-1$ to some $j<n$. For the sizes below, the sample fixes the label of every visited record. Enumerating these return points exhausts the class up to renaming.

| Reachable records | Return points fitting $100100$ | Corresponding bit at index 6 |
|---:|---|---|
| 1 or 2 | None | — |
| 3 | 0 | 1 |
| 4 | 1 | 1 |
| 5 | 1, 2, 4 | 0, 1, 0 |

The bound measures the memory needed for a late departure from an observed regularity. It places no probability on the next flash. A preference for fewer records is an additional choice.

## 5. One instruction in two languages

Now let the spelling of the instruction vary. A left device accepts $a$. A right device accepts only $p$ and $q$. The parties seek a common instruction $s$ that the left will implement by $a$ and the right by a fixed word. A successful translation must agree on the lamp after every number of uses from reset. Each use begins where the previous one ended.

The parties have already agreed to seek one repeatable instruction, to start from reset and to compare lamps. What they have yet to discover is whether a sequence of right-hand instructions can play that role, and whether the observations select just one sequence.

### An exact condition for revising a translation

For arbitrary raw positions $x$ on the left and $y$ on the right, write $x\,M\,y$ if their reports agree after every word of the shared instructions, each interpreted on its own side. The native alphabets and positions may differ.

**Theorem 7 (bilingual extension).** Add a shared instruction implemented by $b$ on the left and $c$ on the right, and a shared test read as $t$ and $u$. Every old match survives every mixed word exactly when

$$
x\,M\,y\quad\Longrightarrow\quad
t(x)=u(y)\ \text{ and }\ b(x)\,M\,c(y).
$$

**Proof.** For necessity, read the new test immediately. Then issue the new instruction and compare the old reports on every old continuation. For sufficiency, matching already survives each old instruction by the definition of $M$. The second condition preserves it across the new instruction. Induction leaves a match after any mixed word, where both reports agree. $\square$

One can require less by protecting only a chosen start pair and the pairs reached from it. A reset trace alone gives no assurance about unused positions. The quantified theorem protects all old matches.

### A search with two winners

For this example the two devices have separately labelled positions $0,1,2$, each starting at its own $0$. The lamp is bright only at $0$. The entries in the table are successor positions. On the right each individual instruction is an involution.

| Position | Left $a$ | Right $p$ | Right $q$ |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 1 | 2 | 0 | 2 |
| 2 | 0 | 2 | 1 |

Execute words left to right. Measure the cost of a translation by its number of native letters per use. The search tries the empty word and every word of length one or two.

| Right word | Lamp comparison with the left from reset |
|---|---|
| $\epsilon,q,pp,qq$ | First disagreement after one use |
| $p$ | First disagreement after two uses |
| $pq$ | Agreement forever via $0\to2\to1\to0$ |
| $qp$ | Agreement forever via $0\to1\to2\to0$ |

The last two claims can be proved without sampling a long trace. In the table's numbering $qp$ acts exactly as $a$. The permutation exchanging 1 and 2 fixes reset, preserves the lamp and takes each $a$ step to a $pq$ step. Induction gives the result for every number of uses. Thus length two is minimal among all fixed native words, and there are two minimizers.

How can we tell the proposals apart? After one use, apply $p$ to a copy of the right position and read. For $pq$ the position is $2$ and stays dark. For $qp$ it is $1$ and lights. The familiar lamp has become a new test by changing what precedes it. The empty probe cannot separate the proposals, and the other one-letter probe $q$ preserves the lamp everywhere.

This distinguishes the proposals. **Which one should be retained still depends on what the parties mean by the extra test.** If the left asks for a test bright at position 1, the right test “apply $p$ and read” respects the $qp$ alignment. If the left instead asks for brightness at position 2, the same right test respects the $pq$ alignment. More observations can settle a stated comparison. They cannot choose the comparison for us.

## 6. What the construction buys

The experiment gives three different answers to the question “must we add something?”

- **A distinction can be compulsory.** For the predictive handover, histories $a$ and $aa$ must receive different records. Any encoding that works has paid for that difference.
- **A primitive symbol can be dispensable.** The right device needs no new native instruction to implement the shared step. It can expand $s$ into two old instructions. A shorter inscription leaves the execution cost untouched.
- **A choice can remain open.** The two expansions tie on cost and all original observations. A convention favoring the first spelling in a search would settle a software decision without finding any further fact about the lamp.

In the vocabulary of this project, **Apeiron** asks what compels a formation. **Aleph** can study the structure available once its terms have been supplied. **AlephIR** can seek other encodings and check what they preserve. The example gives the three investigations a shared test case.

### Relation to the literature

The [representation-discovery review](docs/mathematical-foundations-representation-discovery.md#L9-L21) distinguishes discovering definitions in a host language from changing the available representation. We take up its [hide-and-reconstruct proposal](docs/mathematical-foundations-representation-discovery.md#L621-L627) on a scale where the entire candidate set and the counterexamples fit on a page.

1. **Observation.** Proposition 1 is the deterministic residual construction behind Myhill–Nerode minimization and Moore machines. [Nixon, *The Myhill–Nerode Theorem for Bounded Interaction*](docs/papers/2603.21399.txt#L9-L25) studies finite partially observable stochastic systems with bounded controllers and a clock-aware exact result. Our continuations are finite words. We use none of the probabilistic sufficiency conclusions.
2. **Repair.** [Giacobazzi, Ranzato and Scozzari, *Making Abstract Interpretations Complete*](https://doi.org/10.1145/333979.333989), discussed in [the review](docs/mathematical-foundations-representation-discovery.md#L237-L253), ask when an abstraction preserves an operation exactly and how changing a domain can restore completeness. Our condition $[b(x)]=\bar b([x])$ is the elementary quotient case. We make no transfer of their fixed-point results.
3. **Different languages.** [Antić, *Algebraic Anti-Unification*, Definition 4](docs/papers/2407.15510.txt#L189-L216) orders terms by inclusion of their instance sets in both algebras. The [conclusion](docs/papers/2407.15510.txt#L1405-L1415) explicitly proposes extending the framework to different languages. Our common instruction is a restricted interpretation problem. We supply its arity, compare behavior, and minimize word length. This leaves the bilingual generalization order and the discovery of the shared signature open.
4. **Equivalence.** The [review's discussion of Morita equivalence](docs/mathematical-foundations-representation-discovery.md#L214-L220) needs care. [Barrett and Halvorson](https://arxiv.org/abs/1506.04675) distinguish Morita equivalence from ordinary categorical equivalence. [Tsementzis](https://doi.org/10.1017/jsl.2017.59) treats a qualified correspondence involving extensions and models in Grothendieck topoi. A match of experiments establishes neither a common definitional extension nor an equivalence of whole theories.
5. **Cost and reuse.** [Aksenov et al.](docs/papers/2603.20396.txt#L9-L22) distinguish wrapped from expanded length. [Maruyama and Seya](docs/papers/2612.14016.txt#L16-L30) separate statement, program and proof size in their type-theoretic setting. [Hernandez Cano et al.](docs/papers/full_2605.09985.txt#L36-L50) study prospective reuse in a visual programming task. Our counts concern records and native letters. They do not measure proof length or demonstrate learning on unseen tasks.

### The next experiment

Give two parties several devices with different native instruction sets. Withhold the names and number of shared operations. Let a search propose a small vocabulary and implementations, including the option to decline a match. Before revealing any additional probes, record the surviving alternatives and which new experiments would distinguish them. Then reveal a separately chosen family of comparisons. Record false mergers, missed matches, native execution length and verification effort separately. The two tied translations above are a control case. A method reporting unique recovery on the original lamp alone has already failed.

What remains open is how the parties come to demand a further distinction at all. The lamp shows something narrower and usable. Once they undertake to answer a further question, an old way of treating two histories as one can become untenable. That is a reason to build an object, and a way to say when it may be given up.

---

### Formal and computational record

The [Lean development](lean4/Apeiron.lean) checks the stated relation and quotient criteria, the memory bounds and the translation example. The [Rust experiment](code/rust/src/main.rs) independently enumerates small predictors and native words. The [claim ledger](paper_claim_ledger.md) separates theorems, finite checks and interpretation. The [change log](paper_change_log.md) gives the source revision, commands and evidence limits.
