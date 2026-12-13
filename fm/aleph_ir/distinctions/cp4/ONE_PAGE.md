# The quotient must keep every distinction some word can see

**Terms.** A finite carrier of states; a finite alphabet of letters; a
deterministic transition taking each state and letter to one next state; a
readout assigning each state an observable value; and a probe *P*, a marked
subset of the carrier whose actual membership values are known. A partition
of the carrier is *marked* when readout and probe are constant on each
block, and *stable* when every letter sends each block into a single block.
A *distinguishing word* for two states is a word after which their readout
or probe values differ; the empty word counts. The quotient by a partition
is *sound* when its transition is well defined and readout and probe are
preserved under every word.

**The lost distinction.** Merge two states that some word distinguishes and
the quotient has already lost information it cannot recover: after that
word the merged block must report one readout, while the carrier reports
two. No later refinement of the quotient's bookkeeping repairs this,
because the distinction was erased at the merge.

**Witness.** Take states *s* and *t* with equal readout and probe, where
one letter *a* sends *s* to a state reading 1 and *t* to a state reading 0.
Then [7] "for every word *z*, *s* and *t* agree after *z*" is false;
[8] "there exists a word *z* after which *s* and *t* agree" is true, by the
empty word; and [9] the word *a* is the concrete counterexample to [7]
that leaves [8] untouched. Evidence for [8] therefore never licenses the
merge that [7] would have licensed: the quantifier is load-bearing.

**Repair.** Split blocks until the partition is marked and stable, and no
further: the coarsest marked stable partition. In the witness, *s* and *t*
are separated; states no word distinguishes stay merged.

**Sufficiency.** A marked stable partition gives a sound quotient: marked
makes readout and probe well defined on blocks, stability makes the
quotient transition well defined, and induction on word length then gives
preservation under every word.

**Necessity.** Any sound quotient's partition is marked and stable, and it
never merges states a word distinguishes — merging them is exactly the
lost distinction above. So every sound partition refines the coarsest
marked stable one, and that partition is the unique coarsest sound
quotient: it keeps precisely the distinctions some word can see, and no
others.

**Smallest failure after weakening.** Two states, one letter, identical
readout, transitions self-looping, differing only in probe membership.
With *P* known they must stay separate. Replace *P* by a fresh literal
whose values are unbound, or drop the probe entirely, and the merge passes
every remaining check while the probe distinction is silently lost. Two
states is smallest possible: with one state there is no pair to merge.

**Scope.** Finite carriers, deterministic total transitions, equality-only
readout and probe, all words over the alphabet. Nothing is claimed for
infinite carriers, nondeterminism, partial transitions (unless refusal is
itself encoded as a transition outcome with its own readout), or
distinctions no word and no readout can express.

**Cost.** The price of soundness is measured in distinctions, not bits:
one block per class of states that no word distinguishes. A quotient
cheaper than that has not compressed the system; it has changed it.
