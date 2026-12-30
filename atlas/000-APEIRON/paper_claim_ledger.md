# Apeiron I · Claim ledger

[Paper](paper.md) · [Checks and provenance](paper_change_log.md) · [Lean](lean4/Apeiron.lean) · [Rust](code/rust/src/main.rs)

These identifiers are local to the paper. They change no DAG status. Formalizations are in namespace `Apeiron`. The examples in prose illustrate the statements. The source files linked below identify which instances were executed or proved.

## AP-01 · Predictive objects and elimination

**Statement** Full future agreement is exact and contains every exact relation. A function descends to rows iff it is constant on equal rows. A record determines a row iff equality of records implies full future agreement.

**Holds On (Terms)** A deterministic total step, a report with equality, all finite instruction words including the empty word, and the attained values of the proposed record. The Lean representation of attained values is the quotient by equality of records.

**Discharges / Extends** Proposition 1. The current report and each instruction act on rows. Uniqueness on attained values and the cardinal interpretation follow in prose. Compare [DER-21](../../dag/derivations/01_pregenesis/der_21_slice_ix_profile_preorder_equivalence_bridge.md#L56-L70) on general refinement and [TFQ-0452](../../dag/derivations/02_genesis/tfq_0452_identity_is_index_not_profile.md#L9-L14) on identity.

**Counterexamples / Excluded Scope** A decoder need not update its input encoding.

countermodel: On a constant trace the flag “length equals two” is false at lengths zero and one and differs at their successors.

obstructs: Recovering the row from a record does not imply that the next record is determined by that record.

**Lean / Rust / Receipt Pointers** [Terms](lean4/Apeiron.lean#L12-L84) proves `exact_same`, `coarsest`, `row_eq`, `descends`, `replay` and `factors`. Rust checks only the displayed windows, via `either_future_column_suffices_with_now`.

## AP-02 · When histories multiply

**Statement** A binary product carrying the rows of $h,k$ to the row of $hk$ exists iff prefixing any word preserves future agreement.

**Holds On (Terms)** Finite lists over one instruction alphabet, total reports and concatenation in execution order.

**Discharges / Extends** Proposition 2. The monoid laws and the one-letter specialization are consequences explained in the paper.

**Counterexamples / Excluded Scope** An action of each known word on rows alone gives no product on rows.

countermodel: With the suffix test $ab$, the empty word and $b$ have equal future rows but $a$ and $ab$ do not.

obstructs: Right stability need not give left stability.

**Lean / Rust / Receipt Pointers** [Words](lean4/Apeiron.lean#L154-L192) proves `append_run` and `product_iff`.

## AP-03 · Revision and translation

**Statement** Adding one reading and one step refines future agreement. Equality is preserved iff the reading agrees on each old pair and the step sends it to an old pair. For different carriers, preservation of all old matches is equivalent to the corresponding two cross-carrier tests.

**Holds On (Terms)** Old reports are retained, old letters still available, paired new readings comparable, and both devices interpret the same experimental instructions. Native implementations may differ. Matches range over all raw positions.

**Discharges / Extends** Theorems 3 and 7. Removing a reading or instruction is tested from the reduced system. Use the identity step or a constant reading to isolate one change.

**Counterexamples / Excluded Scope** A surviving match need not identify a unique native implementation.

countermodel: Two hidden switch settings induce the same old cycle and a new reset instruction sends them to different visible phases.

obstructs: The old quotient need not support an arbitrary new operation.

**Lean / Rust / Receipt Pointers** [Terms](lean4/Apeiron.lean#L86-L149) proves `refines`, `revision` and `bilingual`. The general finite partition procedure is a prose consequence.

## AP-04 · Three records from four marks

**Statement** Every deterministic realization of $1001$ has pairwise distinct first three records. With at most three records, both records and reports repeat after three steps at every index. A realization attains the bound.

**Holds On (Terms)** A unary trace, equality of records preserving the lamp and the next record, and a count of distinct reachable records. Capacity means every four visited positions include a repeated record.

**Discharges / Extends** Proposition 4. The cyclic group identification additionally uses Proposition 2 and commutativity of unary word concatenation.

**Counterexamples / Excluded Scope** No unconditional inference of a cycle from finite data.

countermodel: The trace that copies the first six bits of the pulse and stays dark thereafter disagrees with it at index six.

obstructs: The displayed finite rows cannot certify the infinite continuation.

**Lean / Rust / Receipt Pointers** [Pulse](lean4/Apeiron.lean#L197-L266) proves `three`, `forced`, `attained` and `finite_ambiguity`. Rust's `fits` enumerates the return point on a reachable unary orbit.

## AP-05 · Cost of the first disagreement

**Statement** Failure of a fixed width-$d$ predictor first at window $k$ forces unequal records at every $i<j\le k$. For the pulse and first disagreement at $N=k+2$, this gives $N-1$ records. If a flash was due, a frozen counter attains the bound.

**Holds On (Terms)** A total deterministic unary record sequence, identical record implying identical report and successor, a fixed prediction rule, and exact agreement through the index before the first disagreement.

**Discharges / Extends** Lemma 5 and Theorem 6. Lean gives the pairwise inequalities and the explicit bounded counter. Counting the indices converts these to the stated minimum.

**Counterexamples / Excluded Scope** The upper bound assumes a missed flash. No bound on program bytes, computational work, evidence size or stochastic models follows.

countermodel: The five-record path labelled $10010$ with a final self-loop fits $100100$ but predicts zero at index six.

obstructs: Allowing five records invalidates the four-record guarantee for the seventh bit.

**Lean / Rust / Receipt Pointers** [Pulse](lean4/Apeiron.lean#L268-L337) proves `Tracks.shift`, `first_failure`, `pulse_law`, `dissent`, `freeze` and `five`. Rust checks `smallest_dissent_has_five_reachable_records` and `delayed_flash_bound_across_ten_prefixes`.

## AP-06 · Two shortest translations

**Statement** Both $pq$ and $qp$ match every repetition of $a$ from reset. No shorter word works. A final probe $p$ distinguishes their results after one repetition.

**Holds On (Terms)** The two transition tables in Section 5, common reset and lamp comparison, a fixed word used each time, and native letter count per use.

**Discharges / Extends** The worked example after Theorem 7. The two alignments witness an ambiguity even under unbounded repetition.

**Counterexamples / Excluded Scope** A distinguishing probe does not determine which test the left party intended.

countermodel: The two words induce opposite cycles conjugate by the swap of the two dark positions.

obstructs: Minimal length and perfect agreement on all original observations do not identify a unique translation.

**Lean / Rust / Receipt Pointers** [Pulse](lean4/Apeiron.lean#L339-L374) proves `alignment`, `translations`, `separator` and `no_shorter`. Rust checks `search_checks_all_seven_words` and `probe_separates_translations_that_match_forever`.

## What remains open

The handover task, retention, the comparison of reports, the choice of trials and the ability to repeat them are supplied. No result derives these abilities, the first demand, type theory, higher categories or a general method for bilingual anti-unification. In particular the program leaves the endogenous rule questions associated with [DER-23](../../dag/derivations/01_pregenesis/der_23_slice_ix_supplied_generator_trace_and_radius_profile_collision.md#L67-L75) open.
