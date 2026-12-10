import Aleph.«000_040_Refinement»
import Aleph.ANA002.Learner.Terms
import Aleph.ANA002.Learner.Listing
import Aleph.ANA002.Learner.Acting
import Aleph.ANA002.Learner.ReceiptWorld
import Aleph.ANA002.Memory.Recall
import Aleph.ANA002.Memory.ClassLedger
import Aleph.ANA002.DemandCover
import Aleph.ANA002.Pool.LengthBound
import Aleph.ANA002.Memory.SectionReceipts
import Aleph.ANA006.Liar
import Aleph.ANA006.Mind
import Aleph.ANA006.Nash
import Aleph.ANA006.Crowd
import Aleph.ANA006.DemandVacuum
import Aleph.ANA005.Gluing
import Aleph.ANA007.Kernel

/-!
# Axiom report

This file prints one headline theorem from each module homed on
`aleph:sec_5` through `aleph:sec_19`, plus the core headlines below.

AuthorityEffect: None.

Terms: each `#print axioms` line holds on the named theorem.

DAG section: `aleph:sec_20`.

The lines are a headline selection. They are not a line-range census.
Core headlines are declarations in `000_000_Mark` through
`000_040_Refinement`.
-/

#print axioms Aleph.Mark.presentation_not_empty_carrier
#print axioms Aleph.Mark.no_two_cases
#print axioms Aleph.Relation.irrefl_witness_ne
#print axioms Aleph.Relation.subsingleton_irrefl_no_pair
#print axioms Aleph.Relation.mark_no_witnessed
#print axioms Aleph.Obstruction.O_blocks_factors
#print axioms Aleph.Obstruction.subsingleton_source_no_obstruction
#print axioms Aleph.Obstruction.mark_source_no_obstruction
#print axioms Aleph.Obstruction.cert_blocks
#print axioms Aleph.Obstruction.occasion_obstruction
#print axioms Aleph.Obstruction.directed_not_obstruction_relation
#print axioms Aleph.Obstruction.empty_source_no_pair
#print axioms Aleph.Obstruction.empty_source_no_factors
#print axioms Aleph.Refinement.joint_least
#print axioms Aleph.Refinement.joint_adequate
#print axioms Aleph.ANA002.Learner.Terms.ofPool_lesson_reads_no_need
#print axioms Aleph.ANA002.Learner.Listing.obstructions_learn_le
#print axioms Aleph.ANA002.Learner.Acting.extract_witness_on_wrong
#print axioms Aleph.ANA002.Learner.ReceiptWorld.receipt_byNeed
#print axioms Aleph.ANA002.Memory.Recall.recall_spec
#print axioms Aleph.ANA002.Memory.ClassLedger.byNeed_ledger_le_classes
#print axioms Aleph.ANA002.DemandCover.poolVerdict_refused_iff
#print axioms Aleph.ANA002.Pool.LengthBound.poolIdxInv_learn_ofPool
#print axioms Aleph.ANA002.Memory.SectionReceipts.receipt_memory_byNeed
#print axioms Aleph.ANA006.Liar.no_bool_self_negation
#print axioms Aleph.ANA006.Mind.mind_substrate_invariance
#print axioms Aleph.ANA006.Nash.potential_min_is_nash
#print axioms Aleph.ANA006.Crowd.crowd_selfProduced
#print axioms Aleph.ANA006.DemandVacuum.vacuum_superluminal_no_proper_time
#print axioms Aleph.ANA005.Gluing.period_comp_d0_zero
#print axioms Aleph.ANA007.Kernel.cosmos_authority_none
