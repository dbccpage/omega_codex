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

This file prints the axioms of one headline theorem from each module
homed on `aleph:sec_5` through `aleph:sec_19`.

AuthorityEffect: None.

Terms: each `#print axioms` line holds on the named theorem.

DAG section: `aleph:sec_20`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
11586-11729.
-/

#print axioms Aleph.ANA002.Learner.Terms.ofPool_lesson_reads_no_need
#print axioms Aleph.ANA002.Learner.Listing.obstructions_learn_le
#print axioms Aleph.ANA002.Learner.Acting.consult_some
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
#print axioms Aleph.ANA005.Gluing.d1_comp_d0_zero
#print axioms Aleph.ANA007.Kernel.cosmos_authority_none
