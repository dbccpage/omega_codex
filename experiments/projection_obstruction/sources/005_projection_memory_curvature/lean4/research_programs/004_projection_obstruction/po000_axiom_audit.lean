import «004_po000_l001_projection_transfer»
import «004_po000_l001_replica_hierarchy»
import «004_po001_l001a_01_strict_completion»
import «004_po001_l001a_02_curvature_cochain»
import «004_po001_l001a_03_primitive_difference_lggr»

-- PO-000 Projection Transfer Axiom Audit
#print axioms ProjectionTransfer.transfer
#print axioms ProjectionTransfer.transfer_of_lipschitz
#print axioms ProjectionTransfer.tensor_subadd
#print axioms ProjectionTransfer.transfer_product_KPi_three

-- PO-000 Replica Hierarchy Axiom Audit
#print axioms ReplicaHierarchy.sum_singletons_of_replicaAdditive
#print axioms ReplicaHierarchy.unweighted_sum_of_replicaAdditive_of_singleton_calibration

-- PO-001 Strict Completion & Curvature Axiom Audit
#print axioms PaperPO001.diamond_path_independence_of_common_completion
#print axioms PaperPO001.QuadRestriction.d2_curvature_eq_lower_curvature_difference
