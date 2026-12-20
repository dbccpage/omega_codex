# One → physics: canonical ownership

No physical necessity claimed. Phase 0 removes the six provisional declarations from One/9.0.PhysicsAscent.lean. Its replacement exports existing canonical APIs; it does not promise signature compatibility with the provisional names.

| Removed declaration | Disposition | Owner or replacement |
|---|---|---|
| mark_obstruction | DELETE_DUPLICATE | fm/lean/Aleph/0.0.0.0.3.Obstruction.lean: Aleph.Obstruction.O, O_blocks_factors, occasion_obstruction (related specialization, not identical signature) |
| joint_descent | ALREADY_OWNED | fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean: Aleph.Discovery.FiberDescent.factors_iff_fiberConstant (Nonempty demand hypothesis); 0.0.0.0.4.Refinement.lean: Aleph.Refinement.Joint |
| future_update | DELETE_DUPLICATE | fm/lean/Aleph/1.2.0.0.46.SummarySufficiency.lean: OmegaCodex.Reasoning.SummarySufficiency.summaryClosed_iter (related unary closure; exact word-update owner still OPEN) |
| clockCost | DELETE_DUPLICATE | fm/lean/Math/MathematicalPhysics/VirtualWork.lean: HamiltonNoether.twoEdgeKineticAction |
| clock_collision | DELETE_DUPLICATE | 010_what_is_dynamics/HamiltonJacobi.lean: endpoint_collision_unequal_quadratic_cost (staging owner, migration pending; not a canonical receipt) |
| odd_transport | DELETE_DUPLICATE | fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean: Aleph.CyclePeriod.nonzero_period_not_exact (integer cycle obstruction, not identical Boolean signature) |

These dispositions remove redundant provisional witnesses, not prove equivalence of different signatures. No new canonical theorem is admitted in this commit.

SR: Hermitian readout and normalized congruence are admitted; canonical determinant owner audit OPEN.
QM: amplitude composition and positivity are separate admissions; Born necessity OPEN.
GR: local transport is not metric soldering; Einstein dynamics OPEN.
Dynamics: quadratic cost is admitted, not selected by endpoint obstruction.

Remaining One implementations are staging, not certified shims. Existing reverse source registration OneIrLedgerSources in fm/lean/lakefile.toml needs separate migration. Lean build and axiom audit UNEXECUTED.

Phase 0: `9.0.PhysicsAscent.lean` contains no local proofs; repository-wide `|ImplementationOwners(t)| = 1` remains OPEN pending Phase 1 (`One` shims) and `VirtualWork.lean` vs `HamiltonJacobi.lean` reconciliation.
