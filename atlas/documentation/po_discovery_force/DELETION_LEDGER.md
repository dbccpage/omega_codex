# Deletion ledger — PO force-move tranche 1 (execute at landing, before merge)

Base main `2344d7fe4f1911c9adecae4f20748e7c2af71047`. Each old path below is replaced by a staged copy at the new path
(byte-identical except the two DualWitness files noted in CENSUS_AND_RECEIPT.md, whose line 1 import was rewired).
Delete only after verifying the branch blob at the old path still equals the listed base blob SHA; abort that row if it differs.

| # | Old path (delete) | Base blob SHA | New path |
|---|---|---|---|
| 1 | `fm/lean/Math/ProjectionObstruction.lean` | 30fef8ffb2ac116a613408518a4e16c39eba02a1 | `fm/lean/Aleph/Discovery/ProjectionObstruction.lean` |
| 2 | `fm/lean/Math/ProjectionObstruction/AlephBridge.lean` | f878ea82272e96b5678687220af735c25167c2bd | `fm/lean/Aleph/Discovery/ProjectionObstruction/AlephBridge.lean` |
| 3 | `fm/lean/Math/ProjectionObstruction/CAQD/AxiomAudit.lean` | abdad1401d69313bdc94d24c8d35ac784f1446d4 | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/AxiomAudit.lean` |
| 4 | `fm/lean/Math/ProjectionObstruction/CAQD/Core.lean` | 5a5d42785ed9fb22f5a3a96121e80c9ad492e959 | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/Core.lean` |
| 5 | `fm/lean/Math/ProjectionObstruction/CAQD/Duhamel.lean` | 992e9b646b9404b81bb49231ef6a0e7c984d84f8 | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/Duhamel.lean` |
| 6 | `fm/lean/Math/ProjectionObstruction/CAQD/ErrorBound.lean` | cd7ecca647d5bd9db73ae433d57130f45571445a | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/ErrorBound.lean` |
| 7 | `fm/lean/Math/ProjectionObstruction/CAQD/LocalDecomposition.lean` | fb90585dbb010a527fa03a485b9d7639936468e6 | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/LocalDecomposition.lean` |
| 8 | `fm/lean/Math/ProjectionObstruction/CAQD/README.md` | 94970bca44b515cab125b0bac018c0a4e79d8e3a | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/README.md` |
| 9 | `fm/lean/Math/ProjectionObstruction/CAQD/ShortTimeRate.lean` | df30540e611a5f1617470e8162e54c166feb3fce | `fm/lean/Aleph/Discovery/ProjectionObstruction/CAQD/ShortTimeRate.lean` |
| 10 | `fm/lean/Math/ProjectionObstruction/ClaimCoverage.md` | be596d820b3b96fd7fa67de1f8949abddb665c3b | `fm/lean/Aleph/Discovery/ProjectionObstruction/ClaimCoverage.md` |
| 11 | `fm/lean/Math/ProjectionObstruction/Curvature/CurvatureCochain.lean` | eb1c446638e751584091ee774ee50c8b91a9fe7d | `fm/lean/Aleph/Discovery/ProjectionObstruction/Curvature/CurvatureCochain.lean` |
| 12 | `fm/lean/Math/ProjectionObstruction/Curvature/CurvedDerivation.lean` | 61ba615171e81d47adda8f33547c97a082b20261 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Curvature/CurvedDerivation.lean` |
| 13 | `fm/lean/Math/ProjectionObstruction/Curvature/GroupPlaquetteHolonomy.lean` | 4f19a99ab9a65545c5e2fa68d0362c669f156d2f | `fm/lean/Aleph/Discovery/ProjectionObstruction/Curvature/GroupPlaquetteHolonomy.lean` |
| 14 | `fm/lean/Math/ProjectionObstruction/Curvature/ReggeBianchi.lean` | 86173622108ac2f4e762ffb42d789e9fa82a925e | `fm/lean/Aleph/Discovery/ProjectionObstruction/Curvature/ReggeBianchi.lean` |
| 15 | `fm/lean/Math/ProjectionObstruction/Curvature/SU2Curvature.lean` | f40d3efd8e412c742d6091b40442eec750e27087 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Curvature/SU2Curvature.lean` |
| 16 | `fm/lean/Math/ProjectionObstruction/DualWitness/CertificateCountermodels.lean` | 3e7938c4ab791f67a718413598b549f204c7806f | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/CertificateCountermodels.lean` |
| 17 | `fm/lean/Math/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean` | 57da42f7eb51cedc0f394542ad15daebae5a5ac8 | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean` |
| 18 | `fm/lean/Math/ProjectionObstruction/DualWitness/DiscreteLinearSystem.lean` | a1a67379f3a7f88d828483bbba75b5f36440045f | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/DiscreteLinearSystem.lean` |
| 19 | `fm/lean/Math/ProjectionObstruction/DualWitness/GeneralCertificate.lean` | 56114cce6f68d0731258b59af54ce7efe433098e | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/GeneralCertificate.lean` |
| 20 | `fm/lean/Math/ProjectionObstruction/DualWitness/LinearCertificates.lean` | 2bc7b6df4a350c7c453731041a71cae3c320bd10 | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/LinearCertificates.lean` |
| 21 | `fm/lean/Math/ProjectionObstruction/DualWitness/WeakDuality.lean` | f33d6dbbb6055b6ead151ee129f5e271e0582b61 | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/WeakDuality.lean` |
| 22 | `fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap.lean` | 24d1879dbcde3db28d6061172953a6a4fc1cfbc8 | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/ZeroGap.lean` |
| 23 | `fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean` | 4fc7d6310a63b3bbf5fff1c24225bfae64beeb35 | `fm/lean/Aleph/Discovery/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean` |
| 24 | `fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean` | 3962b146a1016aaa3c8a86fbfa29962eea4f2032 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/AuthorizationBoundary.lean` |
| 25 | `fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkCoboundary.lean` | 64f9fb85f173a3cb1d47f8969d6f1df9ee9bdbe4 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkCoboundary.lean` |
| 26 | `fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkReport.lean` | 3200001e1eb1c44979be8272be2ebb0a0edac3dc | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkReport.lean` |
| 27 | `fm/lean/Math/ProjectionObstruction/Factorization/EvalAuthFactor.lean` | 50759142621243cdc3a8dad7b5b7e69c230e8460 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/EvalAuthFactor.lean` |
| 28 | `fm/lean/Math/ProjectionObstruction/Factorization/IsingBond.lean` | b10570ac2b0153cfd3aae5229b9a46dec8745ea1 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/IsingBond.lean` |
| 29 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean` | 8812fd78e2c0d95ba2fb713e4906f777b6d60caf | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor.lean` |
| 30 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/Core.lean` | d30611b2638812b9ccc35d9c4343ffeb6d63b3ac | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/Core.lean` |
| 31 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/FiberDynamicsCongruence.lean` | 5c429c151b297cc569566d0a94f3a079846a5ecf | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/FiberDynamicsCongruence.lean` |
| 32 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/FiberQuotientEquivalence.lean` | a0351a70982279b723df3caedd61ece4bf0a393d | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/FiberQuotientEquivalence.lean` |
| 33 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/ProjectionEscapeResidual.lean` | a2e4a6e7d5c41390c39b7e48a6e5bace54f8896d | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/ProjectionEscapeResidual.lean` |
| 34 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/ProjectionFiberPrimitiveDifference.lean` | 0f5fe5057319a2a9cee7537c8a4b078bd551c796 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/ProjectionFiberPrimitiveDifference.lean` |
| 35 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/SelectedProjectedMap.lean` | f1098a6b8d9be30771fe9d1300f7257e898910e5 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/SelectedProjectedMap.lean` |
| 36 | `fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/UniqueDescendedDynamics.lean` | 7e54a47a5cb47f646db624f9a6e1d3d4c462f17f | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/UniqueDescendedDynamics.lean` |
| 37 | `fm/lean/Math/ProjectionObstruction/Factorization/ShortTimeJets.lean` | bf818b053ca7ef480fcb247e6206069603cffedb | `fm/lean/Aleph/Discovery/ProjectionObstruction/Factorization/ShortTimeJets.lean` |
| 38 | `fm/lean/Math/ProjectionObstruction/GaugeRigidity/CycleQuotient.lean` | fa42c7807b251f42e88c2560417a0c1f1f6ede34 | `fm/lean/Aleph/Discovery/ProjectionObstruction/GaugeRigidity/CycleQuotient.lean` |
| 39 | `fm/lean/Math/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean` | dd236071490ae109141403dabcdd8d590d63432e | `fm/lean/Aleph/Discovery/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean` |
| 40 | `fm/lean/Math/ProjectionObstruction/HigherCell/AxiomAudit.lean` | 3bbc6fdbe68de0d3e83248ebdcc9bb50c384b09b | `fm/lean/Aleph/Discovery/ProjectionObstruction/HigherCell/AxiomAudit.lean` |
| 41 | `fm/lean/Math/ProjectionObstruction/HigherCell/Core.lean` | 5306f6d8dc700de6f0839172e6acd65c1a744e7b | `fm/lean/Aleph/Discovery/ProjectionObstruction/HigherCell/Core.lean` |
| 42 | `fm/lean/Math/ProjectionObstruction/HigherCell/Theorem41Idempotence.lean` | 74627134c06ee7030d08670a3c0afc8303ebfd56 | `fm/lean/Aleph/Discovery/ProjectionObstruction/HigherCell/Theorem41Idempotence.lean` |
| 43 | `fm/lean/Math/ProjectionObstruction/HigherCell/Theorem42Isolation.lean` | 6f0cbdafa88dd1a702da49e411438ff3e4f8bebe | `fm/lean/Aleph/Discovery/ProjectionObstruction/HigherCell/Theorem42Isolation.lean` |
| 44 | `fm/lean/Math/ProjectionObstruction/OperatorNorm/SchattenOrthogonal.lean` | 5429f9966dc136983a7c8bf8778d42d01eb24bac | `fm/lean/Aleph/Discovery/ProjectionObstruction/OperatorNorm/SchattenOrthogonal.lean` |
| 45 | `fm/lean/Math/ProjectionObstruction/Presheaf/PrimeTriadRouter.lean` | 77a3c2252e24bcf8b6268cc65b6e1a647f3ea8ec | `fm/lean/Aleph/Discovery/ProjectionObstruction/Presheaf/PrimeTriadRouter.lean` |
| 46 | `fm/lean/Math/ProjectionObstruction/Presheaf/SheafContextuality.lean` | 7347c933290876bc884f5645a5ac6ee2592d3f6c | `fm/lean/Aleph/Discovery/ProjectionObstruction/Presheaf/SheafContextuality.lean` |
| 47 | `fm/lean/Math/ProjectionObstruction/Presheaf/StrictCompletion.lean` | 1d73f6705df179d1b068c890207f4bfd9dc4c807 | `fm/lean/Aleph/Discovery/ProjectionObstruction/Presheaf/StrictCompletion.lean` |

After these deletions, `fm/lean/Math/ProjectionObstruction/` retains exactly the 8 fenced files listed in OPEN_FENCES.md (7 Mathlib-dependent + PaperCore). No other deletions in this tranche.
