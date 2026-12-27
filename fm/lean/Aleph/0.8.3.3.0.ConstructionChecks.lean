import Aleph.«0.8.3.2.0.ConstructionReceipts»
import Aleph.«0.4.2.1.1.FiniteLadderReadings»
import Aleph.«0.3.4.2.0.DistinctionTransports»
import Aleph.«0.6.1.0.0.RadialMesh»
import Aleph.«0.7.2.1.0.GaussianReadouts»
import Aleph.«0.7.2.2.0.PricedReadouts»
import Aleph.«0.4.2.0.0.FiniteGenesisExamples»
import Aleph.«0.8.3.0.0.CosmosAssemblyGate»

/-!
# Construction and finite readout checks

The compound receipt collects independent results on their explicit inputs, including
pool-cover hypotheses, the priced finite instance, supplied numerical mesh parameters,
and the former assembly and provenance controls.
-/

namespace Aleph.ConstructionChecks

open Aleph.LearnerRun (initialState initialPool poolLive poolLive_ledger_le_pool PoolIdxInv poolIdxInv_start poolLearn_idxInv learn live drill drill_preserves Agent MemSound memSound_start ofPool_ledger_le_pool ofPool_never_refuses poolLive_eq_live_ofPool featureAt climbFromEmptyPool gaps practiceReceipt memoryReceipt twoPasses receipt_unified_modes receipt_climb_from_empty_pool)
open Aleph.PoolRefusal (PoolAleph PoolVerdict poolLearn poolVerdict)
open Aleph.SeparatingLessons (Terms)
open Aleph.ActivePairLedger (pairsWith)
open Aleph.NeedLabelLedger (nodup_length_le_of_subset)
open Aleph.FinitePractice (world4 parity)
open Aleph.LearnerRun (obstructions)
open Aleph.RadialMesh
open Aleph.IntegerInterval (checkVacuumStep)
open Aleph.ConstructionReceipts
open Aleph.PoolRunBounds
open Aleph.FiniteLadderReadings


/-- Layer 8 firewall checks in `_root_.Aleph.CosmosAssemblyGate` preserve `AuthorityEffect.none`,
matching the `_root_.Aleph.BilateralRecordChecker.Stratum.authority = .none` invariant verified along
`_root_.Aleph.ConstructionReceipts.unifiedCosmosTrace`. -/
theorem assembly_layer8_agrees_with_alephZero_authority_none (hasGrant : Bool) :
    (_root_.Aleph.CosmosAssemblyGate.evaluateLayer8 true true hasGrant).authority = .none ∧
      (_root_.Aleph.CosmosAssemblyGate.evaluateLayer8 true true hasGrant).tokenMinted = false ∧
      _root_.Aleph.ConstructionReceipts.checkCosmosDerivation _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace = true ∧
      (∀ st ∈ _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace, st.authority = .none) :=
  ⟨(_root_.Aleph.CosmosAssemblyGate.layer8_never_permits_without_verifier true true hasGrant).2,
   _root_.Aleph.CosmosAssemblyGate.layer8_never_mints_token true true hasGrant,
   _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace_checked,
   _root_.Aleph.ConstructionReceipts.cosmos_authority_none _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace_checked⟩

/-- Operational `F2` DDC checks accept active `E, I, M, T`, refuse `C`, keep
`AuthorityEffect.none`, leave `OWE-05` open, and match the `TheAleph.Collision`
witness on raw `markFrameBytes`. -/
theorem assembly_ddc_f2_and_owe05_barrier_summary :
    (_root_.Aleph.CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      _root_.Aleph.Obstruction.O
        _root_.Aleph.CosmosAssemblyGate.MarkCarrierOffer.frame
        _root_.Aleph.CosmosAssemblyGate.MarkCarrierOffer.uniqueFibers
        _root_.Aleph.CosmosAssemblyGate.markOfferUnique
        _root_.Aleph.CosmosAssemblyGate.markOfferCollapsed ∧
      (_root_.Aleph.CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .I, .M, .T], false⟩).route = .acceptedF2 ∧
      (_root_.Aleph.CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .C, .T], false⟩).route =
        .refusedInactiveLetter :=
  ⟨_root_.Aleph.CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
   _root_.Aleph.CosmosAssemblyGate.raw_bytes_mark_underdetermines_unique_fibers,
   _root_.Aleph.CosmosAssemblyGate.ddc_assembly_f2_packet_accepted,
   _root_.Aleph.CosmosAssemblyGate.ddc_assembly_c_packet_refused⟩


/-- Five canonical experimental collisions from `_root_.Aleph.FiniteGenesisExamples` block every
total report-to-answer decoder directly via `TheAleph.collision_blocks_decoder`. -/
theorem genesis_discoveries_collisions_block_decoders :
    (_root_.Aleph.Obstruction.O
        _root_.Aleph.FiniteGenesisExamples.indexedObservation _root_.Aleph.FiniteGenesisExamples.falseFiberCount
        _root_.Aleph.FiniteGenesisExamples.recordA _root_.Aleph.FiniteGenesisExamples.recordB ∧
      ¬ ∃ dec : (Bool × Bool) → Nat,
        ∀ r, dec (_root_.Aleph.FiniteGenesisExamples.indexedObservation r) = _root_.Aleph.FiniteGenesisExamples.falseFiberCount r) ∧
    (_root_.Aleph.Obstruction.O
        _root_.Aleph.FiniteGenesisExamples.toStanceSummary
        (fun c => (_root_.Aleph.FiniteGenesisExamples.withdrawLivId 0 c).bothStand)
        _root_.Aleph.FiniteGenesisExamples.cardLiv0Tom1 _root_.Aleph.FiniteGenesisExamples.cardTom0Liv1 ∧
      ¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.StanceSummary → Bool,
        ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.toStanceSummary c) =
          (_root_.Aleph.FiniteGenesisExamples.withdrawLivId 0 c).bothStand) ∧
    (_root_.Aleph.Obstruction.O
        _root_.Aleph.FiniteGenesisExamples.wolandVerdict _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord
        .current .wrongReference ∧
      ¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.ReplayVerdict → Bool,
        ∀ h, dec (_root_.Aleph.FiniteGenesisExamples.wolandVerdict h) =
          _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord h) ∧
    (_root_.Aleph.Obstruction.O
        _root_.Aleph.FiniteGenesisExamples.b2312Verdict _root_.Aleph.FiniteGenesisExamples.b2312ClassifiedCount
        (false, false, true, false) (false, false, true, true) ∧
      ¬ ∃ dec : Bool → Nat,
        ∀ a, dec (_root_.Aleph.FiniteGenesisExamples.b2312Verdict a) =
          _root_.Aleph.FiniteGenesisExamples.b2312ClassifiedCount a) ∧
    (_root_.Aleph.Obstruction.O
        _root_.Aleph.FiniteGenesisExamples.unanchoredDiff _root_.Aleph.FiniteGenesisExamples.valueAtZero
        (0, 0, 0) (1, 1, 1) ∧
      ¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.C0Tri → Int,
        ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.unanchoredDiff c) =
          _root_.Aleph.FiniteGenesisExamples.valueAtZero c) := by
  exact
    ⟨⟨_root_.Aleph.FiniteGenesisExamples.indexed_report_collides_on_false_fiber_count.1,
      _root_.Aleph.collision_blocks_decoder
        _root_.Aleph.FiniteGenesisExamples.indexed_report_collides_on_false_fiber_count.1⟩,
     ⟨_root_.Aleph.FiniteGenesisExamples.stance_bits_lose_citation_collision.1,
      _root_.Aleph.collision_blocks_decoder
        _root_.Aleph.FiniteGenesisExamples.stance_bits_lose_citation_collision.1⟩,
     ⟨_root_.Aleph.FiniteGenesisExamples.woland_verified_collides_with_write.1,
      _root_.Aleph.collision_blocks_decoder
        _root_.Aleph.FiniteGenesisExamples.woland_verified_collides_with_write.1⟩,
     ⟨_root_.Aleph.FiniteGenesisExamples.b2312_multiplicity_collision_0010_0011.1,
      _root_.Aleph.collision_blocks_decoder
        _root_.Aleph.FiniteGenesisExamples.b2312_multiplicity_collision_0010_0011.1⟩,
     ⟨_root_.Aleph.FiniteGenesisExamples.unanchored_c1_collides_on_value_at_zero.1,
      _root_.Aleph.collision_blocks_decoder
        _root_.Aleph.FiniteGenesisExamples.unanchored_c1_collides_on_value_at_zero.1⟩⟩

/-- Open experimental obligations (`OWE-05`, `DER-9304`, and `WDP` Ch. 06 external
supplies) remain open alongside `_root_.Aleph.CosmosAssemblyGate` and `_root_.Aleph.ConstructionReceipts.cosmos_authority_none`. -/
theorem genesis_discoveries_open_obligations_preserve_authority_none :
    _root_.Aleph.FiniteGenesisExamples.evalNineBitUplift _root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift =
        .refusedUnlicensedLift ∧
      (_root_.Aleph.CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      (∀ o : _root_.Aleph.FiniteGenesisExamples.Der9304Obligation,
        _root_.Aleph.FiniteGenesisExamples.der9304ObligationStatus o = .openObligation) ∧
      (∀ o : _root_.Aleph.FiniteGenesisExamples.WdpExternalSupplyObligation,
        _root_.Aleph.FiniteGenesisExamples.wdpExternalSupplyStatus o = .openObligation) ∧
      _root_.Aleph.ConstructionReceipts.checkCosmosDerivation _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace = true ∧
      (∀ st ∈ _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace, st.authority = .none) :=
  ⟨_root_.Aleph.FiniteGenesisExamples.owe05_nine_bit_gate_refuses_lift.2.2.1,
   _root_.Aleph.CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
   _root_.Aleph.FiniteGenesisExamples.der9304_open_obligations_stay_open,
   _root_.Aleph.FiniteGenesisExamples.wdp_stop_boundary_stays_open,
   _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace_checked,
   _root_.Aleph.ConstructionReceipts.cosmos_authority_none _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace _root_.Aleph.ConstructionReceipts.unifiedCosmosTrace_checked⟩

/-- Unified bridge summary for `TheLibraryOfBabel.GenesisDiscoveries`. -/
theorem genesis_discoveries_bridge_summary :
    (_root_.Aleph.FiniteGenesisExamples.allBoolRels16.length = 16 ∧
      _root_.Aleph.FiniteGenesisExamples.allBoolRels16.filter
        (fun r => r.isIrrefl && r.offDiagInhabited) =
          [_root_.Aleph.FiniteGenesisExamples.relD2Rev, _root_.Aleph.FiniteGenesisExamples.relD2, _root_.Aleph.FiniteGenesisExamples.relS2Bool]) ∧
    (_root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift.passCount = 4 ∧
      _root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift.failCount = 5 ∧
      _root_.Aleph.FiniteGenesisExamples.evalNineBitUplift _root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift =
        .refusedUnlicensedLift) ∧
    (_root_.Aleph.FiniteGenesisExamples.freshCollapsedPairs _root_.Aleph.FiniteGenesisExamples.r2lInitial = [] ∧
      _root_.Aleph.FiniteGenesisExamples.r2lInitial.collapsed 0 1 = true) ∧
    (_root_.Aleph.FiniteGenesisExamples.rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3) ∧
    (∀ mask : _root_.Aleph.FiniteGenesisExamples.Bit4,
      _root_.Aleph.FiniteGenesisExamples.maskFiberConstant mask = mask.2.2.1) ∧
    (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.length = 16 ∧
      (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.filter
        (fun h => _root_.Aleph.FiniteGenesisExamples.wolandVerdict h == .verified)).length = 13 ∧
      (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.filter
        _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord).length = 4) ∧
    ((_root_.Aleph.FiniteGenesisExamples.gluingDistinctFilling .square,
      _root_.Aleph.FiniteGenesisExamples.gluingTwoColorable .square,
      _root_.Aleph.FiniteGenesisExamples.gluingFreePartner .square) = (true, true, false)) ∧
    (_root_.Aleph.FiniteGenesisExamples.centeredVel4 _root_.Aleph.FiniteGenesisExamples.freeH2 1 0 = (0, 0) ∧
      _root_.Aleph.FiniteGenesisExamples.centeredVel4 _root_.Aleph.FiniteGenesisExamples.springH2 1 0 = (0, -4)) ∧
    (¬ ∃ dec : (Bool × Bool) → Nat,
      ∀ r, dec (_root_.Aleph.FiniteGenesisExamples.indexedObservation r) =
        _root_.Aleph.FiniteGenesisExamples.falseFiberCount r) ∧
    (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.StanceSummary → Bool,
      ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.toStanceSummary c) =
        (_root_.Aleph.FiniteGenesisExamples.withdrawLivId 0 c).bothStand) ∧
    (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.ReplayVerdict → Bool,
      ∀ h, dec (_root_.Aleph.FiniteGenesisExamples.wolandVerdict h) =
        _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord h) ∧
    (¬ ∃ dec : Bool → Nat,
      ∀ a, dec (_root_.Aleph.FiniteGenesisExamples.b2312Verdict a) =
        _root_.Aleph.FiniteGenesisExamples.b2312ClassifiedCount a) ∧
    (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.C0Tri → Int,
      ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.unanchoredDiff c) =
        _root_.Aleph.FiniteGenesisExamples.valueAtZero c) ∧
    (∀ o : _root_.Aleph.FiniteGenesisExamples.Der9304Obligation,
      _root_.Aleph.FiniteGenesisExamples.der9304ObligationStatus o = .openObligation) ∧
    (∀ o : _root_.Aleph.FiniteGenesisExamples.WdpExternalSupplyObligation,
      _root_.Aleph.FiniteGenesisExamples.wdpExternalSupplyStatus o = .openObligation) := by
  have hm := _root_.Aleph.FiniteGenesisExamples.genesis_discoveries_master_summary
  have hc := genesis_discoveries_collisions_block_decoders
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hc.1.2, hc.2.1.2, hc.2.2.1.2,
    hc.2.2.2.1.2, hc.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩


/-- Extended unified bundle uniting the original six strata (`unified_cosmos_six_stratum_bundle`),
PR #1147 `_root_.Aleph.FiniteLadderReadings` + `oneOcc` initiality bridge, `TheAleph` §18 second-order empty-pool climb,
§17 `N`-step radial quadrature & rendezvous dilation, refusal-first specialization, unified run
receipts, `_root_.Aleph.DistinctionTransports` (GLM Part II + Merge Theorem + repaired Stage 1 receipt),
`_root_.Aleph.FiniteArithmeticReadouts` + `RsabreakSnBridge`, `_root_.Aleph.CosmosAssemblyGate`, `PricedObservation` +
`PricedObservationBridge`, and `_root_.Aleph.FiniteGenesisExamples` + `GenesisDiscoveriesBridge` (Stages `01`–`08`
and Reading Path Ch. `00`–`06`). -/
theorem unified_cosmos_full_bundle
    {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) (S : _root_.Aleph.ReportTerms.ReportSystem)
    (hRep : _root_.Aleph.ReportTerms.T_report S) (hRet : _root_.Aleph.ReportTerms.T_retain S)
    (hDist : _root_.Aleph.ReportTerms.T_distinct S) (hRen : _root_.Aleph.ReportTerms.T_renew S) :
    (checkCosmosDerivation unifiedCosmosTrace = true ∧
      (∀ st ∈ unifiedCosmosTrace, st.authority = .none) ∧
      (_root_.Aleph.PointedRelations.receive _root_.Aleph.LicensedFrames.preGenesisHistoryX.frame = some .mark ∧
        _root_.Aleph.LicensedFrames.preGenesisHistoryX.frame = _root_.Aleph.LicensedFrames.preGenesisHistoryY.frame ∧
        _root_.Aleph.LicensedFrames.preGenesisHistoryX.X ≠ _root_.Aleph.LicensedFrames.preGenesisHistoryY.X ∧
        Collision
          (fun o : IndexedOffer => o.frame)
          (fun o : IndexedOffer => _root_.Aleph.LicensedFrames.acceptsIndexed o.frame o.receiptScope (some (o.reportScope, o.bits)))
          indexedX
          indexedY) ∧
      (∃ r0 r1 : S.R, r1 ≠ r0 ∧ S.val1 r0 = S.cZero ∧ S.val1 r1 = S.cOne) ∧
      (¬ ∃ z : _root_.Aleph.Arithmetic.GaussianFractions.SnGaussRat,
        _root_.Aleph.Arithmetic.GaussianFractions.qMul z z = _root_.Aleph.Arithmetic.GaussianFractions.qTwo) ∧
      ((live (Terms.ofPool need pool cover) initialState es).ledger.length ≤ pool.length ∧
        (poolLive need pool initialPool es).self.ledger.length ≤ pool.length) ∧
      (_root_.Aleph.CycleChecks.LocallyGreen _root_.Aleph.CycleChecks.twistCycle ∧
        ¬ _root_.Aleph.CycleChecks.GloballyGreen _root_.Aleph.CycleChecks.twistCycle ∧
        (_root_.Aleph.CyclePeriod.certifyGluing _root_.Aleph.CyclePeriod.twistedOneCochain).authority = .none)) ∧
    ((∀ a : _root_.Aleph.FiniteLadderReadings.Mark, _root_.Aleph.FiniteLadderReadings.dif a a = false) ∧
      (∃ r₁ r₂ : _root_.Aleph.FiniteLadderReadings.Reading,
        Collision _root_.Aleph.FiniteLadderReadings.observe _root_.Aleph.FiniteLadderReadings.Reading.carrier r₁ r₂) ∧
      _root_.Aleph.FiniteLadderReadings.escalation ⟨false, false, false, false⟩ = true ∧
      _root_.Aleph.FiniteLadderReadings.injured _root_.Aleph.FiniteLadderReadings.bodyBudget _root_.Aleph.FiniteLadderReadings.conflictCost 7 ∧
      ¬ _root_.Aleph.FiniteLadderReadings.injured _root_.Aleph.FiniteLadderReadings.bodyBudget _root_.Aleph.FiniteLadderReadings.conflictCost 1) ∧
    ((let step := fun k =>
        let g := climbFromEmptyPool parity (pairsWith world4 world4) k
        (g.pool.length, g.learner.self.features.length,
          g.learner.residual.length, gaps parity world4 g.learner)
      [step 0, step 1, step 2, step 3, step 4] =
        [(0, 0, 0, 8), (1, 1, 0, 4), (2, 2, 0, 2), (3, 3, 0, 0), (3, 3, 0, 0)]) ∧
      (∀ (σ : PoolAleph H) (e : H × H), poolVerdict need pool σ e ≠ .refused)) ∧
    (rendezvousExactBracket 123 205000 = (3567, 3605) ∧
      7 * (1000 + 3605) < 29000 + 5945 ∧
      (practiceReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
        ⟨.listingConsult, 8, 1, 0, 1, 8, 0⟩ ∧
      (memoryReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
        ⟨.memoryOnly, 8, 1, 1, 1, 8, 0⟩) ∧
    (WitnessedDifference.Beginning.Forced WitnessedDifference.Beginning.beginningBill
        (fun P => P.a ≠ P.b) ∧
      (∃ h : Aleph.PointedRelations.Hom
          WitnessedDifference.Beginning.oneOcc _root_.Aleph.FiniteLadderReadings.markPtdRel,
        (∀ h' : Aleph.PointedRelations.Hom
            WitnessedDifference.Beginning.oneOcc _root_.Aleph.FiniteLadderReadings.markPtdRel, h' = h) ∧
        (∀ x y : WitnessedDifference.Beginning.oneOcc.X, h.f x = h.f y → x = y)) ∧
      (∃ S' : _root_.Aleph.DistinctionTransports.Setting, _root_.Aleph.DistinctionTransports.PredA S' ∧ ¬ _root_.Aleph.DistinctionTransports.PredBs S') ∧
      (∃ S' : _root_.Aleph.DistinctionTransports.Setting, _root_.Aleph.DistinctionTransports.PredA S' ∧ ¬ _root_.Aleph.DistinctionTransports.PredBc S') ∧
      ((∀ S' : _root_.Aleph.DistinctionTransports.Setting, _root_.Aleph.DistinctionTransports.PredA S' → _root_.Aleph.DistinctionTransports.LocatedDec S') →
        ∀ p : Prop, p ∨ ¬ p) ∧
      ((let hereU0 : Unpointed.KeepEndorsement.History :=
          [⟨1, 1, ⟨.tom, 7, .privateReview⟩, .keep⟩, ⟨0, 1, ⟨.liv, 7, .privateReview⟩, .keep⟩]
        _root_.Aleph.DistinctionTransports.Warrant [.left, .right]
          (fun p c => OmegaCodex.Genesis.LocalContactWarrant.ownContact p c)
          OmegaCodex.Genesis.LocalContactWarrant.bothClosed OmegaCodex.Genesis.LocalContactWarrant.live ∧
        _root_.Aleph.DistinctionTransports.Warrant [()] (fun _ h => _root_.Aleph.DistinctionTransports.retainRecord h)
          (fun h => Unpointed.KeepEndorsement.joint 7 .privateReview
            (([] : List _root_.Aleph.DistinctionTransports.EndorsementEvent).foldl
              _root_.Aleph.DistinctionTransports.advanceRecord h) = true) hereU0 ∧
        _root_.Aleph.DistinctionTransports.Warrant [()]
          (fun _ m => (m.verified, m.executor, m.pinnedTip))
          (fun m => _root_.Aleph.DistinctionTransports.mandateValid 7 20 m = true) ⟨1, 7, 20, true⟩) ∧
       (NoOutside.certNegC ⟨Represented.genesis, [[[0, 1]], [[0, 1]]]⟩ 0 1 = true ∧
        Represented.sepB [0] 0 1 = true)) ∧
      ((_root_.Aleph.DistinctionTransports.runCosmos id _root_.Aleph.DistinctionTransports.evTwoMarks).wrongs = 1 ∧
        (_root_.Aleph.DistinctionTransports.runCosmos id _root_.Aleph.DistinctionTransports.evTwoMarks).state.features.length = 1 ∧
        obstructions (Terms.byNeed id) [false, true]
          (_root_.Aleph.DistinctionTransports.runCosmos id _root_.Aleph.DistinctionTransports.evTwoMarks).state = 0 ∧
        obstructions (Terms.byNeed id) [false, true] initialState = 2)) ∧
    ((∀ a b : _root_.Aleph.FiniteArithmeticReadouts.GI,
        _root_.Aleph.GaussianReadouts.giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.GI.mul a b) =
          _root_.Aleph.Arithmetic.Gaussian.gMul (_root_.Aleph.GaussianReadouts.giToSnGauss a) (_root_.Aleph.GaussianReadouts.giToSnGauss b)) ∧
      (∀ M q r : Nat, 0 < M → r < M →
        _root_.Aleph.GaussianReadouts.giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.chiOverlapNum M (q * M + r)) =
          _root_.Aleph.GaussianReadouts.giToSnGauss (_root_.Aleph.FiniteArithmeticReadouts.gNum M q r)) ∧
      ((∀ g b : Int, b = 3 * g →
          _root_.Aleph.FiniteArithmeticReadouts.goodOut g b = 2 * (g + b) ∧ _root_.Aleph.FiniteArithmeticReadouts.badOut g b = 0) ∧
        ((_root_.Aleph.FiniteArithmeticReadouts.bipartiteCountK5 = 376 ∧ 1024 - _root_.Aleph.FiniteArithmeticReadouts.bipartiteCountK5 = 648) ∧
         (35 : Nat) ≠ 39 ∧
         Collision _root_.Aleph.FiniteArithmeticReadouts.bitLen _root_.Aleph.FiniteArithmeticReadouts.smallerFactor 35 39 ∧
         Collision _root_.Aleph.FiniteArithmeticReadouts.torusSyndrome _root_.Aleph.FiniteArithmeticReadouts.torusLoops 0 5 ∧
         ¬ ∃ decode : (Bool × Bool × Bool × Bool) → Bool × Bool,
            ∀ e, decode (_root_.Aleph.FiniteArithmeticReadouts.torusSyndrome e) = _root_.Aleph.FiniteArithmeticReadouts.torusLoops e)) ∧
      ((∀ y : Int, _root_.Aleph.FiniteArithmeticReadouts.p2_378 y % 4 = if y % 2 = 0 then 1 else 0) ∧
        (∀ y1 y2 : Int,
          _root_.Aleph.FiniteArithmeticReadouts.trunc2_378 y1 y2 % 4 =
            (_root_.Aleph.FiniteArithmeticReadouts.p2_378 y1 * _root_.Aleph.FiniteArithmeticReadouts.p2_378 y2) % 4)) ∧
      (∀ (T : _root_.Aleph.FiniteArithmeticReadouts.DiscreteIspTower) (b k : Nat) (u : T.K (b + k)),
        _root_.Aleph.FiniteArithmeticReadouts.sumSigns k (fun s => T.normSq b (T.Vs b k s u)) ≤
          2 ^ k * T.normSq (b + k) u)) ∧
    ((_root_.Aleph.CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyStarLinks.all _root_.Aleph.CosmosAssemblyGate.wellFormedLink = true ∧
      (∀ p : _root_.Aleph.CosmosAssemblyGate.DdcPacket,
        (_root_.Aleph.CosmosAssemblyGate.evaluateDdcPacket p).authority = .none) ∧
      (_root_.Aleph.CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .I, .M, .T], false⟩).route = .acceptedF2 ∧
      (_root_.Aleph.CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .C, .T], false⟩).route =
        .refusedInactiveLetter ∧
      (∀ b1 b2 b3 : Bool, (_root_.Aleph.CosmosAssemblyGate.evaluateLayer8 b1 b2 b3).tokenMinted = false) ∧
      ((_root_.Aleph.CosmosAssemblyGate.evaluateLayer8 true true true).decision = .routeRefused ∧
        (_root_.Aleph.CosmosAssemblyGate.evaluateLayer8 true true true).refusal =
          .externalGrantVerifierUnavailable) ∧
      (let D : Bool → Bool → Unit := fun _ _ => ()
       let Z : Unit → Prop := fun _ => True
       _root_.Aleph.CosmosAssemblyGate.Sameness D Z false true ∧ (false : Bool) ≠ true ∧
         _root_.Aleph.CosmosAssemblyGate.Nothingness D Z (fun _ => True)) ∧
      (_root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.collisionDetected = true ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.threeWindowIncompatible = true ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.lggrDefect = -1 ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.f2Accepted = true ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.cRefused = true ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.layer8NoGrant = .routeClosedResidual ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.layer8Grant = .routeRefused ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.owe05 = .openObligation ∧
        _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary.openWdpObligations = 5)) ∧
    (((∀ {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
          (inst : OmegaCodex.PricedObservation.Instance n k P A M),
          OmegaCodex.PricedObservation.adaptiveOpt inst ≤
            OmegaCodex.PricedObservation.fixedOpt inst) ∧
        (OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 4 ∧
          OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 7 ∧
          (4 : Nat) < 7) ∧
        OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fano = .fin 3 ∧
        (OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf ∧
          OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf)) ∧
      ((¬ ∃ S : OmegaCodex.PricedObservation.Suite 3,
          OmegaCodex.PricedObservation.Sufficient OmegaCodex.PricedObservation.Witness.submittedInfeasible S) ∧
        (¬ ∃ σ : Nat → OmegaCodex.PricedObservation.Tree 3 Nat,
          OmegaCodex.PricedObservation.ReportFirstCorrect OmegaCodex.PricedObservation.Witness.submittedInfeasible σ) ∧
        (¬ ∃ d : Nat → Nat, ∀ z : Fin 8,
          d (OmegaCodex.PricedObservation.Witness.submittedInfeasible.report z) =
            OmegaCodex.PricedObservation.Witness.submittedInfeasible.question z))) ∧
    ((_root_.Aleph.FiniteGenesisExamples.allBoolRels16.length = 16 ∧
        _root_.Aleph.FiniteGenesisExamples.allBoolRels16.filter
          (fun r => r.isIrrefl && r.offDiagInhabited) =
            [_root_.Aleph.FiniteGenesisExamples.relD2Rev, _root_.Aleph.FiniteGenesisExamples.relD2, _root_.Aleph.FiniteGenesisExamples.relS2Bool]) ∧
      (_root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift.passCount = 4 ∧
        _root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift.failCount = 5 ∧
        _root_.Aleph.FiniteGenesisExamples.evalNineBitUplift _root_.Aleph.FiniteGenesisExamples.owe05CandidateUplift =
          .refusedUnlicensedLift) ∧
      (_root_.Aleph.FiniteGenesisExamples.freshCollapsedPairs _root_.Aleph.FiniteGenesisExamples.r2lInitial = [] ∧
        _root_.Aleph.FiniteGenesisExamples.r2lInitial.collapsed 0 1 = true) ∧
      (_root_.Aleph.FiniteGenesisExamples.rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3) ∧
      (∀ mask : _root_.Aleph.FiniteGenesisExamples.Bit4,
        _root_.Aleph.FiniteGenesisExamples.maskFiberConstant mask = mask.2.2.1) ∧
      (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.length = 16 ∧
        (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.filter
          (fun h => _root_.Aleph.FiniteGenesisExamples.wolandVerdict h == .verified)).length = 13 ∧
        (_root_.Aleph.FiniteGenesisExamples.allWolandHistories.filter
          _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord).length = 4) ∧
      ((_root_.Aleph.FiniteGenesisExamples.gluingDistinctFilling .square,
        _root_.Aleph.FiniteGenesisExamples.gluingTwoColorable .square,
        _root_.Aleph.FiniteGenesisExamples.gluingFreePartner .square) = (true, true, false)) ∧
      (_root_.Aleph.FiniteGenesisExamples.centeredVel4 _root_.Aleph.FiniteGenesisExamples.freeH2 1 0 = (0, 0) ∧
        _root_.Aleph.FiniteGenesisExamples.centeredVel4 _root_.Aleph.FiniteGenesisExamples.springH2 1 0 = (0, -4)) ∧
      (¬ ∃ dec : (Bool × Bool) → Nat,
        ∀ r, dec (_root_.Aleph.FiniteGenesisExamples.indexedObservation r) =
          _root_.Aleph.FiniteGenesisExamples.falseFiberCount r) ∧
      (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.StanceSummary → Bool,
        ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.toStanceSummary c) =
          (_root_.Aleph.FiniteGenesisExamples.withdrawLivId 0 c).bothStand) ∧
      (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.ReplayVerdict → Bool,
        ∀ h, dec (_root_.Aleph.FiniteGenesisExamples.wolandVerdict h) =
          _root_.Aleph.FiniteGenesisExamples.writesAppliedRecord h) ∧
      (¬ ∃ dec : Bool → Nat,
        ∀ a, dec (_root_.Aleph.FiniteGenesisExamples.b2312Verdict a) =
          _root_.Aleph.FiniteGenesisExamples.b2312ClassifiedCount a) ∧
      (¬ ∃ dec : _root_.Aleph.FiniteGenesisExamples.C0Tri → Int,
        ∀ c, dec (_root_.Aleph.FiniteGenesisExamples.unanchoredDiff c) =
          _root_.Aleph.FiniteGenesisExamples.valueAtZero c) ∧
      (∀ o : _root_.Aleph.FiniteGenesisExamples.Der9304Obligation,
        _root_.Aleph.FiniteGenesisExamples.der9304ObligationStatus o = .openObligation) ∧
      (∀ o : _root_.Aleph.FiniteGenesisExamples.WdpExternalSupplyObligation,
        _root_.Aleph.FiniteGenesisExamples.wdpExternalSupplyStatus o = .openObligation)) := by
  refine ⟨unified_cosmos_six_stratum_bundle need pool cover es S hRep hRet hDist hRen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, _root_.Aleph.ConstructionChecks.genesis_discoveries_bridge_summary⟩
  · exact ⟨_root_.Aleph.FiniteLadderReadings.dif_irrefl, cosmos_carrier_underspecified_is_collision,
      _root_.Aleph.FiniteLadderReadings.escalation_closed, _root_.Aleph.FiniteLadderReadings.weakest_injured, _root_.Aleph.FiniteLadderReadings.strong_uninjured⟩
  · exact ⟨receipt_climb_from_empty_pool, ofPool_never_refuses need pool cover⟩
  · exact ⟨rendezvous_123_exact_enclosure, spaceship_rendezvous_dilation.2.2.2.2.2.2.2.1,
      receipt_unified_modes.1, receipt_unified_modes.2⟩
  · refine ⟨WitnessedDifference.Beginning.ne_forced, _root_.Aleph.FiniteLadderReadings.cosmosLadder_mark_is_oneOcc_hom,
      _root_.Aleph.DistinctionTransports.A_does_not_imply_Bs, _root_.Aleph.DistinctionTransports.A_does_not_imply_Bc,
      _root_.Aleph.DistinctionTransports.em_of_uniform_located_realization, ?_,
      _root_.Aleph.DistinctionTransports.receipt_two_marks_repaired⟩
    have hm := _root_.Aleph.DistinctionTransports.one_warrant_three_witnesses (fun c => c.1 && c.2) 7
      .privateReview []
      [⟨1, 1, ⟨.tom, 7, .privateReview⟩, .keep⟩, ⟨0, 1, ⟨.liv, 7, .privateReview⟩, .keep⟩]
      (by decide) 7 20 ⟨1, 7, 20, true⟩ (by decide)
    exact ⟨⟨hm.1.1, hm.2.1.1, hm.2.2.1⟩, hm.2.2.2.2⟩
  · exact ⟨_root_.Aleph.GaussianReadouts.giToSnGauss_mul, _root_.Aleph.GaussianReadouts.openai_279_lemma32_in_snGauss,
      ⟨_root_.Aleph.FiniteArithmeticReadouts.openai_279_exact_quarter_amplification,
       ⟨_root_.Aleph.FiniteArithmeticReadouts.rsb02_five_vertex_bipartite_census, by decide,
        _root_.Aleph.FiniteArithmeticReadouts.rsb05_bitlen_collision.2.2.2.2,
        _root_.Aleph.FiniteArithmeticReadouts.rsb06_syndrome_collision.2.2,
        _root_.Aleph.FiniteArithmeticReadouts.rsb06_syndrome_blocks_loop_decoder⟩⟩,
      ⟨_root_.Aleph.FiniteArithmeticReadouts.openai_378_lemma51_p2_mod4, _root_.Aleph.FiniteArithmeticReadouts.openai_378_lemma52_trunc2_mod4⟩,
      _root_.Aleph.FiniteArithmeticReadouts.DiscreteIspTower.sum_normSq_Vs_le⟩
  · exact ⟨_root_.Aleph.CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
      _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyStarLinks_wellFormed,
      _root_.Aleph.CosmosAssemblyGate.ddc_authority_always_none,
      _root_.Aleph.CosmosAssemblyGate.ddc_assembly_f2_packet_accepted,
      _root_.Aleph.CosmosAssemblyGate.ddc_assembly_c_packet_refused,
      _root_.Aleph.CosmosAssemblyGate.layer8_never_mints_token,
      _root_.Aleph.CosmosAssemblyGate.layer8_supplied_grant_refused_unavailable true true,
      _root_.Aleph.CosmosAssemblyGate.sameness_does_not_entail_eq,
      _root_.Aleph.CosmosAssemblyGate.cosmosAssemblyLiveSummary_sound⟩
  · exact ⟨_root_.Aleph.PricedReadouts.priced_observation_adaptive_vs_fixed_witness,
      _root_.Aleph.PricedReadouts.badPair_blocks_suite_strategy_and_decoder OmegaCodex.PricedObservation.Witness.submitted_badPair⟩

#print axioms unified_cosmos_full_bundle

end Aleph.ConstructionChecks
