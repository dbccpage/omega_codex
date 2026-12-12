import Aleph.«0.4.2.1.0.LicensedFrames»
import Aleph.«0.4.2.2.0.CycleChecks»
import Aleph.«0.3.4.1.0.PoolRunBounds»
import Aleph.«0.1.5.4.0.GaussianLocalization»
import Aleph.«0.2.0.0.0.ReportTerms»
import Aleph.«0.8.0.0.0.BilateralRecordChecker»

/-!
# Framed construction receipts

A byte frame supplements the six recorded strata. The projection supplies the canonical
checker with the exact mark and license tests. Successful replay certifies the predicates
on the recorded fields.
-/

namespace Aleph.ConstructionReceipts

open Aleph.LearnerRun (initialState initialPool poolLive poolLive_ledger_le_pool PoolIdxInv poolIdxInv_start poolLearn_idxInv learn live drill drill_preserves Agent MemSound memSound_start ofPool_ledger_le_pool ofPool_never_refuses poolLive_eq_live_ofPool featureAt climbFromEmptyPool gaps practiceReceipt memoryReceipt twoPasses receipt_unified_modes receipt_climb_from_empty_pool)
open Aleph.PoolRefusal (PoolAleph PoolVerdict poolLearn poolVerdict)
open Aleph.SeparatingLessons (Terms)
open Aleph.ActivePairLedger (pairsWith)
open Aleph.NeedLabelLedger (nodup_length_le_of_subset)
open Aleph.FinitePractice (world4 parity)
open Aleph.BilateralRecordChecker (Stratum)

structure CosmosStep where
  stratum : Stratum
  frame : List UInt8
  scopeOk : Bool
  uniqueFibersCheck : Bool
  collisionResolved : Bool
  poolLen : Nat
  ledgerLen : Nat
  cocycleSum : Int
  authority : _root_.Aleph.CyclePeriod.AuthorityEffect
  deriving DecidableEq, Repr

/-- Interpret a framed record as the six-stratum flag checker. At the license step the
frame and scope must both agree. The authority value is transferred in both cases. -/
def toKernelRecord (st : CosmosStep) : BilateralRecordChecker.KernelRecord where
  stratum := st.stratum
  scopeOk := match st.stratum with
    | .mark => st.frame == PointedRelations.markBytes
    | .license => st.frame == PointedRelations.markBytes && st.scopeOk
    | .separate => st.scopeOk
    | .lift => st.scopeOk
    | .glue => st.scopeOk
    | .authorityRefusal => st.scopeOk
  uniqueFibersCheck := st.uniqueFibersCheck
  collisionResolved := st.collisionResolved
  poolLen := st.poolLen
  ledgerLen := st.ledgerLen
  cocycleSum := st.cocycleSum
  authority := match st.authority with
    | .none => .none
    | .claimed => .claimed

def checkStep (st : CosmosStep) : Bool :=
  BilateralRecordChecker.checkStep (toKernelRecord st)

/-- Recover the framed decision from the canonical checker, including its raw-byte test. -/
theorem checkStep_eq_frame_rule (st : CosmosStep) :
    checkStep st = (st.authority == .none &&
      match st.stratum with
      | .mark => st.frame == PointedRelations.markBytes
      | .license => st.frame == PointedRelations.markBytes && st.scopeOk && st.uniqueFibersCheck
      | .separate => st.collisionResolved
      | .lift => st.ledgerLen <= st.poolLen
      | .glue => decide (st.cocycleSum = 0)
      | .authorityRefusal => true) := by
  cases st with
  | mk stratum frame scope unique resolved pool ledger sum authority =>
    cases stratum <;> cases authority <;> rfl

def checkCosmosDerivation (steps : List CosmosStep) : Bool :=
  steps.all checkStep

theorem checkCosmosDerivation_sound (steps : List CosmosStep)
    (h : checkCosmosDerivation steps = true) :
    ∀ st ∈ steps, checkStep st = true := by
  intro st hmem
  exact List.all_eq_true.mp h st hmem

theorem cosmos_authority_none (steps : List CosmosStep)
    (h : checkCosmosDerivation steps = true) :
    ∀ st ∈ steps, st.authority = .none := by
  intro st hmem
  have hst := checkCosmosDerivation_sound steps h st hmem
  rw [checkStep_eq_frame_rule] at hst
  cases hauth : st.authority with
  | none => rfl
  | claimed =>
    rw [hauth] at hst
    simp at hst

private theorem subsingleton_eq_unit (T : Type) (h : T = Unit) (a b : T) : a = b := by
  subst h
  cases a
  cases b
  rfl

theorem unit_ne_bool : Unit ≠ Bool := by
  intro h
  exact Bool.noConfusion (subsingleton_eq_unit Bool h.symm false true)

/-- Universe-0 indexed Pre-Genesis offer matching `_root_.Aleph.LicensedFrames.acceptsIndexed`. -/
structure IndexedOffer where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  bits : List Bool
  deriving DecidableEq, Repr

def indexedX : IndexedOffer := ⟨_root_.Aleph.PointedRelations.markBytes, 0, 0, [false, true]⟩
def indexedY : IndexedOffer := ⟨_root_.Aleph.PointedRelations.markBytes, 0, 0, [false]⟩

/-- The indexed finite Pre-Genesis pair `(indexedX, indexedY)` is a `Collision`
in `Aleph001.Collision` (`Type 0`): identical frame bytes `<>`, unequal `acceptsIndexed`. -/
theorem pregenesis_indexed_is_collision :
    Collision
      (fun o : IndexedOffer => o.frame)
      (fun o : IndexedOffer => _root_.Aleph.LicensedFrames.acceptsIndexed o.frame o.receiptScope (some (o.reportScope, o.bits)))
      indexedX
      indexedY :=
  ⟨rfl, by decide⟩

/-- The running `PreGenesisOffer` (`Type 1`) pair `(x, y)` has identical raw bytes
`markBytes` while separating the carrier types `Bool ≠ Unit`. -/
theorem pregenesis_pair_is_collision :
    _root_.Aleph.LicensedFrames.preGenesisHistoryX.frame = _root_.Aleph.LicensedFrames.preGenesisHistoryY.frame ∧
    _root_.Aleph.LicensedFrames.preGenesisHistoryX.X ≠ _root_.Aleph.LicensedFrames.preGenesisHistoryY.X :=
  ⟨rfl, Ne.symm unit_ne_bool⟩

def exactCycleCochain : _root_.Aleph.CyclePeriod.C1 := fun _ => 0

def unifiedCosmosTrace : List CosmosStep :=
  [ { stratum := .mark, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .license, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .separate, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .lift, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .glue, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := _root_.Aleph.CyclePeriod.period exactCycleCochain,
      authority := .none }
  , { stratum := .authorityRefusal, frame := _root_.Aleph.PointedRelations.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none } ]

theorem unifiedCosmosTrace_checked :
    checkCosmosDerivation unifiedCosmosTrace = true := by
  decide

/-- Seven-part witness conjunction bundling per-stratum checks from `_root_.Aleph.ConstructionReceipts`,
`_root_.Aleph.LicensedFrames`, `_root_.Aleph.ReportCapacity`, `_root_.Aleph.Arithmetic.GaussianFractions`, quantified `PoolLedgerBounds`,
and `_root_.Aleph.CycleChecks`. -/
theorem unified_cosmos_six_stratum_bundle
    {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) (S : _root_.Aleph.ReportTerms.ReportSystem)
    (hRep : _root_.Aleph.ReportTerms.T_report S) (hRet : _root_.Aleph.ReportTerms.T_retain S)
    (hDist : _root_.Aleph.ReportTerms.T_distinct S) (hRen : _root_.Aleph.ReportTerms.T_renew S) :
    checkCosmosDerivation unifiedCosmosTrace = true ∧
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
      (_root_.Aleph.CyclePeriod.certifyGluing _root_.Aleph.CyclePeriod.twistedOneCochain).authority = .none) :=
  ⟨unifiedCosmosTrace_checked,
   cosmos_authority_none unifiedCosmosTrace unifiedCosmosTrace_checked,
   ⟨rfl, pregenesis_pair_is_collision.1, pregenesis_pair_is_collision.2,
    pregenesis_indexed_is_collision⟩,
   _root_.Aleph.ReportTerms.four_terms_second_report S hRep hRet hDist hRen,
   _root_.Aleph.Arithmetic.GaussianFractions.snGaussRat_no_sqrt_two,
   ⟨ofPool_ledger_le_pool need pool cover es, poolLive_ledger_le_pool need pool es⟩,
   ⟨_root_.Aleph.CycleChecks.twistCycle_locally_green_globally_red.1,
    _root_.Aleph.CycleChecks.twistCycle_locally_green_globally_red.2,
    _root_.Aleph.CyclePeriod.certifyGluing_authority_none _root_.Aleph.CyclePeriod.twistedOneCochain⟩⟩

#print axioms checkStep_eq_frame_rule
#print axioms checkCosmosDerivation_sound
#print axioms unified_cosmos_six_stratum_bundle

end Aleph.ConstructionReceipts
