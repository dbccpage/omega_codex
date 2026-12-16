import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»
import Aleph.«1.1.0.0.27.FiniteCorrespondenceGate»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ChalmersCoreBridge.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# ChalmersCoreBridge: Mainline `EnactedCarrierPi`, `PiShadowTerms`, and Qualia Bridge (`M6`)

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Promotes the shared kernel carriers and shadow projections from
`experiments/chalmers/lean4/ChalmersCore.lean` onto mainline `Reasoning.ReportDescent`
(`DER-13002`), `WitnessedDifference.LocalGlobalObstructionSchema` (`DER-14502`), and
`WitnessedDifference.FiniteCorrespondenceGate` (`DER-15009`):
1. Exact rings `GaussInt`, `QSqrt2`, `QSqrt2I`, `Pt3`, genuine 6-element `S3` frame group,
   `PhaseMu4`, `LorentzLeg`, `PlaquetteConnection`, `VertexGauge`, and `mRefl` (`9 x 12 = 108`).
2. Unified carrier `EnactedCarrierPi`, external `PiShadowTerms` (`fullShadowTerms`,
   `bareShadowTerms`), shadow projections `projectQM`, `projectSR`, `projectGR`,
   `projectMind`, `PublicOperationalTracePi`, and `eraseCarrierConnection`.
3. `Prop. 2` constitutive bridge types (`ConstitutiveBridgeCandidate`, `NonCircularTerms`,
   `ExcludesTwoStateComparator`, `SurvivesNTBijection`, `AllNullQuantified`),
   `IntrinsicBundleLift`, `FirstPersonEncounterTerms`, and `projectQualia`.
4. Mainline Gate 0 `TranslationMap` and constructive `translationCompleteSystem`
   obstruction witness (`chalmers_core_bridge_obstruction_witness`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ChalmersCoreBridge

open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant)
open WitnessedDifference.FiniteCorrespondenceGate
  (TranslationMap FactorsThrough TranslationCollision
   collision_refutes_factorsThrough finite_translation_factors_iff_descends
   translationCompleteSystem translationCompleteSystem_global_iff_no_collision)

-- ============================================================================
-- 1. Exact Algebraic Rings & Matrix Carriers
-- ============================================================================

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩

def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def normSq (x : GaussInt) : Int := x.re * x.re + x.im * x.im

end GaussInt

structure QSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QSqrt2

def zero : QSqrt2 := ⟨0, 0⟩
def one : QSqrt2 := ⟨1, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : QSqrt2 := ⟨n, 0⟩

def add (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a + y.a, x.b + y.b⟩

def neg (x : QSqrt2) : QSqrt2 :=
  ⟨-x.a, -x.b⟩

def sub (x y : QSqrt2) : QSqrt2 :=
  add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def isNonNeg (x : QSqrt2) : Bool :=
  if decide (0 ≤ x.a) then
    if decide (0 ≤ x.b) then true
    else decide (2 * x.b * x.b ≤ x.a * x.a)
  else
    if decide (0 ≤ x.b) then decide (x.a * x.a ≤ 2 * x.b * x.b)
    else false

def isPos (x : QSqrt2) : Bool :=
  isNonNeg x && decide (x ≠ zero)

def leBool (x y : QSqrt2) : Bool :=
  isNonNeg (sub y x)

def ltBool (x y : QSqrt2) : Bool :=
  isPos (sub y x)

def IsNonNeg (x : QSqrt2) : Prop :=
  isNonNeg x = true

def IsPos (x : QSqrt2) : Prop :=
  isPos x = true

end QSqrt2

/-- Exact quadratic-field complex element `re + i * im` over `Z[sqrt(2)]`. -/
structure QSqrt2I where
  re : QSqrt2
  im : QSqrt2
  deriving DecidableEq, Repr

namespace QSqrt2I

def zero : QSqrt2I := ⟨QSqrt2.zero, QSqrt2.zero⟩
def one : QSqrt2I := ⟨QSqrt2.one, QSqrt2.zero⟩
def imag : QSqrt2I := ⟨QSqrt2.zero, QSqrt2.one⟩
def sqrt2 : QSqrt2I := ⟨QSqrt2.sqrt2, QSqrt2.zero⟩

def add (x y : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.add x.re y.re, QSqrt2.add x.im y.im⟩

def neg (x : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.neg x.re, QSqrt2.neg x.im⟩

def sub (x y : QSqrt2I) : QSqrt2I :=
  add x (neg y)

def mul (x y : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.sub (QSqrt2.mul x.re y.re) (QSqrt2.mul x.im y.im),
   QSqrt2.add (QSqrt2.mul x.re y.im) (QSqrt2.mul x.im y.re)⟩

def conj (x : QSqrt2I) : QSqrt2I :=
  ⟨x.re, QSqrt2.neg x.im⟩

def normSq (x : QSqrt2I) : QSqrt2 :=
  QSqrt2.add (QSqrt2.mul x.re x.re) (QSqrt2.mul x.im x.im)

end QSqrt2I

def Matrix (r c : Nat) : Type := Fin r → Fin c → Int

-- ============================================================================
-- 2. Genuine 6-Element `S3` Frame Group & `PhaseMu4`
-- ============================================================================

inductive Pt3 where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive S3 where
  | e | s01 | s12 | s02 | c012 | c021
  deriving DecidableEq, Repr

def evalS3 : S3 → Fin 3 → Fin 3
  | .e, ⟨0, _⟩ => ⟨0, by decide⟩
  | .e, ⟨1, _⟩ => ⟨1, by decide⟩
  | .e, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s01, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s01, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s02, ⟨1, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c012, ⟨0, _⟩ => ⟨1, by decide⟩
  | .c012, ⟨1, _⟩ => ⟨2, by decide⟩
  | .c012, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨0, _⟩ => ⟨2, by decide⟩
  | .c021, ⟨1, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨2, _⟩ => ⟨1, by decide⟩

def ofTripleS3 (a b c : Fin 3) : S3 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => .e
  | 1, 0, 2 => .s01
  | 0, 2, 1 => .s12
  | 2, 1, 0 => .s02
  | 1, 2, 0 => .c012
  | _, _, _ => .c021

def mulS3 (p q : S3) : S3 :=
  ofTripleS3
    (evalS3 p (evalS3 q ⟨0, by decide⟩))
    (evalS3 p (evalS3 q ⟨1, by decide⟩))
    (evalS3 p (evalS3 q ⟨2, by decide⟩))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 a b) (mulS3 (invS3 a) (invS3 b))

def repS3 (p : S3) : Matrix 3 3 :=
  fun i j => if evalS3 p j = i then 1 else 0

theorem s3_group_and_conjugacy_laws :
    (∀ a b c : S3, mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c)) ∧
    (∀ a : S3, mulS3 .e a = a ∧ mulS3 a .e = a) ∧
    (∀ a : S3, mulS3 (invS3 a) a = .e ∧ mulS3 a (invS3 a) = .e) ∧
    commS3 .s01 .s12 = .c021 ∧
    commS3 .s01 .s12 ≠ .e ∧
    signS3 (commS3 .s01 .s12) = false := by
  refine ⟨?_, ?_, ?_, rfl, by decide, rfl⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro a
    cases a <;> exact ⟨rfl, rfl⟩
  · intro a
    cases a <;> exact ⟨rfl, rfl⟩

inductive PhaseMu4 where
  | p1 | pI | pNeg1 | pNegI
  deriving DecidableEq, Repr

def phaseToGauss : PhaseMu4 → GaussInt
  | .p1 => GaussInt.one
  | .pI => GaussInt.imag
  | .pNeg1 => GaussInt.neg GaussInt.one
  | .pNegI => GaussInt.neg GaussInt.imag

def phaseReInt : PhaseMu4 → Int
  | .p1 => 1
  | .pI => 0
  | .pNeg1 => -1
  | .pNegI => 0

-- ============================================================================
-- 3. `mRefl` (`9 x 12 = 108`) & Pullback Primitives
-- ============================================================================

structure Mealy (S I O : Type) where
  step : S → I → S
  out : S → I → O

inductive ReflMode where
  | direct | inverted | faultZ
  deriving DecidableEq, Repr

def evalReflMode : ReflMode → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

inductive ReflInput where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturb (target : ReflMode)
  | selfAudit
  deriving DecidableEq, Repr

structure ReflState9 where
  rho : ReflMode
  selfTag : ReflMode
  deriving DecidableEq, Repr

abbrev ReflOutput := Option (Bool × ReflMode)

def classifyMode (rho : ReflMode) : ReflMode :=
  match evalReflMode rho true false, evalReflMode rho true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def mRefl : Mealy ReflState9 ReflInput ReflOutput where
  step s i :=
    match i with
    | .eval _ _ => s
    | .warrant vAtX1 auth =>
        if auth then
          let newRho := if vAtX1 then ReflMode.direct else .inverted
          ⟨newRho, classifyMode newRho⟩
        else s
    | .perturb target => { s with rho := target }
    | .selfAudit => { s with selfTag := classifyMode s.rho }
  out s i :=
    match i with
    | .eval x z => some (evalReflMode s.rho x z, s.selfTag)
    | _ => none

def allReflModes : List ReflMode := [.direct, .inverted, .faultZ]

def allReflStates9 : List ReflState9 :=
  allReflModes.foldr (fun r acc =>
    allReflModes.foldr (fun t acc2 => ⟨r, t⟩ :: acc2) acc) []

def allReflInputs12 : List ReflInput :=
  [.eval false false, .eval false true, .eval true false, .eval true true,
   .warrant false false, .warrant false true, .warrant true false, .warrant true true,
   .perturb .direct, .perturb .inverted, .perturb .faultZ,
   .selfAudit]

theorem core_mRefl_108_transition_count :
    allReflStates9.length = 9 ∧
    allReflInputs12.length = 12 ∧
    allReflStates9.length * allReflInputs12.length = 108 ∧
    (∀ s : ReflState9, s ∈ allReflStates9) ∧
    (∀ i : ReflInput, i ∈ allReflInputs12) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro s
    cases s with
    | mk r t => cases r <;> cases t <;> decide
  · intro i
    cases i with
    | eval x z => cases x <;> cases z <;> decide
    | warrant v a => cases v <;> cases a <;> decide
    | perturb m => cases m <;> decide
    | selfAudit => decide

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

def IsBijection {α : Type} (f g : α → α) : Prop :=
  (∀ a : α, g (f a) = a) ∧ (∀ a : α, f (g a) = a)

-- ============================================================================
-- 4. Canonical `EnactedCarrierPi` & `PiShadowTerms`
-- ============================================================================

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

structure VertexGauge where
  g0 : S3
  g1 : S3
  g2 : S3
  g3 : S3
  deriving DecidableEq, Repr

def VertexGauge.one : VertexGauge := ⟨.e, .e, .e, .e⟩

structure PlaquetteConnection where
  uSplit : S3
  uUpper : S3
  uHold : S3
  uLower : S3
  deriving DecidableEq, Repr

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

structure ErasedConnectionLoopRecord where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  recombPhase : PhaseMu4
  deriving DecidableEq, Repr

/-- Four-component external `Terms` bundle enforcing non-collapse across pillars. -/
structure PiShadowTerms where
  qmPhaseTerms : Bool
  srCausalTerms : Bool
  grHolonomyTerms : Bool
  mindLocusTerms : Bool
  deriving DecidableEq, Repr

def fullShadowTerms : PiShadowTerms := ⟨true, true, true, true⟩
def bareShadowTerms : PiShadowTerms := ⟨false, false, false, false⟩

structure EnactedCarrierPi where
  occLeft : Nat
  occRight : Nat
  carriedTouch : Bool
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  baseQutrit : Fin 3
  qmGhzQuantumNum8 : QSqrt2
  qmGhzClassicalCap8 : QSqrt2
  qmLocusBMarginal : QSqrt2I
  locusAStamp : Bool
  locusBStamp : Bool
  reflState : ReflState9
  announcedCmd : ReflMode
  deriving DecidableEq, Repr

def eraseCarrierConnection (pi : EnactedCarrierPi) : ErasedConnectionLoopRecord where
  splitLeg := pi.splitLeg
  upperTravelLeg := pi.upperTravelLeg
  holdLeg := pi.holdLeg
  lowerRecombLeg := pi.lowerRecombLeg
  recombPhase := pi.recombPhase

def boolToInt01 : Bool → Int
  | true => 1
  | false => 0

def EnactedCarrierPi.closedLoopPPlusNum4 (pi : EnactedCarrierPi) : Int :=
  let overlap : Int := boolToInt01 (evalS3 pi.conn.holonomy pi.baseQutrit == pi.baseQutrit)
  2 + 2 * phaseReInt pi.recombPhase * overlap

def EnactedCarrierPi.properTimeDiff (pi : EnactedCarrierPi) : Int :=
  (pi.splitLeg.dtau + pi.upperTravelLeg.dtau) - (pi.holdLeg.dtau + pi.lowerRecombLeg.dtau)

def EnactedCarrierPi.regauge (pi : EnactedCarrierPi) (g : VertexGauge) : EnactedCarrierPi :=
  { pi with
    conn := pi.conn.regauge g
    baseQutrit := evalS3 g.g0 pi.baseQutrit }

def EnactedCarrierPi.mindLocalStep
    (pi : EnactedCarrierPi) (newStampA : Bool) (inp : ReflInput) : EnactedCarrierPi :=
  { pi with
    locusAStamp := newStampA
    reflState := mRefl.step pi.reflState inp }

structure QMShadowView where
  activeWinNum8 : QSqrt2
  locusBMarginal : QSqrt2I
  recombPhase : Option PhaseMu4
  deriving DecidableEq, Repr

structure SRShadowView where
  coordSpans : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  properTimeDiff : Option Int
  deriving DecidableEq, Repr

structure GRShadowView where
  coordSpans : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  erasedLoop : Option ErasedConnectionLoopRecord
  assignedHolonomy : Option S3
  detectorPPlusNum4 : Option Int
  deriving DecidableEq, Repr

structure MindShadowView where
  activeTag : ReflMode
  locusAStamp : Option Bool
  carriedTouch : Option Bool
  deriving DecidableEq, Repr

def projectQM (terms : PiShadowTerms) (pi : EnactedCarrierPi) : QMShadowView where
  activeWinNum8 := if terms.qmPhaseTerms then pi.qmGhzQuantumNum8 else pi.qmGhzClassicalCap8
  locusBMarginal := pi.qmLocusBMarginal
  recombPhase := if terms.qmPhaseTerms then some pi.recombPhase else none

def projectSR (terms : PiShadowTerms) (pi : EnactedCarrierPi) : SRShadowView where
  coordSpans :=
    ((pi.splitLeg.dt, pi.splitLeg.dx),
     (pi.upperTravelLeg.dt, pi.upperTravelLeg.dx),
     (pi.holdLeg.dt, pi.holdLeg.dx),
     (pi.lowerRecombLeg.dt, pi.lowerRecombLeg.dx))
  properTimeDiff := if terms.srCausalTerms then some pi.properTimeDiff else none

def projectGR (terms : PiShadowTerms) (pi : EnactedCarrierPi) : GRShadowView where
  coordSpans :=
    ((pi.splitLeg.dt, pi.splitLeg.dx),
     (pi.upperTravelLeg.dt, pi.upperTravelLeg.dx),
     (pi.holdLeg.dt, pi.holdLeg.dx),
     (pi.lowerRecombLeg.dt, pi.lowerRecombLeg.dx))
  erasedLoop :=
    if terms.srCausalTerms && terms.qmPhaseTerms then some (eraseCarrierConnection pi) else none
  assignedHolonomy := if terms.grHolonomyTerms then some pi.conn.holonomy else none
  detectorPPlusNum4 := if terms.grHolonomyTerms then some pi.closedLoopPPlusNum4 else none

def projectMind (terms : PiShadowTerms) (pi : EnactedCarrierPi) : MindShadowView where
  activeTag := if terms.mindLocusTerms then classifyMode pi.reflState.rho else pi.announcedCmd
  locusAStamp := if terms.mindLocusTerms then some pi.locusAStamp else none
  carriedTouch := if terms.mindLocusTerms then some pi.carriedTouch else none

def piStarFlat : EnactedCarrierPi where
  occLeft := 0
  occRight := 1
  carriedTouch := true
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := ⟨.s01, .s12, .s12, .s01⟩
  recombPhase := .p1
  baseQutrit := ⟨0, by decide⟩
  qmGhzQuantumNum8 := ⟨5, 1⟩
  qmGhzClassicalCap8 := ⟨6, 0⟩
  qmLocusBMarginal := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
  locusAStamp := true
  locusBStamp := false
  reflState := ⟨.faultZ, .direct⟩
  announcedCmd := .direct

def piStarTidal : EnactedCarrierPi :=
  { piStarFlat with conn := ⟨.s12, .s01, .s12, .s01⟩ }

theorem hol_regauge_conjugation (g0 g1 g2 g3 a b c d : S3) :
    mulS3 (mulS3 (mulS3 g0 d) (invS3 g3))
      (mulS3 (mulS3 (mulS3 g3 c) (invS3 g2))
        (mulS3 (mulS3 (mulS3 g2 b) (invS3 g1)) (mulS3 (mulS3 g1 a) (invS3 g0)))) =
      mulS3 g0 (mulS3 (mulS3 d (mulS3 c (mulS3 b a))) (invS3 g0)) := by
  have assoc : ∀ x y z : S3, mulS3 (mulS3 x y) z = mulS3 x (mulS3 y z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have inv_l : ∀ x y : S3, mulS3 (invS3 x) (mulS3 x y) = y := by
    intro x y; cases x <;> cases y <;> rfl
  have cancel1 : ∀ x y z w : S3,
      mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 z w) = mulS3 x (mulS3 y w) := by
    intro x y z w
    rw [assoc (mulS3 x y) (invS3 z) (mulS3 z w), inv_l z w, assoc x y w]
  rw [assoc g1 a (invS3 g0),
      cancel1 g2 b g1 (mulS3 a (invS3 g0)),
      cancel1 g3 c g2 (mulS3 b (mulS3 a (invS3 g0))),
      cancel1 g0 d g3 (mulS3 c (mulS3 b (mulS3 a (invS3 g0)))),
      assoc d (mulS3 c (mulS3 b a)) (invS3 g0),
      assoc c (mulS3 b a) (invS3 g0),
      assoc b a (invS3 g0)]

theorem evalS3_conj_fixed_eq (g k : S3) (p : Fin 3) :
    (evalS3 (mulS3 g (mulS3 k (invS3 g))) (evalS3 g p) == evalS3 g p) =
      (evalS3 k p == p) := by
  cases g <;> cases k <;>
    match p with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

theorem core_enacted_carrier_pi_shadow_commutation_and_erasure :
    (∀ terms : PiShadowTerms, ∀ pi : EnactedCarrierPi, ∀ st : Bool, ∀ inp : ReflInput,
      projectQM terms (pi.mindLocalStep st inp) = projectQM terms pi) ∧
    (∀ terms : PiShadowTerms, ∀ pi : EnactedCarrierPi, ∀ g : VertexGauge,
      projectQM terms (pi.regauge g) = projectQM terms pi ∧
      projectMind terms (pi.regauge g) = projectMind terms pi ∧
      (pi.regauge g).closedLoopPPlusNum4 = pi.closedLoopPPlusNum4) ∧
    eraseCarrierConnection piStarFlat = eraseCarrierConnection piStarTidal ∧
    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 ∧
    (¬ ∃ f : GRShadowView → Int,
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat) =
          piStarFlat.closedLoopPPlusNum4 ∧
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal) =
          piStarTidal.closedLoopPPlusNum4) := by
  refine ⟨?_, ?_, rfl, rfl, by decide, by decide, ?_⟩
  · intro _ _ _ _
    rfl
  · intro terms pi g
    refine ⟨rfl, rfl, ?_⟩
    cases g with
    | mk g0 g1 g2 g3 =>
        cases pi with
        | mk occL occR touch sL uL hL lL conn rPh bQ qQ qC qM lA lB rS aC =>
            cases conn with
            | mk a b c d =>
                dsimp [EnactedCarrierPi.regauge, EnactedCarrierPi.closedLoopPPlusNum4,
                  PlaquetteConnection.regauge, PlaquetteConnection.holonomy]
                rw [hol_regauge_conjugation g0 g1 g2 g3 a b c d,
                    evalS3_conj_fixed_eq g0 (mulS3 d (mulS3 c (mulS3 b a))) bQ]
  · rintro ⟨f, hF, hT⟩
    have hEq :
        projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
          projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal := rfl
    have h42 : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      hF.symm.trans ((congrArg f hEq).trans hT)
    exact (by decide : (4 : Int) ≠ 2) h42

-- ============================================================================
-- 5. Qualia / Dark-Copy Verdict Types & `FiniteCorrespondenceGate` Bridge
-- ============================================================================

structure PublicOperationalTracePi where
  qm : QMShadowView
  sr : SRShadowView
  gr : GRShadowView
  mind : MindShadowView
  deriving DecidableEq, Repr

def publicOperationalTracePi (terms : PiShadowTerms) (pi : EnactedCarrierPi) :
    PublicOperationalTracePi where
  qm := projectQM terms pi
  sr := projectSR terms pi
  gr := projectGR terms pi
  mind := projectMind terms pi

structure ConstitutiveBridgeCandidate (Pi V X : Type) where
  r : Pi × Bool → X
  s : V → X
  nullSet : V → Prop
  isComparator : Pi → Prop
  isEnacted : Pi → Prop
  antecedent : Pi × Bool → Prop
  bridgePremiseSupplied : Bool

def PubliclyGrounded {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∀ u₁ u₂ : Pi × Bool, u₁.1 = u₂.1 → c.r u₁ = c.r u₂) ∧
  ∀ pi : Pi, c.antecedent (pi, true) ↔ c.antecedent (pi, false)

def NonCircularTerms {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  c.bridgePremiseSupplied = false → PubliclyGrounded c

def ExcludesTwoStateComparator {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∀ comp : Pi, c.isComparator comp → ∀ b : Bool, ¬ c.antecedent (comp, b)) ∧
  (∀ comp : Pi, c.isComparator comp → CompatibleNullLift c.r c.s c.nullSet (comp, true))

def SurvivesNTBijection {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∃ v1 v2 : V, ¬ c.nullSet v1 ∧ ¬ c.nullSet v2 ∧ v1 ≠ v2) ∧
  (∀ (σ σInv : V → V), IsBijection σ σInv →
    (∀ v : V, c.nullSet (σ v) ↔ c.nullSet v) →
    ∀ v : V, ¬ c.nullSet v → c.s (σ v) = c.s v) ∧
  (∀ (τ τInv : Pi → Pi), IsBijection τ τInv →
    (∀ pi : Pi, c.isEnacted (τ pi) ↔ c.isEnacted pi) →
    (∀ pi : Pi, c.isComparator (τ pi) ↔ c.isComparator pi) →
    ∀ pi : Pi, ∀ b : Bool,
      CompatibleNullLift c.r c.s c.nullSet (pi, b) ↔
        CompatibleNullLift c.r c.s c.nullSet (τ pi, b))

def AllNullQuantified {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∃ v0a v0b : V, c.nullSet v0a ∧ c.nullSet v0b ∧ v0a ≠ v0b) ∧
  ∀ pi : Pi, c.isEnacted pi → c.antecedent (pi, true) →
    ∀ v0 : V, c.nullSet v0 → c.r (pi, true) ≠ c.s v0

structure IntrinsicBundleLift (E U I O : Type) where
  proj : E → U
  stepE : E → I → E
  stepU : U → I → U
  outE : E → O
  outU : U → O
  surj : ∀ u : U, ∃ e : E, proj e = u

def isEnactedReflectivePi (pi : EnactedCarrierPi) : Bool :=
  decide (pi.occLeft ≠ pi.occRight) && pi.carriedTouch

structure FirstPersonEncounterTerms where
  sealedAccountConfirmed : Bool
  excludesTwoStateComparator : Bool
  allNullExcluded : Bool
  deriving DecidableEq, Repr

def closedEncounterTerms : FirstPersonEncounterTerms := ⟨true, true, true⟩
def publicOnlyEncounterTerms : FirstPersonEncounterTerms := ⟨false, true, true⟩

def FirstPersonEncounterTerms.closesStalk
    (enc : FirstPersonEncounterTerms) (pi : EnactedCarrierPi) : Bool :=
  enc.sealedAccountConfirmed && enc.excludesTwoStateComparator &&
    enc.allNullExcluded && isEnactedReflectivePi pi

structure QualiaShadowView where
  publicTrace : PublicOperationalTracePi
  enactedStalkPresent : Bool
  deriving DecidableEq, Repr

def projectQualia (shadowTerms : PiShadowTerms) (enc : FirstPersonEncounterTerms)
    (pi : EnactedCarrierPi) : QualiaShadowView where
  publicTrace := publicOperationalTracePi shadowTerms pi
  enactedStalkPresent := enc.closesStalk pi

theorem core_publicly_grounded_bridge_preserves_null_lifts
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hpub : PubliclyGrounded c) (pi : Pi) :
    CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false) := by
  have hr : c.r (pi, true) = c.r (pi, false) := hpub.1 (pi, true) (pi, false) rfl
  constructor
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, false) = c.s p.phen :=
      hr.symm.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, false), p.phen, hcomp'⟩, rfl, hnull⟩
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, true) = c.s p.phen :=
      hr.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, true), p.phen, hcomp'⟩, rfl, hnull⟩

theorem core_bare_shadow_terms_zero_leak (pi : EnactedCarrierPi) :
    (projectQM bareShadowTerms pi).activeWinNum8 = pi.qmGhzClassicalCap8 ∧
    (projectQM bareShadowTerms pi).recombPhase = none ∧
    (projectSR bareShadowTerms pi).properTimeDiff = none ∧
    (projectGR bareShadowTerms pi).erasedLoop = none ∧
    (projectGR bareShadowTerms pi).assignedHolonomy = none ∧
    (projectGR bareShadowTerms pi).detectorPPlusNum4 = none ∧
    (projectMind bareShadowTerms pi).activeTag = pi.announcedCmd ∧
    (projectMind bareShadowTerms pi).locusAStamp = none ∧
    (projectMind bareShadowTerms pi).carriedTouch = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Gate 0 translation map forgetting the dark-copy boolean component on `EnactedCarrierPi × Bool`. -/
def coreObstructionT : TranslationMap (EnactedCarrierPi × Bool) PublicOperationalTracePi where
  map ub := publicOperationalTracePi fullShadowTerms ub.1

def coreObstructionReadout (ub : EnactedCarrierPi × Bool) : Bool :=
  ub.2

/-- 2-record slice for `FiniteCorrespondenceGate.translationCompleteSystem`. -/
def coreObstructionFin2 : Fin 2 → EnactedCarrierPi × Bool
  | ⟨0, _⟩ => (piStarFlat, true)
  | ⟨1, _⟩ => (piStarFlat, false)

def coreTraceFin2 : Fin 2 → PublicOperationalTracePi :=
  fun i => coreObstructionT.map (coreObstructionFin2 i)

def coreReadoutFin2 : Fin 2 → Int :=
  fun i => boolToInt01 (coreObstructionReadout (coreObstructionFin2 i))

theorem chalmers_core_bridge_obstruction_witness :
    ¬ FactorsThrough coreObstructionT coreObstructionReadout ∧
    ¬ Descends coreTraceFin2 coreReadoutFin2 ∧
    Nonempty (translationCompleteSystem (TranslationMap.mk coreTraceFin2) coreReadoutFin2).ObstructionWitness ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false := by
  have hcol : TranslationCollision coreObstructionT coreObstructionReadout :=
    ⟨(piStarFlat, true), (piStarFlat, false), rfl, by decide⟩
  have hcolFin2 : TranslationCollision (TranslationMap.mk coreTraceFin2) coreReadoutFin2 :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, by decide⟩
  refine ⟨collision_refutes_factorsThrough _ _ hcol, ?_, ⟨hcolFin2⟩, rfl, rfl⟩
  intro hd
  exact (collision_refutes_factorsThrough _ _ hcolFin2)
    ((finite_translation_factors_iff_descends (TranslationMap.mk coreTraceFin2) coreReadoutFin2).mpr hd)

#print axioms s3_group_and_conjugacy_laws
#print axioms core_mRefl_108_transition_count
#print axioms hol_regauge_conjugation
#print axioms evalS3_conj_fixed_eq
#print axioms core_enacted_carrier_pi_shadow_commutation_and_erasure
#print axioms core_publicly_grounded_bridge_preserves_null_lifts
#print axioms core_bare_shadow_terms_zero_leak
#print axioms chalmers_core_bridge_obstruction_witness

end WitnessedDifference.ChalmersCoreBridge
