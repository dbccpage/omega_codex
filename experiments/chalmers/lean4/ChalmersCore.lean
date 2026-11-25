import Init

/-!
# ChalmersCore: Shared Kernel Types & Unified `EnactedCarrierPi` for `experiments/chalmers`

Standalone Lean 4.33.0 kernel module (`import Init` only, zero `Classical.choice`, zero `sorry`,
axioms strictly within `{propext, Quot.sound}`).

Exports:
1. Canonical shared kernel types aligned token-for-token with frozen Wave 2C–9 modules:
   `GaussInt`, `GVec4`, `GMat4`, `QSqrt2`, `QSqrt2I`, `Matrix`, `S3`, `PhaseMu4`, `Vec3`,
   `EnactedInterferometerProcess`, `Mealy`, `ReflMode`, `ReflInput`, `ReflState9`, `mRefl`,
   `Pullback`, `InImage`, `CompatibleNullLift`, `FactorsThrough`, `Dist`, `AdaptiveProtocol`,
   and `runKernel`.
2. Shared `LocalGlobalObstructionSchema` with `core_schema_fiber_constancy_iff` and
   `core_mRefl_108_transition_count`.
3. Canonical Wave-2 `M3` unified primitive carrier `EnactedCarrierPi`, four-component external
   `Terms` bundle `PiShadowTerms`, shadow projections `projectQM`, `projectSR`, `projectGR`,
   `projectMind`, and `ErasedConnectionLoopRecord` / `eraseCarrierConnection` so all `M3`
   packets compile against one shared carrier (`UM-06A`, keeping `UM-06` Qualia stalk,
   `SD-08A`, `SD-08C`, and `SD-08D` explicitly open).
4. Shared Wave-2 `M4` Qualia / dark-copy verdict types (`PublicOperationalTracePi`,
   `ConstitutiveBridgeCandidate` with four gate predicates `PubliclyGrounded`/`NonCircularTerms`,
   `ExcludesTwoStateComparator`, `SurvivesNTBijection`, `AllNullQuantified`,
   `IntrinsicBundleLift`, `FirstPersonEncounterTerms`, and `QualiaShadowView`) unifying
   `UM-06`'s fourth pillar (`LocalGlobalObstructionSchema`) with `QualiaThreeWayVerdict.lean`.
-/

namespace Chalmers.Core

-- ============================================================================
-- 1. Exact Algebraic Rings & Matrix Carriers (aligned with Wave 2C–8)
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

structure GVec4 where
  c0 : GaussInt
  c1 : GaussInt
  c2 : GaussInt
  c3 : GaussInt
  deriving DecidableEq, Repr

structure GMat4 where
  r0 : GVec4
  r1 : GVec4
  r2 : GVec4
  r3 : GVec4
  deriving DecidableEq, Repr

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

/-- Exact cyclotomic-quadratic ring element `re + i * im` over `Z[sqrt(2)]`. -/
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
-- 2. Genuine 6-Element `S3` & 12-Dim `EnactedInterferometerProcess`
-- ============================================================================

inductive S3 where
  | e : S3
  | s01 : S3
  | s12 : S3
  | s02 : S3
  | c012 : S3
  | c021 : S3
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

def mTranspose {r c : Nat} (A : Matrix r c) : Matrix c r :=
  fun i j => A j i

def repS3 (p : S3) : Matrix 3 3 :=
  fun i j => if evalS3 p j = i then 1 else 0

inductive PhaseMu4 where
  | p1 : PhaseMu4
  | pI : PhaseMu4
  | pNeg1 : PhaseMu4
  | pNegI : PhaseMu4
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

abbrev Vec3 := Fin 3 → Int

def e0Vec3 : Vec3
  | ⟨0, _⟩ => 1
  | _ => 0

def dot3 (u v : Vec3) : Int :=
  u ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
  u ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
  u ⟨2, by decide⟩ * v ⟨2, by decide⟩

structure EnactedInterferometerProcess where
  incidence : Bool × Bool × Bool
  causalSwapFlagFirst : Bool
  relPhase : PhaseMu4
  frameT0 : S3
  frameT1 : S3
  rep0 : Matrix 3 3
  rep1 : Matrix 3 3
  initQutrit : Vec3

def EnactedInterferometerProcess.Compatible (P : EnactedInterferometerProcess) : Prop :=
  P.incidence.1 = true ∧
  P.incidence.2.1 = true ∧
  P.rep0 = repS3 P.frameT0 ∧
  P.rep1 = repS3 P.frameT1 ∧
  dot3 P.initQutrit P.initQutrit = 1

-- ============================================================================
-- 3. Mealy Transducers, `mRefl` (`9 × 12 = 108`), Pullback & `Dist`
-- ============================================================================

structure Mealy (S I O : Type) where
  step : S → I → S
  out : S → I → O

def runMealy {S I O : Type} (m : Mealy S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest => m.out s i :: runMealy m (m.step s i) rest

def liftMealy {S I O : Type} (m : Mealy S I O) : Mealy (S × Bool) I O where
  step sb i := (m.step sb.1 i, sb.2)
  out sb i := m.out sb.1 i

inductive ReflMode where
  | direct
  | inverted
  | faultZ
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

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

def FactorsThrough {U P X : Type} (phys : U → P) (r : U → X) : Prop :=
  ∀ u₁ u₂ : U, phys u₁ = phys u₂ → r u₁ = r u₂

abbrev Dist (α : Type) : Type := List (α × Nat)

def mapDist {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map (fun xw => (f xw.1, xw.2))

def scaleDist {α : Type} (factor : Nat) (d : Dist α) : Dist α :=
  d.map (fun xw => (xw.1, factor * xw.2))

def bindDist {α β : Type} : Dist α → (α → Dist β) → Dist β
  | [], _ => []
  | xw :: rest, k => scaleDist xw.2 (k xw.1) ++ bindDist rest k

def eventWeight {α : Type} (pred : α → Bool) : Dist α → Nat
  | [] => 0
  | xw :: rest => (if pred xw.1 then xw.2 else 0) + eventWeight pred rest

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runKernel {I S O : Type} (kernel : I → S → Dist S) (readout : S → O) :
    AdaptiveProtocol I O → S → Dist (List O)
  | .halt, _ => [([], 1)]
  | .act i next, s =>
      bindDist (kernel i s) (fun s' =>
        let o := readout s'
        mapDist (fun tr => o :: tr) (runKernel kernel readout (next o) s'))

def liftKernel {I U : Type} (kernel : I → U → Dist U) (i : I) (ub : U × Bool) : Dist (U × Bool) :=
  mapDist (fun u' => (u', ub.2)) (kernel i ub.1)

def liftReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O :=
  readout ub.1

-- ============================================================================
-- 4. Shared Local-to-Global Obstruction Schema & Core Theorems
-- ============================================================================

structure LocalGlobalObstructionSchema (State LocalReport Target : Type) where
  localProj : State → LocalReport
  globalTarget : State → Target
  witnessA : State
  witnessB : State
  localAgree : localProj witnessA = localProj witnessB
  targetDiffer : globalTarget witnessA ≠ globalTarget witnessB

theorem core_schema_fiber_constancy_iff
    {State LocalReport Target : Type}
    (localProj : State → LocalReport)
    (globalTarget : State → Target) :
    (FactorsThrough localProj globalTarget ↔
      ∀ s₁ s₂ : State, localProj s₁ = localProj s₂ → globalTarget s₁ = globalTarget s₂) ∧
    (∀ obs : LocalGlobalObstructionSchema State LocalReport Target,
      obs.localProj = localProj →
      obs.globalTarget = globalTarget →
      ¬ FactorsThrough localProj globalTarget ∧
      ¬ ∃ recon : LocalReport → Target,
          recon (localProj obs.witnessA) = globalTarget obs.witnessA ∧
          recon (localProj obs.witnessB) = globalTarget obs.witnessB) := by
  refine ⟨Iff.rfl, ?_⟩
  intro obs hLP hGT
  subst hLP; subst hGT
  refine ⟨?_, ?_⟩
  · intro hFac
    exact obs.targetDiffer (hFac obs.witnessA obs.witnessB obs.localAgree)
  · rintro ⟨recon, hA, hB⟩
    exact obs.targetDiffer (hA.symm.trans ((congrArg recon obs.localAgree).trans hB))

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

-- ============================================================================
-- 5. Canonical Shared Wave-2 `M3` Carrier (`EnactedCarrierPi` & `PiShadowTerms`)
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

/-- Connection-erased loop record keeping the four timelike Minkowski leg displacements and
recombination phase while erasing the assigned 4-edge `S3` connection `conn` (matching Slice `M2`
`ErasedConnectionLoopRecord` so `M3` Packet `03` binds directly to non-recovery without claiming
erasure forces zero curvature, keeping `SD-08D` open). -/
structure ErasedConnectionLoopRecord where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  recombPhase : PhaseMu4
  deriving DecidableEq, Repr

/-- Four-component external `Terms` bundle (`N2` / `FiniteCorrespondenceGate` guard):
each shadow requires its own explicit `Terms` flag to retain non-classical/non-mimic structure. -/
structure PiShadowTerms where
  qmPhaseTerms : Bool
  srCausalTerms : Bool
  grHolonomyTerms : Bool
  mindLocusTerms : Bool
  deriving DecidableEq, Repr

def fullShadowTerms : PiShadowTerms :=
  ⟨true, true, true, true⟩

def bareShadowTerms : PiShadowTerms :=
  ⟨false, false, false, false⟩

/-- Canonical presentation-independent finite primitive enacted carrier `Π` (`UM-06A`) uniting:
(a) `DER-9167`-aligned two-pole edge incidence (`occLeft`, `occRight`, `carriedTouch`),
(b) closed four-leg causal schedule (`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`),
(c) exact `QSqrt2` / `QSqrt2I` quantum GHZ & spacelike marginal weights plus assigned `S3`
    plaquette connection `conn` and recombination phase `recombPhase`, and
(d) local participant locus-write state (`locusAStamp`, `locusBStamp`) and `9`-state `M_refl`
    state (`reflState`, `announcedCmd`). -/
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

/-- GR shadow view. Coordinate spans `(dt, dx)` stay visible, whereas `erasedLoop`
    (`LorentzLeg.dtau` and `recombPhase`) is gated on `srCausalTerms && qmPhaseTerms`
    and holonomy/detector fields are gated on `grHolonomyTerms`, so `bareShadowTerms`
    leaks zero SR, QM, or GR internal fields. -/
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

/-- Canonical flat-connection vs. tidal-connection carrier instances sharing identical Lorentzian
legs and recombination phase (`(5 + sqrt(2))/8 > 6/8` GHZ numerator `(5, 1)` vs `(6, 0)`). -/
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

private theorem hol_regauge_core (g0 g1 g2 g3 a b c d : S3) :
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

private theorem evalS3_conj_fixed_core (g k : S3) (p : Fin 3) :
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
                rw [hol_regauge_core g0 g1 g2 g3 a b c d,
                    evalS3_conj_fixed_core g0 (mulS3 d (mulS3 c (mulS3 b a))) bQ]
  · rintro ⟨f, hF, hT⟩
    have hEq :
        projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
          projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal := rfl
    have h42 : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      hF.symm.trans ((congrArg f hEq).trans hT)
    exact (by decide : (4 : Int) ≠ 2) h42

-- ============================================================================
-- 6. Shared Wave-2 `M4` Qualia / Dark-Copy Verdict Types
-- ============================================================================

/-- Public third-person operational trace across all four `EnactedCarrierPi` shadows
    (`QM`, `SR`, `GR`, and `Mind`). -/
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

/-- Explicit bijection witness without `Classical.choice`. -/
def IsBijection {α : Type} (f g : α → α) : Prop :=
  (∀ a : α, g (f a) = a) ∧ (∀ a : α, f (g a) = a)

/-- Candidate constitutive bridge predicate and stalk valuation on `Pi × Bool` tested
    against the four adversarial gates (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`). -/
structure ConstitutiveBridgeCandidate (Pi V X : Type) where
  r : Pi × Bool → X
  s : V → X
  nullSet : V → Prop
  isComparator : Pi → Prop
  isEnacted : Pi → Prop
  antecedent : Pi × Bool → Prop
  bridgePremiseSupplied : Bool

/-- Gate 1a: antecedent and stalk valuation factor through public physical state `Prod.fst`. -/
def PubliclyGrounded {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  FactorsThrough Prod.fst c.r ∧
  ∀ pi : Pi, c.antecedent (pi, true) ↔ c.antecedent (pi, false)

/-- Gate 1b (`NonCircularTerms`): unless an explicit external constitutive bridge premise
    is declared (`bridgePremiseSupplied = true`), the candidate factors through `Prod.fst`. -/
def NonCircularTerms {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  c.bridgePremiseSupplied = false → PubliclyGrounded c

/-- Gate 2 (`AB-PHEN-04`): excludes every 2-state parity/comparator machine from
    constitutive eligibility and preserves comparator null-lift compatibility. -/
def ExcludesTwoStateComparator {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∀ comp : Pi, c.isComparator comp → ∀ b : Bool, ¬ c.antecedent (comp, b)) ∧
  (∀ comp : Pi, c.isComparator comp → CompatibleNullLift c.r c.s c.nullSet (comp, true))

/-- Gate 3 (`AB-PHEN-08` `NT`): non-null phenomenal fiber has cardinality `>= 2`,
    every non-null-preserving label bijection `σ : V ↔ V` preserves readout symmetry
    on non-null states (`c.s (σ v) = c.s v`), and structural physical state relabelings
    `τ : Pi ↔ Pi` preserve `CompatibleNullLift`. -/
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

/-- Gate 4 (`AB-PHEN-16`): multi-null fiber `|V_0| >= 2`, and enacted lit pairs exclude
    every null element `v0 ∈ V_0` rather than only a single designated null constant. -/
def AllNullQuantified {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∃ v0a v0b : V, c.nullSet v0a ∧ c.nullSet v0b ∧ v0a ≠ v0b) ∧
  ∀ pi : Pi, c.isEnacted pi → c.antecedent (pi, true) →
    ∀ v0 : V, c.nullSet v0 → c.r (pi, true) ≠ c.s v0

/-- Non-product intrinsic bundle carrier `p : E → U` for Fork B (Russellian intrinsic monism). -/
structure IntrinsicBundleLift (E U I O : Type) where
  proj : E → U
  stepE : E → I → E
  stepU : U → I → U
  outE : E → O
  outU : U → O
  surj : ∀ u : U, ∃ e : E, proj e = u

def IntrinsicBundleLift.StepProjectable {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ e : E, ∀ i : I, b.proj (b.stepE e i) = b.stepU (b.proj e) i

def IntrinsicBundleLift.OutProjectable {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ e : E, b.outE e = b.outU (b.proj e)

def IntrinsicBundleLift.VerticalAuto {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) (tau tauInv : E → E) : Prop :=
  IsBijection tau tauInv ∧
  (∀ e : E, b.proj (tau e) = b.proj e) ∧
  (∀ e : E, ∀ i : I, b.stepE (tau e) i = tau (b.stepE e i)) ∧
  (∀ e : E, b.outE (tau e) = b.outE e)

def IntrinsicBundleLift.HasSection {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) (sec : U → E) : Prop :=
  ∀ u : U, b.proj (sec u) = u

/-- Constructive predicate separating non-degenerate enacted `EnactedCarrierPi`
    states (`occLeft ≠ occRight ∧ carriedTouch = true`) from degenerate/comparator records. -/
def isEnactedReflectivePi (pi : EnactedCarrierPi) : Bool :=
  decide (pi.occLeft ≠ pi.occRight) && pi.carriedTouch

/-- Explicit fourth-pillar external `Terms` witness (`DER-16571` / Qualia stalk/acquaintance
    clause for `UM-06`), analogous to `PiShadowTerms` for `QM`, `SR`, `GR`, and `Mind`. -/
structure FirstPersonEncounterTerms where
  sealedAccountConfirmed : Bool
  excludesTwoStateComparator : Bool
  allNullExcluded : Bool
  deriving DecidableEq, Repr

def closedEncounterTerms : FirstPersonEncounterTerms :=
  ⟨true, true, true⟩

def publicOnlyEncounterTerms : FirstPersonEncounterTerms :=
  ⟨false, true, true⟩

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

def piPublicTraceObstruction :
    LocalGlobalObstructionSchema (EnactedCarrierPi × Bool) PublicOperationalTracePi Bool where
  localProj := fun ub => publicOperationalTracePi fullShadowTerms ub.1
  globalTarget := fun ub => ub.2
  witnessA := (piStarFlat, true)
  witnessB := (piStarFlat, false)
  localAgree := rfl
  targetDiffer := by decide

def piEncounterTermsObstruction :
    LocalGlobalObstructionSchema
      (EnactedCarrierPi × FirstPersonEncounterTerms) PublicOperationalTracePi Bool where
  localProj := fun pe => publicOperationalTracePi fullShadowTerms pe.1
  globalTarget := fun pe => pe.2.closesStalk pe.1
  witnessA := (piStarFlat, closedEncounterTerms)
  witnessB := (piStarFlat, publicOnlyEncounterTerms)
  localAgree := rfl
  targetDiffer := by decide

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

theorem core_qualia_stalk_schema_and_encounter_terms :
    ¬ FactorsThrough piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget ∧
    ¬ FactorsThrough piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact ((core_schema_fiber_constancy_iff
      piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget).2
      piPublicTraceObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff
      piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget).2
      piEncounterTermsObstruction rfl rfl).1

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

end Chalmers.Core

#print axioms Chalmers.Core.core_schema_fiber_constancy_iff
#print axioms Chalmers.Core.core_mRefl_108_transition_count
#print axioms Chalmers.Core.core_enacted_carrier_pi_shadow_commutation_and_erasure
#print axioms Chalmers.Core.core_publicly_grounded_bridge_preserves_null_lifts
#print axioms Chalmers.Core.core_qualia_stalk_schema_and_encounter_terms
#print axioms Chalmers.Core.core_bare_shadow_terms_zero_leak
