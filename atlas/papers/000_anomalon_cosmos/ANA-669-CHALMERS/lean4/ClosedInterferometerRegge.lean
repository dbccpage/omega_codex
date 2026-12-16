import Init

/-!
# ClosedInterferometerRegge: Closed-Loop SR vs. GR Holonomy & Multi-Hinge Regge Calculus

Standalone Lean 4.33.0 formalization (`import Init` only, zero `Classical.choice`,
axioms strictly within `{propext, Quot.sound}`).

Consolidates the verified Slice M2 certificates (`evidence/m2_sr_gr_holonomy_swarm_receipt.json`)
on declared **terms** (`Terms`, `supplies_terms`, `holds_on`):
1. Genuine 6-element `S3` frame group, orthogonal `3x3` representation `repS3`, and conjugacy
   invariance of fixed-point counts and the non-identity commutator `[s01, s12] = c021`.
2. Closed 4-leg discrete interferometer (`ClosedInterferometerLoop`) supplying four Lorentzian leg
   displacements (`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`), a 4-edge `S3`
   connection `conn`, and recombination phase `recombPhase` as independent fields (`SD-08B` on
   assigned connection and calibrated phase; deriving two-arm timelike transport from leg geometry
   and independently calibrating detector phase remains open in `SD-08D`):
   `srBoostDiamondLoop` realizes rational Pythagorean boost triples `(3, 4, 5)` and `(5, 12, 13)`
   with nonzero proper-time difference (`-16`) and pure-coboundary plaquette holonomy (`K = e`,
   `4 * p_+ = 4`), whereas `grTidalPlaquetteLoop` realizes contractible tidal plaquette holonomy
   (`[s01, s12] = c021 != e`, `4 * p_+ = 2`), invariant across all `6^4 = 1,296` four-vertex
   `S3` regaugings (`closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings`),
   paired with connection-exchange and `i`-phase diagnostic controls
   (`interferometer_reads_assigned_connection_and_phase_controls`), constructive connection-erasure
   non-recovery of both plaquette holonomy and detector readout `4 * p_+`
   (`erased_connection_loses_holonomy_and_detector_readout_recovery`), and the exact Carroll radial
   orthonormal-frame boost-connection rectangle benchmark (`95/512` vs `0` in
   `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`).
3. Contractible `2x2` Thomas-Wigner coboundary factorization over any group law (`GridBoard G`),
   single-edge hold vs. tidal 2-cell non-cancellation across all vertex gauges, and the exact
   `pi`-phase sign-aliasing / angle-reflection boundary (`tagged_pi_alias_and_orientation_boundary`).
4. Multi-hinge discrete Regge complex (`MultiHingeReggeComplex`), discrete Bianchi cocycle
   identity `d1 (d0 phi) = 0`, 3-hinge Bianchi-constrained equilibrium uniqueness when a stationary
   point exists, modulo-`im B^T` matter-load distinguishability with explicit `(0, 0, 0)` vs.
   `(1, 1, 1)` gauge-kernel collision (`bianchi_im_bt_kernel_witness_and_load_distinguishability`),
   unconstrained scalar species-ratio criterion under nonzero masses (`m_a != 0, m_b != 0` in
   `multi_hinge_bianchi_identity_and_stiffness_uniqueness`), plus `OWE-10704` bare-scale freedom
   and `OWE-10705` zero-stiffness dichotomy
   (`multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy`).
5. Sub-triangulation refinement non-uniqueness (`OWE-10706` / `SD-08C`): explicit 4-hinge fans
   `R_A` and `R_B` share coarse plaquette holonomy and discrete Bianchi closure yet diverge on
   bare quadratic curvature energy (`16 < 18`) unless external UV regulator `Terms` are supplied.
-/

namespace Chalmers.ClosedInterferometerRegge

/-! ## 1. Genuine 6-Element `S3` Frame Group & Orthogonal Representation -/

inductive Pt3 where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive S3 where
  | e | s01 | s12 | s02 | c012 | c021
  deriving DecidableEq, Repr

def evalS3 : S3 → Pt3 → Pt3
  | .e, p => p
  | .s01, .p0 => .p1
  | .s01, .p1 => .p0
  | .s01, .p2 => .p2
  | .s12, .p0 => .p0
  | .s12, .p1 => .p2
  | .s12, .p2 => .p1
  | .s02, .p0 => .p2
  | .s02, .p1 => .p1
  | .s02, .p2 => .p0
  | .c012, .p0 => .p1
  | .c012, .p1 => .p2
  | .c012, .p2 => .p0
  | .c021, .p0 => .p2
  | .c021, .p1 => .p0
  | .c021, .p2 => .p1

def ofTripleS3 : Pt3 → Pt3 → Pt3 → S3
  | .p0, .p1, .p2 => .e
  | .p1, .p0, .p2 => .s01
  | .p0, .p2, .p1 => .s12
  | .p2, .p1, .p0 => .s02
  | .p1, .p2, .p0 => .c012
  | .p2, .p0, .p1 => .c021
  | _, _, _ => .e

def mulS3 (g h : S3) : S3 :=
  ofTripleS3 (evalS3 g (evalS3 h .p0)) (evalS3 g (evalS3 h .p1)) (evalS3 g (evalS3 h .p2))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 (mulS3 a b) (invS3 a)) (invS3 b)

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def allS3 : List S3 := [.e, .s01, .s12, .s02, .c012, .c021]

def fixedPointsS3 (k : S3) : Nat :=
  (if evalS3 k .p0 = .p0 then 1 else 0) +
  (if evalS3 k .p1 = .p1 then 1 else 0) +
  (if evalS3 k .p2 = .p2 then 1 else 0)

/-- Basis-vector `p0` overlap `<e_0 | R(k) | e_0>` in the `3x3` permutation representation of `S3`. -/
def e0OverlapS3 (k : S3) : Int :=
  if evalS3 k .p0 = .p0 then 1 else 0

private theorem mulS3_assoc (a b c : S3) : mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem mulS3_one_left (a : S3) : mulS3 .e a = a := by
  cases a <;> decide

private theorem mulS3_one_right (a : S3) : mulS3 a .e = a := by
  cases a <;> decide

private theorem mulS3_inv_left (a : S3) : mulS3 (invS3 a) a = .e := by
  cases a <;> decide

private theorem mulS3_inv_right (a : S3) : mulS3 a (invS3 a) = .e := by
  cases a <;> decide

private theorem invS3_mul_cancel_left (a b : S3) : mulS3 (invS3 a) (mulS3 a b) = b := by
  cases a <;> cases b <;> decide

private theorem mulS3_inv_rev (a b : S3) : invS3 (mulS3 a b) = mulS3 (invS3 b) (invS3 a) := by
  cases a <;> cases b <;> decide

theorem s3_group_and_conjugacy_laws :
    (∀ a : S3, a ∈ allS3) ∧
    allS3.length ^ 4 = 1296 ∧
    (∀ a b c : S3, mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c)) ∧
    (∀ a : S3, mulS3 .e a = a ∧ mulS3 a .e = a) ∧
    (∀ a : S3, mulS3 (invS3 a) a = .e ∧ mulS3 a (invS3 a) = .e) ∧
    commS3 .s01 .s12 = .c021 ∧
    (∀ g k : S3, fixedPointsS3 (mulS3 g (mulS3 k (invS3 g))) = fixedPointsS3 k) ∧
    (∀ h : S3,
      mulS3 h (mulS3 .c021 (invS3 h)) ≠ .e ∧
      fixedPointsS3 (mulS3 h (mulS3 .c021 (invS3 h))) = 0 ∧
      (mulS3 h (mulS3 .c021 (invS3 h)) = .c012 ∨ mulS3 h (mulS3 .c021 (invS3 h)) = .c021)) := by
  refine ⟨?_, by decide, mulS3_assoc, ?_, ?_, by decide, ?_, ?_⟩
  · intro a; cases a <;> decide
  · intro a; exact ⟨mulS3_one_left a, mulS3_one_right a⟩
  · intro a; exact ⟨mulS3_inv_left a, mulS3_inv_right a⟩
  · intro g k; cases g <;> cases k <;> decide
  · intro h; cases h <;> decide

/-! ## 2. Closed 4-Leg Interferometer: SR Boost Diamond (`K = 0`) vs. GR Tidal Plaquette (`K != 0`) -/

structure VertexGauge where
  g0 : S3
  g1 : S3
  g2 : S3
  g3 : S3
  deriving DecidableEq, Repr

def VertexGauge.one : VertexGauge := ⟨.e, .e, .e, .e⟩

def VertexGauge.mul (g h : VertexGauge) : VertexGauge :=
  ⟨mulS3 g.g0 h.g0, mulS3 g.g1 h.g1, mulS3 g.g2 h.g2, mulS3 g.g3 h.g3⟩

structure PlaquetteConnection where
  uSplit : S3
  uUpper : S3
  uHold : S3
  uLower : S3
  deriving DecidableEq, Repr

def PlaquetteConnection.idConn : PlaquetteConnection := ⟨.e, .e, .e, .e⟩

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

inductive PhaseMu4 where
  | one | posI | negOne | negI
  deriving DecidableEq, Repr

def PhaseMu4.ofQuarterTurns (q : Nat) : PhaseMu4 :=
  match q % 4 with
  | 0 => .one
  | 1 => .posI
  | 2 => .negOne
  | _ => .negI

def PhaseMu4.reInt : PhaseMu4 → Int
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

def visSqNum2 : PhaseMu4 → Nat
  | .one => 2
  | .posI => 1
  | .negOne => 0
  | .negI => 1

/-- Calculated static-hold Rindler witness (`xi_1 = 1/2, xi_2 = 3/4, g_0 = 1, dt = 1`,
giving `dtau = 1/4` i.e. `1` quarter-turn, accel ratio `a_2/a_1 = 2/3`, Kretschmann `K = 0`)
aligned with `Chalmers.EnactedProcessCalculus` (`SD-02A`). -/
structure RindlerStaticHoldSpec where
  xi1Num : Nat
  xi1Den : Nat
  xi2Num : Nat
  xi2Den : Nat
  deriving DecidableEq, Repr

def canonicalRindlerHold : RindlerStaticHoldSpec := ⟨1, 2, 3, 4⟩

/-- Quarter-turn count `4 * (xi_2 - xi_1)` when integral. -/
def RindlerStaticHoldSpec.quarterTurns (h : RindlerStaticHoldSpec) : Option Nat :=
  let d := h.xi1Den * h.xi2Den
  let num4 := 4 * (h.xi2Num * h.xi1Den - h.xi1Num * h.xi2Den)
  if d = 0 || h.xi2Num * h.xi1Den < h.xi1Num * h.xi2Den then none
  else if num4 % d = 0 then some (num4 / d) else none

/-- Calculated static-hold Schwarzschild witness (`r_1 = 4/3, r_2 = 16/7, r_s = 1`,
lapse squares `N_1^2 = 1/4, N_2^2 = 9/16`, `dtau = 3/4 - 1/2 = 1/4` i.e. `1` quarter-turn,
accel ratio `a_2/a_1 = 49/216`, Kretschmann `K_1 = 2187/1024`) aligned with `SD-02A`. -/
structure SchwarzschildStaticHoldSpec where
  r1Num : Nat
  r1Den : Nat
  r2Num : Nat
  r2Den : Nat
  n1Num : Nat
  n1Den : Nat
  n2Num : Nat
  n2Den : Nat
  deriving DecidableEq, Repr

def canonicalSchwarzschildHold : SchwarzschildStaticHoldSpec := ⟨4, 3, 16, 7, 1, 2, 3, 4⟩

def SchwarzschildStaticHoldSpec.lapsesCertified (h : SchwarzschildStaticHoldSpec) : Bool :=
  (0 < h.r1Den) && (0 < h.r2Den) && (0 < h.n1Den) && (0 < h.n2Den) &&
  (h.r1Den < h.r1Num) && (h.r2Den < h.r2Num) &&
  (h.n1Num * h.n1Num * h.r1Num == (h.r1Num - h.r1Den) * h.n1Den * h.n1Den) &&
  (h.n2Num * h.n2Num * h.r2Num == (h.r2Num - h.r2Den) * h.n2Den * h.n2Den)

def SchwarzschildStaticHoldSpec.quarterTurns (h : SchwarzschildStaticHoldSpec) : Option Nat :=
  if !h.lapsesCertified then none
  else
    let d := h.n1Den * h.n2Den
    let num4 := 4 * (h.n2Num * h.n1Den - h.n1Num * h.n2Den)
    if d = 0 || h.n2Num * h.n1Den < h.n1Num * h.n2Den then none
    else if num4 % d = 0 then some (num4 / d) else none

/-- Exact rational `(num, den)` subtraction `(n1, d1) - (n2, d2) = (n1 * d2 - n2 * d1, d1 * d2)`. -/
def ratSubPair (x y : Int × Int) : Int × Int :=
  (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

/-- Exact rational equality with explicit nonzero denominators (`x.2 ≠ 0 ∧ y.2 ≠ 0`). -/
def ratEqNonzeroDen (x y : Int × Int) : Prop :=
  x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ x.1 * y.2 = y.1 * x.2

/-- Orthonormal-frame Rindler radial boost-connection rectangle difference `a - a` over
unit coordinate time `dt = 1` across two static-hold heights (`N'(ell) = a` constant). -/
def rindlerRectBoostLoop (a : Int × Int) : Int × Int :=
  ratSubPair a a

/-- Orthonormal-frame Schwarzschild radial boost rate `N'(ell) = 1 / (2 r^2)` (`r_s = 1`,
`ds^2 = -N(ell)^2 dt^2 + d ell^2`) at rational radius `r = rNum / rDen`, represented as
`(rDen^2, 2 * rNum^2)`. -/
def schwarzschildRadialBoostRate (rNum rDen : Int) : Int × Int :=
  (rDen * rDen, 2 * rNum * rNum)

/-- Orthonormal-frame Schwarzschild radial boost-connection rectangle loop difference over
unit coordinate time `dt = 1` across `r_1` and `r_2`: `1 / (2 r_1^2) - 1 / (2 r_2^2)`. -/
def schwarzschildRectBoostLoop (h : SchwarzschildStaticHoldSpec) : Int × Int :=
  ratSubPair
    (schwarzschildRadialBoostRate (Int.ofNat h.r1Num) (Int.ofNat h.r1Den))
    (schwarzschildRadialBoostRate (Int.ofNat h.r2Num) (Int.ofNat h.r2Den))

/-- Closed 4-leg interferometer supplying four explicit timelike Minkowski leg displacements
(`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`), a 4-edge `S3` plaquette connection
`conn`, a static-hold quarter-turn clock datum, and a recombination reference phase `recombPhase`
as independent fields. Closed-loop readout `closedLoopPPlusNum4` evaluates the assigned connection
and calibrated recombination phase (`SD-08B`); deriving two-arm timelike transport from leg
geometry and independently calibrating detector phase is tracked as open bridge `SD-08D`. -/
structure ClosedInterferometerLoop where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  holdQuarterTurns : Option Nat
  recombPhase : PhaseMu4
  baseQutrit : Pt3
  deriving DecidableEq, Repr

def ClosedInterferometerLoop.legsValidB (L : ClosedInterferometerLoop) : Bool :=
  L.splitLeg.validTimelike && L.upperTravelLeg.validTimelike &&
  L.holdLeg.validTimelike && L.lowerRecombLeg.validTimelike

def ClosedInterferometerLoop.closesB (L : ClosedInterferometerLoop) : Bool :=
  (L.splitLeg.dt + L.upperTravelLeg.dt == L.holdLeg.dt + L.lowerRecombLeg.dt) &&
  (L.splitLeg.dx + L.upperTravelLeg.dx == L.holdLeg.dx + L.lowerRecombLeg.dx)

def ClosedInterferometerLoop.properTimeDiff (L : ClosedInterferometerLoop) : Int :=
  (L.splitLeg.dtau + L.upperTravelLeg.dtau) - (L.holdLeg.dtau + L.lowerRecombLeg.dtau)

def ClosedInterferometerLoop.staticHoldVisSq (L : ClosedInterferometerLoop) : Option (Nat × Nat) :=
  L.holdQuarterTurns.map (fun q => (visSqNum2 (PhaseMu4.ofQuarterTurns q), 2))

def ClosedInterferometerLoop.regauge (L : ClosedInterferometerLoop) (g : VertexGauge) :
    ClosedInterferometerLoop :=
  { L with
    conn := L.conn.regauge g
    baseQutrit := evalS3 g.g0 L.baseQutrit }

/-- Closed-loop `4 * p_+` qutrit-frame recombination numerator (`2 + 2 * Re(e^{i phi}) * <chi | R(K) | chi>`),
matching `EnactedInterferometerProcess` when comparing upper vs. lower loop paths back to `v0`. -/
def ClosedInterferometerLoop.closedLoopPPlusNum4 (L : ClosedInterferometerLoop) : Int :=
  let overlap : Int := if evalS3 L.conn.holonomy L.baseQutrit == L.baseQutrit then 1 else 0
  2 + 2 * L.recombPhase.reInt * overlap

/-- Abelian `Z/2` parity shadow prediction for `4 * p_+` (replaces `R(K)` overlap with `signS3 K == false`). -/
def ClosedInterferometerLoop.shadowLoopPPlusNum4 (L : ClosedInterferometerLoop) : Int :=
  let ovShadow : Int := if signS3 L.conn.holonomy == false then 1 else 0
  2 + 2 * L.recombPhase.reInt * ovShadow

def srPureGauge : VertexGauge := ⟨.e, .s01, .c021, .s01⟩

/-- Flat Minkowski / boosted closed diamond (`K = e` pure coboundary, Pythagorean `(3,4,5)` and `(5,12,13)`
legs scaled to common coordinate span `65`, proper-time difference `104 - 120 = -16`). -/
def srBoostDiamondLoop : ClosedInterferometerLoop where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := ⟨.s01, .s12, .s12, .s01⟩
  holdQuarterTurns := canonicalRindlerHold.quarterTurns
  recombPhase := .one
  baseQutrit := .p0

/-- Curved contractible tidal plaquette loop (`[s01, s12] = c021 != e`, closed legs `(13, 5, 12)` vs. `(13, 0, 13)`,
proper-time difference `24 - 26 = -2`, static-hold `V^2 = 1/2` from Schwarzschild `r = 4/3, 16/7`). -/
def grTidalPlaquetteLoop : ClosedInterferometerLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  conn := ⟨.s12, .s01, .s12, .s01⟩
  holdQuarterTurns := canonicalSchwarzschildHold.quarterTurns
  recombPhase := .one
  baseQutrit := .p0

/-- Diagnostic control: SR boost-diamond leg kinematics paired with the curved tidal connection. -/
def srLegsWithGrConnLoop : ClosedInterferometerLoop :=
  { srBoostDiamondLoop with conn := grTidalPlaquetteLoop.conn }

/-- Diagnostic control: GR plaquette leg kinematics paired with the flat pure-coboundary connection. -/
def grLegsWithSrConnLoop : ClosedInterferometerLoop :=
  { grTidalPlaquetteLoop with conn := srBoostDiamondLoop.conn }

/-- Diagnostic control: SR boost-diamond loop with recombination phase shifted to `posI` (`i`). -/
def srFlatPhasePosILoop : ClosedInterferometerLoop :=
  { srBoostDiamondLoop with recombPhase := .posI }

private theorem compConjS3 (g1 h1 a g0 h0 : S3) :
    mulS3 (mulS3 g1 (mulS3 (mulS3 h1 a) (invS3 h0))) (invS3 g0) =
      mulS3 (mulS3 (mulS3 g1 h1) a) (invS3 (mulS3 g0 h0)) := by
  cases g1 <;> cases h1 <;> cases a <;> cases g0 <;> cases h0 <;> decide

private theorem cancelMidS3 (x y z w : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 z w) = mulS3 x (mulS3 y w) := by
  rw [mulS3_assoc (mulS3 x y) (invS3 z) (mulS3 z w), invS3_mul_cancel_left z w, mulS3_assoc x y w]

private theorem cancelMid2S3 (x y z u v : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 (mulS3 z u) v) =
      mulS3 x (mulS3 y (mulS3 u v)) := by
  rw [mulS3_assoc z u v, cancelMidS3 x y z (mulS3 u v)]

private theorem hol_regauge_raw (g0 g1 g2 g3 a b c d : S3) :
    mulS3 (mulS3 (mulS3 g0 d) (invS3 g3))
      (mulS3 (mulS3 (mulS3 g3 c) (invS3 g2))
        (mulS3 (mulS3 (mulS3 g2 b) (invS3 g1)) (mulS3 (mulS3 g1 a) (invS3 g0)))) =
      mulS3 g0 (mulS3 (mulS3 d (mulS3 c (mulS3 b a))) (invS3 g0)) := by
  rw [cancelMid2S3 g2 b g1 a (invS3 g0),
      cancelMidS3 g3 c g2 (mulS3 b (mulS3 a (invS3 g0))),
      cancelMidS3 g0 d g3 (mulS3 c (mulS3 b (mulS3 a (invS3 g0)))),
      mulS3_assoc d (mulS3 c (mulS3 b a)) (invS3 g0),
      mulS3_assoc c (mulS3 b a) (invS3 g0),
      mulS3_assoc b a (invS3 g0)]

theorem plaquette_holonomy_regauge_conjugation (A : PlaquetteConnection) (g h : VertexGauge) :
    (A.regauge VertexGauge.one) = A ∧
    ((A.regauge h).regauge g) = A.regauge (VertexGauge.mul g h) ∧
    (A.regauge g).holonomy = mulS3 g.g0 (mulS3 A.holonomy (invS3 g.g0)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases A with
    | mk a b c d =>
        cases a <;> cases b <;> cases c <;> cases d <;> decide
  · cases g with
    | mk g0 g1 g2 g3 =>
        cases h with
        | mk h0 h1 h2 h3 =>
            cases A with
            | mk a b c d =>
                dsimp [PlaquetteConnection.regauge, VertexGauge.mul]
                rw [compConjS3 g1 h1 a g0 h0, compConjS3 g2 h2 b g1 h1,
                    compConjS3 g3 h3 c g2 h2, compConjS3 g0 h0 d g3 h3]
  · cases g with
    | mk g0 g1 g2 g3 =>
        cases A with
        | mk a b c d =>
            exact hol_regauge_raw g0 g1 g2 g3 a b c d

private theorem evalS3_conj_fixed_beq (g k : S3) (p : Pt3) :
    (evalS3 (mulS3 g (mulS3 k (invS3 g))) (evalS3 g p) == evalS3 g p) =
      (evalS3 k p == p) := by
  cases g <;> cases k <;> cases p <;> decide

private theorem closedLoopPPlusNum4_regauge (L : ClosedInterferometerLoop) (g : VertexGauge) :
    (L.regauge g).closedLoopPPlusNum4 = L.closedLoopPPlusNum4 := by
  have hHol := (plaquette_holonomy_regauge_conjugation L.conn g VertexGauge.one).2.2
  dsimp [ClosedInterferometerLoop.closedLoopPPlusNum4, ClosedInterferometerLoop.regauge]
  rw [hHol, evalS3_conj_fixed_beq g.g0 L.conn.holonomy L.baseQutrit]

theorem sr_boost_diamond_zero_curvature_holonomy :
    srBoostDiamondLoop.legsValidB = true ∧
    srBoostDiamondLoop.closesB = true ∧
    srBoostDiamondLoop.splitLeg = ⟨13 * 5, 13 * 3, 13 * 4⟩ ∧
    srBoostDiamondLoop.lowerRecombLeg = ⟨5 * 13, 5 * 5, 5 * 12⟩ ∧
    srBoostDiamondLoop.properTimeDiff = -16 ∧
    srBoostDiamondLoop.conn ≠ PlaquetteConnection.idConn ∧
    srBoostDiamondLoop.conn = PlaquetteConnection.idConn.regauge srPureGauge ∧
    (∀ g : VertexGauge,
      (srBoostDiamondLoop.regauge g).conn.holonomy = .e ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 = 4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hHol : (srBoostDiamondLoop.conn.regauge g).holonomy = .e := by
    rw [(plaquette_holonomy_regauge_conjugation srBoostDiamondLoop.conn g VertexGauge.one).2.2]
    have hBase : srBoostDiamondLoop.conn.holonomy = .e := by decide
    rw [hBase, mulS3_one_left, mulS3_inv_right]
  refine ⟨hHol, ?_⟩
  rw [closedLoopPPlusNum4_regauge]
  decide

theorem gr_tidal_plaquette_regauging_invariant :
    grTidalPlaquetteLoop.legsValidB = true ∧
    grTidalPlaquetteLoop.closesB = true ∧
    grTidalPlaquetteLoop.properTimeDiff = -2 ∧
    grTidalPlaquetteLoop.conn.holonomy = commS3 .s01 .s12 ∧
    commS3 .s01 .s12 = .c021 ∧
    grTidalPlaquetteLoop.shadowLoopPPlusNum4 = 4 ∧
    (∀ g : VertexGauge,
      (grTidalPlaquetteLoop.regauge g).conn.holonomy ≠ .e ∧
      fixedPointsS3 (grTidalPlaquetteLoop.regauge g).conn.holonomy = 0 ∧
      ((grTidalPlaquetteLoop.regauge g).conn.holonomy = .c012 ∨
       (grTidalPlaquetteLoop.regauge g).conn.holonomy = .c021) ∧
      (grTidalPlaquetteLoop.regauge g).closedLoopPPlusNum4 = 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hHol : (grTidalPlaquetteLoop.conn.regauge g).holonomy =
      mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    rw [(plaquette_holonomy_regauge_conjugation grTidalPlaquetteLoop.conn g VertexGauge.one).2.2]
    rfl
  have hConj := s3_group_and_conjugacy_laws.2.2.2.2.2.2.2 g.g0
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.1
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.2.1
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.2.2
  · rw [closedLoopPPlusNum4_regauge]
    decide

theorem closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings :
    canonicalRindlerHold.quarterTurns = some 1 ∧
    canonicalSchwarzschildHold.lapsesCertified = true ∧
    canonicalSchwarzschildHold.quarterTurns = some 1 ∧
    srBoostDiamondLoop.staticHoldVisSq = some (1, 2) ∧
    grTidalPlaquetteLoop.staticHoldVisSq = some (1, 2) ∧
    srBoostDiamondLoop.staticHoldVisSq = grTidalPlaquetteLoop.staticHoldVisSq ∧
    (∀ g g' : VertexGauge,
      (srBoostDiamondLoop.regauge g).conn.holonomy = .e ∧
      (grTidalPlaquetteLoop.regauge g').conn.holonomy ≠ .e ∧
      (srBoostDiamondLoop.regauge g).conn.holonomy ≠
        (grTidalPlaquetteLoop.regauge g').conn.holonomy ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 = 4 ∧
      (grTidalPlaquetteLoop.regauge g').closedLoopPPlusNum4 = 2 ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 ≠
        (grTidalPlaquetteLoop.regauge g').closedLoopPPlusNum4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g g'
  have hs := sr_boost_diamond_zero_curvature_holonomy.2.2.2.2.2.2.2 g
  have hg := gr_tidal_plaquette_regauging_invariant.2.2.2.2.2.2 g'
  refine ⟨hs.1, hg.1, ?_, hs.2, hg.2.2.2, ?_⟩
  · rw [hs.1]; intro hEq; exact hg.1 hEq.symm
  · rw [hs.2, hg.2.2.2]; decide

/-- Connection-exchange and phase-shift diagnostic controls (`SD-08B` / `SD-08D` scope fence):
exchanging assigned connections (`SR` legs with tidal `conn` gives `4 * p_+ = 2`, i.e. `p_+ = 1/2`;
tidal legs with flat `conn` gives `4 * p_+ = 4`, i.e. `p_+ = 1`) and shifting the flat loop's
recombination phase to `posI` (`i`) gives `4 * p_+ = 2` (`p_+ = 1/2`) across all `6^4 = 1,296`
four-vertex `S3` regaugings, showing directly that `closedLoopPPlusNum4` reads the assigned
connection and recombination phase rather than deriving transport from leg displacements alone. -/
theorem interferometer_reads_assigned_connection_and_phase_controls :
    srLegsWithGrConnLoop.legsValidB = true ∧
    srLegsWithGrConnLoop.closesB = true ∧
    srLegsWithGrConnLoop.properTimeDiff = -16 ∧
    grLegsWithSrConnLoop.legsValidB = true ∧
    grLegsWithSrConnLoop.closesB = true ∧
    grLegsWithSrConnLoop.properTimeDiff = -2 ∧
    srFlatPhasePosILoop.legsValidB = true ∧
    srFlatPhasePosILoop.closesB = true ∧
    (∀ g : VertexGauge,
      (srLegsWithGrConnLoop.regauge g).conn.holonomy ≠ .e ∧
      (srLegsWithGrConnLoop.regauge g).closedLoopPPlusNum4 = 2 ∧
      (grLegsWithSrConnLoop.regauge g).conn.holonomy = .e ∧
      (grLegsWithSrConnLoop.regauge g).closedLoopPPlusNum4 = 4 ∧
      (srFlatPhasePosILoop.regauge g).conn.holonomy = .e ∧
      (srFlatPhasePosILoop.regauge g).closedLoopPPlusNum4 = 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hs := sr_boost_diamond_zero_curvature_holonomy.2.2.2.2.2.2.2 g
  have hg := gr_tidal_plaquette_regauging_invariant.2.2.2.2.2.2 g
  have hSwapSRHol : (srLegsWithGrConnLoop.regauge g).conn.holonomy ≠ .e := hg.1
  have hSwapGRHol : (grLegsWithSrConnLoop.regauge g).conn.holonomy = .e := hs.1
  have hPhaseHol : (srFlatPhasePosILoop.regauge g).conn.holonomy = .e := hs.1
  refine ⟨hSwapSRHol, ?_, hSwapGRHol, ?_, hPhaseHol, ?_⟩
  · rw [closedLoopPPlusNum4_regauge]; decide
  · rw [closedLoopPPlusNum4_regauge]; decide
  · rw [closedLoopPPlusNum4_regauge]; decide

/-- Connection-erased loop record keeping the four timelike Minkowski leg displacements and
recombination phase while erasing the assigned 4-edge `S3` connection `conn` (grounding `M3`
Packet `03` projection-loss non-recovery while keeping `SD-08D` geometry-derived transport open). -/
structure ErasedConnectionLoopRecord where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  recombPhase : PhaseMu4
  deriving DecidableEq, Repr

/-- Forgetful map erasing `conn` from a `ClosedInterferometerLoop`. -/
def eraseConnection (L : ClosedInterferometerLoop) : ErasedConnectionLoopRecord where
  splitLeg := L.splitLeg
  upperTravelLeg := L.upperTravelLeg
  holdLeg := L.holdLeg
  lowerRecombLeg := L.lowerRecombLeg
  recombPhase := L.recombPhase

/-- Connection-erasure non-recovery theorem (`SD-08B` / `SD-08D` / `M3` Packet `03` grounding):
`srBoostDiamondLoop` and `srLegsWithGrConnLoop` have identical connection-erased records
(`eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop`), yet have distinct
plaquette holonomies (`.e` vs. `.c021`) and distinct detector readouts (`4 * p_+ = 4` vs.
`4 * p_+ = 2`, invariant across all `6^4 = 1,296` four-vertex `S3` regaugings); hence neither
the plaquette holonomy nor the detector readout `4 * p_+` factors through `eraseConnection`. -/
theorem erased_connection_loses_holonomy_and_detector_readout_recovery :
    eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop ∧
    srBoostDiamondLoop.conn.holonomy = .e ∧
    srLegsWithGrConnLoop.conn.holonomy = .c021 ∧
    srBoostDiamondLoop.conn.holonomy ≠ srLegsWithGrConnLoop.conn.holonomy ∧
    srBoostDiamondLoop.closedLoopPPlusNum4 = 4 ∧
    srLegsWithGrConnLoop.closedLoopPPlusNum4 = 2 ∧
    srBoostDiamondLoop.closedLoopPPlusNum4 ≠ srLegsWithGrConnLoop.closedLoopPPlusNum4 ∧
    (¬ ∃ f : ErasedConnectionLoopRecord → S3,
        f (eraseConnection srBoostDiamondLoop) = srBoostDiamondLoop.conn.holonomy ∧
        f (eraseConnection srLegsWithGrConnLoop) = srLegsWithGrConnLoop.conn.holonomy) ∧
    (¬ ∃ f : ErasedConnectionLoopRecord → Int,
        f (eraseConnection srBoostDiamondLoop) = srBoostDiamondLoop.closedLoopPPlusNum4 ∧
        f (eraseConnection srLegsWithGrConnLoop) = srLegsWithGrConnLoop.closedLoopPPlusNum4) ∧
    (∀ g g' : VertexGauge,
      eraseConnection (srBoostDiamondLoop.regauge g) =
        eraseConnection (srLegsWithGrConnLoop.regauge g') ∧
      ¬ ∃ f : ErasedConnectionLoopRecord → Int,
        f (eraseConnection (srBoostDiamondLoop.regauge g)) =
          (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 ∧
        f (eraseConnection (srLegsWithGrConnLoop.regauge g')) =
          (srLegsWithGrConnLoop.regauge g').closedLoopPPlusNum4) := by
  have hErase : eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop := rfl
  have hHolNe : srBoostDiamondLoop.conn.holonomy ≠ srLegsWithGrConnLoop.conn.holonomy := by decide
  have hPNe : srBoostDiamondLoop.closedLoopPPlusNum4 ≠ srLegsWithGrConnLoop.closedLoopPPlusNum4 := by
    decide
  refine ⟨hErase, rfl, rfl, hHolNe, rfl, rfl, hPNe, ?_, ?_, ?_⟩
  · intro ⟨f, hf1, hf2⟩
    exact hHolNe (hf1.symm.trans ((congrArg f hErase).trans hf2))
  · intro ⟨f, hf1, hf2⟩
    exact hPNe (hf1.symm.trans ((congrArg f hErase).trans hf2))
  · intro g g'
    have hErReg :
        eraseConnection (srBoostDiamondLoop.regauge g) =
          eraseConnection (srLegsWithGrConnLoop.regauge g') := rfl
    refine ⟨hErReg, ?_⟩
    intro ⟨f, hf1, hf2⟩
    rw [closedLoopPPlusNum4_regauge] at hf1
    rw [closedLoopPPlusNum4_regauge] at hf2
    exact hPNe (hf1.symm.trans ((congrArg f hErReg).trans hf2))

/-- Exact Carroll radial orthonormal-frame boost-connection (`N'(ell) dt`) rectangle benchmark
over unit coordinate time (`dt = 1`) across static-hold heights (`SD-08B`, with two-arm timelike
transport and independent detector-phase calibration kept open in `SD-08D`):
Rindler constant slope `a` cancels (`a - a = 0`), whereas Schwarzschild (`r_s = 1`,
`N'(ell) = 1 / (2 r^2)`) across `r_1 = 4/3` (`9/32`) and `r_2 = 16/7` (`49/512`) yields exact
non-canceling boost-loop residual `9/32 - 49/512 = 95/512 != 0` (`gcd(95, 512) = 1`). -/
theorem carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512 :
    (∀ aNum aDen : Int, aDen ≠ 0 →
      ratEqNonzeroDen (rindlerRectBoostLoop (aNum, aDen)) (0, 1)) ∧
    schwarzschildRadialBoostRate (Int.ofNat canonicalSchwarzschildHold.r1Num)
      (Int.ofNat canonicalSchwarzschildHold.r1Den) = (9, 32) ∧
    schwarzschildRadialBoostRate (Int.ofNat canonicalSchwarzschildHold.r2Num)
      (Int.ofNat canonicalSchwarzschildHold.r2Den) = (49, 512) ∧
    ratEqNonzeroDen (schwarzschildRectBoostLoop canonicalSchwarzschildHold) (95, 512) ∧
    ¬ ratEqNonzeroDen (schwarzschildRectBoostLoop canonicalSchwarzschildHold) (0, 1) ∧
    Nat.gcd 95 512 = 1 := by
  refine ⟨?_, rfl, rfl, ?_, ?_, by decide⟩
  · intro aNum aDen hDen
    refine ⟨?_, by decide, ?_⟩
    · dsimp [rindlerRectBoostLoop, ratSubPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with h | h <;> exact hDen h
    · dsimp [rindlerRectBoostLoop, ratSubPair]
      rw [Int.sub_self, Int.zero_mul, Int.zero_mul]
  · refine ⟨by decide, by decide, by decide⟩
  · intro h
    exact absurd h.2.2 (by decide)

/-! ## 3. Contractible `2x2` Thomas-Wigner Coboundary & `pi`-Phase Aliasing Fence -/

structure GroupLaw (G : Type u) where
  one : G
  op : G → G → G
  back : G → G
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  idL : ∀ a, op one a = a
  idR : ∀ a, op a one = a
  invL : ∀ a, op (back a) a = one
  invR : ∀ a, op a (back a) = one

section GridCoboundary

variable {G : Type u} (L : GroupLaw G)

private theorem popR (a b : G) : L.op a (L.op (L.back a) b) = b := by
  rw [← L.assoc, L.invR, L.idL]

private theorem popL (a b : G) : L.op (L.back a) (L.op a b) = b := by
  rw [← L.assoc, L.invL, L.idL]

private theorem inv_unique (a b : G) (h : L.op a b = L.one) : L.back a = b := by
  calc
    L.back a = L.op (L.back a) L.one := (L.idR _).symm
    _ = L.op (L.back a) (L.op a b) := by rw [h]
    _ = b := popL L a b

private theorem back_op (a b : G) : L.back (L.op a b) = L.op (L.back b) (L.back a) := by
  apply inv_unique L
  simp only [L.assoc, popR, L.invR]

private theorem back_back (a : G) : L.back (L.back a) = a := inv_unique L _ _ (L.invL a)

def deltaG (a b : G) : G := L.op a (L.back b)

private theorem deltaG_unit (a b : G) : deltaG L a b = L.one ↔ a = b := by
  constructor
  · intro h
    calc
      a = L.op (deltaG L a b) b := by simp only [deltaG, L.assoc, L.invL, L.idR]
      _ = b := by rw [h, L.idL]
  · intro h
    exact h ▸ L.invR b

def twistG (s t x : G) : G := L.op (L.back s) (L.op x t)

private theorem twistG_chain (s t w x y : G) :
    L.op (twistG L s t x) (twistG L t w y) = twistG L s w (L.op x y) := by
  simp only [twistG, L.assoc, popR]

private theorem twistG_delta (s t x y : G) :
    deltaG L (twistG L s t x) (twistG L s t y) = twistG L s s (deltaG L x y) := by
  simp only [twistG, deltaG, back_op, back_back, L.assoc, popR]

private theorem twistG_unit (s : G) : twistG L s s L.one = L.one := by
  simp only [twistG, L.idL, L.invL]

private theorem conjG_ne (s k : G) (h : k ≠ L.one) : twistG L s s k ≠ L.one := by
  intro he
  apply h
  calc
    k = L.op s (L.op (twistG L s s k) (L.back s)) := by
      simp only [twistG, L.assoc, L.invR, L.idR, popR]
    _ = L.one := by rw [he, L.idL, L.invR]

inductive GridStep where | a | b deriving DecidableEq, Repr
inductive GridSite where | z | o | t deriving DecidableEq, Repr

def gridSrc : GridStep → GridSite | .a => .z | .b => .o
def gridDst : GridStep → GridSite | .a => .o | .b => .t

abbrev GridGauge (A : Type u) := GridSite → GridSite → A

structure GridBoard (A : Type u) where
  h : GridStep → GridSite → A
  v : GridSite → GridStep → A

def regaugeBoard (D : GridBoard G) (g : GridGauge G) : GridBoard G where
  h i y := twistG L (g (gridSrc i) y) (g (gridDst i) y) (D.h i y)
  v x j := twistG L (g x (gridSrc j)) (g x (gridDst j)) (D.v x j)

def cellHolonomy (D : GridBoard G) (i j : GridStep) : G :=
  deltaG L
    (L.op (D.h i (gridSrc j)) (D.v (gridDst i) j))
    (L.op (D.v (gridSrc i) j) (D.h i (gridDst j)))

def FlatBoard (D : GridBoard G) : Prop := ∀ i j, cellHolonomy L D i j = L.one

private theorem cellHolonomy_regauge (D : GridBoard G) (g : GridGauge G) (i j : GridStep) :
    cellHolonomy L (regaugeBoard L D g) i j =
      twistG L (g (gridSrc i) (gridSrc j)) (g (gridSrc i) (gridSrc j)) (cellHolonomy L D i j) := by
  simp only [cellHolonomy, regaugeBoard, twistG_chain, twistG_delta]

def rowWord (D : GridBoard G) (y : GridSite) : G := L.op (D.h .a y) (D.h .b y)
def colWord (D : GridBoard G) (x : GridSite) : G := L.op (D.v x .a) (D.v x .b)

def perimeterHolonomy (D : GridBoard G) : G :=
  deltaG L (L.op (rowWord L D .z) (colWord L D .t)) (L.op (colWord L D .z) (rowWord L D .t))

private theorem rowWord_regauge (D : GridBoard G) (g : GridGauge G) (y : GridSite) :
    rowWord L (regaugeBoard L D g) y = twistG L (g .z y) (g .t y) (rowWord L D y) :=
  twistG_chain L _ _ _ _ _

private theorem colWord_regauge (D : GridBoard G) (g : GridGauge G) (x : GridSite) :
    colWord L (regaugeBoard L D g) x = twistG L (g x .z) (g x .t) (colWord L D x) :=
  twistG_chain L _ _ _ _ _

private theorem perimeter_regauge (D : GridBoard G) (g : GridGauge G) :
    perimeterHolonomy L (regaugeBoard L D g) =
      twistG L (g .z .z) (g .z .z) (perimeterHolonomy L D) := by
  simp only [perimeterHolonomy, rowWord_regauge, colWord_regauge, twistG_chain, twistG_delta]

def gridWalk (s : G) (d : GridStep → G) : GridSite → G
  | .z => s
  | .o => L.op s (d .a)
  | .t => L.op (L.op s (d .a)) (d .b)

private theorem gridWalk_next (s : G) (d : GridStep → G) (i : GridStep) :
    L.op (gridWalk L s d (gridSrc i)) (d i) = gridWalk L s d (gridDst i) := by
  cases i <;> rfl

def gridPotential (D : GridBoard G) (x y : GridSite) : G :=
  gridWalk L (gridWalk L L.one (fun i => D.h i .z) x) (D.v x) y

private theorem pot_v (D : GridBoard G) (x : GridSite) (j : GridStep) :
    L.op (gridPotential L D x (gridSrc j)) (D.v x j) = gridPotential L D x (gridDst j) :=
  gridWalk_next L _ _ j

private theorem pot_lift (D : GridBoard G) (f : FlatBoard L D) (i j : GridStep)
    (h : L.op (gridPotential L D (gridSrc i) (gridSrc j)) (D.h i (gridSrc j)) =
      gridPotential L D (gridDst i) (gridSrc j)) :
    L.op (gridPotential L D (gridSrc i) (gridDst j)) (D.h i (gridDst j)) =
      gridPotential L D (gridDst i) (gridDst j) := by
  have q : L.op (D.h i (gridSrc j)) (D.v (gridDst i) j) =
      L.op (D.v (gridSrc i) j) (D.h i (gridDst j)) :=
    (deltaG_unit L _ _).mp (f i j)
  calc
    _ = L.op (gridPotential L D (gridSrc i) (gridSrc j))
          (L.op (D.v (gridSrc i) j) (D.h i (gridDst j))) := by
          rw [← pot_v L D (gridSrc i) j, L.assoc]
    _ = L.op (gridPotential L D (gridSrc i) (gridSrc j))
          (L.op (D.h i (gridSrc j)) (D.v (gridDst i) j)) := by rw [q]
    _ = _ := by rw [← L.assoc, h, pot_v]

private theorem pot_h (D : GridBoard G) (f : FlatBoard L D) (i : GridStep) (y : GridSite) :
    L.op (gridPotential L D (gridSrc i) y) (D.h i y) = gridPotential L D (gridDst i) y := by
  have h0 : L.op (gridPotential L D (gridSrc i) .z) (D.h i .z) = gridPotential L D (gridDst i) .z :=
    gridWalk_next L L.one (fun k => D.h k .z) i
  have h1 := pot_lift L D f i .a h0
  cases y with
  | z => exact h0
  | o => exact h1
  | t => exact pot_lift L D f i .b h1

def coboundaryLink (a b : G) : G := L.op (L.back a) b

private theorem solve_link (a x b : G) (h : L.op a x = b) : x = coboundaryLink L a b := by
  rw [← h]
  exact (popL L a x).symm

private theorem link_chain (a b c : G) :
    L.op (coboundaryLink L a b) (coboundaryLink L b c) = coboundaryLink L a c := by
  simp only [coboundaryLink, L.assoc, popR]

def FactorsAsCoboundary (D : GridBoard G) : Prop :=
  ∃ p : GridGauge G,
    (∀ i y, D.h i y = coboundaryLink L (p (gridSrc i) y) (p (gridDst i) y)) ∧
    (∀ x j, D.v x j = coboundaryLink L (p x (gridSrc j)) (p x (gridDst j)))

private theorem factors_perimeter (D : GridBoard G) (f : FactorsAsCoboundary L D) :
    perimeterHolonomy L D = L.one := by
  obtain ⟨p, hp, vp⟩ := f
  simp only [perimeterHolonomy, rowWord, colWord, hp, vp, gridSrc, gridDst, link_chain, deltaG, L.invR]

theorem thomas_wigner_flat_holonomy_factors_as_pure_coboundary
    (D : GridBoard G) (f : FlatBoard L D) :
    FactorsAsCoboundary L D ∧
    perimeterHolonomy L D = L.one ∧
    (∀ g : GridGauge G,
      perimeterHolonomy L (regaugeBoard L D g) =
        twistG L (g .z .z) (g .z .z) (perimeterHolonomy L D) ∧
      perimeterHolonomy L (regaugeBoard L D g) = L.one) := by
  have p : FactorsAsCoboundary L D :=
    ⟨gridPotential L D,
     fun i y => solve_link L _ _ _ (pot_h L D f i y),
     fun x j => solve_link L _ _ _ (pot_v L D x j)⟩
  have e := factors_perimeter L D p
  refine ⟨p, e, ?_⟩
  intro g
  exact ⟨perimeter_regauge L D g, by rw [perimeter_regauge, e, twistG_unit]⟩

private theorem separate_cell (D T : GridBoard G) (f : FlatBoard L D) (i j : GridStep)
    (k : cellHolonomy L T i j ≠ L.one) (g h : GridGauge G) :
    cellHolonomy L (regaugeBoard L D g) i j ≠ cellHolonomy L (regaugeBoard L T h) i j := by
  simp only [cellHolonomy_regauge, f i j, twistG_unit]
  intro he
  exact conjG_ne L _ _ k he.symm

end GridCoboundary

def s3GroupLaw : GroupLaw S3 where
  one := .e
  op := mulS3
  back := invS3
  assoc := mulS3_assoc
  idL := mulS3_one_left
  idR := mulS3_one_right
  invL := mulS3_inv_left
  invR := mulS3_inv_right

def pureCoboundaryBoard {G : Type u} (L : GroupLaw G) (p : GridGauge G) : GridBoard G where
  h i y := coboundaryLink L (p (gridSrc i) y) (p (gridDst i) y)
  v x j := coboundaryLink L (p x (gridSrc j)) (p x (gridDst j))

def tidalBoardS3 : GridBoard S3 where
  h i _ := match i with | .a => .s01 | .b => .e
  v _ j := match j with | .a => .s12 | .b => .e

theorem rindler_matches_single_edge_hold_not_tidal_2cell
    (D : GridBoard S3) (f : FlatBoard s3GroupLaw D) :
    canonicalRindlerHold.quarterTurns = canonicalSchwarzschildHold.quarterTurns ∧
    srBoostDiamondLoop.staticHoldVisSq = grTidalPlaquetteLoop.staticHoldVisSq ∧
    cellHolonomy s3GroupLaw tidalBoardS3 .a .a = .c021 ∧
    perimeterHolonomy s3GroupLaw tidalBoardS3 = .c021 ∧
    (∀ g h : GridGauge S3,
      cellHolonomy s3GroupLaw (regaugeBoard s3GroupLaw D g) .a .a ≠
        cellHolonomy s3GroupLaw (regaugeBoard s3GroupLaw tidalBoardS3 h) .a .a ∧
      perimeterHolonomy s3GroupLaw (regaugeBoard s3GroupLaw D g) ≠
        perimeterHolonomy s3GroupLaw (regaugeBoard s3GroupLaw tidalBoardS3 h)) := by
  have kc : cellHolonomy s3GroupLaw tidalBoardS3 .a .a ≠ s3GroupLaw.one := by decide
  have kp : perimeterHolonomy s3GroupLaw tidalBoardS3 ≠ s3GroupLaw.one := by decide
  have e := (thomas_wigner_flat_holonomy_factors_as_pure_coboundary s3GroupLaw D f).2.1
  refine ⟨by decide, by decide, rfl, rfl, ?_⟩
  intro g h
  refine ⟨separate_cell s3GroupLaw D tidalBoardS3 f .a .a kc g h, ?_⟩
  rw [perimeter_regauge s3GroupLaw D g, e, twistG_unit, perimeter_regauge s3GroupLaw tidalBoardS3 h]
  intro he
  exact conjG_ne s3GroupLaw _ _ kp he.symm

inductive SignedContrast where
  | zero | pos (n : Nat) | neg (n : Nat)
  deriving DecidableEq, Repr

def flipContrast : SignedContrast → SignedContrast
  | .zero => .zero
  | .pos n => .neg n
  | .neg n => .pos n

def enabledSignChoice (free b : Bool) : Prop := b = false ∨ free = true

def taggedSense {T : Type v} (a : SignedContrast) (tag : Bool → T) (b : Bool) : SignedContrast × T :=
  (if b then flipContrast a else a, tag b)

def NoPiAlias {T : Type v} (a : SignedContrast) (tag : Bool → T) (free : Bool) : Prop :=
  ∀ b d, enabledSignChoice free b → enabledSignChoice free d →
    taggedSense a tag b ≠ taggedSense (flipContrast a) tag d

def reflectQuarterAngle : PhaseMu4 → PhaseMu4
  | .one => .one
  | .posI => .negI
  | .negOne => .negOne
  | .negI => .posI

private theorem flipContrast_involutive (a : SignedContrast) :
    flipContrast (flipContrast a) = a := by
  cases a <;> rfl

private theorem flipContrast_fixed (a : SignedContrast) :
    a = flipContrast a ↔ a = .zero := by
  cases a <;> simp [flipContrast]

theorem tagged_pi_alias_and_orientation_boundary
    {T : Type v} (a : SignedContrast) (tag : Bool → T) (free : Bool) :
    (NoPiAlias a tag free ↔ a ≠ .zero ∧ (free = false ∨ tag false ≠ tag true)) ∧
    reflectQuarterAngle .negOne = .negOne ∧
    (∀ ph : PhaseMu4, reflectQuarterAngle ph ≠ ph ↔ ph = .posI ∨ ph = .negI) := by
  refine ⟨?_, rfl, ?_⟩
  · constructor
    · intro h
      constructor
      · intro z
        subst z
        exact h false false (Or.inl rfl) (Or.inl rfl) rfl
      · cases free with
        | false => exact Or.inl rfl
        | true =>
          right
          intro ht
          apply h false true (Or.inl rfl) (Or.inr rfl)
          change (a, tag false) = (flipContrast (flipContrast a), tag true)
          rw [flipContrast_involutive, ht]
    · intro h b d eb ed he
      have bd : b = d := by
        cases h.2 with
        | inl closed =>
          have forceOff (w : Bool) (hw : enabledSignChoice free w) : w = false := by
            cases hw with
            | inl k => exact k
            | inr k => rw [closed] at k; cases k
          exact (forceOff b eb).trans (forceOff d ed).symm
        | inr tagged =>
          have ht : tag b = tag d := congrArg Prod.snd he
          cases b <;> cases d
          · rfl
          · exact False.elim (tagged ht)
          · exact False.elim (tagged ht.symm)
          · rfl
      subst bd
      have hf := congrArg Prod.fst he
      cases b with
      | false => exact h.1 ((flipContrast_fixed a).mp hf)
      | true =>
        change flipContrast a = flipContrast (flipContrast a) at hf
        rw [flipContrast_involutive] at hf
        exact h.1 ((flipContrast_fixed a).mp hf.symm)
  · intro ph; cases ph <;> decide

/-! ## 4. Multi-Hinge Regge Complex, Discrete Bianchi, `SD-06B`, and `OWE-10704..10705` -/

/-- Finite multi-hinge discrete Regge complex with `H` hinges and `V` vertices:
edge/deficit configuration `Fin H → Int`, stiffness weights `alpha`, reference deficits `kappa0`,
linearized vertex-to-hinge coboundary `d0`, and linearized Bianchi cycle map `bianchi`. -/
structure MultiHingeReggeComplex (H V : Nat) where
  alpha : Fin H → Int
  kappa0 : Fin H → Int
  d0 : (Fin V → Int) → (Fin H → Int)
  bianchi : (Fin H → Int) → Int

def hIdx0 : Fin 3 := ⟨0, by decide⟩
def hIdx1 : Fin 3 := ⟨1, by decide⟩
def hIdx2 : Fin 3 := ⟨2, by decide⟩

def triangleReggeComplex (a0 a1 a2 k00 k01 k02 : Int) : MultiHingeReggeComplex 3 3 where
  alpha
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
  kappa0
    | ⟨0, _⟩ => k00
    | ⟨1, _⟩ => k01
    | ⟨2, _⟩ => k02
  d0 phi
    | ⟨0, _⟩ => phi hIdx1 - phi hIdx0
    | ⟨1, _⟩ => phi hIdx2 - phi hIdx1
    | ⟨2, _⟩ => phi hIdx0 - phi hIdx2
  bianchi k :=
    k hIdx0 + k hIdx1 + k hIdx2

def basisVec3 (i : Fin 3) (step : Int) : Fin 3 → Int :=
  fun j => if i = j then step else 0

def singleHingeEnergy (a k0 l x : Int) : Int :=
  a * (x - k0) * (x - k0) + 2 * l * x

/-- Scaled quadratic 3-hinge Regge-matter action
`S_total(s, C, load, k) = s * sum_i [alpha_i * (k_i - kappa0_i)^2 + 2 * load_i * k_i]`. -/
def multiHingeAction3 (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) : Int :=
  s * (singleHingeEnergy (C.alpha hIdx0) (C.kappa0 hIdx0) (load hIdx0) (k hIdx0) +
       singleHingeEnergy (C.alpha hIdx1) (C.kappa0 hIdx1) (load hIdx1) (k hIdx1) +
       singleHingeEnergy (C.alpha hIdx2) (C.kappa0 hIdx2) (load hIdx2) (k hIdx2))

/-- Centered finite variation along hinge `i`: `S(k + e_i) - S(k - e_i)`. -/
def multiHingeVariation3 (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) (i : Fin 3) : Int :=
  multiHingeAction3 s C load (fun j => k j + basisVec3 i 1 j) -
    multiHingeAction3 s C load (fun j => k j - basisVec3 i 1 j)

/-- Cleared-denominator (`denom > 0`) stationary equilibrium on the Bianchi subspace `bianchi k = 0`:
`B(k) = 0` and for every Bianchi-tangent variation `v` (`B(v) = 0`),
`sum_i (alpha_i * (k_i - denom * kappa0_i) + denom * load_i) * v_i = 0`. -/
def BianchiStationary3 (denom : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) : Prop :=
  C.bianchi k = 0 ∧
  ∀ v : Fin 3 → Int, C.bianchi v = 0 →
    (C.alpha hIdx0 * (k hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * v hIdx0 +
    (C.alpha hIdx1 * (k hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * v hIdx1 +
    (C.alpha hIdx2 * (k hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * v hIdx2 = 0

/-- Image of `B^T` for `B = (1, 1, 1)` on 3 hinges: uniform gauge-shift loads `(c, c, c)`
annihilated on the Bianchi tangent kernel `v_0 + v_1 + v_2 = 0`. -/
def InImBTranspose3 (u : Fin 3 → Int) : Prop :=
  ∃ c : Int, u hIdx0 = c ∧ u hIdx1 = c ∧ u hIdx2 = c

def zeroLoad3 : Fin 3 → Int := fun _ => 0
def onesLoad3 : Fin 3 → Int := fun _ => 1
def zeroHinges3 : Fin 3 → Int := fun _ => 0

def unitFlatTriangleComplex : MultiHingeReggeComplex 3 3 :=
  triangleReggeComplex 1 1 1 0 0 0

/-- Cleared-denominator `SD-06B` unconstrained scalar species shift numerator/denominator
`(kappa0 - kStar) / m = (g * tau) / (alpha * m)` (requiring `alpha > 0` and `m ≠ 0` so
denominator `alpha * m ≠ 0`). -/
def sd06bShiftPair (alpha g tau m : Int) : Int × Int :=
  (g * tau, alpha * m)

private theorem singleHingeEnergy_diff (a k0 l x : Int) :
    singleHingeEnergy a k0 l (x + 1) - singleHingeEnergy a k0 l (x - 1) =
      4 * (a * (x - k0) + l) := by
  dsimp [singleHingeEnergy]
  have hP : x + 1 - k0 = (x - k0) + 1 := by omega
  have hM : x - 1 - k0 = (x - k0) - 1 := by omega
  rw [hP, hM]
  have hQuad : a * ((x - k0) + 1) * ((x - k0) + 1) -
      a * ((x - k0) - 1) * ((x - k0) - 1) = 4 * (a * (x - k0)) := by
    have h1 : a * ((x - k0) + 1) * ((x - k0) + 1) =
        (a * (x - k0)) * (x - k0) + 2 * (a * (x - k0)) + a := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      omega
    have h2 : a * ((x - k0) - 1) * ((x - k0) - 1) =
        (a * (x - k0)) * (x - k0) - 2 * (a * (x - k0)) + a := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
      omega
    rw [h1, h2]
    omega
  have hLin : 2 * l * (x + 1) - 2 * l * (x - 1) = 4 * l := by
    rw [← Int.mul_sub (2 * l)]
    have hTwo : (x + 1) - (x - 1) = 2 := by omega
    rw [hTwo]
    omega
  omega

private theorem multiHingeVariation3_formula (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) (i : Fin 3) :
    multiHingeVariation3 s C load k i =
      4 * s * (C.alpha i * (k i - C.kappa0 i) + load i) := by
  have hFactor : ∀ a : Int, s * (4 * a) = 4 * s * a := fun a => by
    rw [← Int.mul_assoc s 4 a, Int.mul_comm s 4]
  match i with
  | ⟨0, _⟩ =>
      have hi : (⟨0, ‹_›⟩ : Fin 3) = hIdx0 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx0 1 hIdx0 = 1 := rfl
      have hb1 : basisVec3 hIdx0 1 hIdx1 = 0 := rfl
      have hb2 : basisVec3 hIdx0 1 hIdx2 = 0 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ uplus uminus v w : Int, (uplus + v + w) - (uminus + v + w) = uplus - uminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]
  | ⟨1, _⟩ =>
      have hi : (⟨1, ‹_›⟩ : Fin 3) = hIdx1 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx1 1 hIdx0 = 0 := rfl
      have hb1 : basisVec3 hIdx1 1 hIdx1 = 1 := rfl
      have hb2 : basisVec3 hIdx1 1 hIdx2 = 0 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ u vplus vminus w : Int, (u + vplus + w) - (u + vminus + w) = vplus - vminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]
  | ⟨2, _⟩ =>
      have hi : (⟨2, ‹_›⟩ : Fin 3) = hIdx2 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx2 1 hIdx0 = 0 := rfl
      have hb1 : basisVec3 hIdx2 1 hIdx1 = 0 := rfl
      have hb2 : basisVec3 hIdx2 1 hIdx2 = 1 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ u v wplus wminus : Int, (u + v + wplus) - (u + v + wminus) = wplus - wminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]

private theorem pos_quad_sum3_zero {a0 a1 a2 u0 u1 u2 : Int}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hSum : a0 * (u0 * u0) + a1 * (u1 * u1) + a2 * (u2 * u2) = 0) :
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
  have sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
    rcases Int.lt_trichotomy x 0 with hlt | rfl | hgt
    · have hpos : 0 < (-x) * (-x) := Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul_neg] at hpos
      omega
    · decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)
  have ht0 : 0 ≤ a0 * (u0 * u0) := Int.mul_nonneg (by omega) (sq_nonneg u0)
  have ht1 : 0 ≤ a1 * (u1 * u1) := Int.mul_nonneg (by omega) (sq_nonneg u1)
  have ht2 : 0 ≤ a2 * (u2 * u2) := Int.mul_nonneg (by omega) (sq_nonneg u2)
  have hz0 : a0 * (u0 * u0) = 0 := by omega
  have hz1 : a1 * (u1 * u1) = 0 := by omega
  have hz2 : a2 * (u2 * u2) = 0 := by omega
  have hu0 : u0 = 0 := by
    rcases Int.mul_eq_zero.mp hz0 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  have hu1 : u1 = 0 := by
    rcases Int.mul_eq_zero.mp hz1 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  have hu2 : u2 = 0 := by
    rcases Int.mul_eq_zero.mp hz2 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  exact ⟨hu0, hu1, hu2⟩

/-- Discrete Bianchi cocycle identity (`bianchi (d0 phi) = 0`), 3-hinge positive-definite
stiffness uniqueness when a Bianchi-stationary equilibrium exists, and separate unconstrained
scalar `SD-06B` species-ratio equivalence under explicit nonzero mass guards (`m_a ≠ 0`, `m_b ≠ 0`,
rejecting `m = 0` zero denominators; `1/2 = 1/2` vs. `1/200 != 1/2`). -/
theorem multi_hinge_bianchi_identity_and_stiffness_uniqueness :
    (∀ (a0 a1 a2 k00 k01 k02 : Int) (phi : Fin 3 → Int),
      (triangleReggeComplex a0 a1 a2 k00 k01 k02).bianchi
        ((triangleReggeComplex a0 a1 a2 k00 k01 k02).d0 phi) = 0) ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load k1 k2 : Fin 3 → Int),
      0 < a0 → 0 < a1 → 0 < a2 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load k1 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load k2 →
      k1 = k2) ∧
    (∀ (alpha tau g_a m_a g_b m_b : Int),
      0 < alpha → tau ≠ 0 → m_a ≠ 0 → m_b ≠ 0 →
      (sd06bShiftPair alpha g_a tau m_a).2 ≠ 0 ∧
      (sd06bShiftPair alpha g_b tau m_b).2 ≠ 0 ∧
      (ratEqNonzeroDen (sd06bShiftPair alpha g_a tau m_a) (sd06bShiftPair alpha g_b tau m_b) ↔
        g_a * m_b = g_b * m_a)) ∧
    (∀ alpha g tau : Int, ¬ ratEqNonzeroDen (sd06bShiftPair alpha g tau 0) (1, 2)) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 2 3 3) (1, 2) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 4 3 6) (1, 2) ∧
    ¬ ratEqNonzeroDen (sd06bShiftPair 4 4 3 600) (1, 2) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 4 3 600) (1, 200) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 k00 k01 k02 phi
    dsimp [triangleReggeComplex, hIdx0, hIdx1, hIdx2]
    omega
  · intro denom a0 a1 a2 k00 k01 k02 load k1 k2 ha0 ha1 ha2 hSt1 hSt2
    let C := triangleReggeComplex a0 a1 a2 k00 k01 k02
    let u : Fin 3 → Int := fun i => k1 i - k2 i
    have hBu : C.bianchi u = 0 := by
      have hb1 := hSt1.1
      have hb2 := hSt2.1
      dsimp [C, triangleReggeComplex, u] at hb1 hb2 ⊢
      omega
    have hEq1 := hSt1.2 u hBu
    have hEq2 := hSt2.2 u hBu
    have hDiff : a0 * (u hIdx0 * u hIdx0) +
        a1 * (u hIdx1 * u hIdx1) +
        a2 * (u hIdx2 * u hIdx2) = 0 := by
      have hSubEq :
          ((C.alpha hIdx0 * (k1 hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * u hIdx0 +
           (C.alpha hIdx1 * (k1 hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * u hIdx1 +
           (C.alpha hIdx2 * (k1 hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * u hIdx2) -
          ((C.alpha hIdx0 * (k2 hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * u hIdx0 +
           (C.alpha hIdx1 * (k2 hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * u hIdx1 +
           (C.alpha hIdx2 * (k2 hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * u hIdx2) = 0 := by
        rw [hEq1, hEq2]; rfl
      have hTerm : ∀ (a c l x1 x2 : Int),
          (a * (x1 - c) + l) * (x1 - x2) - (a * (x2 - c) + l) * (x1 - x2) =
            a * ((x1 - x2) * (x1 - x2)) := fun a c l x1 x2 => by
        rw [← Int.sub_mul]
        have hInner : (a * (x1 - c) + l) - (a * (x2 - c) + l) = a * (x1 - x2) := by
          simp only [Int.mul_sub]
          omega
        rw [hInner, Int.mul_assoc]
      have hCombine : ∀ p1 q1 r1 p2 q2 r2 : Int,
          (p1 + q1 + r1) - (p2 + q2 + r2) = (p1 - p2) + (q1 - q2) + (r1 - r2) :=
        fun _ _ _ _ _ _ => by omega
      dsimp [C, triangleReggeComplex, hIdx0, hIdx1, hIdx2, u] at hSubEq ⊢
      rw [hCombine, hTerm, hTerm, hTerm] at hSubEq
      exact hSubEq
    have ⟨hu0, hu1, hu2⟩ := pos_quad_sum3_zero ha0 ha1 ha2 hDiff
    funext i
    match i with
    | ⟨0, _⟩ =>
        have hi : (⟨0, ‹_›⟩ : Fin 3) = hIdx0 := rfl
        rw [hi]; dsimp [u] at hu0; omega
    | ⟨1, _⟩ =>
        have hi : (⟨1, ‹_›⟩ : Fin 3) = hIdx1 := rfl
        rw [hi]; dsimp [u] at hu1; omega
    | ⟨2, _⟩ =>
        have hi : (⟨2, ‹_›⟩ : Fin 3) = hIdx2 := rfl
        rw [hi]; dsimp [u] at hu2; omega
  · intro alpha tau g_a m_a g_b m_b hAlpha hTau hMa hMb
    have hDenA : (sd06bShiftPair alpha g_a tau m_a).2 ≠ 0 := by
      dsimp [sd06bShiftPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with hA | hM
      · omega
      · exact hMa hM
    have hDenB : (sd06bShiftPair alpha g_b tau m_b).2 ≠ 0 := by
      dsimp [sd06bShiftPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with hA | hM
      · omega
      · exact hMb hM
    refine ⟨hDenA, hDenB, ?_⟩
    have hSwap : ∀ x y z w : Int, (x * y) * (z * w) = (z * y) * (x * w) := fun x y z w => by
      simp only [Int.mul_left_comm, Int.mul_comm]
    constructor
    · intro hEq
      have hCross := hEq.2.2
      dsimp [sd06bShiftPair] at hCross
      have hFact : (alpha * tau) * (g_a * m_b - g_b * m_a) = 0 := by
        rw [Int.mul_sub]
        have hL : (alpha * tau) * (g_a * m_b) = (g_a * tau) * (alpha * m_b) := hSwap alpha tau g_a m_b
        have hR : (alpha * tau) * (g_b * m_a) = (g_b * tau) * (alpha * m_a) := hSwap alpha tau g_b m_a
        rw [hL, hR, hCross, Int.sub_self]
      rcases Int.mul_eq_zero.mp hFact with hAT | hGM
      · rcases Int.mul_eq_zero.mp hAT with hA | hT
        · omega
        · exact False.elim (hTau hT)
      · omega
    · intro hGM
      refine ⟨hDenA, hDenB, ?_⟩
      dsimp [sd06bShiftPair]
      have hL : (g_a * tau) * (alpha * m_b) = (alpha * tau) * (g_a * m_b) := hSwap g_a tau alpha m_b
      have hR : (g_b * tau) * (alpha * m_a) = (alpha * tau) * (g_b * m_a) := hSwap g_b tau alpha m_a
      rw [hL, hR, hGM]
  · intro alpha g tau h
    have hz : (sd06bShiftPair alpha g tau 0).2 = 0 := by
      dsimp [sd06bShiftPair]; exact Int.mul_zero alpha
    exact h.1 hz
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · intro h; exact absurd h.2.2 (by decide)
  · exact ⟨by decide, by decide, by decide⟩

/-- `im B^T` gauge-kernel collision witness and modulo-`im B^T` matter-load distinguishability
on the 3-hinge Bianchi-constrained Regge model (`SD-06B`):
1. With `B = (1, 1, 1)`, unit stiffness `(1, 1, 1)`, zero reference deficits `(0, 0, 0)`, and
   `denom = 1`, distinct matter loads `zeroLoad3 = (0, 0, 0)` and `onesLoad3 = (1, 1, 1)` satisfy
   `onesLoad3 - zeroLoad3 ∈ im B^T` and share the **exact same** constrained equilibrium
   `zeroHinges3 = (0, 0, 0)`.
2. For any `denom > 0`, two matter loads `load1` and `load2` admit a common Bianchi-stationary
   hinge vector `kStar` if and only if `load1 - load2 ∈ im B^T`; hence `load1 - load2 ∉ im B^T`
   strictly separates any Bianchi-stationary equilibria `k1 ≠ k2`. -/
theorem bianchi_im_bt_kernel_witness_and_load_distinguishability :
    zeroLoad3 ≠ onesLoad3 ∧
    InImBTranspose3 (fun i => onesLoad3 i - zeroLoad3 i) ∧
    BianchiStationary3 1 unitFlatTriangleComplex zeroLoad3 zeroHinges3 ∧
    BianchiStationary3 1 unitFlatTriangleComplex onesLoad3 zeroHinges3 ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 kStar : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 kStar →
      (BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 kStar ↔
        InImBTranspose3 (fun i => load1 i - load2 i))) ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 k1 k2 : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 k1 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 k2 →
      ¬ InImBTranspose3 (fun i => load1 i - load2 i) →
      k1 ≠ k2) := by
  have hNe : zeroLoad3 ≠ onesLoad3 := by
    intro hEq
    have h0 := congrFun hEq hIdx0
    exact (by decide : (0 : Int) ≠ 1) h0
  have hImOnes : InImBTranspose3 (fun i => onesLoad3 i - zeroLoad3 i) :=
    ⟨1, rfl, rfl, rfl⟩
  have hZeroSt : BianchiStationary3 1 unitFlatTriangleComplex zeroLoad3 zeroHinges3 := by
    refine ⟨rfl, ?_⟩
    intro v _
    dsimp [unitFlatTriangleComplex, triangleReggeComplex, zeroLoad3, zeroHinges3, hIdx0, hIdx1, hIdx2]
    omega
  have hOnesSt : BianchiStationary3 1 unitFlatTriangleComplex onesLoad3 zeroHinges3 := by
    refine ⟨rfl, ?_⟩
    intro v hv
    dsimp [unitFlatTriangleComplex, triangleReggeComplex, onesLoad3, zeroHinges3, hIdx0, hIdx1, hIdx2] at hv ⊢
    omega
  have hIff : ∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 kStar : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 kStar →
      (BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 kStar ↔
        InImBTranspose3 (fun i => load1 i - load2 i)) := by
    intro denom a0 a1 a2 k00 k01 k02 load1 load2 kStar hDen hSt1
    let C := triangleReggeComplex a0 a1 a2 k00 k01 k02
    constructor
    · intro hSt2
      let v01 : Fin 3 → Int := fun i => if i = hIdx0 then 1 else if i = hIdx1 then -1 else 0
      let v12 : Fin 3 → Int := fun i => if i = hIdx1 then 1 else if i = hIdx2 then -1 else 0
      have hv01 : C.bianchi v01 = 0 := rfl
      have hv12 : C.bianchi v12 = 0 := rfl
      have eq1_01 := hSt1.2 v01 hv01
      have eq2_01 := hSt2.2 v01 hv01
      have eq1_12 := hSt1.2 v12 hv12
      have eq2_12 := hSt2.2 v12 hv12
      have hv01_0 : v01 hIdx0 = 1 := rfl
      have hv01_1 : v01 hIdx1 = -1 := rfl
      have hv01_2 : v01 hIdx2 = 0 := rfl
      have hv12_0 : v12 hIdx0 = 0 := rfl
      have hv12_1 : v12 hIdx1 = 1 := rfl
      have hv12_2 : v12 hIdx2 = -1 := rfl
      rw [hv01_0, hv01_1, hv01_2] at eq1_01 eq2_01
      rw [hv12_0, hv12_1, hv12_2] at eq1_12 eq2_12
      have hDiff01 : denom * ((load1 hIdx0 - load2 hIdx0) - (load1 hIdx1 - load2 hIdx1)) = 0 := by
        simp only [Int.mul_sub]
        omega
      have hDiff12 : denom * ((load1 hIdx1 - load2 hIdx1) - (load1 hIdx2 - load2 hIdx2)) = 0 := by
        simp only [Int.mul_sub]
        omega
      have hd01 : load1 hIdx0 - load2 hIdx0 = load1 hIdx1 - load2 hIdx1 := by
        rcases Int.mul_eq_zero.mp hDiff01 with hd | hsub
        · omega
        · omega
      have hd12 : load1 hIdx1 - load2 hIdx1 = load1 hIdx2 - load2 hIdx2 := by
        rcases Int.mul_eq_zero.mp hDiff12 with hd | hsub
        · omega
        · omega
      exact ⟨load1 hIdx0 - load2 hIdx0, rfl, hd01.symm, (hd01.trans hd12).symm⟩
    · intro ⟨c, hc0, hc1, hc2⟩
      dsimp at hc0 hc1 hc2
      refine ⟨hSt1.1, ?_⟩
      intro v hv
      have h1 := hSt1.2 v hv
      have hl0 : load2 hIdx0 = load1 hIdx0 - c := by omega
      have hl1 : load2 hIdx1 = load1 hIdx1 - c := by omega
      have hl2 : load2 hIdx2 = load1 hIdx2 - c := by omega
      have hB : v hIdx0 + v hIdx1 + v hIdx2 = 0 := hv
      have hShift :
          (denom * c) * v hIdx0 + (denom * c) * v hIdx1 + (denom * c) * v hIdx2 = 0 := by
        rw [← Int.mul_add (denom * c) (v hIdx0) (v hIdx1),
            ← Int.mul_add (denom * c) (v hIdx0 + v hIdx1) (v hIdx2),
            hB, Int.mul_zero]
      have hStep : ∀ (p l d c0 w : Int),
          (p + d * (l - c0)) * w = (p + d * l) * w - (d * c0) * w := fun p l d c0 w => by
        rw [Int.mul_sub, ← Int.add_sub_assoc, Int.sub_mul]
      rw [hl0, hl1, hl2, hStep, hStep, hStep]
      have hRearr : ∀ (r0 s0 r1 s1 r2 s2 : Int),
          (r0 - s0) + (r1 - s1) + (r2 - s2) = (r0 + r1 + r2) - (s0 + s1 + s2) :=
        fun _ _ _ _ _ _ => by omega
      rw [hRearr, h1, hShift, Int.sub_zero]
  refine ⟨hNe, hImOnes, hZeroSt, hOnesSt, hIff, ?_⟩
  intro denom a0 a1 a2 k00 k01 k02 load1 load2 k1 k2 hDen hSt1 hSt2 hNotIm hEq
  subst hEq
  exact hNotIm ((hIff denom a0 a1 a2 k00 k01 k02 load1 load2 k1 hDen hSt1).mp hSt2)

/-- `OWE-10704` bare-scale freedom (uniform positive unit rescaling `s > 0` preserves stationary
multi-hinge configurations, keeping `G` and `hbar` as external `Terms`) and `OWE-10705`
zero-stiffness dichotomy (`alpha = 0` leaves zero-load hinges completely degenerate across
distinct stress labels while leaving nonzero-load hinges without unconstrained solutions). -/
theorem multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy :
    (∀ (s : Int) (C : MultiHingeReggeComplex 3 3) (load k : Fin 3 → Int) (i : Fin 3),
      0 < s →
      (multiHingeVariation3 s C load k i = 0 ↔ multiHingeVariation3 1 C load k i = 0)) ∧
    (∀ (k00 k01 k02 : Int) (stress1 stress2 k : Fin 3 → Int) (i : Fin 3),
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
        (fun j => 0 * stress1 j) k i = 0 ∧
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
        (fun j => 0 * stress2 j) k i = 0) ∧
    (∀ (k00 k01 k02 : Int) (load k : Fin 3 → Int) (i : Fin 3),
      load i ≠ 0 →
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02) load k i ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s C load k i hs
    rw [multiHingeVariation3_formula s C load k i, multiHingeVariation3_formula 1 C load k i]
    constructor
    · intro h
      have h4s : 4 * s ≠ 0 := by omega
      rcases Int.mul_eq_zero.mp h with hLeft | hRight
      · exact False.elim (h4s hLeft)
      · rw [hRight]; decide
    · intro h
      have h4 : (4 * (1 : Int)) = 4 := rfl
      rw [h4] at h
      rcases Int.mul_eq_zero.mp h with hFour | hRight
      · exact False.elim ((by decide : (4 : Int) ≠ 0) hFour)
      · rw [hRight, Int.mul_zero]
  · intro k00 k01 k02 stress1 stress2 k i
    have hz : ∀ st : Fin 3 → Int,
        multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
          (fun j => 0 * st j) k i = 0 := by
      intro st
      rw [multiHingeVariation3_formula]
      match i with
      | ⟨0, _⟩ => dsimp [triangleReggeComplex]; omega
      | ⟨1, _⟩ => dsimp [triangleReggeComplex]; omega
      | ⟨2, _⟩ => dsimp [triangleReggeComplex]; omega
    exact ⟨hz stress1, hz stress2⟩
  · intro k00 k01 k02 load k i hLoad hZero
    rw [multiHingeVariation3_formula] at hZero
    have hZeroAlpha : (triangleReggeComplex 0 0 0 k00 k01 k02).alpha i = 0 := by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hZeroAlpha, Int.zero_mul, Int.zero_add] at hZero
    have hLoadZero : load i = 0 := by omega
    exact hLoad hLoadZero

/-! ## 5. `OWE-10706` / `SD-08C` Sub-Triangulation Refinement Fence -/

structure GridPoint2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure QuadDefects4 where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq, Repr

def QuadDefects4.total (q : QuadDefects4) : Int := q.q0 + q.q1 + q.q2 + q.q3

def sqV0 : GridPoint2 := ⟨0, 0⟩
def sqV1 : GridPoint2 := ⟨4, 0⟩
def sqV2 : GridPoint2 := ⟨4, 4⟩
def sqV3 : GridPoint2 := ⟨0, 4⟩

structure PlaquetteRefinement where
  center : GridPoint2
  inside : 0 < center.x ∧ center.x < 4 ∧ 0 < center.y ∧ center.y < 4
  spoke : QuadDefects4

def refinementRA : PlaquetteRefinement := ⟨⟨2, 2⟩, by decide, ⟨0, 0, 0, 0⟩⟩
def refinementRB : PlaquetteRefinement := ⟨⟨2, 1⟩, by decide, ⟨1, 0, 1, 1⟩⟩

def hingeTriangles (r : PlaquetteRefinement) : List (GridPoint2 × GridPoint2 × GridPoint2) :=
  [(r.center, sqV0, sqV1), (r.center, sqV1, sqV2),
   (r.center, sqV2, sqV3), (r.center, sqV3, sqV0)]

def twiceTriangleArea (t : GridPoint2 × GridPoint2 × GridPoint2) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

def coarseRim : QuadDefects4 := ⟨2, 2, 2, 2⟩

def faceDefects (r : PlaquetteRefinement) : QuadDefects4 :=
  let s := r.spoke
  ⟨s.q0 + coarseRim.q0 - s.q1, s.q1 + coarseRim.q1 - s.q2,
   s.q2 + coarseRim.q2 - s.q3, s.q3 + coarseRim.q3 - s.q0⟩

def turnClass32 (ticks : Int) : Int := ticks % 32

structure CoarsePlaquette where
  loopHolonomy : Int
  loopDefect : Int
  deriving DecidableEq, Repr

def coarseProject (r : PlaquetteRefinement) : CoarsePlaquette :=
  let d := (faceDefects r).total
  ⟨turnClass32 d, d⟩

def capDefect : Int := -coarseRim.total

def bianchiResidual (r : PlaquetteRefinement) : Int := (coarseProject r).loopDefect + capDefect

def RefinementBianchi (r : PlaquetteRefinement) : Prop :=
  bianchiResidual r = 0 ∧ turnClass32 (bianchiResidual r) = 0

def fineCurvatureEnergy (r : PlaquetteRefinement) : Int :=
  let q := faceDefects r
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

abbrev RegulatorTerms := PlaquetteRefinement → Int

def regulatedEnergy (terms : RegulatorTerms) (r : PlaquetteRefinement) : Int :=
  fineCurvatureEnergy r + terms r

def regulatorWitness : RegulatorTerms := fun r => if r.center.y = 1 then -2 else 0

theorem refinements_share_coarse_holonomy_and_bianchi :
    List.map twiceTriangleArea (hingeTriangles refinementRA) = [8, 8, 8, 8] ∧
    List.map twiceTriangleArea (hingeTriangles refinementRB) = [4, 8, 12, 8] ∧
    faceDefects refinementRA = ⟨2, 2, 2, 2⟩ ∧
    faceDefects refinementRB = ⟨3, 1, 2, 2⟩ ∧
    coarseProject refinementRA = coarseProject refinementRB ∧
    RefinementBianchi refinementRA ∧
    RefinementBianchi refinementRB ∧
    (coarseProject refinementRA).loopDefect = 8 ∧
    (coarseProject refinementRA).loopHolonomy = 8 := by
  unfold RefinementBianchi
  decide

theorem refinements_diverge_on_quadratic_curvature_energy :
    fineCurvatureEnergy refinementRA = 16 ∧
    fineCurvatureEnergy refinementRB = 18 ∧
    fineCurvatureEnergy refinementRA < fineCurvatureEnergy refinementRB ∧
    (∀ terms : RegulatorTerms,
      regulatedEnergy terms refinementRA = regulatedEnergy terms refinementRB ↔
      terms refinementRA = 2 + terms refinementRB) ∧
    regulatedEnergy regulatorWitness refinementRA = regulatedEnergy regulatorWitness refinementRB ∧
    (∀ f : CoarsePlaquette → Int,
      regulatedEnergy (fun r => f (coarseProject r)) refinementRA ≠
        regulatedEnergy (fun r => f (coarseProject r)) refinementRB) := by
  have ha : fineCurvatureEnergy refinementRA = 16 := by decide
  have hb : fineCurvatureEnergy refinementRB = 18 := by decide
  have peel : ∀ z : Int, (-16 : Int) + (16 + z) = z := fun z => by
    rw [← Int.add_assoc (-16) 16 z]
    change (0 : Int) + z = z
    exact Int.zero_add z
  refine ⟨ha, hb, by decide, ?_, by decide, ?_⟩
  · intro terms
    dsimp [regulatedEnergy]
    rw [ha, hb]
    have hs : (18 : Int) + terms refinementRB = 16 + (2 + terms refinementRB) := by
      calc
        (18 : Int) + terms refinementRB = (16 + 2) + terms refinementRB := rfl
        _ = 16 + (2 + terms refinementRB) := Int.add_assoc 16 2 (terms refinementRB)
    rw [hs]
    constructor
    · intro h
      calc
        terms refinementRA = (-16 : Int) + (16 + terms refinementRA) := (peel _).symm
        _ = (-16 : Int) + (16 + (2 + terms refinementRB)) := congrArg (fun z => -16 + z) h
        _ = 2 + terms refinementRB := peel _
    · intro h
      exact congrArg (fun z => 16 + z) h
  · intro f hEq
    dsimp [regulatedEnergy] at hEq
    have hProj : coarseProject refinementRA = coarseProject refinementRB := by decide
    rw [ha, hb, hProj] at hEq
    have hShift : (16 : Int) = 18 := by
      calc
        (16 : Int) = (16 + f (coarseProject refinementRB)) - f (coarseProject refinementRB) :=
          (Int.add_sub_cancel 16 _).symm
        _ = (18 + f (coarseProject refinementRB)) - f (coarseProject refinementRB) :=
          congrArg (fun z => z - f (coarseProject refinementRB)) hEq
        _ = 18 := Int.add_sub_cancel 18 _
    exact (by decide : (16 : Int) ≠ 18) hShift

/-- `LA2-07b` regression: zero denominators in `SchwarzschildStaticHoldSpec` are rejected by
`lapsesCertified` and `quarterTurns`, even when the cross-multiplied lapse identity holds.
Scope note (`LA2-05`, `LA2-06`, `LA2-07`): `MultiHingeReggeComplex` (`d0`) specializes dynamics
to `H = V = 3` (`triangleReggeComplex`), `RefinementBianchi` is a telescoping identity on
`spoke`, and `closedLoopPPlusNum4` evaluates the assigned connection (`SD-08D` open bridge). -/
theorem schwarzschild_zero_denominator_rejected :
    (SchwarzschildStaticHoldSpec.mk 1 0 1 0 1 1 1 1).lapsesCertified = false ∧
    (SchwarzschildStaticHoldSpec.mk 1 0 1 0 1 1 1 1).quarterTurns = none ∧
    (∀ r1n r2n n1n n2n : Nat,
      (SchwarzschildStaticHoldSpec.mk r1n 0 r2n 1 n1n 1 n2n 1).lapsesCertified = false) := by
  refine ⟨by decide, by decide, ?_⟩
  intro r1n r2n n1n n2n
  rfl

end Chalmers.ClosedInterferometerRegge

#print axioms Chalmers.ClosedInterferometerRegge.s3_group_and_conjugacy_laws
#print axioms Chalmers.ClosedInterferometerRegge.plaquette_holonomy_regauge_conjugation
#print axioms Chalmers.ClosedInterferometerRegge.sr_boost_diamond_zero_curvature_holonomy
#print axioms Chalmers.ClosedInterferometerRegge.gr_tidal_plaquette_regauging_invariant
#print axioms Chalmers.ClosedInterferometerRegge.closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings
#print axioms Chalmers.ClosedInterferometerRegge.interferometer_reads_assigned_connection_and_phase_controls
#print axioms Chalmers.ClosedInterferometerRegge.erased_connection_loses_holonomy_and_detector_readout_recovery
#print axioms Chalmers.ClosedInterferometerRegge.carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512
#print axioms Chalmers.ClosedInterferometerRegge.thomas_wigner_flat_holonomy_factors_as_pure_coboundary
#print axioms Chalmers.ClosedInterferometerRegge.rindler_matches_single_edge_hold_not_tidal_2cell
#print axioms Chalmers.ClosedInterferometerRegge.tagged_pi_alias_and_orientation_boundary
#print axioms Chalmers.ClosedInterferometerRegge.multi_hinge_bianchi_identity_and_stiffness_uniqueness
#print axioms Chalmers.ClosedInterferometerRegge.bianchi_im_bt_kernel_witness_and_load_distinguishability
#print axioms Chalmers.ClosedInterferometerRegge.multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy
#print axioms Chalmers.ClosedInterferometerRegge.refinements_share_coarse_holonomy_and_bianchi
#print axioms Chalmers.ClosedInterferometerRegge.refinements_diverge_on_quadratic_curvature_energy
#print axioms Chalmers.ClosedInterferometerRegge.schwarzschild_zero_denominator_rejected
