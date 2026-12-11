import Reasoning.EncounterClocks

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ValidTimelikeJunction.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# ValidTimelikeJunction: Strictly `ValidTimelikePi` Worldline-Junction & `S3` Holonomy Obstruction

Layer: formal finite distinction and structural obstruction over Lean 4.33.0 core
(`S0_lean_core_host`, axioms strictly within `{propext, Quot.sound}`). Nothing here
claims continuum differential geometry or empirical trials.

Implements Path 2 (`experiments/chalmers/docs/five_omega_codex_unification_paths.md` §2):
1. Replaces the unvalidated `srWitnessB` (`holdLeg.validTimelike = false`) with three
   strictly timelike-certified closed 4-leg interferometer witnesses (`piFlatD`, `piFlatB`,
   `piTidalD`), all satisfying `ValidTimelikePi` (`legsValidB = true ∧ closesB = true`)
   from Pythagorean triples `(39, 52, 65)` and `(25, 60, 65)` (`39^2 + 52^2 = 65^2 = 25^2 + 60^2`).
2. Separates `piFlatD` (`properTimeDiff = -16`, `upperCrossUV = 5746`, `K = .e`, `4*p_+ = 4`),
   `piFlatB` (identical unordered leg multiset re-paired across arms, `properTimeDiff = 0`,
   `upperCrossUV = 3250`, `K = .e`, `4*p_+ = 4`), and `piTidalD` (identical legs to `piFlatD`,
   curved `S3` connection `K = .c021`, `4*p_+ = 2`) across both the order/sign-erasing quotient
   `q_bag_bare` and the SR shadow `projectSR fullShadowTerms` (`valid_timelike_junction_sep`).
3. Establishes `S3` plaquette regauging invariance across all `6^4 = 1,296` vertex gauges
   (`regauge_invariance_across_all_vertex_gauges`).
4. Connects `ValidTimelikePi` light-cone `(u, v)` coordinates and loop-closure integrability
   to `Reasoning.EncounterClocks` (`home`, `traveler`, `twiceMean`, `productLeg`, `Forward`,
   `ClockUnit`, `calibrated_iff_forward_elapsed`) in `encounter_clocks_uv_calibration_bridge`.

Terms used: `S0_lean_core_host`, `lorentzian_interval_terms`, `arm_junction_order_terms`,
`ClockUnit`, `grHolonomyTerms`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ValidTimelikeJunction

open OmegaCodex.Reasoning.WalkHolonomy
open Reasoning.EncounterClocks

-- ============================================================================
-- 1. Lorentzian Timelike Legs & Light-Cone `(u, v)` Junction Coordinates
-- ============================================================================

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

structure LegUV where
  u : Int
  v : Int
  deriving DecidableEq, Repr

def LorentzLeg.toUV (l : LorentzLeg) : LegUV :=
  ⟨l.dt + l.dx, l.dt - l.dx⟩

def LegUV.product (uv : LegUV) : Int :=
  uv.u * uv.v

def LorentzLeg.toUVNat (l : LorentzLeg) : Signals :=
  ((l.dt + l.dx).toNat, (l.dt - l.dx).toNat)

/-- Half of the symmetric light-cone cross-product `(u_a * v_b + u_b * v_a)`,
    equal to the Minkowski inner product `dt_a * dt_b - dx_a * dx_b`. -/
def junctionCrossUV (a b : LorentzLeg) : Int :=
  a.dt * b.dt - a.dx * b.dx

private theorem valid_timelike_sq_and_pos (l : LorentzLeg) (hl : l.validTimelike = true) :
    l.dtau * l.dtau + l.dx * l.dx = l.dt * l.dt ∧ 0 < l.dtau ∧ 0 < l.dt := by
  unfold LorentzLeg.validTimelike at hl
  have h12 := (Bool.and_eq_true _ _).mp hl
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  exact ⟨eq_of_beq h1.1, of_decide_eq_true h1.2, of_decide_eq_true h12.2⟩

theorem leg_uv_product_eq_dtau_sq (l : LorentzLeg) (hl : l.validTimelike = true) :
    l.toUV.product = l.dtau * l.dtau := by
  have hsq := (valid_timelike_sq_and_pos l hl).1
  dsimp [LegUV.product, LorentzLeg.toUV]
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm l.dx l.dt]
  omega

theorem junctionCrossUV_twice_eq_uv (a b : LorentzLeg) :
    2 * junctionCrossUV a b = a.toUV.u * b.toUV.v + b.toUV.u * a.toUV.v := by
  dsimp [junctionCrossUV, LorentzLeg.toUV]
  simp only [Int.add_mul, Int.mul_sub]
  rw [Int.mul_comm b.dt a.dx, Int.mul_comm b.dx a.dt, Int.mul_comm b.dx a.dx, Int.mul_comm b.dt a.dt]
  omega

theorem arm_interval_eq_dtau_sq_plus_cross (a b : LorentzLeg)
    (ha : a.validTimelike = true) (hb : b.validTimelike = true) :
    (a.dt + b.dt) * (a.dt + b.dt) - (a.dx + b.dx) * (a.dx + b.dx) =
      a.dtau * a.dtau + b.dtau * b.dtau + 2 * junctionCrossUV a b := by
  have hsa := (valid_timelike_sq_and_pos a ha).1
  have hsb := (valid_timelike_sq_and_pos b hb).1
  dsimp [junctionCrossUV]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
    Int.mul_comm b.dt a.dt, Int.mul_comm b.dx a.dx]
  omega

-- ============================================================================
-- 2. Genuine 6-Element `S3` Frame Group, Vertex Gauges & `PhaseMu4`
-- ============================================================================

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

def e0OverlapS3 (k : S3) : Int :=
  if evalS3 k .p0 = .p0 then 1 else 0

def allS3 : List S3 := [.e, .s01, .s12, .s02, .c012, .c021]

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

def PlaquetteConnection.idConn : PlaquetteConnection := ⟨.e, .e, .e, .e⟩

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

inductive PhaseMu4 where
  | one | posI | negOne | negI
  deriving DecidableEq, Repr

def phaseRealCos : PhaseMu4 → Int
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

private theorem mulS3_assoc (a b c : S3) : mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem invS3_mul_cancel_left (a b : S3) : mulS3 (invS3 a) (mulS3 a b) = b := by
  cases a <;> cases b <;> decide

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

theorem plaquette_holonomy_regauge_conjugation (A : PlaquetteConnection) (g : VertexGauge) :
    (A.regauge g).holonomy = mulS3 g.g0 (mulS3 A.holonomy (invS3 g.g0)) := by
  cases g with
  | mk g0 g1 g2 g3 =>
    cases A with
    | mk a b c d =>
      exact hol_regauge_raw g0 g1 g2 g3 a b c d

private theorem conj_e_eq_e (g0 : S3) : mulS3 g0 (mulS3 .e (invS3 g0)) = .e := by
  cases g0 <;> decide

private theorem conj_c021_props (g0 : S3) :
    mulS3 g0 (mulS3 .c021 (invS3 g0)) ≠ .e ∧
    signS3 (mulS3 g0 (mulS3 .c021 (invS3 g0))) = false ∧
    e0OverlapS3 (mulS3 g0 (mulS3 .c021 (invS3 g0))) = 0 := by
  cases g0 <;> decide

-- ============================================================================
-- 3. `TimelikeInterferometerPi`, `ArmJunctionUV`, `UnorderedLegBag` & Shadows
-- ============================================================================

structure TimelikeInterferometerPi where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def TimelikeInterferometerPi.legsValidB (p : TimelikeInterferometerPi) : Bool :=
  p.splitLeg.validTimelike && p.upperTravelLeg.validTimelike &&
  p.holdLeg.validTimelike && p.lowerRecombLeg.validTimelike

def TimelikeInterferometerPi.closesB (p : TimelikeInterferometerPi) : Bool :=
  (p.splitLeg.dt + p.upperTravelLeg.dt == p.holdLeg.dt + p.lowerRecombLeg.dt) &&
  (p.splitLeg.dx + p.upperTravelLeg.dx == p.holdLeg.dx + p.lowerRecombLeg.dx)

def ValidTimelikePi (p : TimelikeInterferometerPi) : Prop :=
  p.legsValidB = true ∧ p.closesB = true

def TimelikeInterferometerPi.regauge (p : TimelikeInterferometerPi) (g : VertexGauge) :
    TimelikeInterferometerPi :=
  { p with conn := p.conn.regauge g }

def TimelikeInterferometerPi.properTimeDiff (p : TimelikeInterferometerPi) : Int :=
  (p.splitLeg.dtau + p.upperTravelLeg.dtau) - (p.holdLeg.dtau + p.lowerRecombLeg.dtau)

def properTimeDiff (p : TimelikeInterferometerPi) : Int :=
  p.properTimeDiff

def TimelikeInterferometerPi.closedLoopPPlusNum4 (p : TimelikeInterferometerPi) : Int :=
  2 + 2 * phaseRealCos p.recombPhase * e0OverlapS3 p.conn.holonomy

def closedLoopPPlusNum4 (p : TimelikeInterferometerPi) : Int :=
  p.closedLoopPPlusNum4

structure ArmJunctionUV where
  upperFirst : LegUV
  upperSecond : LegUV
  lowerFirst : LegUV
  lowerSecond : LegUV
  upperCrossUV : Int
  lowerCrossUV : Int
  deriving DecidableEq, Repr

def armJunctionUV (p : TimelikeInterferometerPi) : ArmJunctionUV where
  upperFirst := p.splitLeg.toUV
  upperSecond := p.upperTravelLeg.toUV
  lowerFirst := p.holdLeg.toUV
  lowerSecond := p.lowerRecombLeg.toUV
  upperCrossUV := junctionCrossUV p.splitLeg p.upperTravelLeg
  lowerCrossUV := junctionCrossUV p.holdLeg p.lowerRecombLeg

structure BareLeg where
  dt : Int
  absDx : Nat
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.toBare (l : LorentzLeg) : BareLeg :=
  ⟨l.dt, Int.natAbs l.dx, l.dtau⟩

def BareLeg.leBool (a b : BareLeg) : Bool :=
  if a.dt < b.dt then true
  else if b.dt < a.dt then false
  else if a.absDx < b.absDx then true
  else if b.absDx < a.absDx then false
  else if a.dtau ≤ b.dtau then true else false

private theorem bareLeg_leBool_total (a b : BareLeg) :
    a.leBool b = true ∨ b.leBool a = true := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  dsimp [BareLeg.leBool]
  by_cases h1 : dt1 < dt2
  · left; simp only [if_pos h1]
  · by_cases h2 : dt2 < dt1
    · right; simp only [if_pos h2]
    · simp only [if_neg h1, if_neg h2]
      by_cases h3 : ax1 < ax2
      · left; simp only [if_pos h3]
      · by_cases h4 : ax2 < ax1
        · right; simp only [if_pos h4]
        · simp only [if_neg h3, if_neg h4]
          by_cases h5 : tau1 ≤ tau2
          · left; simp only [if_pos h5]
          · right
            have h6 : tau2 ≤ tau1 := by omega
            simp only [if_pos h6]

private theorem bareLeg_leBool_antisymm (a b : BareLeg)
    (hab : a.leBool b = true) (hba : b.leBool a = true) : a = b := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  dsimp [BareLeg.leBool] at hab hba
  by_cases h1 : dt1 < dt2
  · have h2 : ¬ dt2 < dt1 := by omega
    simp only [if_neg h2, if_pos h1] at hba
    cases hba
  · by_cases h2 : dt2 < dt1
    · simp only [if_neg h1, if_pos h2] at hab
      cases hab
    · simp only [if_neg h1, if_neg h2] at hab hba
      by_cases h3 : ax1 < ax2
      · have h4 : ¬ ax2 < ax1 := by omega
        simp only [if_neg h4, if_pos h3] at hba
        cases hba
      · by_cases h4 : ax2 < ax1
        · simp only [if_neg h3, if_pos h4] at hab
          cases hab
        · simp only [if_neg h3, if_neg h4] at hab hba
          by_cases h5 : tau1 ≤ tau2
          · by_cases h6 : tau2 ≤ tau1
            · have heq1 : dt1 = dt2 := by omega
              have heq2 : ax1 = ax2 := by omega
              have heq3 : tau1 = tau2 := by omega
              rw [heq1, heq2, heq3]
            · simp only [if_neg h6] at hba
              cases hba
          · simp only [if_neg h5] at hab
            cases hab

private theorem bareLeg_leBool_trans (a b c : BareLeg)
    (hab : a.leBool b = true) (hbc : b.leBool c = true) : a.leBool c = true := by
  cases a with | mk dt1 ax1 tau1 =>
  cases b with | mk dt2 ax2 tau2 =>
  cases c with | mk dt3 ax3 tau3 =>
  dsimp [BareLeg.leBool] at hab hbc ⊢
  by_cases h12 : dt1 < dt2
  · by_cases h23 : dt2 < dt3
    · have h13 : dt1 < dt3 := by omega
      simp only [if_pos h13]
    · by_cases h32 : dt3 < dt2
      · simp only [if_neg h23, if_pos h32] at hbc; cases hbc
      · have h13 : dt1 < dt3 := by omega
        simp only [if_pos h13]
  · by_cases h21 : dt2 < dt1
    · simp only [if_neg h12, if_pos h21] at hab; cases hab
    · simp only [if_neg h12, if_neg h21] at hab
      by_cases h23 : dt2 < dt3
      · have h13 : dt1 < dt3 := by omega
        simp only [if_pos h13]
      · by_cases h32 : dt3 < dt2
        · simp only [if_neg h23, if_pos h32] at hbc; cases hbc
        · simp only [if_neg h23, if_neg h32] at hbc
          have h13n : ¬ dt1 < dt3 := by omega
          have h31n : ¬ dt3 < dt1 := by omega
          simp only [if_neg h13n, if_neg h31n]
          by_cases g12 : ax1 < ax2
          · by_cases g23 : ax2 < ax3
            · have g13 : ax1 < ax3 := by omega
              simp only [if_pos g13]
            · by_cases g32 : ax3 < ax2
              · simp only [if_neg g23, if_pos g32] at hbc; cases hbc
              · have g13 : ax1 < ax3 := by omega
                simp only [if_pos g13]
          · by_cases g21 : ax2 < ax1
            · simp only [if_neg g12, if_pos g21] at hab; cases hab
            · simp only [if_neg g12, if_neg g21] at hab
              by_cases g23 : ax2 < ax3
              · have g13 : ax1 < ax3 := by omega
                simp only [if_pos g13]
              · by_cases g32 : ax3 < ax2
                · simp only [if_neg g23, if_pos g32] at hbc; cases hbc
                · simp only [if_neg g23, if_neg g32] at hbc
                  have g13n : ¬ ax1 < ax3 := by omega
                  have g31n : ¬ ax3 < ax1 := by omega
                  simp only [if_neg g13n, if_neg g31n]
                  by_cases t12 : tau1 ≤ tau2
                  · by_cases t23 : tau2 ≤ tau3
                    · have t13 : tau1 ≤ tau3 := by omega
                      simp only [if_pos t13]
                    · simp only [if_neg t23] at hbc; cases hbc
                  · simp only [if_neg t12] at hab; cases hab

def insertLeg (x : BareLeg) : List BareLeg → List BareLeg
  | [] => [x]
  | y :: ys => if x.leBool y then x :: y :: ys else y :: insertLeg x ys

private theorem insertLeg_comm (x y : BareLeg) (zs : List BareLeg) :
    insertLeg x (insertLeg y zs) = insertLeg y (insertLeg x zs) := by
  induction zs with
  | nil =>
    dsimp [insertLeg]
    by_cases hxy : x.leBool y = true
    · by_cases hyx : y.leBool x = true
      · have heq := bareLeg_leBool_antisymm x y hxy hyx
        rw [heq]
      · simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
    · have hyx : y.leBool x = true := by
        rcases bareLeg_leBool_total x y with h | h
        · exact absurd h hxy
        · exact h
      simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
  | cons z rest ih =>
    dsimp [insertLeg]
    by_cases hyz : y.leBool z = true
    · by_cases hxz : x.leBool z = true
      · simp only [insertLeg, hyz, hxz, ↓reduceIte]
        by_cases hxy : x.leBool y = true
        · by_cases hyx : y.leBool x = true
          · have heq := bareLeg_leBool_antisymm x y hxy hyx
            subst heq
            rfl
          · simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
        · have hyx : y.leBool x = true := by
            rcases bareLeg_leBool_total x y with h | h
            · exact absurd h hxy
            · exact h
          simp only [hxy, hyx, ↓reduceIte, Bool.false_eq_true]
      · have hzx : z.leBool x = true := by
          rcases bareLeg_leBool_total x z with h | h
          · exact absurd h hxz
          · exact h
        have hyx : y.leBool x = true := bareLeg_leBool_trans y z x hyz hzx
        have hxy : ¬ (x.leBool y = true) := fun h => hxz (bareLeg_leBool_trans x y z h hyz)
        simp only [insertLeg, hyz, hxz, hxy, ↓reduceIte, Bool.false_eq_true]
    · by_cases hxz : x.leBool z = true
      · have hzy : z.leBool y = true := by
          rcases bareLeg_leBool_total y z with h | h
          · exact absurd h hyz
          · exact h
        have hxy : x.leBool y = true := bareLeg_leBool_trans x z y hxz hzy
        have hyx : ¬ (y.leBool x = true) := fun h => hyz (bareLeg_leBool_trans y x z h hxz)
        simp only [insertLeg, hyz, hxz, hyx, ↓reduceIte, Bool.false_eq_true]
      · simp only [insertLeg, hyz, hxz, ↓reduceIte, Bool.false_eq_true]
        rw [ih]

def sortBareLegs (xs : List BareLeg) : List BareLeg :=
  xs.foldr insertLeg []

private theorem sortBareLegs_swap01 (a b : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: rest) = sortBareLegs (b :: a :: rest) :=
  insertLeg_comm a b (sortBareLegs rest)

private theorem sortBareLegs_swap12 (a b c : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: c :: rest) = sortBareLegs (a :: c :: b :: rest) :=
  congrArg (insertLeg a) (sortBareLegs_swap01 b c rest)

private theorem sortBareLegs_swap23 (a b c d : BareLeg) (rest : List BareLeg) :
    sortBareLegs (a :: b :: c :: d :: rest) = sortBareLegs (a :: b :: d :: c :: rest) :=
  congrArg (insertLeg a) (congrArg (insertLeg b) (sortBareLegs_swap01 c d rest))

structure UnorderedLegBag where
  sortedLegs : List BareLeg
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def q_bag_bare (p : TimelikeInterferometerPi) : UnorderedLegBag where
  sortedLegs := sortBareLegs
    [p.splitLeg.toBare, p.upperTravelLeg.toBare, p.holdLeg.toBare, p.lowerRecombLeg.toBare]
  encounterSignals := p.encounterSignals

def LorentzLeg.flipDx (l : LorentzLeg) : LorentzLeg :=
  { l with dx := -l.dx }

theorem lorentzLeg_flipDx_toBare (l : LorentzLeg) :
    l.flipDx.toBare = l.toBare := by
  dsimp [LorentzLeg.toBare, LorentzLeg.flipDx]
  rw [Int.natAbs_neg]

theorem q_bag_bare_invariances (p : TimelikeInterferometerPi)
    (c' : PlaquetteConnection) (ph' : PhaseMu4) :
    q_bag_bare { p with conn := c', recombPhase := ph' } = q_bag_bare p ∧
    q_bag_bare { p with
      splitLeg := p.splitLeg.flipDx
      upperTravelLeg := p.upperTravelLeg.flipDx
      holdLeg := p.holdLeg.flipDx
      lowerRecombLeg := p.lowerRecombLeg.flipDx } = q_bag_bare p ∧
    q_bag_bare { p with splitLeg := p.upperTravelLeg, upperTravelLeg := p.splitLeg } = q_bag_bare p ∧
    q_bag_bare { p with holdLeg := p.lowerRecombLeg, lowerRecombLeg := p.holdLeg } = q_bag_bare p ∧
    q_bag_bare { p with
      splitLeg := p.splitLeg
      upperTravelLeg := p.holdLeg
      holdLeg := p.upperTravelLeg
      lowerRecombLeg := p.lowerRecombLeg } = q_bag_bare p := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp [q_bag_bare]
    simp only [lorentzLeg_flipDx_toBare]
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap01 _ _ _)
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap23 _ _ _ _ _)
  · dsimp [q_bag_bare]
    exact congrArg (fun ls => UnorderedLegBag.mk ls p.encounterSignals)
      (sortBareLegs_swap12 _ _ _ _)

structure PiShadowTerms where
  srCausalTerms : Bool
  grHolonomyTerms : Bool
  deriving DecidableEq, Repr

def fullShadowTerms : PiShadowTerms := ⟨true, true⟩
def srOnlyTerms : PiShadowTerms := ⟨true, false⟩

structure SRShadowView where
  coordSpans : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  properTimeDiff : Option Int
  armJunction : Option ArmJunctionUV
  encounterSignals : Nat × Nat
  deriving DecidableEq, Repr

def projectSR (terms : PiShadowTerms) (p : TimelikeInterferometerPi) : SRShadowView where
  coordSpans :=
    ((p.splitLeg.dt, p.splitLeg.dx),
     (p.upperTravelLeg.dt, p.upperTravelLeg.dx),
     (p.holdLeg.dt, p.holdLeg.dx),
     (p.lowerRecombLeg.dt, p.lowerRecombLeg.dx))
  properTimeDiff := if terms.srCausalTerms then some (properTimeDiff p) else none
  armJunction := if terms.srCausalTerms then some (armJunctionUV p) else none
  encounterSignals := p.encounterSignals

structure GRShadowView where
  assignedHolonomy : Option S3
  detectorPPlusNum4 : Option Int
  deriving DecidableEq, Repr

def projectGR (terms : PiShadowTerms) (p : TimelikeInterferometerPi) : GRShadowView where
  assignedHolonomy := if terms.grHolonomyTerms then some p.conn.holonomy else none
  detectorPPlusNum4 := if terms.grHolonomyTerms then some (closedLoopPPlusNum4 p) else none

-- ============================================================================
-- 4. Three Strictly `ValidTimelikePi` Witnesses (`piFlatD`, `piFlatB`, `piTidalD`)
-- ============================================================================

/-- Diamond closed timelike interferometer (`properTimeDiff = 104 - 120 = -16`,
    `upperCrossUV = 5746`, `conn = idConn` with holonomy `.e`, `4 * p_+ = 4`). -/
def piFlatD : TimelikeInterferometerPi where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := PlaquetteConnection.idConn
  recombPhase := .one
  encounterSignals := (10, 10)

/-- Same unordered 4-leg bag re-paired per arm `[(65, 39, 52), (65, 25, 60)]`
    (`dt = 130`, `dx = 64` on both arms, `closesB = true`, `properTimeDiff = 0`,
    `upperCrossUV = 3250`, `K = .e`, `4 * p_+ = 4`). -/
def piFlatB : TimelikeInterferometerPi where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, 25, 60⟩
  holdLeg := ⟨65, 39, 52⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := PlaquetteConnection.idConn
  recombPhase := .one
  encounterSignals := (10, 10)

/-- Identical 4 timelike legs to `piFlatD` equipped with the curved `S3` tidal
    plaquette connection (`commS3 .s01 .s12 = .c021`, `4 * p_+ = 2`). -/
def piTidalD : TimelikeInterferometerPi :=
  { piFlatD with conn := ⟨.s12, .s01, .s12, .s01⟩ }

-- ============================================================================
-- 5. Exported Separation, Regauging & `EncounterClocks` Bridge Theorems
-- ============================================================================

theorem valid_timelike_junction_sep :
    ValidTimelikePi piFlatD ∧ ValidTimelikePi piFlatB ∧ ValidTimelikePi piTidalD ∧
    q_bag_bare piFlatD = q_bag_bare piFlatB ∧ q_bag_bare piFlatD = q_bag_bare piTidalD ∧
    (¬ ∃ f : UnorderedLegBag → Int, f (q_bag_bare piFlatD) = -16 ∧ f (q_bag_bare piFlatB) = 0) ∧
    (¬ ∃ g : SRShadowView → S3,
      g (projectSR fullShadowTerms piFlatD) = .e ∧ g (projectSR fullShadowTerms piTidalD) = .c021) ∧
    (¬ ∃ h : SRShadowView → Int,
      h (projectSR fullShadowTerms piFlatD) = closedLoopPPlusNum4 piFlatD ∧
      h (projectSR fullShadowTerms piTidalD) = closedLoopPPlusNum4 piTidalD) ∧
    properTimeDiff piFlatD = -16 ∧ properTimeDiff piFlatB = 0 ∧
    (armJunctionUV piFlatD).upperCrossUV = 5746 ∧ (armJunctionUV piFlatB).upperCrossUV = 3250 ∧
    closedLoopPPlusNum4 piFlatD = 4 ∧ closedLoopPPlusNum4 piFlatB = 4 ∧
    closedLoopPPlusNum4 piTidalD = 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨f, h1, h2⟩
    have hBag : q_bag_bare piFlatD = q_bag_bare piFlatB := rfl
    have hEq : (-16 : Int) = 0 := h1.symm.trans ((congrArg f hBag).trans h2)
    exact (by decide : (-16 : Int) ≠ 0) hEq
  · rintro ⟨g, h1, h2⟩
    have hSR : projectSR fullShadowTerms piFlatD = projectSR fullShadowTerms piTidalD := rfl
    have hEq : S3.e = S3.c021 := h1.symm.trans ((congrArg g hSR).trans h2)
    exact S3.noConfusion hEq
  · rintro ⟨h, h1, h2⟩
    have hSR : projectSR fullShadowTerms piFlatD = projectSR fullShadowTerms piTidalD := rfl
    have hEq : closedLoopPPlusNum4 piFlatD = closedLoopPPlusNum4 piTidalD :=
      h1.symm.trans ((congrArg h hSR).trans h2)
    exact (by decide : (4 : Int) ≠ 2) hEq

theorem sr_only_terms_loses_gr_readout :
    projectGR srOnlyTerms piFlatD = projectGR srOnlyTerms piTidalD ∧
    ¬ ∃ f : GRShadowView → Int,
      f (projectGR srOnlyTerms piFlatD) = closedLoopPPlusNum4 piFlatD ∧
      f (projectGR srOnlyTerms piTidalD) = closedLoopPPlusNum4 piTidalD := by
  refine ⟨rfl, ?_⟩
  rintro ⟨f, h1, h2⟩
  have hGR : projectGR srOnlyTerms piFlatD = projectGR srOnlyTerms piTidalD := rfl
  have hEq : closedLoopPPlusNum4 piFlatD = closedLoopPPlusNum4 piTidalD :=
    h1.symm.trans ((congrArg f hGR).trans h2)
  exact (by decide : (4 : Int) ≠ 2) hEq

theorem regauge_invariance_across_all_vertex_gauges (g : VertexGauge) :
    ValidTimelikePi (piTidalD.regauge g) ∧
    ValidTimelikePi (piFlatD.regauge g) ∧
    (piTidalD.regauge g).closedLoopPPlusNum4 = 2 ∧
    (piTidalD.regauge g).conn.holonomy ≠ .e ∧
    signS3 (piTidalD.regauge g).conn.holonomy = false ∧
    (piFlatD.regauge g).closedLoopPPlusNum4 = 4 ∧
    (piFlatD.regauge g).conn.holonomy = .e ∧
    signS3 (piFlatD.regauge g).conn.holonomy = false ∧
    allS3.length ^ 4 = 1296 := by
  have hTidalHol : (piTidalD.regauge g).conn.holonomy = mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    dsimp [TimelikeInterferometerPi.regauge]
    rw [plaquette_holonomy_regauge_conjugation]
    have hBase : piTidalD.conn.holonomy = .c021 := by decide
    rw [hBase]
  have hFlatHol : (piFlatD.regauge g).conn.holonomy = .e := by
    dsimp [TimelikeInterferometerPi.regauge]
    rw [plaquette_holonomy_regauge_conjugation]
    have hBase : piFlatD.conn.holonomy = .e := by decide
    rw [hBase, conj_e_eq_e]
  have hProps := conj_c021_props g.g0
  refine ⟨⟨by change piTidalD.legsValidB = true; decide,
            by change piTidalD.closesB = true; decide⟩,
          ⟨by change piFlatD.legsValidB = true; decide,
            by change piFlatD.closesB = true; decide⟩,
          ?_, ?_, ?_, ?_, hFlatHol, ?_, by decide⟩
  · dsimp [TimelikeInterferometerPi.closedLoopPPlusNum4]
    rw [hTidalHol, hProps.2.2]
    change 2 + 2 * phaseRealCos piTidalD.recombPhase * 0 = 2
    decide
  · rw [hTidalHol]; exact hProps.1
  · rw [hTidalHol]; exact hProps.2.1
  · dsimp [TimelikeInterferometerPi.closedLoopPPlusNum4]
    rw [hFlatHol]
    change 2 + 2 * phaseRealCos piFlatD.recombPhase * e0OverlapS3 S3.e = 4
    decide
  · rw [hFlatHol]; decide

def ecHomeLeg : LorentzLeg := ⟨5, 0, 5⟩
def ecTravelerOutLeg : LorentzLeg := ⟨5, -3, 4⟩
def ecTravelerBackLeg : LorentzLeg := ⟨5, 3, 4⟩

def armGraph (p : TimelikeInterferometerPi) : Graph 4 4 where
  src := fun e => match e.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 2
  tgt := fun e => match e.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 3
  w := fun e => match e.val with
    | 0 => p.splitLeg.dtau
    | 1 => p.upperTravelLeg.dtau
    | 2 => p.holdLeg.dtau
    | _ => p.lowerRecombLeg.dtau

def upperArmWalk (p : TimelikeInterferometerPi) : Walk (armGraph p) 0 3 :=
  Walk.fwd (G := armGraph p) 0 (Walk.fwd (G := armGraph p) 1 (Walk.nil 3))

def lowerArmWalk (p : TimelikeInterferometerPi) : Walk (armGraph p) 0 3 :=
  Walk.fwd (G := armGraph p) 2 (Walk.fwd (G := armGraph p) 3 (Walk.nil 3))

def piFlatBClockReading : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 52
  | ⟨2, _⟩ => 52
  | ⟨3, _⟩ => 112

def unitClock : ClockUnit := ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

theorem encounter_clocks_uv_calibration_bridge :
    ecHomeLeg.validTimelike = true ∧
    ecTravelerOutLeg.validTimelike = true ∧
    ecTravelerBackLeg.validTimelike = true ∧
    [ecHomeLeg.toUVNat, ecHomeLeg.toUVNat] = home ∧
    [ecTravelerOutLeg.toUVNat, ecTravelerBackLeg.toUVNat] = traveler ∧
    (total Prod.fst home, total Prod.snd home) = piFlatD.encounterSignals ∧
    (total Prod.fst traveler, total Prod.snd traveler) = piFlatD.encounterSignals ∧
    total twiceMean home = 20 ∧
    total twiceMean traveler = 20 ∧
    home.zipWith productLeg [5, 5] = [true, true] ∧
    traveler.zipWith productLeg [4, 4] = [true, true] ∧
    ecHomeLeg.toUV.product = 25 ∧
    ecTravelerOutLeg.toUV.product = 16 ∧
    productLeg (5, 5) 5 = true ∧ productLeg (2, 8) 4 = true ∧
    productLeg (5, 5) 4 = false ∧ productLeg (2, 8) 5 = false ∧
    Forward (upperArmWalk piFlatD) ∧ Forward (lowerArmWalk piFlatD) ∧
    (¬ ∃ (reading : Fin 4 → Int) (unit : ClockUnit),
      ∀ e, 0 < (armGraph piFlatD).w e ∧
        reading ((armGraph piFlatD).src e) + (unit.partsPerTick : Int) * (armGraph piFlatD).w e =
          reading ((armGraph piFlatD).tgt e)) ∧
    ((∀ e, 0 < (armGraph piFlatB).w e) ∧
      ∀ {u v} (p : Walk (armGraph piFlatB) u v), Forward p →
        piFlatBClockReading u + (unitClock.partsPerTick : Int) * p.tally = piFlatBClockReading v) := by
  have hSig := twin_same_signals
  have hOrd := twin_three_orderings
  have hProd := twin_product_choice
  have hCalFlatB :
      ∀ e, 0 < (armGraph piFlatB).w e ∧
        piFlatBClockReading ((armGraph piFlatB).src e) +
          (unitClock.partsPerTick : Int) * (armGraph piFlatB).w e =
            piFlatBClockReading ((armGraph piFlatB).tgt e) := by
    intro e
    rcases e with ⟨v, hv⟩
    match v with
    | 0 => change 0 < (52 : Int) ∧ (0 : Int) + (1 : Nat) * 52 = 52; decide
    | 1 => change 0 < (60 : Int) ∧ (52 : Int) + (1 : Nat) * 60 = 112; decide
    | 2 => change 0 < (52 : Int) ∧ (0 : Int) + (1 : Nat) * 52 = 52; decide
    | 3 => change 0 < (60 : Int) ∧ (52 : Int) + (1 : Nat) * 60 = 112; decide
    | _ + 4 => omega
  refine ⟨by decide, by decide, by decide, rfl, rfl,
    hSig.1, hSig.2, congrArg Prod.fst hOrd.2.1, congrArg Prod.snd hOrd.2.1, hProd.1, hProd.2.1,
    by decide, by decide, by decide, by decide, by decide, by decide,
    trivial, trivial, ?_, (calibrated_iff_forward_elapsed (armGraph piFlatB) piFlatBClockReading unitClock).mp hCalFlatB⟩
  rintro ⟨reading, unit, hcal⟩
  have hCal := (calibrated_iff_forward_elapsed (armGraph piFlatD) reading unit).mp hcal
  have hUp : reading 0 + (unit.partsPerTick : Int) * (upperArmWalk piFlatD).tally = reading 3 :=
    hCal.2 (u := 0) (v := 3) (upperArmWalk piFlatD) trivial
  have hLo : reading 0 + (unit.partsPerTick : Int) * (lowerArmWalk piFlatD).tally = reading 3 :=
    hCal.2 (u := 0) (v := 3) (lowerArmWalk piFlatD) trivial
  have hUpTally : (upperArmWalk piFlatD).tally = 104 := by decide
  have hLoTally : (lowerArmWalk piFlatD).tally = 120 := by decide
  rw [hUpTally] at hUp
  rw [hLoTally] at hLo
  have hEq : reading 0 + (unit.partsPerTick : Int) * 104 =
      reading 0 + (unit.partsPerTick : Int) * 120 := hUp.trans hLo.symm
  have hTickPos : 0 < unit.partsPerTick := unit.positiveTick
  omega

end WitnessedDifference.ValidTimelikeJunction

#print axioms WitnessedDifference.ValidTimelikeJunction.leg_uv_product_eq_dtau_sq
#print axioms WitnessedDifference.ValidTimelikeJunction.junctionCrossUV_twice_eq_uv
#print axioms WitnessedDifference.ValidTimelikeJunction.arm_interval_eq_dtau_sq_plus_cross
#print axioms WitnessedDifference.ValidTimelikeJunction.plaquette_holonomy_regauge_conjugation
#print axioms WitnessedDifference.ValidTimelikeJunction.q_bag_bare_invariances
#print axioms WitnessedDifference.ValidTimelikeJunction.valid_timelike_junction_sep
#print axioms WitnessedDifference.ValidTimelikeJunction.sr_only_terms_loses_gr_readout
#print axioms WitnessedDifference.ValidTimelikeJunction.regauge_invariance_across_all_vertex_gauges
#print axioms WitnessedDifference.ValidTimelikeJunction.encounter_clocks_uv_calibration_bridge
