import WitnessedDifference.FiniteHermitianization
import WitnessedDifference.CayleyMengerSchlafli
import WitnessedDifference.FiniteGravityObstructions
import WitnessedDifference.NonabelianCurvatureShadow

/-!
# MetricInducedReggeHolonomy: Metric-Induced Regge Connection & Interferometer Holonomy (`SD-08D`)

Constructive Lean 4.33.0 core module over `WitnessedDifference.FiniteHermitianization.Q`
(zero Mathlib, zero `Classical.choice`, axioms strictly within `{propext, Quot.sound}`).

Narrows open bridge `SD-08D` while keeping `SD-08C` (`OWE-10706`) open:
instead of stipulating an `S3` connection `conn` and recombination phase `recombPhase`,
`MetricSimplexArmLoop` induces exact `SO(4, Q)` parallel transport links directly from
Euclidean 4-simplex squared edge lengths (`SqTable 4` via `CayleyMengerSchlafli.gramMat`
and Schur normal projection) and induces `PhaseMu4` from `properTimeDiff * clockRate`.

Main components:
1. `HingePlane` and `So4Q` (`4 x 4` special orthogonal matrices over `Q` via `Mat 4`),
   `planeRot` for any rational Pythagorean `(c, s)` with `c * c + s * s = 1`, trace
   conjugation invariance under all `VertexFrameGauge`, and `<e_2 | R | e_2>` invariance
   under `e_2`-stabilizing gauges.
2. `MetricHingeSector`: 4-simplex `SqTable 4`, Schur normal Gram entries `(aa, bb, ab)` from
   `gramMat T`, and certified rational Pythagorean `(cosTheta, sinTheta)` with `sinTheta > 0`,
   `cosTheta^2 * (aa * bb) = ab^2`, `cosTheta^2 + sinTheta^2 = 1`.
3. `MetricHingeStar`: closed cycle of `MetricHingeSector`s on a `HingePlane`, inducing
   `inducedStarHolonomy : So4Q`.
4. `MetricSimplexArmLoop`: two closing timelike `LorentzArm`s, a multi-hinge star array
   (supporting non-commuting planes `plane12` and `plane23`), `clockRate : Int`,
   `inducedHolonomy`, `inducedPPlusNum4 : Q`, `bianchiResidual : Int`, and quotient
   `eraseMetricHinges : MetricSimplexArmLoop -> CoarseMetricView`.
5. Concrete witnesses `flatMetricLoop` and `curvedMetricLoop`, theorem
   `metric_induced_loop_sep`, and hostile-mimic negative theorems for dropping
   Pythagorean normal rotation, clock phase calibration, and hinge orientation gluing.

Terms used: `S0_lean_core_host`, `metric_simplex_edge_table_terms`,
`lorentzian_interval_terms`, `pythagorean_normal_rotation_terms`,
`hinge_orientation_gluing_terms`, `clock_phase_calibration_terms`.
-/

set_option autoImplicit false

namespace WitnessedDifference.MetricInducedReggeHolonomy

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CayleyMengerSchlafli

/-! ## 1. `HingePlane` and `So4Q` (`SO(4, Q)`) -/

inductive HingePlane where
  | plane01
  | plane12
  | plane23
  | plane02
  | plane03
  | plane13
  deriving DecidableEq, Repr

private def row4Of (a b c d : Q) (j : Fin 4) : Q :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else d

private def mat4OfRows
    (r00 r01 r02 r03
     r10 r11 r12 r13
     r20 r21 r22 r23
     r30 r31 r32 r33 : Q) : Mat 4 :=
  fun i j =>
    if i = 0 then row4Of r00 r01 r02 r03 j
    else if i = 1 then row4Of r10 r11 r12 r13 j
    else if i = 2 then row4Of r20 r21 r22 r23 j
    else row4Of r30 r31 r32 r33 j

private def det3Expr (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) : Q :=
  a00 * (a11 * a22 - a21 * a12) -
  a10 * (a01 * a22 - a21 * a02) +
  a20 * (a01 * a12 - a11 * a02)

theorem det_mat4 (M : Mat 4) :
    det M =
      M 0 0 * det3Expr (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
      M 1 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
      M 2 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 3 1) (M 3 2) (M 3 3) -
      M 3 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) := by
  rw [det_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  rw [det_mat3, det_mat3, det_mat3, det_mat3]
  change 1 * M 0 0 * det3Expr (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
    ((-1) * M 1 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) +
     (1 * M 2 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 3 1) (M 3 2) (M 3 3) +
      (-1) * M 3 0 * det3Expr (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3))) = _
  have hcomb : ∀ m0 d0 m1 d1 m2 d2 m3 d3 : Q,
      1 * m0 * d0 + ((-1) * m1 * d1 + (1 * m2 * d2 + (-1) * m3 * d3)) =
        m0 * d0 - m1 * d1 + m2 * d2 - m3 * d3 := by
    intro m0 d0 m1 d1 m2 d2 m3 d3
    rat_ring
  exact hcomb _ _ _ _ _ _ _ _

private theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, hv⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem sumFin4_expand (f : Fin 4 → Q) :
    sumFin 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [sumFin_succ, sumFin_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rat_ring

private theorem matId4_eq :
    matId 4 = mat4OfRows 1 0 0 0  0 1 0 0  0 0 1 0  0 0 0 1 := by
  funext i j
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matId, mat4OfRows, row4Of, Fin.isValue, Fin.reduceEq, ↓reduceIte]

def mat4DecEq (A B : Mat 4) : Decidable (A = B) :=
  if h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3) ∧
         (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3) ∧
         (A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3) ∧
         (A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3)
  then isTrue (by
    funext i j
    rcases h with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
    revert j
    refine fin4_all (P := fun i => ∀ j : Fin 4, A i j = B i j) ?_ ?_ ?_ ?_ i
    · exact fin4_all h00 h01 h02 h03
    · exact fin4_all h10 h11 h12 h13
    · exact fin4_all h20 h21 h22 h23
    · exact fin4_all h30 h31 h32 h33)
  else isFalse (fun heq => h (by
    subst heq
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩))

theorem matTrans_trans {n : Nat} (A : Mat n) : matTrans (matTrans A) = A :=
  rfl

theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  dsimp [matTrans, matMul]
  apply sumFin_congr
  intro k
  exact Q.mul_comm (A j k) (B k i)

theorem matTrans_id (n : Nat) : matTrans (matId n) = matId n := by
  funext i j
  dsimp [matTrans, matId]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

def trace4 (M : Mat 4) : Q :=
  sumFin 4 (fun i => M i i)

theorem trace4_mul_comm (A B : Mat 4) : trace4 (matMul A B) = trace4 (matMul B A) := by
  dsimp [trace4, matMul]
  rw [sumFin_comm]
  apply sumFin_congr
  intro k
  apply sumFin_congr
  intro i
  exact Q.mul_comm (A i k) (B k i)

structure So4Q where
  m : Mat 4
  orthogLeft : matMul (matTrans m) m = matId 4
  orthogRight : matMul m (matTrans m) = matId 4
  det1 : det m = 1

theorem So4Q.ext {A B : So4Q} (h : A.m = B.m) : A = B := by
  cases A; cases B; simp only [So4Q.mk.injEq]; exact h

instance : DecidableEq So4Q := fun A B =>
  match mat4DecEq A.m B.m with
  | isTrue h => isTrue (So4Q.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg So4Q.m heq))

def So4Q.id : So4Q where
  m := matId 4
  orthogLeft := by rw [matTrans_id, matMul_id_left]
  orthogRight := by rw [matTrans_id, matMul_id_left]
  det1 := by rw [det_mat4]; decide

def So4Q.mul (A B : So4Q) : So4Q where
  m := matMul A.m B.m
  orthogLeft := by
    rw [matTrans_mul, matMul_assoc, ← matMul_assoc (matTrans A.m) A.m B.m,
        A.orthogLeft, matMul_id_left, B.orthogLeft]
  orthogRight := by
    rw [matTrans_mul, matMul_assoc, ← matMul_assoc B.m (matTrans B.m) (matTrans A.m),
        B.orthogRight, matMul_id_left, A.orthogRight]
  det1 := by rw [det_mul, A.det1, B.det1, Q.one_mul]

def So4Q.transpose (A : So4Q) : So4Q where
  m := matTrans A.m
  orthogLeft := by rw [matTrans_trans, A.orthogRight]
  orthogRight := by rw [matTrans_trans, A.orthogLeft]
  det1 := by
    have hmul : det (matTrans A.m) * det A.m = 1 := by
      rw [← det_mul, A.orthogLeft]
      exact So4Q.id.det1
    rw [A.det1, Q.mul_one] at hmul
    exact hmul

def So4Q.comm (A B : So4Q) : So4Q :=
  So4Q.mul (So4Q.mul A B) (So4Q.mul A.transpose B.transpose)

def So4Q.conj (G R : So4Q) : So4Q :=
  So4Q.mul (So4Q.mul G R) G.transpose

theorem So4Q.mul_assoc (A B C : So4Q) :
    So4Q.mul (So4Q.mul A B) C = So4Q.mul A (So4Q.mul B C) :=
  So4Q.ext (matMul_assoc A.m B.m C.m)

theorem So4Q.id_mul (A : So4Q) : So4Q.mul So4Q.id A = A :=
  So4Q.ext (matMul_id_left A.m)

theorem So4Q.mul_id (A : So4Q) : So4Q.mul A So4Q.id = A :=
  So4Q.ext (matMul_id_right A.m)

theorem So4Q.trace_conj (G R : So4Q) :
    trace4 (So4Q.conj G R).m = trace4 R.m := by
  change trace4 (matMul (matMul G.m R.m) (matTrans G.m)) = trace4 R.m
  rw [trace4_mul_comm, ← matMul_assoc, G.orthogLeft, matMul_id_left]

theorem So4Q.conj_ne_id_of_ne_id (G R : So4Q) (hR : R ≠ So4Q.id) :
    So4Q.conj G R ≠ So4Q.id := by
  intro hEq
  apply hR
  apply So4Q.ext
  have hm := congrArg So4Q.m hEq
  change matMul (matMul G.m R.m) (matTrans G.m) = matId 4 at hm
  calc R.m
    _ = matMul (matId 4) (matMul R.m (matId 4)) := by rw [matMul_id_left, matMul_id_right]
    _ = matMul (matMul (matTrans G.m) G.m) (matMul R.m (matMul (matTrans G.m) G.m)) := by
          rw [G.orthogLeft]
    _ = matMul (matTrans G.m) (matMul (matMul (matMul G.m R.m) (matTrans G.m)) G.m) := by
          simp only [matMul_assoc]
    _ = matMul (matTrans G.m) (matMul (matId 4) G.m) := by rw [hm]
    _ = matId 4 := by rw [matMul_id_left, G.orthogLeft]

def stabilizesE2 (G : So4Q) : Prop :=
  G.m 2 0 = 0 ∧ G.m 2 1 = 0 ∧ G.m 2 2 = 1 ∧ G.m 2 3 = 0

theorem So4Q.e22_conj_of_stabilizesE2 (G R : So4Q) (hG : stabilizesE2 G) :
    (So4Q.conj G R).m 2 2 = R.m 2 2 := by
  rcases hG with ⟨h20, h21, h22, h23⟩
  change sumFin 4 (fun k => sumFin 4 (fun l => G.m 2 l * R.m l k) * G.m 2 k) = R.m 2 2
  simp only [sumFin4_expand, h20, h21, h22, h23]
  rat_ring

abbrev Vec4 := Fin 4 → Q

def dot4 (u v : Vec4) : Q :=
  sumFin 4 (fun i => u i * v i)

def matVec4 (M : Mat 4) (v : Vec4) : Vec4 :=
  fun i => dot4 (M i) v

def e2Vec4 : Vec4 :=
  fun i => if i = 2 then 1 else 0

theorem matVec4_e2_entry (M : Mat 4) :
    dot4 e2Vec4 (matVec4 M e2Vec4) = M 2 2 := by
  simp only [dot4, matVec4, e2Vec4, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rat_ring

theorem dot4_matVec4_transpose (M : Mat 4) (u v : Vec4) :
    dot4 u (matVec4 (matTrans M) v) = dot4 (matVec4 M u) v := by
  dsimp [dot4, matVec4, matTrans]
  calc sumFin 4 (fun i => u i * sumFin 4 (fun j => M j i * v j))
    _ = sumFin 4 (fun i => sumFin 4 (fun j => u i * (M j i * v j))) :=
      sumFin_congr (fun i => (sumFin_mul_left (u i) _).symm)
    _ = sumFin 4 (fun j => sumFin 4 (fun i => u i * (M j i * v j))) := sumFin_comm _
    _ = sumFin 4 (fun j => sumFin 4 (fun i => (M j i * u i) * v j)) :=
      sumFin_congr (fun j => sumFin_congr (fun i => by rat_ring))
    _ = sumFin 4 (fun j => sumFin 4 (fun i => M j i * u i) * v j) :=
      sumFin_congr (fun j => sumFin_mul_right _ (v j))

theorem matVec4_matMul (A B : Mat 4) (v : Vec4) :
    matVec4 (matMul A B) v = matVec4 A (matVec4 B v) := by
  funext i
  dsimp [matVec4, matMul, dot4]
  calc sumFin 4 (fun j => sumFin 4 (fun k => A i k * B k j) * v j)
    _ = sumFin 4 (fun j => sumFin 4 (fun k => (A i k * B k j) * v j)) :=
      sumFin_congr (fun j => (sumFin_mul_right _ (v j)).symm)
    _ = sumFin 4 (fun k => sumFin 4 (fun j => (A i k * B k j) * v j)) := sumFin_comm _
    _ = sumFin 4 (fun k => sumFin 4 (fun j => A i k * (B k j * v j))) :=
      sumFin_congr (fun k => sumFin_congr (fun j => Q.mul_assoc _ _ _))
    _ = sumFin 4 (fun k => A i k * sumFin 4 (fun j => B k j * v j)) :=
      sumFin_congr (fun k => sumFin_mul_left (A i k) _)

theorem matVec4_matId4 (v : Vec4) :
    matVec4 (matId 4) v = v := by
  funext i
  revert i
  refine fin4_all ?_ ?_ ?_ ?_ <;>
    (simp only [matVec4, matId, dot4, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rat_ring)

theorem So4Q.detector_invariance (G R : So4Q) (v : Vec4) :
    dot4 (matVec4 G.m v) (matVec4 (So4Q.conj G R).m (matVec4 G.m v)) =
      dot4 v (matVec4 R.m v) := by
  have cancel (w : Vec4) : matVec4 (matTrans G.m) (matVec4 G.m w) = w := by
    calc matVec4 (matTrans G.m) (matVec4 G.m w)
      _ = matVec4 (matMul (matTrans G.m) G.m) w := (matVec4_matMul (matTrans G.m) G.m w).symm
      _ = matVec4 (matId 4) w := by rw [G.orthogLeft]
      _ = w := matVec4_matId4 w
  change dot4 (matVec4 G.m v) (matVec4 (matMul (matMul G.m R.m) (matTrans G.m)) (matVec4 G.m v)) =
    dot4 v (matVec4 R.m v)
  rw [matVec4_matMul (matMul G.m R.m) (matTrans G.m) (matVec4 G.m v),
      cancel v,
      matVec4_matMul G.m R.m v,
      ← dot4_matVec4_transpose G.m v (matVec4 G.m (matVec4 R.m v)),
      cancel (matVec4 R.m v)]

def planeRotMat (p : HingePlane) (c s : Q) : Mat 4 :=
  match p with
  | .plane01 => mat4OfRows c (-s) 0 0   s c 0 0   0 0 1 0   0 0 0 1
  | .plane12 => mat4OfRows 1 0 0 0   0 c (-s) 0   0 s c 0   0 0 0 1
  | .plane23 => mat4OfRows 1 0 0 0   0 1 0 0   0 0 c (-s)   0 0 s c
  | .plane02 => mat4OfRows c 0 (-s) 0   0 1 0 0   s 0 c 0   0 0 0 1
  | .plane03 => mat4OfRows c 0 0 (-s)   0 1 0 0   0 0 1 0   s 0 0 c
  | .plane13 => mat4OfRows 1 0 0 0   0 c 0 (-s)   0 0 1 0   0 s 0 c

private theorem q_zero_add (a : Q) : 0 + a = a := Q.zero_add a
private theorem q_add_zero (a : Q) : a + 0 = a := Q.add_zero a
private theorem q_zero_mul (a : Q) : 0 * a = 0 := Q.zero_mul a
private theorem q_mul_zero (a : Q) : a * 0 = 0 := Q.mul_zero a
private theorem q_one_mul (a : Q) : 1 * a = a := Q.one_mul a
private theorem q_mul_one (a : Q) : a * 1 = a := Q.mul_one a

private theorem q_cs_sq {c s : Q} (h : c * c + s * s = 1) : s * s + c * c = 1 := by
  rw [Q.add_comm]; exact h

private theorem q_neg_sq {c s : Q} (h : c * c + s * s = 1) : (-s) * (-s) + c * c = 1 := by
  have heq : (-s) * (-s) + c * c = c * c + s * s := by rat_ring
  rw [heq, h]

private theorem q_sq_neg {c s : Q} (h : c * c + s * s = 1) : c * c + (-s) * (-s) = 1 := by
  have heq : c * c + (-s) * (-s) = c * c + s * s := by rat_ring
  rw [heq, h]

private theorem q_cross_neg_r {c s : Q} : c * (-s) + s * c = 0 := by rat_ring
private theorem q_cross_neg_l {c s : Q} : (-s) * c + c * s = 0 := by rat_ring

local macro "q_simp_cell" : tactic =>
  `(tactic| (
    simp only [q_zero_mul, q_mul_zero, q_one_mul, q_mul_one, q_zero_add, q_add_zero]
    all_goals first
      | rfl
      | exact q_cross_neg_r
      | exact q_cross_neg_l
      | assumption
      | exact q_cs_sq (by assumption)
      | exact q_neg_sq (by assumption)
      | exact q_sq_neg (by assumption)
      | rat_ring))

private theorem planeRotMat_orthogLeft_01 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane01 c s)) (planeRotMat .plane01 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_12 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane12 c s)) (planeRotMat .plane12 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_23 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane23 c s)) (planeRotMat .plane23 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_02 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane02 c s)) (planeRotMat .plane02 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_03 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane03 c s)) (planeRotMat .plane03 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft_13 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat .plane13 c s)) (planeRotMat .plane13 c s) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogLeft (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    matMul (matTrans (planeRotMat p c s)) (planeRotMat p c s) = matId 4 := by
  cases p with
  | plane01 => exact planeRotMat_orthogLeft_01 c s hcs
  | plane12 => exact planeRotMat_orthogLeft_12 c s hcs
  | plane23 => exact planeRotMat_orthogLeft_23 c s hcs
  | plane02 => exact planeRotMat_orthogLeft_02 c s hcs
  | plane03 => exact planeRotMat_orthogLeft_03 c s hcs
  | plane13 => exact planeRotMat_orthogLeft_13 c s hcs

private theorem planeRotMat_orthogRight_01 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane01 c s) (matTrans (planeRotMat .plane01 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_12 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane12 c s) (matTrans (planeRotMat .plane12 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_23 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane23 c s) (matTrans (planeRotMat .plane23 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_02 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane02 c s) (matTrans (planeRotMat .plane02 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_03 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane03 c s) (matTrans (planeRotMat .plane03 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight_13 (c s : Q) (hcs : c * c + s * s = 1) :
    matMul (planeRotMat .plane13 c s) (matTrans (planeRotMat .plane13 c s)) = matId 4 := by
  rw [matId4_eq]; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matTrans, planeRotMat, mat4OfRows, row4Of, sumFin4_expand,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> q_simp_cell

private theorem planeRotMat_orthogRight (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    matMul (planeRotMat p c s) (matTrans (planeRotMat p c s)) = matId 4 := by
  cases p with
  | plane01 => exact planeRotMat_orthogRight_01 c s hcs
  | plane12 => exact planeRotMat_orthogRight_12 c s hcs
  | plane23 => exact planeRotMat_orthogRight_23 c s hcs
  | plane02 => exact planeRotMat_orthogRight_02 c s hcs
  | plane03 => exact planeRotMat_orthogRight_03 c s hcs
  | plane13 => exact planeRotMat_orthogRight_13 c s hcs

private theorem planeRotMat_det1 (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) :
    det (planeRotMat p c s) = 1 := by
  rw [det_mat4]
  apply Q.eq_of_sub_eq_zero
  rw [← hcs]
  cases p <;>
    simp only [planeRotMat, mat4OfRows, row4Of, det3Expr, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    rat_ring

def planeRot (p : HingePlane) (c s : Q) (hcs : c * c + s * s = 1) : So4Q where
  m := planeRotMat p c s
  orthogLeft := planeRotMat_orthogLeft p c s hcs
  orthogRight := planeRotMat_orthogRight p c s hcs
  det1 := planeRotMat_det1 p c s hcs

private theorem pyth_mul {c1 s1 c2 s2 : Q}
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
      (s1 * c2 + c1 * s2) * (s1 * c2 + c1 * s2) = 1 := by
  have hid : (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
      (s1 * c2 + c1 * s2) * (s1 * c2 + c1 * s2) =
      (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := by rat_ring
  rw [hid, h1, h2, Q.one_mul]

local macro "q_simp_mul_cell" : tactic =>
  `(tactic| (
    simp only [q_zero_mul, q_mul_zero, q_one_mul, q_mul_one, q_zero_add, q_add_zero]
    all_goals first
      | rfl
      | rat_ring))

private theorem planeRot_mul_01 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane01 c1 s1 h1) (planeRot .plane01 c2 s2 h2) =
      planeRot .plane01 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_12 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane12 c1 s1 h1) (planeRot .plane12 c2 s2 h2) =
      planeRot .plane12 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_23 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane23 c1 s1 h1) (planeRot .plane23 c2 s2 h2) =
      planeRot .plane23 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_02 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane02 c1 s1 h1) (planeRot .plane02 c2 s2 h2) =
      planeRot .plane02 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_03 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane03 c1 s1 h1) (planeRot .plane03 c2 s2 h2) =
      planeRot .plane03 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

private theorem planeRot_mul_13 (c1 s1 c2 s2 : Q) (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot .plane13 c1 s1 h1) (planeRot .plane13 c2 s2 h2) =
      planeRot .plane13 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  apply So4Q.ext; funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    simp only [So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> q_simp_mul_cell

theorem planeRot_mul (p : HingePlane) (c1 s1 c2 s2 : Q)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    So4Q.mul (planeRot p c1 s1 h1) (planeRot p c2 s2 h2) =
      planeRot p (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) (pyth_mul h1 h2) := by
  cases p with
  | plane01 => exact planeRot_mul_01 c1 s1 c2 s2 h1 h2
  | plane12 => exact planeRot_mul_12 c1 s1 c2 s2 h1 h2
  | plane23 => exact planeRot_mul_23 c1 s1 c2 s2 h1 h2
  | plane02 => exact planeRot_mul_02 c1 s1 c2 s2 h1 h2
  | plane03 => exact planeRot_mul_03 c1 s1 c2 s2 h1 h2
  | plane13 => exact planeRot_mul_13 c1 s1 c2 s2 h1 h2

theorem planeRot_1_0 (p : HingePlane) (h : (1 : Q) * 1 + 0 * 0 = 1) :
    planeRot p 1 0 h = So4Q.id := by
  apply So4Q.ext
  change planeRotMat p 1 0 = matId 4
  rw [matId4_eq]
  funext i j
  cases p <;> revert i j <;>
    refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
      dsimp [planeRotMat, mat4OfRows, row4Of] <;> decide

/-! ## 2. `MetricHingeSector` from 4-Simplex Squared Edge Lengths (`SqTable 4`) -/

/-- Schur-complement normal `2 x 2` Gram entry at `(i, j)` across tangent hinge `[0, 1, 2]`. -/
def schurNormalEntry (T : SqTable 4) (i j : Fin 2) : Q :=
  let G := gramMat T
  let g00 := G 0 0
  let g01 := G 0 1
  let g11 := G 1 1
  let detT := g00 * g11 - g01 * g01
  let r : Fin 4 := if i = 0 then 2 else 3
  let c : Fin 4 := if j = 0 then 2 else 3
  let ur := G 0 r
  let vr := G 1 r
  let uc := G 0 c
  let vc := G 1 c
  G r c - (ur * (uc * g11 - vc * g01) + vr * (g00 * vc - g01 * uc)) / detT

/-- Validated 4-simplex hinge sector with Schur normal Gram `(aa, bb, ab)` and certified
rational Pythagorean rotation `(cosTheta, sinTheta)`. -/
structure MetricHingeSector where
  sqTable : SqTable 4
  cosTheta : Q
  sinTheta : Q
  g00Pos : 0 < gramMat sqTable 0 0
  tangentPos : 0 < gramMat sqTable 0 0 * gramMat sqTable 1 1 -
                   gramMat sqTable 0 1 * gramMat sqTable 0 1
  gramDetPos : 0 < det (gramMat sqTable)
  aaPos : 0 < schurNormalEntry sqTable 0 0
  bbPos : 0 < schurNormalEntry sqTable 1 1
  normalDiscPos : 0 < schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1 -
                      schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1
  sinPos : 0 < sinTheta
  cosSqMatch : cosTheta * cosTheta * (schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1) =
               schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1
  cosSignMatch : 0 ≤ schurNormalEntry sqTable 0 1 * cosTheta
  pyth : cosTheta * cosTheta + sinTheta * sinTheta = 1

private theorem pyth_neg_sin {c s : Q} (h : c * c + s * s = 1) :
    c * c + (-s) * (-s) = 1 := by
  calc c * c + (-s) * (-s)
    _ = c * c + s * s := by rat_ring
    _ = 1 := h

def MetricHingeSector.linkSo4 (sec : MetricHingeSector) (plane : HingePlane) : So4Q :=
  planeRot plane sec.cosTheta (-sec.sinTheta) (pyth_neg_sin sec.pyth)

private def orderedNormalEdge (l03 l04 l34 : Q) : Nat → Nat → Q
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => l03
  | 0, 4 => l04
  | 1, 2 => 2
  | 1, 3 => 1 + l03
  | 1, 4 => 1 + l04
  | 2, 3 => 1 + l03
  | 2, 4 => 1 + l04
  | 3, 4 => l34
  | _, _ => 0

/-- Constructive 4-simplex `SqTable 4` with orthonormal tangent hinge `(0, e_0, e_1)` and
normal vertices `(v_3, v_4)` in the orthogonal 2-plane (`|v_3|^2 = l03, |v_4|^2 = l04, |v_3 - v_4|^2 = l34`). -/
def normalSectorSqTable (l03 l04 l34 : Q) : SqTable 4 where
  s i j :=
    if i = j then 0
    else if i.val < j.val then orderedNormalEdge l03 l04 l34 i.val j.val
    else orderedNormalEdge l03 l04 l34 j.val i.val
  symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases h : i.val < j.val
      · have hnot : ¬ j.val < i.val := by omega
        simp [hij, hji, h, hnot]
      · have hj : j.val < i.val := by omega
        simp [hij, hji, h, hj]
  diag i := by simp

def flatSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 2

/-- Symmetric gluable `(3/5, 4/5)` Euclidean 4-simplex sector (`l03 = 1, l04 = 1, l34 = 4/5`):
both incoming and outgoing shared tetrahedral faces have identical squared edge lengths `(1, 1, 2, 1, 2, 2)`. -/
def curved345SectorSqTable : SqTable 4 := normalSectorSqTable 1 1 (4 / 5)

/-- Asymmetric `(3/5, 4/5)` sector (`(1, 25)`): short incoming face `(1,1,2,1,2,2)`,
long outgoing face `(1,1,2,25,26,26)`. Requires alternating pairing to glue cleanly. -/
def asym345InOutSqTable : SqTable 4 := normalSectorSqTable 1 25 20

def asym345OutInSqTable : SqTable 4 := normalSectorSqTable 25 1 20

def uncertifiedSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 1

def nonEuclideanSectorSqTable : SqTable 4 := normalSectorSqTable 1 1 5

def flatRightSector : MetricHingeSector where
  sqTable := flatSectorSqTable
  cosTheta := 0
  sinTheta := 1
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def curved345Sector : MetricHingeSector where
  sqTable := curved345SectorSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def asym345SectorInOut : MetricHingeSector where
  sqTable := asym345InOutSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

def asym345SectorOutIn : MetricHingeSector where
  sqTable := asym345OutInSqTable
  cosTheta := 3 / 5
  sinTheta := 4 / 5
  g00Pos := by decide
  tangentPos := by decide
  gramDetPos := by rw [det_mat4]; decide
  aaPos := by decide
  bbPos := by decide
  normalDiscPos := by decide
  sinPos := by decide
  cosSqMatch := by decide
  cosSignMatch := by decide
  pyth := by decide

theorem concrete_sectors_schur_values :
    schurNormalEntry flatSectorSqTable 0 0 = 1 ∧
    schurNormalEntry flatSectorSqTable 1 1 = 1 ∧
    schurNormalEntry flatSectorSqTable 0 1 = 0 ∧
    schurNormalEntry curved345SectorSqTable 0 0 = 1 ∧
    schurNormalEntry curved345SectorSqTable 1 1 = 1 ∧
    schurNormalEntry curved345SectorSqTable 0 1 = 3 / 5 ∧
    schurNormalEntry asym345InOutSqTable 0 0 = 1 ∧
    schurNormalEntry asym345InOutSqTable 1 1 = 25 ∧
    schurNormalEntry asym345InOutSqTable 0 1 = 3 := by
  decide

/-! ## 3. Shared-Face Metric Compatibility & `MetricHingeStar` -/

/-- Squared edge-length tuple of the incoming shared tetrahedron `(0, 1, 2, 3)`. -/
def inTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 3, T.s 1 3, T.s 2 3)

/-- Squared edge-length tuple of the outgoing shared tetrahedron `(0, 1, 2, 4)`. -/
def outTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 4, T.s 1 4, T.s 2 4)

private def adjGluedAux (firstIn : Q × Q × Q × Q × Q × Q) : List MetricHingeSector → Bool
  | [] => false
  | [last] => decide (outTetMetric last.sqTable = firstIn)
  | s1 :: s2 :: rest =>
      decide (outTetMetric s1.sqTable = inTetMetric s2.sqTable) &&
      adjGluedAux firstIn (s2 :: rest)

/-- Cyclic shared-face tetrahedral metric compatibility around a hinge star (`≥ 3` sectors
with adjacent `(0,1,2,4)` / `(0,1,2,3)` shared-face squared edge tuples matching). -/
def sectorsMetricCompatibleB (secs : List MetricHingeSector) : Bool :=
  decide (3 ≤ secs.length) &&
  match secs with
  | [] => false
  | first :: _ => adjGluedAux (inTetMetric first.sqTable) secs

private def adjMismatchCount (firstIn : Q × Q × Q × Q × Q × Q) : List MetricHingeSector → Nat
  | [] => 1
  | [last] => if decide (outTetMetric last.sqTable = firstIn) then 0 else 1
  | s1 :: s2 :: rest =>
      (if decide (outTetMetric s1.sqTable = inTetMetric s2.sqTable) then 0 else 1) +
      adjMismatchCount firstIn (s2 :: rest)

def sectorListFaceResidual (secs : List MetricHingeSector) : Int :=
  if secs.length < 3 then 1
  else
    match secs with
    | [] => 1
    | first :: _ => Int.ofNat (adjMismatchCount (inTetMetric first.sqTable) secs)

structure MetricHingeStar where
  plane : HingePlane
  sectors : List MetricHingeSector
  minThree : 3 ≤ sectors.length
  glued : sectorsMetricCompatibleB sectors = true

def inducedStarHolonomy (star : MetricHingeStar) : So4Q :=
  star.sectors.foldl (fun acc sec => So4Q.mul (sec.linkSo4 star.plane) acc) So4Q.id

def MetricHingeStar.sectorCycleResidual (star : MetricHingeStar) : Int :=
  sectorListFaceResidual star.sectors

def flatFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [flatRightSector, flatRightSector, flatRightSector, flatRightSector]
  minThree := by decide
  glued := by decide

def flatThreeSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [flatRightSector, flatRightSector, flatRightSector]
  minThree := by decide
  glued := by decide

def curvedFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [curved345Sector, curved345Sector, curved345Sector, curved345Sector]
  minThree := by decide
  glued := by decide

def curvedFiveSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [curved345Sector, curved345Sector, curved345Sector, curved345Sector, curved345Sector]
  minThree := by decide
  glued := by decide

def curvedAlternatingFourSectorStar (p : HingePlane) : MetricHingeStar where
  plane := p
  sectors := [asym345SectorInOut, asym345SectorOutIn, asym345SectorInOut, asym345SectorOutIn]
  minThree := by decide
  glued := by decide

def ungluableFiveAsymSectors : List MetricHingeSector :=
  [asym345SectorInOut, asym345SectorInOut, asym345SectorInOut, asym345SectorInOut, asym345SectorInOut]

/-- Five copies of the asymmetric `(1, 25, 20)` sector have unequal short/long tetrahedral faces
and fail `sectorsMetricCompatibleB` across all `32 = 2^5` cyclic orientation assignments, whereas
the four-sector alternating ring `(1, 25)`–`(25, 1)` glues compatibly. -/
theorem ungluable_five_asymmetric_sectors_rejected :
    sectorsMetricCompatibleB ungluableFiveAsymSectors = false ∧
    0 < sectorListFaceResidual ungluableFiveAsymSectors ∧
    sectorsMetricCompatibleB (curvedAlternatingFourSectorStar .plane12).sectors = true ∧
    ((List.range 32).filter fun mask =>
      let pick := fun k => if ((mask >>> k) &&& 1) == 1 then asym345SectorOutIn else asym345SectorInOut
      sectorsMetricCompatibleB [pick 0, pick 1, pick 2, pick 3, pick 4]).length = 0 := by
  decide

private theorem planeRot_congr {p : HingePlane} {c1 s1 c2 s2 : Q}
    (hc : c1 = c2) (hs : s1 = s2)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    planeRot p c1 s1 h1 = planeRot p c2 s2 h2 := by
  subst hc; subst hs; rfl

theorem flatFourSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (flatFourSectorStar p) = So4Q.id := by
  dsimp [inducedStarHolonomy, flatFourSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, flatRightSector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * (-1) = -1)
                     (by decide : (-1 : Q) * 0 + 0 * (-1) = 0) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * (-1) - (-1) * 0 = 0)
                     (by decide : (-1 : Q) * (-1) + 0 * 0 = 1) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * 1 = 1)
                     (by decide : (-1 : Q) * 0 + 0 * 1 = 0) _ (by decide)]
  exact planeRot_1_0 p _

theorem flatThreeSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (flatThreeSectorStar p) =
      planeRot p 0 1 (by decide) := by
  dsimp [inducedStarHolonomy, flatThreeSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, flatRightSector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : (0 : Q) * 0 - (-1) * (-1) = -1)
                     (by decide : (-1 : Q) * 0 + 0 * (-1) = 0) _ (by decide)]
  rw [planeRot_mul]
  exact planeRot_congr (by decide : (0 : Q) * (-1) - (-1) * 0 = 0)
                       (by decide : (-1 : Q) * (-1) + 0 * 0 = 1) _ _

theorem curvedFourSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (curvedFourSectorStar p) =
      planeRot p (-527 / 625) (336 / 625) (by decide) := by
  dsimp [inducedStarHolonomy, curvedFourSectorStar, List.foldl]
  rw [So4Q.mul_id]
  dsimp [MetricHingeSector.linkSo4, curved345Sector]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : ((3 : Q) / 5) * (3 / 5) - (-(4 / 5)) * (-(4 / 5)) = -7 / 25)
                     (by decide : (-(4 / 5 : Q)) * (3 / 5) + (3 / 5) * (-(4 / 5)) = -24 / 25) _ (by decide)]
  rw [planeRot_mul]
  rw [planeRot_congr (by decide : ((3 : Q) / 5) * (-7 / 25) - (-(4 / 5)) * (-24 / 25) = -117 / 125)
                     (by decide : (-(4 / 5 : Q)) * (-7 / 25) + (3 / 5) * (-24 / 25) = -44 / 125) _ (by decide)]
  rw [planeRot_mul]
  exact planeRot_congr (by decide : ((3 : Q) / 5) * (-117 / 125) - (-(4 / 5)) * (-44 / 125) = -527 / 625)
                       (by decide : (-(4 / 5 : Q)) * (-117 / 125) + (3 / 5) * (-44 / 125) = 336 / 625) _ _

theorem curvedFiveSectorStar_holonomy (p : HingePlane) :
    inducedStarHolonomy (curvedFiveSectorStar p) =
      planeRot p (-237 / 3125) (3116 / 3125) (by decide) := by
  have h4 : inducedStarHolonomy (curvedFourSectorStar p) =
      planeRot p (-527 / 625) (336 / 625) (by decide) := curvedFourSectorStar_holonomy p
  change So4Q.mul (curved345Sector.linkSo4 p) (inducedStarHolonomy (curvedFourSectorStar p)) = _
  rw [h4]
  dsimp [MetricHingeSector.linkSo4, curved345Sector]
  rw [planeRot_mul]
  exact planeRot_congr
    (by decide : ((3 : Q) / 5) * (-527 / 625) - (-(4 / 5)) * (336 / 625) = -237 / 3125)
    (by decide : (-(4 / 5 : Q)) * (-527 / 625) + (3 / 5) * (336 / 625) = 3116 / 3125) _ _

private theorem planeRot_ne_id_of_c_ne_one (p : HingePlane) (c s : Q)
    (hcs : c * c + s * s = 1) (hc : c ≠ 1) :
    planeRot p c s hcs ≠ So4Q.id := by
  intro hEq
  apply hc
  cases p
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 1 1) hEq
  · exact congrArg (fun X => X.m 2 2) hEq
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 0 0) hEq
  · exact congrArg (fun X => X.m 1 1) hEq

private theorem curved_comm_13_entry (c s : Q) (h1 : c * c + s * s = 1) :
    (So4Q.comm (planeRot .plane12 c s h1) (planeRot .plane23 c s h1)).m 1 3 =
      s * s * (2 * c - c * c) := by
  let A := planeRot .plane12 c s h1
  let B := planeRot .plane23 c s h1
  have hab10 : (So4Q.mul A B).m 1 0 = 0 := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab11 : (So4Q.mul A B).m 1 1 = c := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab12 : (So4Q.mul A B).m 1 2 = (-s) * c := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hab13 : (So4Q.mul A B).m 1 3 = s * s := by
    simp only [A, B, So4Q.mul, planeRot, planeRotMat, mat4OfRows, row4Of, matMul, sumFin4_expand,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt03 : (So4Q.mul A.transpose B.transpose).m 0 3 = 0 := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt13 : (So4Q.mul A.transpose B.transpose).m 1 3 = s * s := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt23 : (So4Q.mul A.transpose B.transpose).m 2 3 = c * s := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  have hbt33 : (So4Q.mul A.transpose B.transpose).m 3 3 = c := by
    simp only [A, B, So4Q.mul, So4Q.transpose, planeRot, planeRotMat, mat4OfRows, row4Of, matMul,
      matTrans, sumFin4_expand, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rat_ring
  change sumFin 4 (fun k => (So4Q.mul A B).m 1 k * (So4Q.mul A.transpose B.transpose).m k 3) =
    s * s * (2 * c - c * c)
  rw [sumFin4_expand, hab10, hab11, hab12, hab13, hbt03, hbt13, hbt23, hbt33]
  rat_ring

theorem star_holonomy_examples :
    inducedStarHolonomy (flatFourSectorStar .plane12) = So4Q.id ∧
    inducedStarHolonomy (flatFourSectorStar .plane23) = So4Q.id ∧
    inducedStarHolonomy (flatThreeSectorStar .plane23) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFourSectorStar .plane12) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFourSectorStar .plane23) ≠ So4Q.id ∧
    inducedStarHolonomy (curvedFiveSectorStar .plane23) ≠ So4Q.id ∧
    So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
              (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id := by
  refine ⟨flatFourSectorStar_holonomy .plane12, flatFourSectorStar_holonomy .plane23, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatThreeSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 0 1 _ (by decide)
  · rw [curvedFourSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane12 (-527/625) (336/625) _ (by decide)
  · rw [curvedFourSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 (-527/625) (336/625) _ (by decide)
  · rw [curvedFiveSectorStar_holonomy]; exact planeRot_ne_id_of_c_ne_one .plane23 (-237/3125) (3116/3125) _ (by decide)
  · rw [curvedFourSectorStar_holonomy, curvedFourSectorStar_holonomy]
    intro hEq
    have h13 := congrArg (fun X => X.m 1 3) hEq
    rw [curved_comm_13_entry] at h13
    have hid13 : So4Q.id.m 1 3 = 0 := rfl
    rw [hid13] at h13
    exact (by decide : (336 / 625 : Q) * (336 / 625) * (2 * (-527 / 625) - (-527 / 625) * (-527 / 625)) ≠ 0) h13

/-! ## 4. `LorentzArm`, `PhaseMu4`, `MetricSimplexArmLoop`, and `CoarseMetricView` -/

structure LorentzArm where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzArm.validTimelike (a : LorentzArm) : Bool :=
  (a.dtau * a.dtau + a.dx * a.dx == a.dt * a.dt) && decide (0 < a.dtau) && decide (0 < a.dt)

inductive PhaseMu4 where
  | one
  | posI
  | negOne
  | negI
  deriving DecidableEq, Repr

def PhaseMu4.ofQuarterTurns (q : Int) : PhaseMu4 :=
  match q % 4 with
  | 0 => .one
  | 1 => .posI
  | 2 => .negOne
  | _ => .negI

def PhaseMu4.reQ : PhaseMu4 → Q
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

structure VertexFrameGauge where
  baseFrame : So4Q
  deriving DecidableEq

def VertexFrameGauge.one : VertexFrameGauge := ⟨So4Q.id⟩

structure MetricSimplexArmLoop where
  splitLeg : LorentzArm
  upperTravelLeg : LorentzArm
  holdLeg : LorentzArm
  lowerRecombLeg : LorentzArm
  stars : List MetricHingeStar
  starOrientations : List Int
  clockRate : Int
  outerEdgeWords : List (Int × Int × Int)
  assignedOverride : Option So4Q

def MetricSimplexArmLoop.armsValidB (M : MetricSimplexArmLoop) : Bool :=
  M.splitLeg.validTimelike && M.upperTravelLeg.validTimelike &&
  M.holdLeg.validTimelike && M.lowerRecombLeg.validTimelike

def MetricSimplexArmLoop.closesB (M : MetricSimplexArmLoop) : Bool :=
  (M.splitLeg.dt + M.upperTravelLeg.dt == M.holdLeg.dt + M.lowerRecombLeg.dt) &&
  (M.splitLeg.dx + M.upperTravelLeg.dx == M.holdLeg.dx + M.lowerRecombLeg.dx)

def MetricSimplexArmLoop.starsConsistentB (M : MetricSimplexArmLoop) : Bool :=
  decide (2 ≤ M.stars.length) &&
  (M.starOrientations.length == M.stars.length) &&
  M.starOrientations.all (fun o => o == 1) &&
  M.stars.all (fun st => sectorsMetricCompatibleB st.sectors)

def MetricSimplexArmLoop.validPyth (M : MetricSimplexArmLoop) : Prop :=
  M.armsValidB = true ∧
  M.closesB = true ∧
  M.starsConsistentB = true ∧
  0 < M.clockRate ∧
  M.assignedOverride = none

def MetricSimplexArmLoop.properTimeDiff (M : MetricSimplexArmLoop) : Int :=
  (M.splitLeg.dtau + M.upperTravelLeg.dtau) - (M.holdLeg.dtau + M.lowerRecombLeg.dtau)

def MetricSimplexArmLoop.recombPhase (M : MetricSimplexArmLoop) : PhaseMu4 :=
  PhaseMu4.ofQuarterTurns (M.properTimeDiff * M.clockRate)

def starListHolonomy (stars : List MetricHingeStar) (orientations : List Int) : So4Q :=
  (stars.zip orientations).foldl
    (fun acc (st, ori) =>
      let h := if ori == 1 then inducedStarHolonomy st else (inducedStarHolonomy st).transpose
      So4Q.mul h acc)
    So4Q.id

def inducedHolonomy (M : MetricSimplexArmLoop) : So4Q :=
  match M.assignedOverride with
  | some R => R
  | none => starListHolonomy M.stars M.starOrientations

def inducedPPlusNum4 (M : MetricSimplexArmLoop) : Q :=
  2 + 2 * M.recombPhase.reQ * (inducedHolonomy M).m 2 2

def regaugeHolonomy (M : MetricSimplexArmLoop) (g : VertexFrameGauge) : So4Q :=
  So4Q.conj g.baseFrame (inducedHolonomy M)

def MetricSimplexArmLoop.regauge (M : MetricSimplexArmLoop) (g : VertexFrameGauge) :
    MetricSimplexArmLoop :=
  { M with assignedOverride := some (regaugeHolonomy M g) }

theorem MetricSimplexArmLoop.legacy_regauge_escapes_validPyth
    (M : MetricSimplexArmLoop) (g : VertexFrameGauge) :
    ¬ (M.regauge g).validPyth := by
  intro hv
  have hNone : (M.regauge g).assignedOverride = none := hv.2.2.2.2
  change some (regaugeHolonomy M g) = none at hNone
  cases hNone

def developFrameGauges : List VertexFrameGauge → So4Q → So4Q
  | [], R => R
  | g :: gs, R => So4Q.conj g.baseFrame (developFrameGauges gs R)

structure CovariantMetricLoop where
  baseLoop : MetricSimplexArmLoop
  frameStack : List VertexFrameGauge := []
  detAxis : Vec4 := e2Vec4

def CovariantMetricLoop.validPyth (C : CovariantMetricLoop) : Prop :=
  C.baseLoop.validPyth ∧ dot4 C.detAxis C.detAxis = 1

def CovariantMetricLoop.inducedHolonomy (C : CovariantMetricLoop) : So4Q :=
  developFrameGauges C.frameStack (WitnessedDifference.MetricInducedReggeHolonomy.inducedHolonomy C.baseLoop)

def CovariantMetricLoop.inducedPPlusNum4 (C : CovariantMetricLoop) : Q :=
  2 + 2 * C.baseLoop.recombPhase.reQ * dot4 C.detAxis (matVec4 C.inducedHolonomy.m C.detAxis)

def CovariantMetricLoop.regaugeCovariant (C : CovariantMetricLoop) (g : VertexFrameGauge) :
    CovariantMetricLoop where
  baseLoop := C.baseLoop
  frameStack := g :: C.frameStack
  detAxis := matVec4 g.baseFrame.m C.detAxis

theorem CovariantMetricLoop.validPyth_regaugeCovariant
    (C : CovariantMetricLoop) (g : VertexFrameGauge) (hV : C.validPyth) :
    (C.regaugeCovariant g).validPyth := by
  refine ⟨hV.1, ?_⟩
  dsimp [CovariantMetricLoop.regaugeCovariant]
  rw [← dot4_matVec4_transpose g.baseFrame.m C.detAxis (matVec4 g.baseFrame.m C.detAxis),
      ← matVec4_matMul (matTrans g.baseFrame.m) g.baseFrame.m C.detAxis,
      g.baseFrame.orthogLeft, matVec4_matId4]
  exact hV.2

theorem CovariantMetricLoop.inducedPPlus_regaugeCovariant
    (C : CovariantMetricLoop) (g : VertexFrameGauge) :
    (C.regaugeCovariant g).inducedPPlusNum4 = C.inducedPPlusNum4 := by
  unfold CovariantMetricLoop.inducedPPlusNum4 CovariantMetricLoop.regaugeCovariant
    CovariantMetricLoop.inducedHolonomy
  dsimp [developFrameGauges]
  rw [So4Q.detector_invariance g.baseFrame (developFrameGauges C.frameStack (WitnessedDifference.MetricInducedReggeHolonomy.inducedHolonomy C.baseLoop)) C.detAxis]

theorem CovariantMetricLoop.ofBase_pPlus_eq (M : MetricSimplexArmLoop) :
    (CovariantMetricLoop.mk M [] e2Vec4).inducedPPlusNum4 =
      WitnessedDifference.MetricInducedReggeHolonomy.inducedPPlusNum4 M := by
  unfold CovariantMetricLoop.inducedPPlusNum4
    WitnessedDifference.MetricInducedReggeHolonomy.inducedPPlusNum4
    CovariantMetricLoop.inducedHolonomy
  dsimp [developFrameGauges]
  rw [matVec4_e2_entry]

def MetricSimplexArmLoop.bianchiResidual (M : MetricSimplexArmLoop) : Int :=
  let outerWord := M.outerEdgeWords.foldl (fun acc (u, v, sgn) => acc + sgn * (v - u)) 0
  let starWord := M.stars.foldl (fun acc st => acc + st.sectorCycleResidual) 0
  let orientWord :=
    (M.stars.zip M.starOrientations).foldl
      (fun acc (_, ori) => acc + (if ori == 1 then 0 else 1)) 0
  outerWord + starWord + orientWord

structure CoarseMetricView where
  splitSpan : Int × Int
  upperTravelSpan : Int × Int
  holdSpan : Int × Int
  lowerRecombSpan : Int × Int
  starPlanes : List HingePlane
  starSectorCounts : List Nat
  deriving DecidableEq, Repr

def eraseMetricHinges (M : MetricSimplexArmLoop) : CoarseMetricView where
  splitSpan := (M.splitLeg.dt, M.splitLeg.dx)
  upperTravelSpan := (M.upperTravelLeg.dt, M.upperTravelLeg.dx)
  holdSpan := (M.holdLeg.dt, M.holdLeg.dx)
  lowerRecombSpan := (M.lowerRecombLeg.dt, M.lowerRecombLeg.dx)
  starPlanes := M.stars.map (fun s => s.plane)
  starSectorCounts := M.stars.map (fun s => s.sectors.length)

/-! ## 5. Concrete `flatMetricLoop` and `curvedMetricLoop` Witnesses -/

private def canonicalOuterWords : List (Int × Int × Int) :=
  [(0, 1, 1), (1, 2, 1), (3, 2, -1), (0, 3, -1)]

def flatMetricLoop : MetricSimplexArmLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  stars := [flatFourSectorStar .plane12, flatFourSectorStar .plane23]
  starOrientations := [1, 1]
  clockRate := 2
  outerEdgeWords := canonicalOuterWords
  assignedOverride := none

def curvedMetricLoop : MetricSimplexArmLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  stars := [curvedFourSectorStar .plane12, curvedFourSectorStar .plane23]
  starOrientations := [1, 1]
  clockRate := 2
  outerEdgeWords := canonicalOuterWords
  assignedOverride := none

private theorem flatMetricLoop_holonomy :
    inducedHolonomy flatMetricLoop = So4Q.id := by
  dsimp [inducedHolonomy, flatMetricLoop, starListHolonomy, List.zip, List.foldl]
  rw [flatFourSectorStar_holonomy, flatFourSectorStar_holonomy, So4Q.mul_id, So4Q.id_mul]

private theorem curvedMetricLoop_holonomy_eq :
    inducedHolonomy curvedMetricLoop =
      So4Q.mul (planeRot .plane23 (-527 / 625) (336 / 625) (by decide))
               (planeRot .plane12 (-527 / 625) (336 / 625) (by decide)) := by
  dsimp [inducedHolonomy, curvedMetricLoop, starListHolonomy, List.zip, List.foldl]
  rw [curvedFourSectorStar_holonomy, curvedFourSectorStar_holonomy, So4Q.mul_id]

private theorem curvedMetricLoop_m22 :
    (inducedHolonomy curvedMetricLoop).m 2 2 = 277729 / 390625 := by
  rw [curvedMetricLoop_holonomy_eq]
  dsimp [So4Q.mul, planeRot, planeRotMat, mat4OfRows, matMul]
  simp only [sumFin4_expand]
  decide

private theorem curvedMetricLoop_holonomy_ne_id :
    inducedHolonomy curvedMetricLoop ≠ So4Q.id := by
  intro hEq
  have h22 := congrArg (fun X => X.m 2 2) hEq
  rw [curvedMetricLoop_m22] at h22
  have hid22 : So4Q.id.m 2 2 = 1 := rfl
  rw [hid22] at h22
  exact (by decide : (277729 / 390625 : Q) ≠ 1) h22

private theorem curvedMetricLoop_pPlus :
    inducedPPlusNum4 curvedMetricLoop = 1336708 / 390625 := by
  unfold inducedPPlusNum4
  have hRecomb : curvedMetricLoop.recombPhase = .one := by decide
  rw [hRecomb, curvedMetricLoop_m22]
  decide

/-! ## 6. Mainline Separation Theorem (`metric_induced_loop_sep`) & Hostile Mimics -/

theorem metric_induced_loop_sep_of (Mf Mc : MetricSimplexArmLoop)
    (_hF : Mf.validPyth) (_hC : Mc.validPyth)
    (hEq : eraseMetricHinges Mf = eraseMetricHinges Mc)
    (hFid : inducedHolonomy Mf = So4Q.id)
    (hCne : inducedHolonomy Mc ≠ So4Q.id)
    (hFPPlus : inducedPPlusNum4 Mf = 4)
    (hCPPlus : inducedPPlusNum4 Mc ≠ 4)
    (hBianchi : Mc.bianchiResidual = 0) :
    inducedHolonomy Mf = So4Q.id ∧
    inducedHolonomy Mc ≠ So4Q.id ∧
    (∀ g : VertexFrameGauge,
      trace4 (regaugeHolonomy Mc g).m = trace4 (inducedHolonomy Mc).m ∧
      regaugeHolonomy Mc g ≠ So4Q.id) ∧
    (∀ g : VertexFrameGauge, stabilizesE2 g.baseFrame →
      inducedPPlusNum4 (Mc.regauge g) = inducedPPlusNum4 Mc) ∧
    Mc.bianchiResidual = 0 ∧
    (¬ ∃ f : CoarseMetricView → So4Q,
      f (eraseMetricHinges Mf) = So4Q.id ∧
      f (eraseMetricHinges Mc) = inducedHolonomy Mc) ∧
    (¬ ∃ f : CoarseMetricView → Q,
      f (eraseMetricHinges Mf) = inducedPPlusNum4 Mf ∧
      f (eraseMetricHinges Mc) = inducedPPlusNum4 Mc) := by
  refine ⟨hFid, hCne, ?_, ?_, hBianchi, ?_, ?_⟩
  · intro g
    exact ⟨So4Q.trace_conj g.baseFrame (inducedHolonomy Mc),
           So4Q.conj_ne_id_of_ne_id g.baseFrame (inducedHolonomy Mc) hCne⟩
  · intro g hStab
    unfold inducedPPlusNum4
    have hRecomb : (Mc.regauge g).recombPhase = Mc.recombPhase := rfl
    have hHol : inducedHolonomy (Mc.regauge g) = So4Q.conj g.baseFrame (inducedHolonomy Mc) := rfl
    rw [hRecomb, hHol, So4Q.e22_conj_of_stabilizesE2 g.baseFrame (inducedHolonomy Mc) hStab]
  · rintro ⟨f, h1, h2⟩
    rw [hEq] at h1
    rw [h1] at h2
    exact hCne h2.symm
  · rintro ⟨f, h1, h2⟩
    rw [hEq] at h1
    rw [h1] at h2
    rw [hFPPlus] at h2
    exact hCPPlus h2.symm

theorem metric_induced_loop_sep :
    flatMetricLoop.validPyth ∧
    curvedMetricLoop.validPyth ∧
    eraseMetricHinges flatMetricLoop = eraseMetricHinges curvedMetricLoop ∧
    inducedHolonomy flatMetricLoop = So4Q.id ∧
    inducedHolonomy curvedMetricLoop ≠ So4Q.id ∧
    So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
              (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id ∧
    inducedPPlusNum4 flatMetricLoop = 4 ∧
    inducedPPlusNum4 curvedMetricLoop ≠ 4 ∧
    (∀ g : VertexFrameGauge,
      trace4 (regaugeHolonomy curvedMetricLoop g).m = trace4 (inducedHolonomy curvedMetricLoop).m ∧
      regaugeHolonomy curvedMetricLoop g ≠ So4Q.id) ∧
    (∀ g : VertexFrameGauge, stabilizesE2 g.baseFrame →
      inducedPPlusNum4 (curvedMetricLoop.regauge g) = inducedPPlusNum4 curvedMetricLoop) ∧
    flatMetricLoop.bianchiResidual = 0 ∧
    curvedMetricLoop.bianchiResidual = 0 ∧
    (¬ ∃ f : CoarseMetricView → So4Q,
      f (eraseMetricHinges flatMetricLoop) = So4Q.id ∧
      f (eraseMetricHinges curvedMetricLoop) = inducedHolonomy curvedMetricLoop) ∧
    (¬ ∃ f : CoarseMetricView → Q,
      f (eraseMetricHinges flatMetricLoop) = inducedPPlusNum4 flatMetricLoop ∧
      f (eraseMetricHinges curvedMetricLoop) = inducedPPlusNum4 curvedMetricLoop) := by
  have hF : flatMetricLoop.validPyth := ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hC : curvedMetricLoop.validPyth := ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hEq : eraseMetricHinges flatMetricLoop = eraseMetricHinges curvedMetricLoop := by decide
  have hFid : inducedHolonomy flatMetricLoop = So4Q.id := flatMetricLoop_holonomy
  have hCne : inducedHolonomy curvedMetricLoop ≠ So4Q.id := curvedMetricLoop_holonomy_ne_id
  have hComm : So4Q.comm (inducedStarHolonomy (curvedFourSectorStar .plane12))
      (inducedStarHolonomy (curvedFourSectorStar .plane23)) ≠ So4Q.id :=
    star_holonomy_examples.2.2.2.2.2.2
  have hFPPlus : inducedPPlusNum4 flatMetricLoop = 4 := by
    unfold inducedPPlusNum4
    have hRecomb : flatMetricLoop.recombPhase = .one := by decide
    have hid22 : So4Q.id.m 2 2 = 1 := rfl
    rw [hRecomb, hFid, hid22]
    decide
  have hCPPlus : inducedPPlusNum4 curvedMetricLoop ≠ 4 := by
    rw [curvedMetricLoop_pPlus]
    decide
  have hFBianchi : flatMetricLoop.bianchiResidual = 0 := by decide
  have hCBianchi : curvedMetricLoop.bianchiResidual = 0 := by decide
  have hSep := metric_induced_loop_sep_of flatMetricLoop curvedMetricLoop
    hF hC hEq hFid hCne hFPPlus hCPPlus hCBianchi
  exact ⟨hF, hC, hEq, hFid, hCne, hComm, hFPPlus, hCPPlus,
         hSep.2.2.1, hSep.2.2.2.1, hFBianchi, hCBianchi, hSep.2.2.2.2.2.1, hSep.2.2.2.2.2.2⟩

/-! ### Hostile-Mimic Negative Theorems -/

/-- Mimic 1 (dropping `pythagorean_normal_rotation_terms`):
(a) an uncertified pair `(1/2, 1/2)` fails the Pythagorean identity and `SO(4)` orthogonality,
and (b) a flat-metric loop overridden by a disconnected curved connection violates `validPyth`
while mimicking curved `4 * p_+ ≠ 4`. -/
def hostileDisconnectedConnLoop : MetricSimplexArmLoop :=
  { flatMetricLoop with assignedOverride := some (inducedHolonomy curvedMetricLoop) }

theorem hostile_drop_pythagorean_normal_rotation :
    ((1 / 2 : Q) * (1 / 2 : Q) + (1 / 2 : Q) * (1 / 2 : Q) ≠ 1) ∧
    (matMul (matTrans (planeRotMat .plane23 (1 / 2) (1 / 2)))
            (planeRotMat .plane23 (1 / 2) (1 / 2)) ≠ matId 4) ∧
    (schurNormalEntry nonEuclideanSectorSqTable 0 0 * schurNormalEntry nonEuclideanSectorSqTable 1 1 -
     schurNormalEntry nonEuclideanSectorSqTable 0 1 * schurNormalEntry nonEuclideanSectorSqTable 0 1 ≤ 0) ∧
    (¬ hostileDisconnectedConnLoop.validPyth) ∧
    inducedPPlusNum4 hostileDisconnectedConnLoop ≠ 4 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro hEq
    have h22 := congrArg (fun M => M 2 2) hEq
    dsimp [matMul, matTrans, planeRotMat, mat4OfRows, matId] at h22
    rw [sumFin4_expand] at h22
    revert h22
    decide
  · intro hV
    have hNone : hostileDisconnectedConnLoop.assignedOverride = none := hV.2.2.2.2
    revert hNone
    decide
  · unfold inducedPPlusNum4
    have hRecomb : hostileDisconnectedConnLoop.recombPhase = .one := by decide
    have hHol : inducedHolonomy hostileDisconnectedConnLoop = inducedHolonomy curvedMetricLoop := rfl
    rw [hRecomb, hHol, curvedMetricLoop_m22]
    decide

/-- Mimic 2 (dropping `clock_phase_calibration_terms`):
a flat loop with `clockRate = 1` instead of `2` retains `inducedHolonomy = So4Q.id` yet shifts
`recombPhase` to `negOne` and collapses `inducedPPlusNum4` to `0 ≠ 4`. -/
def flatMisCalibratedClockLoop : MetricSimplexArmLoop :=
  { flatMetricLoop with clockRate := 1 }

theorem hostile_drop_clock_phase_calibration :
    flatMisCalibratedClockLoop.validPyth ∧
    inducedHolonomy flatMisCalibratedClockLoop = So4Q.id ∧
    flatMisCalibratedClockLoop.recombPhase = .negOne ∧
    inducedPPlusNum4 flatMisCalibratedClockLoop = 0 := by
  have hValid : flatMisCalibratedClockLoop.validPyth :=
    ⟨by decide, by decide, by decide, by decide, rfl⟩
  have hHol : inducedHolonomy flatMisCalibratedClockLoop = So4Q.id := by
    exact flatMetricLoop_holonomy
  have hPhase : flatMisCalibratedClockLoop.recombPhase = .negOne := by decide
  have hPPlus : inducedPPlusNum4 flatMisCalibratedClockLoop = 0 := by
    unfold inducedPPlusNum4
    have hid22 : So4Q.id.m 2 2 = 1 := rfl
    rw [hPhase, hHol, hid22]
    decide
  exact ⟨hValid, hHol, hPhase, hPPlus⟩

/-- Mimic 3 (dropping `hinge_orientation_gluing_terms`):
flipping star orientation collapses `starsConsistentB` and breaks `bianchiResidual = 0`,
while projecting `So4Q` holonomy to `det` collapses curved loops (`det = 1`) to flat (`det = 1`). -/
def curvedFlippedOrientLoop : MetricSimplexArmLoop :=
  { curvedMetricLoop with starOrientations := [1, -1] }

theorem hostile_drop_hinge_orientation_gluing :
    curvedFlippedOrientLoop.starsConsistentB = false ∧
    curvedFlippedOrientLoop.bianchiResidual ≠ 0 ∧
    (¬ curvedFlippedOrientLoop.validPyth) ∧
    det (inducedHolonomy flatMetricLoop).m = det (inducedHolonomy curvedMetricLoop).m := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hV
    have hS : curvedFlippedOrientLoop.starsConsistentB = true := hV.2.2.1
    revert hS
    decide
  · rw [(inducedHolonomy flatMetricLoop).det1, (inducedHolonomy curvedMetricLoop).det1]

#print axioms det_mat4
#print axioms concrete_sectors_schur_values
#print axioms ungluable_five_asymmetric_sectors_rejected
#print axioms flatFourSectorStar_holonomy
#print axioms flatThreeSectorStar_holonomy
#print axioms curvedFourSectorStar_holonomy
#print axioms curvedFiveSectorStar_holonomy
#print axioms star_holonomy_examples
#print axioms metric_induced_loop_sep_of
#print axioms metric_induced_loop_sep
#print axioms hostile_drop_pythagorean_normal_rotation
#print axioms hostile_drop_clock_phase_calibration
#print axioms hostile_drop_hinge_orientation_gluing
#print axioms So4Q.detector_invariance
#print axioms MetricSimplexArmLoop.legacy_regauge_escapes_validPyth
#print axioms CovariantMetricLoop.validPyth_regaugeCovariant
#print axioms CovariantMetricLoop.inducedPPlus_regaugeCovariant
#print axioms CovariantMetricLoop.ofBase_pPlus_eq

end WitnessedDifference.MetricInducedReggeHolonomy
