import MUBFullBridge.RaysAndCharts
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The two equal-sign constraint rays and their complex bra rows, in the coordinates of
`build_v_eq_iu_bra_box24` in `circles_compact_cover.rs`. The column type separates the
first six complex coordinates from the last six. A row index selects a ray and then a
symplectic row. All entries are exact before rounding to the Rust fixed-point grid.
-/

namespace MUBFullBridge.QuaternionicBridge

noncomputable section

open ComplexConjugate

/-- The phase common to both complex coordinates of a ray: one for the first ray
and `i` for the second ray on the locus `v = iu`. -/
def rayPhase (second : Bool) : ℂ := if second then Complex.I else 1

/-- The phase on the third even/odd pair is `-ω² conj u` for family zero
and `-conj u` for family one. -/
def thirdPhaseCoefficient (familyOne : Bool) : ℂ :=
  if familyOne then 1 else ⟨-1 / 2, -Real.sqrt 3 / 2⟩

private def thirdPhase (familyOne : Bool) (u : ℂ) : ℂ :=
  -thirdPhaseCoefficient familyOne * conj u

private def halfAxis : ℂ := ⟨0, Real.sqrt 2 / 2⟩

private def signedAxis (negative : Bool) : ℂ := if negative then -halfAxis else halfAxis

private def plusAxis (familyOne : Bool) : ℂ := rayPhase familyOne * halfAxis

private def minusAxis (familyOne : Bool) : ℂ := conj (rayPhase familyOne) * halfAxis

private def coordsA (c p a : ℂ) (u v : ℂ) : Fin 6 → ℂ :=
  ![0, c, u * a, -(u * p), v * a, v * p]

private def coordsB (c q a : ℂ) (u v : ℂ) : Fin 6 → ℂ :=
  ![c, 0, u * q, -(u * a), -(v * q), -(v * a)]

/-- `qa` in the Rust bra constructor, ordered by even/odd coordinates. -/
def equalSignA (familyOne negative second : Bool) (u : ℂ) (k : Fin 6) : ℂ :=
  rayPhase second * coordsA (rayPhase familyOne) (plusAxis familyOne) (signedAxis negative)
    u (thirdPhase familyOne u) k

/-- `qb` in the Rust bra constructor, with the same ordering as `qa`. -/
def equalSignB (familyOne negative second : Bool) (u : ℂ) (k : Fin 6) : ℂ :=
  rayPhase second * coordsB (conj (rayPhase familyOne)) (minusAxis familyOne)
    (signedAxis negative) u (thirdPhase familyOne u) k

/-- The unscaled right-quaternionic ray with entries `qa + qb j`. -/
def equalSignRay (familyOne negative second : Bool) (u : ℂ) : RayVector := fun k =>
  let a := equalSignA familyOne negative second u k
  let b := equalSignB familyOne negative second u k
  ⟨a.re, a.im, b.re, b.im⟩

/-- The two symplectic rows of a quaternionic bra. -/
private def packBra (a b : Fin 6 → ℂ) : Bool → (Fin 6 ⊕ Fin 6) → ℂ
  | false, .inl k => conj (a k)
  | false, .inr k => b k
  | true, .inl k => -conj (b k)
  | true, .inr k => a k

/-- The exact four-by-twelve matrix for the selected equal-sign component. -/
def equalSignBra (familyOne negative : Bool) (u : ℂ) (r : Bool × Bool) :
    (Fin 6 ⊕ Fin 6) → ℂ :=
  packBra (equalSignA familyOne negative r.1 u) (equalSignB familyOne negative r.1 u) r.2

/-- Symplectic bra rows of any quaternionic six-vector, in complex coordinates. -/
def quaternionBraRows (q : RayVector) : Bool → (Fin 6 ⊕ Fin 6) → ℂ :=
  packBra (fun k => ⟨(q k).re, (q k).imI⟩) (fun k => ⟨(q k).imJ, (q k).imK⟩)

/-- Both measured rows come from the constructed quaternionic ray. -/
theorem equalSignBra_from_ray (l n m j : Bool) (u : ℂ) (k : Fin 6 ⊕ Fin 6) :
    equalSignBra l n u (m,j) k = quaternionBraRows (equalSignRay l n m u) j k := rfl

private theorem phase_unit (b : Bool) : Complex.normSq (rayPhase b) = 1 := by
  cases b <;> simp [rayPhase]

private theorem third_unit (b : Bool) : Complex.normSq (thirdPhaseCoefficient b) = 1 := by
  cases b
  · change (-1 / 2 : ℝ) * (-1 / 2) + (-Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2) = 1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [thirdPhaseCoefficient]

private theorem axis_sq : Complex.normSq halfAxis = 1 / 2 := by
  rw [halfAxis, Complex.normSq_mk]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem signed_sq (b : Bool) : Complex.normSq (signedAxis b) = 1 / 2 := by
  cases b <;> simp [signedAxis, axis_sq]

private theorem plus_sq (b : Bool) : Complex.normSq (plusAxis b) = 1 / 2 := by
  simp [plusAxis, phase_unit, axis_sq]

private theorem minus_sq (b : Bool) : Complex.normSq (minusAxis b) = 1 / 2 := by
  simp [minusAxis, phase_unit, axis_sq]

private theorem third_sq (l : Bool) (u : ℂ) :
    Complex.normSq (thirdPhase l u) = Complex.normSq u := by
  simp [thirdPhase, third_unit]

private theorem equalSignRay_coord_sq (l n m : Bool) (u : ℂ) (k : Fin 6) :
    Quaternion.normSq (equalSignRay l n m u k) =
      Complex.normSq (equalSignA l n m u k) + Complex.normSq (equalSignB l n m u k) := by
  rw [Quaternion.normSq_def', Complex.normSq_apply, Complex.normSq_apply]
  dsimp only [equalSignRay]
  ring

/-- The six quaternion entries have total squared norm six at every unit phase,
for both members of each of the four equal-sign components. -/
theorem equalSignRay_normSq (l n m : Bool) (u : ℂ) (hu : ‖u‖ = 1) :
    rayNormSq (equalSignRay l n m u) = 6 := by
  have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  simp only [rayNormSq, equalSignRay_coord_sq]
  simp [Fin.sum_univ_succ, equalSignA, equalSignB, coordsA, coordsB, phase_unit, signed_sq,
    plus_sq, minus_sq, third_sq, h]
  norm_num

private theorem sub_third (l : Bool) (u v : ℂ) :
    thirdPhase l u - thirdPhase l v = thirdPhase l (u - v) := by
  simp only [thirdPhase, map_sub, mul_sub]

private theorem sub_coordsA (c p a x y z w : ℂ) (k : Fin 6) :
    coordsA c p a x y k - coordsA c p a z w k = coordsA 0 p a (x-z) (y-w) k := by
  fin_cases k <;> simp [coordsA] <;> ring

private theorem sub_coordsB (c p a x y z w : ℂ) (k : Fin 6) :
    coordsB c p a x y k - coordsB c p a z w k = coordsB 0 p a (x-z) (y-w) k := by
  fin_cases k <;> simp [coordsB] <;> ring

private def diffA (l n : Bool) (e : ℂ) : Fin 6 → ℂ :=
  coordsA 0 (plusAxis l) (signedAxis n) e (thirdPhase l e)

private def diffB (l n : Bool) (e : ℂ) : Fin 6 → ℂ :=
  coordsB 0 (minusAxis l) (signedAxis n) e (thirdPhase l e)

private theorem sub_a (l n m : Bool) (u v : ℂ) (k : Fin 6) :
    equalSignA l n m u k - equalSignA l n m v k = rayPhase m * diffA l n (u-v) k := by
  simp only [equalSignA, diffA, ← mul_sub, sub_coordsA, sub_third]

private theorem sub_b (l n m : Bool) (u v : ℂ) (k : Fin 6) :
    equalSignB l n m u k - equalSignB l n m v k = rayPhase m * diffB l n (u-v) k := by
  simp only [equalSignB, diffB, ← mul_sub, sub_coordsB, sub_third]

private theorem sub_bra (l n m j : Bool) (u v : ℂ) (k : Fin 6 ⊕ Fin 6) :
    equalSignBra l n u (m,j) k - equalSignBra l n v (m,j) k =
      packBra (fun i => rayPhase m * diffA l n (u-v) i)
        (fun i => rayPhase m * diffB l n (u-v) i) j k := by
  cases j <;> cases k with
  | inl i =>
    first
    | simpa only [equalSignBra, packBra, map_sub] using
        congrArg (fun z : ℂ => conj z) (sub_a l n m u v i)
    | simpa only [equalSignBra, packBra, map_sub, neg_sub, neg_sub_neg] using
        congrArg (fun z : ℂ => -conj z) (sub_b l n m u v i)
  | inr i => first | exact sub_b l n m u v i | exact sub_a l n m u v i

private theorem norm_diffA (l n : Bool) (e : ℂ) :
    ∑ k, Complex.normSq (diffA l n e k) = 2 * Complex.normSq e := by
  simp [Fin.sum_univ_succ, diffA, coordsA, plus_sq, signed_sq, third_sq]
  ring

private theorem norm_diffB (l n : Bool) (e : ℂ) :
    ∑ k, Complex.normSq (diffB l n e k) = 2 * Complex.normSq e := by
  simp [Fin.sum_univ_succ, diffB, coordsB, minus_sq, signed_sq, third_sq]
  ring

private theorem diff_cross (l n : Bool) (e : ℂ) :
    ∑ k, conj (diffA l n e k) * diffB l n e k = 0 := by
  calc
    _ = (conj e * e - conj (thirdPhase l e) * thirdPhase l e) *
          (conj (signedAxis n) * minusAxis l + conj (plusAxis l) * signedAxis n) := by
      simp [Fin.sum_univ_succ, diffA, diffB, coordsA, coordsB]
      ring
    _ = 0 := by simp only [← Complex.normSq_eq_conj_mul_self, third_sq, sub_self, zero_mul]

private theorem diff_cross_rev (l n : Bool) (e : ℂ) :
    ∑ k, conj (diffB l n e k) * diffA l n e k = 0 := by
  simpa [mul_comm] using congrArg (fun z : ℂ => conj z) (diff_cross l n e)

private theorem self_dot (x : Fin 6 → ℂ) :
    ∑ k, conj (x k) * x k = ((∑ k, Complex.normSq (x k) : ℝ) : ℂ) := by
  simp [Complex.normSq_eq_conj_mul_self]

private def leftHalf (l n j : Bool) (e : ℂ) (k : Fin 6) : ℂ :=
  if j then -diffB l n e k else diffA l n e k

private def rightHalf (l n j : Bool) (e : ℂ) (k : Fin 6) : ℂ :=
  if j then diffA l n e k else diffB l n e k

private theorem left_inner (l n j j' : Bool) (e : ℂ) :
    ∑ k, conj (leftHalf l n j e k) * leftHalf l n j' e k =
      if j = j' then (2 * (Complex.normSq e : ℂ)) else 0 := by
  cases j <;> cases j' <;>
    simp [leftHalf, self_dot, norm_diffA, norm_diffB, diff_cross, diff_cross_rev]

private theorem right_inner (l n j j' : Bool) (e : ℂ) :
    ∑ k, rightHalf l n j e k * conj (rightHalf l n j' e k) =
      if j = j' then (2 * (Complex.normSq e : ℂ)) else 0 := by
  rw [show (∑ k, rightHalf l n j e k * conj (rightHalf l n j' e k)) =
      ∑ k, conj (rightHalf l n j' e k) * rightHalf l n j e k from
    Finset.sum_congr rfl fun k _ => mul_comm _ _]
  cases j <;> cases j' <;>
    simp [rightHalf, self_dot, norm_diffA, norm_diffB, diff_cross, diff_cross_rev]

/-- The row Gram matrix of the exact perturbation is the scalar matrix
`4 |u-v|² I₄`. In particular the off-diagonal cancellations use both varying
coordinate pairs. Each side can be evaluated even when the two phases coincide. -/
theorem equalSignBra_delta_gram (l n : Bool) (u v : ℂ) (r s : Bool × Bool) :
    (∑ k, (equalSignBra l n u r k - equalSignBra l n v r k) *
      conj (equalSignBra l n u s k - equalSignBra l n v s k)) =
        if r = s then 4 * (Complex.normSq (u-v) : ℂ) else 0 := by
  obtain ⟨m,j⟩ := r
  obtain ⟨m',j'⟩ := s
  calc
    _ = (conj (rayPhase m) * rayPhase m') *
           (∑ k, conj (leftHalf l n j (u-v) k) * leftHalf l n j' (u-v) k) +
        (rayPhase m * conj (rayPhase m')) *
           (∑ k, rightHalf l n j (u-v) k * conj (rightHalf l n j' (u-v) k)) := by
      simp_rw [sub_bra]
      rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
      apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro k _
      all_goals cases j <;> cases j' <;> simp [packBra, leftHalf, rightHalf] <;> ring
    _ = _ := by
      rw [left_inner, right_inner]
      cases m <;> cases m' <;> cases j <;> cases j' <;>
        simp [rayPhase, Complex.I_mul_I] <;> ring

/-- The exact measurement bra as a matrix acting on complex Euclidean twelve-space. -/
def equalSignBraMatrix (l n : Bool) (u : ℂ) : Matrix (Bool × Bool) (Fin 6 ⊕ Fin 6) ℂ :=
  equalSignBra l n u

open scoped Matrix Matrix.Norms.L2Operator

/-- Squared Euclidean operator norm used in the kernel perturbation estimate. -/
theorem equalSignBra_delta_op_sq (l n : Bool) (u v : ℂ) :
    ‖equalSignBraMatrix l n u - equalSignBraMatrix l n v‖ ^ 2 =
      4 * Complex.normSq (u-v) := by
  let A := equalSignBraMatrix l n u - equalSignBraMatrix l n v
  have hAA : A * Aᴴ = Matrix.diagonal (fun _ : Bool × Bool => 4 * (Complex.normSq (u-v) : ℂ)) := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Complex.star_def]
    exact equalSignBra_delta_gram l n u v i j
  calc
    ‖A‖ ^ 2 = ‖Aᴴ‖ * ‖Aᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose, pow_two]
    _ = ‖Aᴴᴴ * Aᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ).symm
    _ = _ := by
      rw [Matrix.conjTranspose_conjTranspose, hAA, Matrix.l2_opNorm_diagonal, pi_norm_const]
      norm_num [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- Operator perturbation about any real chart midpoint, with both endpoints allowed. -/
theorem equalSignBra_chart_op_sq_le (l n : Bool) (c : CayleyChart) (t s : ℝ) :
    ‖equalSignBraMatrix l n (cayley c t) - equalSignBraMatrix l n (cayley c s)‖ ^ 2 ≤
      16 * (t-s)^2 := by
  rw [equalSignBra_delta_op_sq, Complex.normSq_eq_norm_sq]
  linarith [cayley_chord_sq_le c t s]

/-- Each complex row of the changing bra has squared Euclidean norm `4 |u-v|²`. -/
theorem equalSignBra_delta_row_sq (l n : Bool) (u v : ℂ) (r : Bool × Bool) :
    ∑ k, Complex.normSq (equalSignBra l n u r k - equalSignBra l n v r k) =
      4 * Complex.normSq (u-v) := by
  obtain ⟨m,j⟩ := r
  simp_rw [sub_bra]
  cases j <;>
    simp [Fintype.sum_sum_type, packBra, phase_unit, norm_diffA, norm_diffB] <;> ring

/-- Exact Frobenius cost of perturbing all four complex measurement rows between any
two phases on the same component. The sum includes all 48 squared moduli. -/
theorem equalSignBra_delta_frob_sq (l n : Bool) (u v : ℂ) :
    (∑ r : Bool × Bool, ∑ k, Complex.normSq (equalSignBra l n u r k - equalSignBra l n v r k)) =
      16 * Complex.normSq (u-v) := by
  simp_rw [equalSignBra_delta_row_sq]
  norm_num [Fintype.card_prod, nsmul_eq_mul]
  ring

/-- Uniform squared Frobenius cost in the real coordinate of either Cayley chart. -/
theorem equalSignBra_chart_frob_sq_le (l n : Bool) (c : CayleyChart) (t s : ℝ) :
    (∑ r : Bool × Bool, ∑ k,
      Complex.normSq (equalSignBra l n (cayley c t) r k - equalSignBra l n (cayley c s) r k)) ≤
        64 * (t-s)^2 := by
  rw [equalSignBra_delta_frob_sq, Complex.normSq_eq_norm_sq]
  linarith [cayley_chord_sq_le c t s]

/-- Antipodal real phases give a nonzero perturbation. -/
theorem equalSignBra_antipodes :
    (∑ r : Bool × Bool, ∑ k, Complex.normSq
      (equalSignBra false false 1 r k - equalSignBra false false (-1) r k)) = 64 := by
  rw [equalSignBra_delta_frob_sq]
  norm_num [Complex.normSq_apply]

#print axioms equalSignBra_from_ray
#print axioms equalSignRay_normSq
#print axioms equalSignBra_delta_gram
#print axioms equalSignBra_delta_op_sq
#print axioms equalSignBra_chart_op_sq_le
#print axioms equalSignBra_delta_row_sq
#print axioms equalSignBra_delta_frob_sq
#print axioms equalSignBra_chart_frob_sq_le
#print axioms equalSignBra_antipodes

end

end MUBFullBridge.QuaternionicBridge
