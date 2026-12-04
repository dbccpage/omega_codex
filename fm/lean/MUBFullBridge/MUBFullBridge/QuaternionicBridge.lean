import MUBFullBridge.RaysAndCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-!
# Symplectic coordinates and the physical trace

For a quaternion `q = a + b j`, the two ket columns are `(a, conj b)` and
`(-b, conj a)`. The bra acts by the conjugate transpose of these columns.
The trace functional sums six specified minors of their exterior product. Its
value on a unit quaternionic representative is exactly one.

The last theorem compares the trace lower estimate and cubic residual upper
estimate at the cell's actual coordinate bound. The matrix witness that yields
the two estimates must be verified for each cell.
-/

namespace MUBFullBridge.QuaternionicBridge

open scoped ComplexConjugate
noncomputable section

/-- The upper complex coordinate of the first symplectic column. -/
def symplecticTop : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.re, q.imI⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The lower complex coordinate of the first symplectic column. -/
def symplecticBottom : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.imJ, -q.imK⟩
  map_zero' := by apply Complex.ext <;> simp [Quaternion.imJ_zero, Quaternion.imK_zero]
  map_add' x y := by apply Complex.ext <;> simp [add_comm]

@[simp] private theorem top_re (q : Quaternion ℝ) : (symplecticTop q).re = q.re := rfl
@[simp] private theorem top_im (q : Quaternion ℝ) : (symplecticTop q).im = q.imI := rfl
@[simp] private theorem bottom_re (q : Quaternion ℝ) : (symplecticBottom q).re = q.imJ := rfl
@[simp] private theorem bottom_im (q : Quaternion ℝ) : (symplecticBottom q).im = -q.imK := rfl

private theorem top_bra_mul (p q : Quaternion ℝ) :
    symplecticTop (star p * q) =
      conj (symplecticTop p) * symplecticTop q +
      conj (symplecticBottom p) * symplecticBottom q := by
  apply Complex.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem bottom_bra_mul (p q : Quaternion ℝ) :
    symplecticBottom (star p * q) =
      -(symplecticBottom p) * symplecticTop q +
      symplecticTop p * symplecticBottom q := by
  apply Complex.ext <;>
    simp [Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The two complex row evaluations are the coordinates of the right inner product. -/
theorem symplectic_bra (b v : RayVector) :
    symplecticTop (innerH b v) =
      ∑ k, (conj (symplecticTop (b k)) * symplecticTop (v k) +
            conj (symplecticBottom (b k)) * symplecticBottom (v k)) ∧
    symplecticBottom (innerH b v) =
      ∑ k, (-(symplecticBottom (b k)) * symplecticTop (v k) +
             symplecticTop (b k) * symplecticBottom (v k)) := by
  simp only [innerH, map_sum, top_bra_mul, bottom_bra_mul, and_self]

/-- First and second complex columns, in the same block order as the four-row bra. -/
def ketOne (v : RayVector) : Fin 6 ⊕ Fin 6 → ℂ :=
  Sum.elim (fun i => symplecticTop (v i)) (fun i => symplecticBottom (v i))

def ketTwo (v : RayVector) : Fin 6 ⊕ Fin 6 → ℂ :=
  Sum.elim (fun i => -conj (symplecticBottom (v i))) (fun i => conj (symplecticTop (v i)))

/-- Exterior coordinates of the two columns of an actual quaternionic representative. -/
def rayMinor (v : RayVector) (i j : Fin 6 ⊕ Fin 6) : ℂ :=
  ketOne v i * ketTwo v j - ketOne v j * ketTwo v i

/-- Every quadruple of indices satisfies the quadratic Plücker relation. -/
theorem rayMinor_pluecker (v : RayVector) (i j k l : Fin 6 ⊕ Fin 6) :
    rayMinor v i j * rayMinor v k l - rayMinor v i k * rayMinor v j l +
      rayMinor v i l * rayMinor v j k = 0 := by
  unfold rayMinor
  ring

private theorem top_bottom_normSq (q : Quaternion ℝ) :
    Complex.normSq (symplecticTop q) + Complex.normSq (symplecticBottom q) =
      Quaternion.normSq q := by
  simp [Complex.normSq_apply, Quaternion.normSq_def']
  ring

/-- The trace of the exterior coordinates is the squared norm of the ray representative. -/
theorem physical_trace (v : RayVector) :
    (∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) = (rayNormSq v : ℂ) := by
  unfold rayNormSq
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  change symplecticTop (v k) * conj (symplecticTop (v k)) -
    symplecticBottom (v k) * (-conj (symplecticBottom (v k))) = _
  rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
      top_bottom_normSq]

theorem normalized_physical_trace (v : RayVector) (hv : Normalized v) :
    (∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) = 1 := by
  rw [physical_trace, show rayNormSq v = 1 from hv, Complex.ofReal_one]

/-- The first coordinate vector realizes the unit trace in the physical construction. -/
theorem coordinate_ray_trace :
    let v : RayVector := fun i => if i = 0 then 1 else 0
    Normalized v ∧ (∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) = 1 := by
  let v : RayVector := fun i => if i = 0 then 1 else 0
  have hv : Normalized v := by
    classical
    simp [Normalized, rayNormSq, v, apply_ite Quaternion.normSq]
  exact ⟨hv, normalized_physical_trace v hv⟩

/-- Homogeneous unbiasedness alone also accepts the zero vector. The unit
normalization supplied by a ray excludes this boundary case. -/
theorem zero_unbiased_and_not_normalized (b : RayVector) :
    Unbiased b 0 ∧ ¬ Normalized 0 := by
  simp [Unbiased, innerH, Normalized, rayNormSq]

/-- Ray norm is the determinant of its two-by-two symplectic overlap block. -/
theorem bra_overlap_determinant (b v : RayVector) :
    let a := symplecticTop (innerH b v)
    let c := symplecticBottom (innerH b v)
    a * conj a - (-conj c) * c = Complex.ofReal (Quaternion.normSq (innerH b v)) := by
  dsimp only
  rw [neg_mul, sub_neg_eq_add, Complex.mul_conj, mul_comm (conj _),
    Complex.mul_conj, ← Complex.ofReal_add, top_bottom_normSq]

/-- Homogeneous unbiasedness in the physical coordinates of the two evaluated bra rows. -/
theorem unbiased_iff_bra_row_norms (b v : RayVector) :
    Unbiased b v ↔
      Complex.normSq (∑ k, (conj (symplecticTop (b k)) * symplecticTop (v k) +
        conj (symplecticBottom (b k)) * symplecticBottom (v k))) +
      Complex.normSq (∑ k, (-(symplecticBottom (b k)) * symplecticTop (v k) +
        symplecticTop (b k) * symplecticBottom (v k))) =
      (1 / 6 : ℝ) * rayNormSq b * rayNormSq v := by
  change Quaternion.normSq (innerH b v) = _ ↔ _
  rw [← (symplectic_bra b v).1, ← (symplectic_bra b v).2, top_bottom_normSq]

private def columnDot (f g : Fin 6 ⊕ Fin 6 → ℂ) : ℂ :=
  ∑ i, conj (f i) * g i

private theorem column_dots (b v : RayVector) :
    columnDot (ketOne b) (ketOne v) = symplecticTop (innerH b v) ∧
    columnDot (ketOne b) (ketTwo v) = -conj (symplecticBottom (innerH b v)) ∧
    columnDot (ketTwo b) (ketOne v) = symplecticBottom (innerH b v) ∧
    columnDot (ketTwo b) (ketTwo v) = conj (symplecticTop (innerH b v)) := by
  obtain ⟨ha, hc⟩ := symplectic_bra b v
  rw [ha, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [columnDot, Fintype.sum_sum_type, ketOne, ketTwo,
    Finset.sum_add_distrib, mul_neg, neg_mul]
  all_goals abel

/-- The physical measurement is linear in the exterior coordinates. The ordered
double sum evaluates the two-by-two overlap determinant. Antisymmetry is already
in `rayMinor`, so each omitted lower-triangular entry has its opposite sign. -/
theorem measurement_on_ray_minors (b v : RayVector) :
    ∑ i, ∑ j, conj (ketOne b i) * conj (ketTwo b j) * rayMinor v i j =
      Complex.ofReal (Quaternion.normSq (innerH b v)) := by
  calc
    _ = columnDot (ketOne b) (ketOne v) * columnDot (ketTwo b) (ketTwo v) -
        columnDot (ketOne b) (ketTwo v) * columnDot (ketTwo b) (ketOne v) := by
      simp only [columnDot, Fintype.sum_mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold rayMinor
      ring
    _ = _ := by
      obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := column_dots b v
      rw [h₀₀, h₀₁, h₁₀, h₁₁]
      exact bra_overlap_determinant b v

/-- Doubled exterior norm of the physical ray. Every unordered pair contributes
twice in this ordered sum, and the diagonal coordinates vanish. -/
theorem rayMinor_normSq_sum (v : RayVector) :
    (∑ i, ∑ j, Complex.normSq (rayMinor v i j)) = 2 * rayNormSq v ^ 2 := by
  let f (i j : Fin 6 ⊕ Fin 6) : ℂ := conj (ketOne v i) * conj (ketTwo v j) * rayMinor v i j
  have hsum : (∑ i, ∑ j, f i j) = ((rayNormSq v ^ 2 : ℝ) : ℂ) := by
    simpa only [f, innerH_self, Quaternion.normSq_coe] using measurement_on_ray_minors v v
  have hterm (i j : Fin 6 ⊕ Fin 6) :
      (Complex.normSq (rayMinor v i j) : ℂ) = f i j + f j i := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [f, rayMinor, map_mul, map_sub]
    ring
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, hterm, Finset.sum_add_distrib, hswap, hsum, Complex.ofReal_mul]
  push_cast
  ring

/-- The nonzero normalization that bounds the corrected coordinates uses the
unit exterior norm of a physical representative. -/
theorem normalized_rayMinor_normSq_sum (v : RayVector) (hv : Normalized v) :
    (∑ i, ∑ j, Complex.normSq (rayMinor v i j)) = 2 := by
  rw [rayMinor_normSq_sum, show rayNormSq v = 1 from hv]
  norm_num

/-- A candidate unbiased to a physical measurement obeys its linear constraint
on the Plücker coordinates. This includes the standard basis rows of squared norm
one and the unscaled quaternionic basis rows of squared norm six. -/
theorem unbiased_measurement_row {b v : RayVector} (h : Unbiased b v) :
    6 * (∑ i, ∑ j, conj (ketOne b i) * conj (ketTwo b j) * rayMinor v i j) =
      (rayNormSq b : ℂ) * (∑ k : Fin 6, rayMinor v (.inl k) (.inr k)) := by
  rw [measurement_on_ray_minors, physical_trace]
  have hreal : (6 : ℝ) * Quaternion.normSq (innerH b v) = rayNormSq b * rayNormSq v := by
    change Quaternion.normSq (innerH b v) = _ at h
    rw [h]
    ring
  exact_mod_cast hreal

/-- Correction of an approximate kernel basis using a measured approximate right
inverse. For the task of recovering vectors in the exact kernel, compare vectors
at identical input coordinates; the cost is their distance in the ambient norm.

Use this lemma first with the bra and its proposed right inverse and then with
the selected measurement rows and their proposed right inverse. The two measured
residuals are the inputs in each application. -/
theorem correct_kernel_from_residuals
    {U E F : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →ₗ[ℂ] F) (P : F →ₗ[ℂ] E) (W : U →ₗ[ℂ] E)
    {η ρ p : ℝ} (hη : η < 1) (hp : 0 ≤ p)
    (hAP : ∀ y, ‖A (P y) - y‖ ≤ η * ‖y‖)
    (hAW : ∀ u, ‖A (W u)‖ ≤ ρ * ‖u‖)
    (hP : ∀ y, ‖P y‖ ≤ p * ‖y‖) :
    ∃ T : U →ₗ[ℂ] E, (∀ u, A (T u) = 0) ∧
      ∀ u, ‖T u - W u‖ ≤ (p * ρ / (1 - η)) * ‖u‖ := by
  let B := A.comp P
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hmin (y : F) : (1 - η) * ‖y‖ ≤ ‖B y‖ := by
    have h := norm_sub_norm_le y (A (P y))
    rw [norm_sub_rev] at h
    change (1 - η) * ‖y‖ ≤ ‖A (P y)‖
    linarith only [h, hAP y]
  have hinj : Function.Injective B := by
    intro y z he
    by_contra hne
    have hzero : B (y - z) = 0 := by rw [map_sub, he, sub_self]
    have h := hmin (y - z)
    rw [hzero, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hpos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let e := LinearEquiv.ofBijective B ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let Y := e.symm.toLinearMap.comp (A.comp W)
  have hy (u : U) : B (Y u) = A (W u) := e.apply_symm_apply (A (W u))
  refine ⟨W - P.comp Y, ?_, ?_⟩
  · intro u
    change A (W u - P (Y u)) = 0
    rw [map_sub, show A (P (Y u)) = A (W u) from hy u, sub_self]
  · intro u
    have h := hmin (Y u)
    rw [hy] at h
    have hY : ‖Y u‖ ≤ ρ * ‖u‖ / (1 - η) := by
      apply (le_div_iff₀ hpos).2
      calc
        ‖Y u‖ * (1 - η) = (1 - η) * ‖Y u‖ := mul_comm _ _
        _ ≤ ‖A (W u)‖ := h
        _ ≤ ρ * ‖u‖ := hAW u
    change ‖W u - P (Y u) - W u‖ ≤ _
    calc
      _ = ‖P (Y u)‖ := by rw [show W u - P (Y u) - W u = -P (Y u) by abel, norm_neg]
      _ ≤ p * ‖Y u‖ := hP (Y u)
      _ ≤ p * (ρ * ‖u‖ / (1 - η)) := mul_le_mul_of_nonneg_left hY hp
      _ = _ := by ring

/-- A norm lower bound survives a measured error in a linear map. The task is
bounding the output norm over all inputs with the given input norm, using the
ambient output distance as the perturbation cost. -/
theorem lower_bound_after_kernel_correction
    {U E : Type*} [NormedAddCommGroup U] [NormedAddCommGroup E]
    (W T : U → E) {s e : ℝ}
    (hW : ∀ u, s * ‖u‖ ≤ ‖W u‖) (hT : ∀ u, ‖T u - W u‖ ≤ e * ‖u‖) (u : U) :
    (s - e) * ‖u‖ ≤ ‖T u‖ := by
  have h := norm_sub_norm_le (W u) (T u)
  rw [norm_sub_rev] at h
  linarith only [h, hW u, hT u]

/-- Comparison for the compact cells. The cost is the cubed trace magnitude,
scaled by eight times the cubed lower estimate at the largest allowed coordinate norm. -/
theorem compact_physical_trace_contradiction
    {z Z d R t : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hpos : 0 < 1 - d * Z)
    (hlower : 1 - d * z ≤ t) (hupper : t ^ 3 ≤ R * z ^ 3)
    (hcompact : Z ^ 3 * R < (1 - d * Z) ^ 3) : False := by
  have hlow : 1 - d * Z ≤ t := le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hzZ hd) 1) hlower
  have hlowCubed := pow_le_pow_left₀ hpos.le hlow 3
  have hhighCubed := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzZ 3) hR
  linarith only [hlowCubed, hupper, hhighCubed, hcompact]

/-- Physical pointwise form of the compact trace obstruction. Here `z` is the
coordinate of a normalized quaternionic ray in the corrected kernel, `T` is
the rounded trace row, `q` is the rounded quadrics vector at `z`, and `L` is
the bilinear multiplier evaluated first on `z` and then on `q`. The comparison
uses the residual of the actual cubic identity and the operator norm of `L`.
It leaves the construction and estimates of these witnesses explicit. -/
theorem compact_ray_trace_exclusion
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (v : RayVector) (hv : Normalized v) (z : E) (q : P)
    (T : E →L[ℂ] ℂ) (L : E →L[ℂ] (P →L[ℂ] ℂ))
    {Z dT dQ normL rem : ℝ} (hdT : 0 ≤ dT) (hdQ : 0 ≤ dQ) (hrem : 0 ≤ rem)
    (hz : ‖z‖ ≤ Z) (hL : ‖L‖ ≤ normL)
    (htrace : ‖(∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) - T z‖ ≤ dT * ‖z‖)
    (hquad : ‖q‖ ≤ dQ * ‖z‖ ^ 2)
    (hresidual : ‖(T z) ^ 3 - L z q‖ ≤ rem * ‖z‖ ^ 3)
    (hpos : 0 < 1 - dT * Z)
    (hcompact : Z ^ 3 * (rem + normL * dQ) < (1 - dT * Z) ^ 3) : False := by
  rw [normalized_physical_trace v hv] at htrace
  have hlower : 1 - dT * ‖z‖ ≤ ‖T z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (T z)
    rw [norm_one] at h
    linarith only [h, htrace]
  have hnL : 0 ≤ normL := (norm_nonneg L).trans hL
  have hmul : ‖L z q‖ ≤ normL * ‖z‖ * (dQ * ‖z‖ ^ 2) :=
    ((L z).le_opNorm q).trans <| mul_le_mul
      ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg z)))
      hquad (norm_nonneg q) (mul_nonneg hnL (norm_nonneg z))
  have hub : ‖T z‖ ^ 3 ≤ (rem + normL * dQ) * ‖z‖ ^ 3 := by
    calc
      ‖T z‖ ^ 3 = ‖(T z) ^ 3‖ := (norm_pow _ _).symm
      _ ≤ ‖(T z) ^ 3 - L z q‖ + ‖L z q‖ := norm_le_norm_sub_add _ _
      _ ≤ rem * ‖z‖ ^ 3 + normL * ‖z‖ * (dQ * ‖z‖ ^ 2) :=
        add_le_add hresidual hmul
      _ = _ := by ring
  exact compact_physical_trace_contradiction (norm_nonneg z) hz hdT
    (add_nonneg hrem (mul_nonneg hnL hdQ)) hpos hlower hub hcompact

/-- The first East cell for component `(0,+1)` uses the normalized cubic check.
Its stored coarser estimate using a coordinate norm of two exceeds the physical threshold. -/
theorem first_east_compact_comparison :
    (1 / 8 : ℚ) <
      3139973981257848317963087103 / 1250000000000000000000000000 ∧
    (4114436570089 / 100000000000000 : ℚ) < 1 / 8 := by
  norm_num

#print axioms symplectic_bra
#print axioms rayMinor_pluecker
#print axioms physical_trace
#print axioms normalized_physical_trace
#print axioms coordinate_ray_trace
#print axioms zero_unbiased_and_not_normalized
#print axioms bra_overlap_determinant
#print axioms unbiased_iff_bra_row_norms
#print axioms measurement_on_ray_minors
#print axioms rayMinor_normSq_sum
#print axioms normalized_rayMinor_normSq_sum
#print axioms unbiased_measurement_row
#print axioms correct_kernel_from_residuals
#print axioms lower_bound_after_kernel_correction
#print axioms compact_physical_trace_contradiction
#print axioms compact_ray_trace_exclusion
#print axioms first_east_compact_comparison

end
end MUBFullBridge.QuaternionicBridge
