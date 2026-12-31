import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MonomialSummable
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.LatticeSumIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

def Phi (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (p w : J → ℂ) (z : ℂ) : ℂ :=
  mo d (star p + z • star w) * cexp (-((r : ℂ) * ((p + z • w) ⬝ᵥ (Matrix.of H *ᵥ (star p + z • star w)))))

lemma Phi_diff (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (p w : J → ℂ) : Differentiable ℂ (Phi d H r p w) := by
  unfold Phi mo
  simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  fun_prop

lemma Phi_real (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (p w : J → ℂ) (s : ℝ) :
    Phi d H r p w (s : ℂ) = ga d H r (p + s • w) := by
  rw [Phi, ga, herm_rsmul]
  have e1 : star (p + s • w) = star p + (s : ℂ) • star w := by
    rw [star_add, star_smul, star_trivial s, Complex.coe_smul]
  have e2 : p + s • w = p + (s : ℂ) • w := by rw [Complex.coe_smul]
  unfold ArtinSoluble.Z.K.herm
  rw [e1, ← e2]

lemma Phi_shift (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (p w : J → ℂ) (z : ℂ) (s : ℝ) :
    Phi d H r p w (z + s) = Phi d H r (p + s • w) w z := by
  have e1 : star p + (z + s) • star w = star (p + s • w) + z • star w := by
    rw [star_add, star_smul, star_trivial s, ← Complex.coe_smul, add_smul]; abel
  have e2 : p + (z + s) • w = (p + s • w) + z • w := by
    rw [← Complex.coe_smul, add_smul]; abel
  rw [Phi, Phi, e1, e2]

lemma Phi_scale (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (hr : 0 < r) (p w : J → ℂ) (z : ℂ) :
    Phi d H r p w z = ((Real.sqrt r : ℂ) ^ (∑ j ∈ d.support, d j))⁻¹ *
      Phi d H 1 (Real.sqrt r • p) w ((Real.sqrt r : ℂ) * z) := by
  set s : ℝ := Real.sqrt r
  have s0 : (s : ℂ) ≠ 0 := by simp [s, Real.sqrt_ne_zero'.2 hr]
  have ss : (s : ℂ) * s = r := by rw [← ofReal_mul, Real.mul_self_sqrt hr.le]
  have e1 : star (s • p) + ((s : ℂ) * z) • star w = (s : ℂ) • (star p + z • star w) := by
    rw [star_smul, star_trivial s, ← Complex.coe_smul, smul_add, smul_smul]
  have e2 : s • p + ((s : ℂ) * z) • w = (s : ℂ) • (p + z • w) := by
    rw [← Complex.coe_smul, smul_add, smul_smul]
  rw [Phi, Phi, e1, e2, monomial_eval_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have : ((1 : ℝ) : ℂ) * ((s : ℂ) * ((s : ℂ) * ((p + z • w) ⬝ᵥ (Matrix.of H *ᵥ (star p + z • star w))))) =
      (r : ℂ) * ((p + z • w) ⬝ᵥ (Matrix.of H *ᵥ (star p + z • star w))) := by
    rw [ofReal_one, one_mul, ← mul_assoc, ss]
  rw [this]
  field_simp

lemma dot_le (H : J → J → ℂ) (u v : J → ℂ) :
    ‖u ⬝ᵥ (Matrix.of H *ᵥ v)‖ ≤ (Fintype.card J : ℝ) ^ 2 * ‖H‖ * ‖u‖ * ‖v‖ := by
  simp only [dotProduct, mulVec, Matrix.of_apply]
  calc _ ≤ ∑ i, ‖u i * ∑ j, H i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : J, ‖u‖ * ((Fintype.card J : ℝ) * (‖H‖ * ‖v‖)) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        refine mul_le_mul (norm_le_pi_norm u i) ?_ (norm_nonneg _) (norm_nonneg _)
        calc _ ≤ ∑ j, ‖H i j * v j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : J, ‖H‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul ((norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)) (norm_le_pi_norm v j)
                (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp
    _ = _ := by simp; ring

lemma poly_gauss (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (m : ℕ) :
    (1 + t) ^ (2 * m) * Real.exp (-(a * t ^ 2)) ≤ Real.exp a * m ! * (2 / a) ^ m := by
  set s := (1 + t) ^ 2
  have e := Real.pow_div_factorial_le_exp (a * s / 2) (by positivity) m
  have h1 : Real.exp (-(a * t ^ 2)) ≤ Real.exp a * Real.exp (-(a * s / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [s]
    nlinarith [mul_nonneg ha.le (sq_nonneg (t - 1))]
  have hf : (m ! : ℝ) ≠ 0 := by positivity
  have q0 : (2 / a) ^ m * m ! * ((a * s / 2) ^ m / m !) = ((2 / a) * (a * s / 2)) ^ m := by
    rw [mul_pow]; field_simp
  have q1 : (2 / a) * (a * s / 2) = s := by field_simp
  have q : s ^ m = (2 / a) ^ m * m ! * ((a * s / 2) ^ m / m !) := by rw [q0, q1]
  have h2 : s ^ m ≤ (2 / a) ^ m * m ! * Real.exp (a * s / 2) := by
    rw [q]; exact mul_le_mul_of_nonneg_left e (by positivity)
  have h3 : Real.exp (a * s / 2) * Real.exp (-(a * s / 2)) = 1 := by rw [← Real.exp_add]; simp
  calc (1 + t) ^ (2 * m) * Real.exp (-(a * t ^ 2)) = s ^ m * Real.exp (-(a * t ^ 2)) := by rw [pow_mul]
    _ ≤ ((2 / a) ^ m * m ! * Real.exp (a * s / 2)) * (Real.exp a * Real.exp (-(a * s / 2))) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = Real.exp a * m ! * (2 / a) ^ m * (Real.exp (a * s / 2) * Real.exp (-(a * s / 2))) := by ring
    _ = _ := by rw [h3, mul_one]

end ArtinGaloisProofs.ThetaPoissonAsymptotics
