import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Product
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Means

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Theta
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem theta_ne_zero {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) : theta (p := p) τ ≠ 0 := fun h =>
  (meanSquare_pos hτ).ne <| Complex.ofReal_injective <| by
    simpa [h, ballCoeff, ballMean] using
      tendsto_ballCoeff_apply (hasSum_norm_theta_sq (p := p) hτ 1) Int.cast_injective.comp_left 0

namespace Theta
variable {τ : Matrix n n ℂ} {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ}

theorem exists_realTheta_ne_zero (hτ : τ ∈ upperHalfSpace n) : ∃ y, realTheta τ y ≠ 0 := by
  by_contra! h
  exact theta_ne_zero (p := 2) hτ <| funext <| eq_of_eq_on_awayInt (continuous_theta τ) continuous_const
    fun r hr => (theta_eq_realTheta τ hr).trans (h _)

theorem intCast_comp_mulVec {ι R : Type*} [Fintype ι] [CommRing R] (γ : Matrix ι ι ℤ) (m : ι → ℤ) :
    (Int.cast ∘ (γ *ᵥ m) : ι → R) = γ.map Int.cast *ᵥ (Int.cast ∘ m) :=
  comp_mulVec (Int.castRingHom R) γ m

theorem meanSquare_moebius (hγ : γ ∈ symplecticGroup n ℤ) (hτ : τ ∈ upperHalfSpace n) :
    meanSquare (moebius γ τ) = ‖(denom γ τ).det‖ * meanSquare τ := by
  have := ((isUnit_iff_isUnit_det _).1 (moebius_spec hγ hτ).1).ne_zero
  rw [meanSquare, meanSquare, det_smul, det_smul, ← det_im_moebius hγ hτ, mul_left_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_inv, mul_inv_cancel_left₀ (by simpa)]

theorem realTheta_moebius_mul_conj (hγ : IsSimilitude 1 γ) (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℝ) :
    realTheta (moebius γ τ) (γ.map (↑) *ᵥ y) * conj (realTheta (moebius γ τ) (γ.map (↑) *ᵥ z)) =
      ‖(denom γ τ).det‖ * (realTheta τ y * conj (realTheta τ z)) := by
  have hs := mem_symplecticGroup hγ
  let φ := Equiv.ofBijective γ.mulVec
    ⟨mulVec_injective_of_isUnit hγ.isUnit, mulVec_surjective_iff_isUnit.2 hγ.isUnit⟩
  refine (φ.hasSum_iff.2 (hasSum_realTheta_mul_conj (moebius_mem hs hτ) _ _)).unique
    (((hasSum_realTheta_mul_conj hτ y z).mul_left _).congr_fun fun m => ?_)
  obtain ⟨k, hk⟩ := hγ.2 m
  have hk : splitForm (Int.cast ∘ (γ *ᵥ m)) = splitForm (Int.cast ∘ m) + (2 * k : ℝ) := by
    simpa [splitForm, sub_eq_iff_eq_add'] using congrArg (Int.cast : ℤ → ℝ) hk
  rw [Function.comp_apply, show φ m = γ *ᵥ m from rfl, hk]
  simp only [intCast_comp_mulVec, ← mulVec_add, ← mulVec_sub, (isSimilitude_intCast hγ).1, weight,
    lengthSq_moebius hs hτ, meanSquare_moebius hs hτ, Complex.ofReal_mul, mul_assoc]
  congr 3
  exact e_congr k (by push_cast; ring)

end Theta

variable (p n) in
theorem transformation : Transformation p n := by
  intro γ hγ τ hτ
  have hs := mem_symplecticGroup hγ
  have hD := ((isUnit_iff_isUnit_det _).1 (moebius_spec hs hτ).1).ne_zero
  have H := realTheta_moebius_mul_conj hγ hτ
  obtain ⟨z, hz⟩ := exists_realTheta_ne_zero hτ
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ y, realTheta (moebius γ τ) (γ.map (↑) *ᵥ y) = κ * realTheta τ y := by
    have := right_ne_zero_of_mul ((H z z).trans_ne (by simp [hz, hD]))
    exact ⟨‖(denom γ τ).det‖ * conj (realTheta τ z) / conj (realTheta (moebius γ τ) (γ.map (↑) *ᵥ z)),
      fun y => by rw [div_mul_eq_mul_div, eq_div_iff this, H]; ring⟩
  have hn : ‖κ‖ ^ 2 = ‖(denom γ τ).det‖ := by
    have := H z z
    rw [hκ, Complex.mul_conj', Complex.mul_conj'] at this
    simpa [mul_pow, hz] using congrArg norm this
  refine ⟨moebius_mem hs hτ, κ, by rintro rfl; simp [eq_comm (a := (0 : ℝ)), hD] at hn, hn, hκ,
    eq_of_eq_on_awayInt (by fun_prop) (by fun_prop) fun r hr => ?_⟩
  rw [theta_eq_realTheta τ hr, ← hκ]
  convert theta_eq_realTheta (p := p) (moebius γ τ) (y := fun i => ∑ j, γ i j * r j) fun i => ?_
  · simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct]
  · simp only [Finset.sum_div, mul_div_assoc]
    exact sum_mem fun j _ => mul_mem (intCast_mem _ _) (hr j)

end MainClauses.AnabelianReciprocity.Forms.Siegel
