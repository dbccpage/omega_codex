import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.FormalDegreeBounds
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.ExplicitUpperBound
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.typeDimensionUpperBoundClaim_holds : ArtinGalois.EllipticWhittakerLocal.TypeDimensionUpperBoundClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TypeDimensionUpperBoundClaim ArtinGalois.EllipticWhittakerLocal.TypeDimensionUpperBound
  intro x n hn
  have hq1 : (1 : ℝ) ≤ x.q := by
    have := Nat.pos_of_ne_zero (ArtinGaloisProofs.InducingDimensionUpperBound.q_ne (x := x))
    exact_mod_cast this
  have hq0 : (0 : ℝ) < x.q := lt_of_lt_of_le one_pos hq1
  refine ⟨(x.q : ℝ) ^ ((n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2), Real.rpow_pos_of_pos hq0 _, ?_⟩
  intro e ϖ ψ₀ β L he hϖ hψ hβ hL
  have hb := ArtinGaloisProofs.InducingDimensionUpperBound.main_bound L hn he ϖ hϖ ψ₀ hψ β hβ hL
  have h2c : 2 * (e - e / 2) ≤ e + 1 := by omega
  generalize e - e / 2 = c at hb h2c
  have hbR : (Module.finrank ℂ L.V : ℝ) ≤ (x.q : ℝ) ^ ((n + c * (n * (n - 1)) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_le_pow_left (le_refl _) _ |>.trans' (by exact_mod_cast hb)
  refine hbR.trans ?_
  rw [← Real.rpow_add hq0]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have hcR : (2 : ℝ) * c ≤ e + 1 := by exact_mod_cast h2c
  have hnn : (0 : ℝ) ≤ n * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  push_cast [Nat.cast_sub hn]
  nlinarith [mul_le_mul_of_nonneg_right hcR hnn]
