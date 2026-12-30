import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.HolomorphicExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

lemma Q_expand (H : J → J → ℂ) (v w : J → ℂ) (ζ : ℂ) :
    (v + ζ • w) ⬝ᵥ (Matrix.of H *ᵥ (star v + ζ • star w)) = v ⬝ᵥ (Matrix.of H *ᵥ star v) +
      ζ * (w ⬝ᵥ (Matrix.of H *ᵥ star v)) + ζ * (v ⬝ᵥ (Matrix.of H *ᵥ star w)) +
      ζ ^ 2 * (w ⬝ᵥ (Matrix.of H *ᵥ star w)) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma re_lower (z : ℂ) (B : ℝ) (h : ‖z‖ ≤ B) : -B ≤ z.re := by
  have := Complex.abs_re_le_norm z
  have := neg_abs_le z.re
  linarith

lemma Phi_bound [Nonempty J] (d : J →₀ ℕ) (C : Set (J → J → ℂ)) (hC : C ⊆ ArtinGalois.Z.Dom J) (hCc : IsCompact C)
    (ρ W : ℝ) (hρ : 0 ≤ ρ) (hW : 0 ≤ W) (T : ℕ) :
    ∃ K : ℝ, ∀ H ∈ C, ∀ v w : J → ℂ, ∀ ζ : ℂ, ‖w‖ ≤ W → ‖ζ‖ ≤ ρ →
      ‖Phi d H 1 v w ζ‖ * (1 + ‖v‖) ^ T ≤ K := by
  obtain ⟨c, c0, hc⟩ := herm_lower C hC hCc
  obtain ⟨R0, hR0⟩ := hCc.isBounded.exists_norm_le
  set A : ℝ := (Fintype.card J : ℝ) ^ 2 * max R0 0
  have hA : 0 ≤ A := by positivity
  have hdot : ∀ H ∈ C, ∀ u v : J → ℂ, ‖u ⬝ᵥ (Matrix.of H *ᵥ v)‖ ≤ A * ‖u‖ * ‖v‖ := fun H hH u v =>
    (dot_le H u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hR0 H hH).trans (le_max_left _ _)) (by positivity)) (norm_nonneg _))
      (norm_nonneg _))
  set D := ∑ j ∈ d.support, d j
  set β : ℝ := 2 * ρ * A * W
  set γ : ℝ := ρ ^ 2 * (A * W * W)
  set E0 : ℝ := β ^ 2 / (2 * c) + γ
  set m := D + T
  refine ⟨(1 + ρ * W) ^ D * Real.exp E0 * (Real.exp (c / 2) * m ! * (2 / (c / 2)) ^ m), ?_⟩
  intro H hH v w ζ hw hζ
  set t := ‖v‖
  have ht : 0 ≤ t := norm_nonneg _
  have hre : (c / 2) * t ^ 2 - E0 ≤ ((v + ζ • w) ⬝ᵥ (Matrix.of H *ᵥ (star v + ζ • star w))).re := by
    rw [Q_expand]
    simp only [add_re]
    have h0 : c * t ^ 2 ≤ (v ⬝ᵥ (Matrix.of H *ᵥ star v)).re := hc H hH v
    have h1 := re_lower (ζ * (w ⬝ᵥ (Matrix.of H *ᵥ star v))) (ρ * (A * W * t)) (by
      rw [norm_mul]
      refine mul_le_mul hζ ((hdot H hH w (star v)).trans ?_) (norm_nonneg _) hρ
      rw [norm_star]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) ht)
    have h2 := re_lower (ζ * (v ⬝ᵥ (Matrix.of H *ᵥ star w))) (ρ * (A * W * t)) (by
      rw [norm_mul]
      refine mul_le_mul hζ ((hdot H hH v (star w)).trans ?_) (norm_nonneg _) hρ
      rw [norm_star]
      calc A * t * ‖w‖ ≤ A * t * W := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = A * W * t := by ring)
    have h3 := re_lower (ζ ^ 2 * (w ⬝ᵥ (Matrix.of H *ᵥ star w))) γ (by
      rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ 2) ((hdot H hH w (star w)).trans ?_)
        (norm_nonneg _) (by positivity)
      rw [norm_star]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw hA) hw (norm_nonneg _) (by positivity))
    have sq : (c / 2) * (t - β / c) ^ 2 = (c / 2) * t ^ 2 - β * t + β ^ 2 / (2 * c) := by
      field_simp; ring
    have : 0 ≤ (c / 2) * (t - β / c) ^ 2 := by positivity
    simp only [β] at sq
    linarith
  have hmo : ‖mo d (star v + ζ • star w)‖ ≤ (1 + ρ * W) ^ D * (1 + t) ^ D := by
    refine (norm_mo_le_norm_pow d _).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    calc ‖star v + ζ • star w‖ ≤ t + ρ * W := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_star, norm_star]
          exact add_le_add_right (mul_le_mul hζ hw (norm_nonneg _) hρ) _
      _ ≤ (1 + ρ * W) * (1 + t) := by nlinarith [mul_nonneg (mul_nonneg hρ hW) ht]
  have hex : ‖cexp (-(((1 : ℝ) : ℂ) * ((v + ζ • w) ⬝ᵥ (Matrix.of H *ᵥ (star v + ζ • star w)))))‖ ≤
      Real.exp E0 * Real.exp (-((c / 2) * t ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [ofReal_one, one_mul, neg_re]
    linarith
  have hpow : (1 + t) ^ (D + T) ≤ (1 + t) ^ (2 * m) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hg := poly_gauss (c / 2) t (by positivity) ht m
  calc ‖Phi d H 1 v w ζ‖ * (1 + t) ^ T
      ≤ ((1 + ρ * W) ^ D * (1 + t) ^ D) * (Real.exp E0 * Real.exp (-((c / 2) * t ^ 2))) * (1 + t) ^ T := by
        rw [Phi, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hmo hex (norm_nonneg _) (by positivity)) (by positivity)
    _ = (1 + ρ * W) ^ D * Real.exp E0 * ((1 + t) ^ (D + T) * Real.exp (-((c / 2) * t ^ 2))) := by ring
    _ ≤ (1 + ρ * W) ^ D * Real.exp E0 * ((1 + t) ^ (2 * m) * Real.exp (-((c / 2) * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

end ArtinGaloisProofs.ThetaPoissonAsymptotics
