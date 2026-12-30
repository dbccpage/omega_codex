import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.ExponentInequality
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem tail_bound (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R r : ℕ) (i : Fam Tw)
    (c c' : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (t : Fin c'.1 → ℝ) (s : Fin c'.1 → ℂ)
    (η η' C₂ C₃ K₀ K₁ M θ κ' B O₁ ρ' : ℝ)
    (hpt : ‖XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 s‖ ≤
      K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Ytr T Tw n gc r i ^ (M + θ + O₁ - B) +
      ((((c'.1 : ℕ) + 1) ^ (c.1 : ℕ) : ℕ) : ℝ) * ((4 * Real.pi) ^ (c.1 : ℕ) * (max 1 ρ'⁻¹) ^ ((c.1 : ℕ) * (c'.1 : ℕ)) *
        (|K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃) *
        (W0 T Tw n gc).X i ^ ((∑ a, ((base T).rank (c.2.1 a) : ℝ)) * (M + θ) - (M + θ - κ'))))
    (hX1 : 1 ≤ (W0 T Tw n gc).X i) (hParameterPos : 0 < (W0 T Tw n gc).T i) (hs : ∀ j, ‖s j - line M t j‖ ≤ θ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 100) (hM4 : 4 ≤ M) (hη : 0 < η) (hη'0 : 0 < η') (hκ'def : κ' = M - η' * M)
    (hexp : C₂ * (M + 1 - κ') ≤ η * M) (hB : 5 * (((r : ℝ) + 6 / 5) * (M + θ + |O₁|) + η' * M) ≤ B) :
    ‖XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 s‖ ≤
      (|K₀| + (((r + 2) ^ (r + 1) : ℕ) : ℝ) * ((4 * Real.pi) ^ (r + 1) * (max 1 ρ'⁻¹) ^ ((r + 1) * (r + 1)) *
        (|K₁| * ((2 + M) ^ (r + 1)) ^ (η * M)))) *
      (((W0 T Tw n gc).T i ^ C₃ + 1) * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * (M + θ) - η' * M)) *
      Cc c'.2.1 t ^ (η * M) := by
  set D : ℝ := max 1 ρ'⁻¹ with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hcond0 : ∀ π : Form k, 0 ≤ (base T).cond π := fun π => ArtinGaloisProofs.NormSquareSeriesBound.cond_nonneg T π
  have hbase1 : 1 ≤ ∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖) :=
    Finset.one_le_prod₀ fun b _ => one_le_mul_of_one_le_of_one_le (ArtinGaloisProofs.a4c.cond_ge_one _) (by linarith [norm_nonneg (s b)])
  have hbase0 : 0 ≤ ∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖) := by linarith
  have hA0 : 0 ≤ |K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) *
      (W0 T Tw n gc).T i ^ C₃ := by
    have := Real.rpow_nonneg hbase0 (C₂ * (M + 1 - κ')); have := Real.rpow_nonneg hParameterPos.le C₃; positivity
  have hM0 : 0 ≤ M := by linarith
  have hη'M : 0 ≤ η' * M := by positivity
  have hTc1 : 1 ≤ (W0 T Tw n gc).T i ^ C₃ + 1 := by have := Real.rpow_nonneg hParameterPos.le C₃; linarith
  have hCc1 : 1 ≤ Cc c'.2.1 t :=
    Finset.one_le_prod₀ fun b _ => one_le_mul_of_one_le_of_one_le (ArtinGaloisProofs.a4c.cond_ge_one _) (by linarith [abs_nonneg (t b)])
  have hCp1 : 1 ≤ Cc c'.2.1 t ^ (η * M) := Real.one_le_rpow hCc1 (by positivity)
  have hXe0 : 0 ≤ (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * (M + θ) - η' * M) :=
    Real.rpow_nonneg (le_trans zero_le_one hX1) _
  have hErr : K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Ytr T Tw n gc r i ^ (M + θ + O₁ - B) ≤
      |K₀| * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * (M + θ) - η' * M) := by
    have := err_le ((W0 T Tw n gc).X i) K₀ B (M + θ) O₁ (η' * M) (r : ℝ) hX1 (Nat.cast_nonneg r) (by linarith)
      (by positivity) hB
    unfold Ytr
    push_cast
    exact this
  have hcard : ((((c'.1 : ℕ) + 1) ^ (c.1 : ℕ) : ℕ) : ℝ) ≤ (((r + 2) ^ (r + 1) : ℕ) : ℝ) := by
    have h1 := c.1.isLt
    have h2 := c'.1.isLt
    exact_mod_cast (Nat.pow_le_pow_left (by omega : (c'.1 : ℕ) + 1 ≤ r + 2) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega : (c.1 : ℕ) ≤ r + 1))
  have h4π : (4 * Real.pi) ^ (c.1 : ℕ) ≤ (4 * Real.pi) ^ (r + 1) := by
    have := c.1.isLt
    exact pow_le_pow_right₀ (by nlinarith [Real.pi_gt_three]) (by omega)
  have hDp : D ^ ((c.1 : ℕ) * (c'.1 : ℕ)) ≤ D ^ ((r + 1) * (r + 1)) := by
    have := c.1.isLt; have := c'.1.isLt
    exact pow_le_pow_right₀ hD1 (Nat.mul_le_mul (by omega) (by omega))
  have hb2 : ∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖) ≤ (2 + M) ^ (r + 1) * Cc c'.2.1 t := by
    have h1 := base_le (B := base T) c'.2.1 hcond0 M θ (by linarith) (by linarith) t s hs
    have h2 : (2 + M) ^ (c'.1 : ℕ) ≤ (2 + M) ^ (r + 1) := by
      have := c'.1.isLt; exact pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  have hA : |K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃ ≤
      (|K₁| * ((2 + M) ^ (r + 1)) ^ (η * M)) * (Cc c'.2.1 t ^ (η * M) * ((W0 T Tw n gc).T i ^ C₃ + 1)) := by
    have h1 : (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) ≤
        ((2 + M) ^ (r + 1)) ^ (η * M) * Cc c'.2.1 t ^ (η * M) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact (Real.rpow_le_rpow_of_exponent_le hbase1 hexp).trans (Real.rpow_le_rpow hbase0 hb2 (by positivity))
    have h2 : (W0 T Tw n gc).T i ^ C₃ ≤ (W0 T Tw n gc).T i ^ C₃ + 1 := by linarith
    have h3 := Real.rpow_nonneg hbase0 (C₂ * (M + 1 - κ'))
    have h4 := Real.rpow_nonneg hParameterPos.le C₃
    calc |K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃
        ≤ |K₁| * (((2 + M) ^ (r + 1)) ^ (η * M) * Cc c'.2.1 t ^ (η * M)) * ((W0 T Tw n gc).T i ^ C₃ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 h4 (mul_nonneg (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hsumrk : (∑ a, ((base T).rank (c.2.1 a) : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, c.2.2]
  have hXr : (W0 T Tw n gc).X i ^ ((∑ a, ((base T).rank (c.2.1 a) : ℝ)) * (M + θ) - (M + θ - κ')) ≤
      (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * (M + θ) - η' * M) := by
    rw [hsumrk]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hκ'def]; linarith)
  refine hpt.trans ?_
  exact final_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ hErr (abs_nonneg _) hcard (by positivity) h4π (by positivity)
    hDp (by positivity) hA hA0 hXr (Real.rpow_nonneg (le_trans zero_le_one hX1) _) (by positivity) hTc1 hCp1

end ArtinGaloisProofs.ResidueExpansionBound
