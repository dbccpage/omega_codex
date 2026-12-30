import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.PointwiseBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem err_le (X K₀ B σ O₁ q r' : ℝ) (hX : 1 ≤ X) (hr' : 0 ≤ r') (hσ : 0 ≤ σ) (hq : 0 ≤ q)
    (hB : 5 * ((r' + 6 / 5) * (σ + |O₁|) + q) ≤ B) :
    K₀ * X ^ ((r' + 1) * B) * (X ^ (r' + 6 / 5)) ^ (σ + O₁ - B) ≤ |K₀| * X ^ ((r' + 1) * σ - q) := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_mul hX0.le, mul_assoc, ← Real.rpow_add hX0]
  have hexp : (r' + 1) * B + (r' + 6 / 5) * (σ + O₁ - B) ≤ (r' + 1) * σ - q := by
    have h1 : O₁ ≤ |O₁| := le_abs_self O₁
    nlinarith
  calc K₀ * X ^ ((r' + 1) * B + (r' + 6 / 5) * (σ + O₁ - B)) ≤ |K₀| * X ^ ((r' + 1) * B + (r' + 6 / 5) * (σ + O₁ - B)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |K₀| * X ^ ((r' + 1) * σ - q) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hexp) (abs_nonneg _)

theorem two_pow_le_T {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.T e := by
  obtain ⟨w₀, hw₀⟩ := Tw.ne
  unfold Tower.T
  rw [← Finset.mul_prod_erase _ _ hw₀]
  have h1 : (2 : ℝ) ^ e ≤ RamanujanSelberg.q w₀ ^ e := pow_le_pow_left₀ (by norm_num) (ArtinGaloisProofs.e_moments.two_le_q w₀) e
  have h2 : (1 : ℝ) ≤ ∏ w ∈ Tw.Sd.erase w₀, RamanujanSelberg.q w ^ e :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_trans (by norm_num) (ArtinGaloisProofs.e_moments.two_le_q w))
  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) e]


theorem delta_tendsto {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (Tf Xf : Fam Tw → ℝ) (N : ℕ)
    (hT : ∀ i : Fam Tw, (2 : ℝ) ^ i.1 ≤ Tf i) (hX : ∀ i, Xf i = Tf i ^ N) (C₃ a b c : ℝ)
    (hE : (N : ℝ) * (a + b) + c ≤ -|C₃| - 1) :
    Tendsto (fun i => (Tf i ^ C₃ + 1) * Xf i ^ a * Xf i ^ b * Tf i ^ c) (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw) (𝓝 0) := by
  have hT1 : ∀ i, 1 ≤ Tf i := fun i => le_trans (one_le_pow₀ (by norm_num)) (hT i)
  have hT0 : ∀ i, 0 < Tf i := fun i => lt_of_lt_of_le one_pos (hT1 i)
  have hXp : ∀ i (y : ℝ), Xf i ^ y = Tf i ^ ((N : ℝ) * y) := by
    intro i y
    rw [hX i, ← Real.rpow_natCast, ← Real.rpow_mul (hT0 i).le]
  have hub : ∀ i, (Tf i ^ C₃ + 1) * Xf i ^ a * Xf i ^ b * Tf i ^ c ≤ 2 * (Tf i)⁻¹ := by
    intro i
    rw [hXp, hXp]
    have e1 : (Tf i ^ C₃ + 1) * Tf i ^ ((N : ℝ) * a) * Tf i ^ ((N : ℝ) * b) * Tf i ^ c =
        Tf i ^ (C₃ + ((N : ℝ) * (a + b) + c)) + Tf i ^ ((N : ℝ) * (a + b) + c) := by
      simp only [mul_add, Real.rpow_add (hT0 i)]
      ring
    rw [e1]
    have h1 : Tf i ^ (C₃ + ((N : ℝ) * (a + b) + c)) ≤ Tf i ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (hT1 i) (by linarith [le_abs_self C₃])
    have h2 : Tf i ^ ((N : ℝ) * (a + b) + c) ≤ Tf i ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (hT1 i) (by linarith [abs_nonneg C₃])
    rw [Real.rpow_neg_one] at h1 h2
    linarith
  have hlb : ∀ i, 0 ≤ (Tf i ^ C₃ + 1) * Xf i ^ a * Xf i ^ b * Tf i ^ c := by
    intro i
    rw [hXp, hXp]
    have := hT0 i
    positivity
  have hTt : Tendsto Tf (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw) atTop := by
    have h2 : Tendsto (fun i : Fam Tw => (2 : ℝ) ^ i.1) (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw) atTop := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp tendsto_comap
    exact tendsto_atTop_mono hT h2
  have hlim : Tendsto (fun i => 2 * (Tf i)⁻¹) (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw) (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hTt).const_mul 2
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlb hub


theorem base_le {B : Base} {m' : ℕ} (π' : Fin m' → B.Form) (hcond : ∀ π, 0 ≤ B.cond π) (M θ : ℝ) (hM : 0 ≤ M)
    (hθ : θ ≤ 1) (t : Fin m' → ℝ) (s : Fin m' → ℂ) (hs : ∀ j, ‖s j - line M t j‖ ≤ θ) :
    ∏ b, B.cond (π' b) * (1 + ‖s b‖) ≤ (2 + M) ^ m' * Cc π' t := by
  unfold Cc
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun b _ => mul_nonneg (hcond _) (by positivity)) fun b _ => ?_
  have h1 : ‖s b‖ ≤ M + |t b| + θ := by
    have e1 : ‖line M t b‖ ≤ M + |t b| := by
      unfold line
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hM]
    have e2 := norm_le_norm_add_norm_sub' (s b) (line M t b)
    have e3 := hs b
    rw [norm_sub_rev] at e3
    linarith [norm_sub_rev (s b) (line M t b)]
  have h2 : 1 + ‖s b‖ ≤ (2 + M) * (1 + |t b|) := by nlinarith [abs_nonneg (t b)]
  have h3 := hcond (π' b)
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
theorem final_arith (Err card fpi Dm A Xr Kc fpi' Dm' P Cp Tc Xe K0a : ℝ) (hErr : Err ≤ K0a * Xe) (hK0a : 0 ≤ K0a)
    (hcard : card ≤ Kc) (hcard0 : 0 ≤ card) (h4 : fpi ≤ fpi') (h40 : 0 ≤ fpi) (hD : Dm ≤ Dm') (hD0 : 0 ≤ Dm)
    (hA : A ≤ P * (Cp * Tc)) (hA0 : 0 ≤ A) (hXr : Xr ≤ Xe) (hXr0 : 0 ≤ Xr) (hP0 : 0 ≤ P) (hTc : 1 ≤ Tc) (hCp : 1 ≤ Cp) :
    Err + card * (fpi * Dm * A * Xr) ≤ (K0a + Kc * (fpi' * Dm' * P)) * (Tc * Xe) * Cp := by
  have hXe0 : 0 ≤ Xe := le_trans hXr0 hXr
  have h1 : fpi * Dm ≤ fpi' * Dm' := mul_le_mul h4 hD hD0 (le_trans h40 h4)
  have h2 : fpi * Dm * A ≤ fpi' * Dm' * (P * (Cp * Tc)) :=
    mul_le_mul h1 hA hA0 (mul_nonneg (le_trans h40 h4) (le_trans hD0 hD))
  have h3 : fpi * Dm * A * Xr ≤ fpi' * Dm' * (P * (Cp * Tc)) * Xe :=
    mul_le_mul h2 hXr hXr0 (mul_nonneg (mul_nonneg (le_trans h40 h4) (le_trans hD0 hD)) (mul_nonneg hP0 (by nlinarith)))
  have h4' : card * (fpi * Dm * A * Xr) ≤ Kc * (fpi' * Dm' * (P * (Cp * Tc)) * Xe) :=
    mul_le_mul hcard h3 (by positivity) (le_trans hcard0 hcard)
  have h5 : K0a * Xe ≤ K0a * (Tc * Xe) * Cp := by
    have : Xe ≤ Tc * Xe * Cp := by nlinarith [mul_nonneg hXe0 (by linarith : (0:ℝ) ≤ Tc - 1), mul_nonneg (mul_nonneg hXe0 (by linarith : (0:ℝ) ≤ Tc)) (by linarith : (0:ℝ) ≤ Cp - 1)]
    nlinarith
  have e : Kc * (fpi' * Dm' * (P * (Cp * Tc)) * Xe) = Kc * (fpi' * Dm' * P) * (Tc * Xe) * Cp := by ring
  nlinarith
end ArtinGaloisProofs.ResidueExpansionBound
