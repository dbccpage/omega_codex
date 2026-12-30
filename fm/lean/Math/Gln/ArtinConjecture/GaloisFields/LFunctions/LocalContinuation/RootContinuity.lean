import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.Existence
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity
theorem th_le (R : ℕ) : th R ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]

theorem sr_le (b : Bool) (x : ℝ) : sr b * x ≤ |x| := by
  cases b <;> simp [sr] <;> [exact neg_le_abs x; exact le_abs_self x]

theorem z_strip (Q : ℕ) (hQ : 1 < Q) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) (ϑ : ℝ)
    (hϑ : 0 < ϑ) (hb : ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - ϑ)) (hu : |u.re| < ϑ / 8) : ‖zA Q t u x‖ < 1 := by
  refine (norm_zA_le_exp Q hQ t u x ϑ hb).trans_lt ?_
  rw [Real.exp_lt_one_iff]
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  have := sr_le x.2.1 u.re
  have : sr x.2.1 * u.re - ϑ < 0 := by linarith
  nlinarith

theorem good_shiftedRoot_of_root_bounds (Q : ℕ) (hQ : 1 < Q) {m : ℕ} (t : Fin m → ℝ) (x : ℂ × Bool × Fin m) (ϑ M : ℝ)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hM : 1 < M) (hb : ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - ϑ))
    (hl : x.1 ≠ 0 → (Q : ℝ) ^ (-((1 : ℝ) / 2 - ϑ)) ≤ ‖x.1‖) :
    GoodM (Real.exp (Real.log Q * (M - ϑ))) x.2.1 (zA Q t (M : ℂ) x) := by
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  have hup := norm_zA_le_exp Q hQ t (M : ℂ) x ϑ hb
  simp only [Complex.ofReal_re] at hup
  obtain ⟨r, b, j⟩ := x
  cases b
  · simp only [sr, Bool.false_eq_true, if_false] at hup
    refine ⟨fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
    · calc ‖zA Q t (M : ℂ) (r, false, j)‖ * Real.exp (Real.log Q * (M - ϑ))
          ≤ Real.exp (Real.log Q * (-1 * M - ϑ)) * Real.exp (Real.log Q * (M - ϑ)) := by gcongr
        _ < 1 := by rw [← Real.exp_add, Real.exp_lt_one_iff]; nlinarith
    · exact hup.trans_lt (by rw [Real.exp_lt_one_iff]; nlinarith)
  · simp only [sr, if_true] at hup
    refine ⟨fun _ => ⟨?_, by simpa using hup⟩, fun h => absurd h (by simp)⟩
    by_cases h0 : r = 0
    · exact Or.inl (shiftedRoot_eq_zero Q t _ _ h0)
    · right
      have hlo := exp_le_norm_zA Q hQ t (M : ℂ) (r, true, j) ϑ (hl h0)
      simp only [sr, if_true, Complex.ofReal_re] at hlo
      refine lt_of_lt_of_le ?_ hlo
      rw [Real.one_lt_exp_iff]; nlinarith

theorem norm_boolSign_mul (b : Bool) (z : ℂ) : ‖sg b * z‖ = ‖z‖ := by cases b <;> simp [sg]

theorem continuous_rootCoefficient (Q : ℕ) {m : ℕ} (x : ℂ × Bool × Fin m) : Continuous fun t : Fin m → ℝ => zc Q t x := by
  unfold zc
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)))

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
