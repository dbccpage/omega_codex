import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Estermann
namespace ArtinSoluble.X.A12
open Estermann

theorem estermann_lower_bound : ArtinGalois.BaseChangeLemmaOfInputs.CCore := fun A => by
  obtain ⟨C, C1, far⟩ := far
  obtain ⟨a, a1, ha⟩ : ∃ a : ℝ, 1 ≤ a ∧ ∀ s : ℂ, dist s 2 ≤ 4 → (2 + ‖s - 1‖) ^ A ≤ a :=
    ⟨7 ^ |A|, Real.one_le_rpow (by norm_num) (abs_nonneg _), fun s m =>
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (s - 1)]) (le_abs_self A)).trans (by
        gcongr; rw [← dist_eq_norm]; linarith [dist_triangle s 2 1, show dist (2 : ℂ) 1 = 1 by norm_num [dist_eq_norm]])⟩
  refine ⟨(208 : ℕ), (2 ^ 26 * 5 ^ 176 * C ^ 11 * a ^ 10)⁻¹, by positivity, fun k ρ b G N M k4 M1 b0 hN NM big re sep h bd eq => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  by_contra! sm
  have k4 : (Finset.univ : Finset (Fin k)).card ≤ 4 := by simpa
  obtain ⟨g, g1, g2, g3⟩ := divide (U := M * a) ρ M1 (re · |>.1) sep .univ k4 h (by positivity)
    (le_trans (by grw [← C1.le, ← M1, ← a1]; norm_num) (one_le_mul_of_one_le_of_one_le M1 a1)) (fun s m => by
      have m : dist s 2 ≤ 4 := by grw [m, k4]; norm_num
      have := (Complex.re_le_norm _).trans (mem_closedBall_iff_norm'.1 m)
      grw [bd s (by rw [Complex.sub_re, Complex.re_ofNat] at this; linarith), ha s m]) fun j i lt => (sm j i lt).le
  have K : 1 ≤ (5 * M) ^ 4 := one_le_pow₀ (by linarith)
  refine (far (U := ((5 * M) ^ 4) ^ 4 * (M * a)) (ε := (2 * (5 * M) ^ 4) ^ 4 * ((2 ^ 26 * 5 ^ 176 * C ^ 11 * a ^ 10)⁻¹ * (M ^ 208)⁻¹)) M1
    (by grw [← K, ← M1, ← a1]; norm_num) (by positivity) (taylor b0 (fun s r => (eq s r).1) hN NM big g1
    (fun s m => (g2 s m).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K k4) (by positivity))) fun s r => ?_)).not_gt (by field_simp; norm_num)
  have := g3 s r
  rw [(eq s (by linarith)).2, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun e => by norm_num [e, (re j).1] at r)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) k4) (by positivity))

end ArtinSoluble.X.A12
