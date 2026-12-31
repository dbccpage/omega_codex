import Gln.ArtinConjecture.GaloisFields.Parts.Part08
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuotientMeanBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section gen
variable {B : Base} (W : TowerWithFamilies B)

theorem J_ofFn {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) :
    W.J (List.ofFn fun a => (π a, s a)) =
      ∑ a, sh (W.dat (B.star (π a))) (-(s a)) - ∑ a, sh (W.dat (π a)) (s a) := by
  simp only [TowerWithFamilies.J, List.map_ofFn, List.sum_ofFn]
  rw [← Finset.sum_sub_distrib]
  rfl

theorem norm_sh (a : B.P → ℂ) (u : ℂ) (p : B.P) (hp : 0 < nm p) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh, norm_mul]
  rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]

theorem norm_dat_le (ρ : B.Form) (p : B.P) : ‖W.dat ρ p‖ ≤ ‖B.dat ρ p‖ := by
  simp only [TowerWithFamilies.dat, off]
  split_ifs <;> simp

theorem term_le (ρ : B.Form) (u : ℂ) (p : B.P) (ϑ y K : ℝ) (hy : y ≤ ϑ / 2) (hu : |u.re| ≤ y)
    (hnm : 1 ≤ nm p) (hd : ‖B.dat ρ p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) :
    ‖sh (W.dat ρ) u p‖ ≤ K * (nm p : ℝ) ^ (-ϑ / 2) := by
  have hn : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast hnm
  have hn0 : (0 : ℝ) < (nm p : ℝ) := by linarith
  rw [norm_sh _ u p (by omega)]
  have hK : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans hd
    have h2 : 0 < (nm p : ℝ) ^ (-ϑ) := Real.rpow_pos_of_pos hn0 _
    exact nonneg_of_mul_nonneg_left h1 h2
  have e1 : ‖W.dat ρ p‖ * (nm p : ℝ) ^ (-u.re) ≤ K * (nm p : ℝ) ^ (-ϑ) * (nm p : ℝ) ^ (-u.re) :=
    mul_le_mul_of_nonneg_right ((norm_dat_le W ρ p).trans hd) (Real.rpow_nonneg hn0.le _)
  refine e1.trans ?_
  rw [mul_assoc, ← Real.rpow_add hn0]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le hn
  have := (abs_le.mp hu).1
  linarith

theorem J_ball {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (ϑ y K : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ ϑ / 2)
    (hnm : ∀ p : B.P, 1 ≤ nm p)
    (hd : ∀ a p, ‖B.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ) ∧ ‖B.dat (B.star (π a)) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (p : B.P) :
    ‖W.J (List.ofFn fun a => (π a, line y t a)) p‖ ≤ (2 * m * K) * (nm p : ℝ) ^ (-ϑ / 2) := by
  rw [J_ofFn, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ a, sh (W.dat (B.star (π a))) (-line y t a) p‖ ≤ ∑ _a : Fin m, K * (nm p : ℝ) ^ (-ϑ / 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact term_le W _ _ p ϑ y K hy (by simp [line, abs_of_nonneg hy0]) (hnm p) (hd a p).2
  have h2 : ‖∑ a, sh (W.dat (π a)) (line y t a) p‖ ≤ ∑ _a : Fin m, K * (nm p : ℝ) ^ (-ϑ / 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact term_le W _ _ p ϑ y K hy (by simp [line, abs_of_nonneg hy0]) (hnm p) (hd a p).1
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem summable_norm_sq_and_normSq_le (a : B.P → ℂ) (M ϑ : ℝ) (hM : 0 ≤ M) (hϑ : 0 ≤ ϑ)
    (hs : Summable fun p : B.P => (nm p : ℝ) ^ (-(2 : ℝ)))
    (hnm : ∀ p : B.P, 1 ≤ nm p) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) :
    Summable (fun p => ‖sh a ((1 : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh a ((1 : ℝ) : ℂ)) ≤ M ^ 2 * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)) := by
  have key : ∀ p, ‖sh a ((1 : ℝ) : ℂ) p‖ ^ 2 ≤ M ^ 2 * (nm p : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    have hn : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast hnm p
    have hn0 : (0 : ℝ) < (nm p : ℝ) := by linarith
    rw [norm_sh _ _ p (by have := hnm p; omega), Complex.ofReal_re]
    have hle : ‖a p‖ ≤ M := (ha p).trans (mul_le_of_le_one_right hM
      (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)))
    have e : (nm p : ℝ) ^ (-(2 : ℝ)) = ((nm p : ℝ) ^ (-(1 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hn0.le _))
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le _)) 2
  have hs' : Summable fun p => M ^ 2 * (nm p : ℝ) ^ (-(2 : ℝ)) := hs.mul_left _
  have hS : Summable (fun p => ‖sh a ((1 : ℝ) : ℂ) p‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun p => sq_nonneg _) key hs'
  refine ⟨hS, ?_⟩
  unfold nsq
  rw [← tsum_mul_left]
  exact hS.tsum_le_tsum key hs'

end gen
end ArtinGaloisProofs.QuotientMeanBound
