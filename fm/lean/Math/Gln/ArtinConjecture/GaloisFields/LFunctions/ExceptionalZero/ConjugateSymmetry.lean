import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.LogarithmicDerivative
set_option autoImplicit false
open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem primePowerNorm_bar_eq (p : B.P) : nm (bar p) = nm p := by
  unfold nm pl deg
  by_cases h : B.split p.1.1 <;> simp [bar, h]

theorem sh_sh (a : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (u w : ℂ) : sh (sh a u) w = sh a (u + w) := by
  funext p
  unfold sh
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (hq p).ne'
  rw [mul_assoc, ← Complex.cpow_add _ _ h0, neg_add]

theorem conj_primePowerNorm_cpow (p : B.P) (v : ℂ) : conj ((nm p : ℂ) ^ v) = (nm p : ℂ) ^ (conj v) := by
  have h : ((nm p : ℕ) : ℂ) = (((nm p : ℕ) : ℝ) : ℂ) := by norm_cast
  have harg : (((nm p : ℕ) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  rw [h, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

theorem st_sh (b : B.P → ℂ) (v : ℂ) : st (sh b v) = sh (st b) (conj v) := by
  funext p
  unfold st sh
  rw [map_mul, conj_primePowerNorm_cpow, primePowerNorm_bar_eq, map_neg]

theorem pr_sh_sh_eq_pr_sh_add (a b : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (w v : ℂ) :
    pr (sh a w) (sh b v) = pr (sh a (w + v)) b := by
  unfold pr sh
  congr 1
  funext p
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (hq p).ne'
  rw [primePowerNorm_bar_eq, neg_add, Complex.cpow_add _ _ h0]
  ring

theorem D_twist (a b : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (s t : ℝ) (w : ℂ) :
    D (sh (sh a (s * I)) w) (st (sh b (t * I))) = D (sh a (w + (s - t) * I)) (st b) := by
  unfold D
  rw [st_sh, sh_sh a hq, pr_sh_sh_eq_pr_sh_add _ _ hq]
  congr 3
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem D_conj (a b : B.P → ℂ) (w : ℂ) : D (sh b (conj w)) (st a) = conj (D (sh a w) (st b)) := by
  unfold D
  rw [← Complex.exp_conj, pairing_shift_star_eq_tsum, pairing_shift_star_eq_tsum, Complex.conj_tsum]
  congr 2
  funext p
  rw [map_mul, map_mul, Complex.conj_conj, conj_primePowerNorm_cpow, map_neg]
  ring
end ArtinGaloisProofs.a4e
