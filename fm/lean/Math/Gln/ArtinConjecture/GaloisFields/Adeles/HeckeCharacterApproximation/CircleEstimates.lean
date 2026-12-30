import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂

theorem sin_lb {x : ℝ} (h0 : 0 < |x|) (h1 : |x| ≤ 1) : |x| / 2 < ‖Complex.exp (x * I) - 1‖ := by
  have hi : |(Complex.exp (x * I) - 1).im| ≤ ‖Complex.exp (x * I) - 1‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero] at hi
  have key : |x| / 2 < |Real.sin x| := by
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
    · rw [hx] at h0 h1 ⊢
      have := Real.sin_gt_sub_cube h0
      have h2 : x ^ 2 ≤ 1 := by nlinarith
      have h3 : x ^ 3 ≤ x := by nlinarith
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    · rw [hx] at h0 h1 ⊢
      have := Real.sin_gt_sub_cube h0
      rw [Real.sin_neg] at this
      have h2 : (-x) ^ 2 ≤ 1 := by nlinarith
      have h3 : (-x) ^ 3 ≤ -x := by nlinarith
      rw [abs_of_neg (by nlinarith)]
      nlinarith
  linarith

theorem t_close {a d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((a * s : ℝ) * I) - 1‖ < d / 2) : |a| < d := by
  by_contra hc
  push Not at hc
  have ha : 0 < |a| := lt_of_lt_of_le hd hc
  have hs : d / |a| ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ha).2 hc⟩
  have := h _ hs
  have e : |a * (d / |a|)| = d := by
    rw [abs_mul, abs_div, abs_abs, abs_of_pos hd]; field_simp
  have := sin_lb (x := a * (d / |a|)) (by rw [e]; exact hd) (by rw [e]; exact hd1)
  rw [e] at this
  linarith

theorem zpow_triv {m : ℤ} (h : ∀ z : Circle, ‖(z : ℂ) ^ m - 1‖ < 1) : m = 0 := by
  by_contra hm
  have := h (Circle.exp (Real.pi / m))
  rw [Circle.coe_exp, ← Complex.exp_int_mul] at this
  have e : (m : ℂ) * (((Real.pi / m : ℝ) : ℂ) * I) = Real.pi * I := by
    push_cast; field_simp
  rw [e, Complex.exp_pi_mul_I] at this
  norm_num at this

end ArtinGaloisProofs.HeckeCharacterApproximation₂
