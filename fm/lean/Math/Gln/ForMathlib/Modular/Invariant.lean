import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open UpperHalfPlane ModularForm Derivative
open scoped MatrixGroups Manifold Modular

namespace Modular

variable {f : ℍ → ℂ}

theorem analyticAt_ofComplex (hf : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 hf).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

theorem _root_.MDifferentiable.comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ : ℍ => f (γ • τ) :=
  hf.comp (mdifferentiable_smul (g := γ) (by simp))

theorem E₄_smul (g : SL(2, ℤ)) (τ : ℍ) : E₄ (g • τ) = denom g τ ^ 4 * E₄ τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ ⟨g, rfl⟩ τ

theorem E₆_smul (g : SL(2, ℤ)) (τ : ℍ) : E₆ (g • τ) = denom g τ ^ 6 * E₆ τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₆ ⟨g, rfl⟩ τ

theorem discriminant_smul (g : SL(2, ℤ)) (τ : ℍ) :
    discriminant (g • τ) = denom g τ ^ 12 * discriminant τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant ⟨g, rfl⟩ τ

noncomputable def jInvariant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

theorem mdifferentiable_discriminant : MDiff discriminant :=
  CuspFormClass.holo CuspForm.discriminant

theorem mdifferentiable_jInvariant : MDiff jInvariant :=
  ((ModularFormClass.holo E₄).pow 3).div mdifferentiable_discriminant discriminant_ne_zero

theorem jInvariant_smul (g : SL(2, ℤ)) (τ : ℍ) : jInvariant (g • τ) = jInvariant τ := by
  rw [jInvariant, jInvariant, E₄_smul, discriminant_smul, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (denom_ne_zero g τ))

theorem jInvariant_sub (τ : ℍ) : jInvariant τ - 1728 = E₆ τ ^ 2 / discriminant τ := by
  rw [jInvariant, div_sub' (discriminant_ne_zero τ), div_left_inj₀ (discriminant_ne_zero τ)]
  linear_combination -1728 * discriminant_eq_E₄_cube_sub_E₆_sq τ

end Modular
