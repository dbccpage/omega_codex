import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetSwapConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma cc_ne (v : 𝕜) (hv : v ≠ 0) : cc v ≠ 0 := by
  intro h1
  unfold cc at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  exact hv (RCLike.ext (by simpa using hre) (by simpa using him))

lemma character_ne_zero₃ (x : CharacterEntry) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch x t ≠ 0 := by
  unfold ArchimedeanWhittaker.ch
  refine mul_ne_zero (zpow_ne_zero _ (div_ne_zero (cc_ne _ t.ne_zero) ?_)) (Complex.exp_ne_zero _)
  exact_mod_cast norm_ne_zero_iff.mpr t.ne_zero

theorem main : SimpleRootConstantFormula → SimpleRootIntertwiningConstant := by
  intro h 𝕜 _ _ _ μ n c p q ρ hSD hc hpq hρ L ℓ a hℓ ha hR
  obtain ⟨e, ε, hε, hh⟩ := h 𝕜 μ n c p q ρ hSD hc hpq hρ L
  rw [hh L ℓ a (fun _ => rfl) hℓ ha]
  exact mul_ne_zero (mul_ne_zero hε (character_ne_zero₃ _ _)) hR

end GeneralLinearForms.Proofs₂.JacquetSwapConstant
