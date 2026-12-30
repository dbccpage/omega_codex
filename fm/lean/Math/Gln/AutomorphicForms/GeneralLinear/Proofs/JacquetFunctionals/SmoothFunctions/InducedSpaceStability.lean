import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSpaceStability₂
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma lin_mem {L : List CharacterEntry} {f f' : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (hf' : f' ∈ NormalisedPrincipalSeries L) (c : ℂ) : c • f + f' ∈ NormalisedPrincipalSeries L :=
  ⟨smooth_smul_add₃ hf.1 hf'.1 c, fun y t g hy => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf.2 y t g hy, hf'.2 y t g hy]; ring⟩

lemma smul_mem {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (c : ℂ) : c • f ∈ NormalisedPrincipalSeries L := by
  have := lin_mem hf hf (c - 1)
  have e : (c - 1) • f + f = c • f := by rw [sub_smul, one_smul, sub_add_cancel]
  rwa [e] at this

lemma lieDeriv_mem_inducedSpace {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (X : Matrix (Fin n) (Fin n) 𝕜) : li X f ∈ NormalisedPrincipalSeries L :=
  ⟨Sm_li_of_Sm hf.1 X, fun y t g hy => by
    simp only [lieDeriv_eq_deriv]
    rw [← deriv_const_mul_field]
    congr 1
    ext u
    rw [mul_assoc, hf.2 y t _ hy]⟩

lemma dH_mem_II {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (a b : Fin n) : dH a b f ∈ NormalisedPrincipalSeries L := by
  have e : dH a b f = ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ • ((-I) • li (single a b RCLike.I) f + li (single a b 1) f) := by
    funext g
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    show (li (single a b 1) f g - I * li (single a b RCLike.I) f g) / (Module.finrank ℝ 𝕜 : ℂ) = _
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact smul_mem (lin_mem (lieDeriv_mem_inducedSpace hf _) (lieDeriv_mem_inducedSpace hf _) _) _

theorem main : St_k1 → LieDerivativeRules → InducedSpaceStability := by
  intro _ _ 𝕜 _ n L f f' hf hf'
  refine ⟨lin_mem hf hf', lieDeriv_mem_inducedSpace hf, dH_mem_II hf, ?_, fun g => ⟨smooth_translate_right hf.1 g, fun y t g' hy => ?_⟩⟩
  · intro w
    induction w with
    | nil => exact hf
    | cons p w ih => exact lieDeriv_mem_inducedSpace ih _
  · show f (y * dg t * g' * g) = _ * f (g' * g)
    rw [mul_assoc, hf.2 y t _ hy]

end GeneralLinearForms.Proofs₂.InducedSpaceStability₂
