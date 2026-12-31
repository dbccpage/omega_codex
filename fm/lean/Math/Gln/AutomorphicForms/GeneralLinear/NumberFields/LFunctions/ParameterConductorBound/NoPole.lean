import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open Complex MeasureTheory
open GaussianFoundations GaussianFoundations.Zeros
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.B

theorem NonzeroMeanCharacterProduct.twist {Z : Flow} {n : ℕ} {φ : C(Z, ℂ)} (h : IsIrr n φ) : ∃ χ ∈ Irr Z, ∃ τ : ℝ, ∀ z, φ z = χ z * exp (τ * Z.pos z * I) := by
  obtain ⟨ρ, ⟨h0, h1⟩, e⟩ := h
  simp only [e]
  exact Motives.Conductors.exists_twist ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ.toMonoidHom) (continuous_subtype_val.comp ρ.continuous_toFun)
    (fun z => congrArg Subtype.val (ρ.map_inv z)) ⟨0, h0⟩ h1

theorem irreducible_product_nonzero_mean : IrreducibleProductNonzeroMean := fun Z n m φ ψ hφ hψ h => by
  obtain ⟨χ, hχ, σ, e⟩ := NonzeroMeanCharacterProduct.twist hφ
  obtain ⟨ω, hω, τ, f⟩ := NonzeroMeanCharacterProduct.twist hψ
  obtain rfl : χ = star ω := by
    by_contra c
    refine h (.trans ?_ ((Irr.orthonormal hχ (Irr.star hω)).trans (ite_eq_right c)))
    congr 1; ext g; simp [e, f, Z.mem_ker.1 g.2]
  refine ⟨σ + τ, fun z => ?_⟩
  rw [e, f, map_mul, ← exp_conj, mul_assoc (conj _), ← exp_add]
  congr 2; simp; ring

end GeneralLinearForms.B
