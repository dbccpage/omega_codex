import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding

theorem rational_invariant_and_bounded_of_mem_space {F : Type} [Field F] [NumberField F] {n : ℕ} (f : RamanujanSelberg.G F n → ℂ) (φ : RamanujanSelberg.G F n → ℂ)
    (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) : Continuous φ ∧
      (∀ (γ : GL (Fin n) F) (x : RamanujanSelberg.G F n), φ (Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ * x) = φ x) ∧
      ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨-, hc, -⟩ := hψ
    exact ⟨hc.cont, hc.inv, hc.bdd⟩
  | zero => exact ⟨continuous_const, fun _ _ => rfl, ⟨0, fun x => by simp⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨c1, i1, C1, b1⟩ := ha
    obtain ⟨c2, i2, C2, b2⟩ := hb
    refine ⟨c1.add c2, fun γ x => by simp only [Pi.add_apply, i1, i2], C1 + C2, fun x => ?_⟩
    simp only [Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (b1 x) (b2 x))
  | smul r a _ ha =>
    obtain ⟨c1, i1, C1, b1⟩ := ha
    refine ⟨continuous_const.mul c1, fun γ x => by simp only [Pi.smul_apply, smul_eq_mul, i1], ‖r‖ * C1, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (b1 x) (norm_nonneg _)
end ArtinGaloisProofs.MeanTestUnfolding
