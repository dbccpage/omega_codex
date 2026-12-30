import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetSmoothExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_ext := by
  intro E _ _ V φ h
  by_cases hV : V.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hV
    have h0 : (0 : E) ∈ V ∧ φ 0 = 0 := by
      have := h f₀ hf₀ f₀ hf₀ (-1)
      simp only [neg_smul, one_smul, neg_add_cancel] at this
      exact ⟨this.1, by rw [this.2]; ring⟩
    let W : Submodule ℂ E :=
      { carrier := V
        add_mem' := fun {a b} ha hb => by have := (h a ha b hb 1).1; rwa [one_smul] at this
        zero_mem' := h0.1
        smul_mem' := fun c x hx => by have := (h x hx 0 h0.1 c).1; rwa [add_zero] at this }
    let j : W →ₗ[ℂ] ℂ :=
      { toFun := fun x => φ x.1
        map_add' := fun x y => by
          have := (h x.1 x.2 y.1 y.2 1).2
          rw [one_smul, one_mul] at this
          exact this
        map_smul' := fun c x => by
          have := (h x.1 x.2 0 h0.1 c).2
          rw [add_zero, h0.2, add_zero] at this
          exact this }
    obtain ⟨J, hJ⟩ := LinearMap.exists_extend j
    exact ⟨J, fun f hf => by
      have := congrArg (fun m => m ⟨f, hf⟩) hJ
      exact this⟩
  · exact ⟨0, fun f hf => absurd ⟨f, hf⟩ hV⟩

end GeneralLinearForms.Proofs₂.JacquetSmoothExtension
