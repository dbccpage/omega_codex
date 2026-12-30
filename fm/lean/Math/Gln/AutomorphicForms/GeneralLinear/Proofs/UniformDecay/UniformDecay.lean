import Gln.AutomorphicForms.GeneralLinear.Proofs.UniformDecay.CuspidalDecay

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.UniformDecay GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.SiegelSetDecayProof

theorem ln1 {k : Type} [Field k] [NumberField k] (L : IdeleLogNormProperties k) (g : G k 1) (ξ : NonzeroVector k 1)
    (h : ∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) : 0 ≤ lnd g := by
  have r0 : ξ.1 0 ≠ 0 := fun e => ξ.2 (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
  have h0 := h 0
  have e : (g.inv *ᵥ ra ξ.1) 0 = ((GeneralLinearGroup.det g)⁻¹).val * algebraMap k _ (ξ.1 0) := by
    have : ((GeneralLinearGroup.det g)⁻¹).val = g.inv 0 0 := Matrix.det_fin_one g.inv
    rw [this]; simp [Matrix.mulVec, dotProduct, ra]
  rw [e] at h0
  have := ln_le L r0 h0
  rw [ln_inv L] at this
  show 0 ≤ ln _
  linarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.SiegelSetReduction →
    UniformCuspFormDecay := by
  intro hb hx hc hs hl ha hm ho _ hsie k _ _ _ n ι w M n0 hw hC N
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · obtain ⟨C, hC⟩ := hC 0
    refine ⟨|C|, fun x g ⟨ξ, hξ⟩ => ?_⟩
    have := ln1 (hl k) g ξ hξ
    calc ‖w x g‖ ≤ ‖w x‖ := (w x).norm_coe_le_norm g
      _ ≤ C := (hC x).1
      _ ≤ |C| := le_abs_self C
      _ ≤ |C| * Real.exp (N * lnd g) := le_mul_of_one_le_right (abs_nonneg C) (Real.one_le_exp (by positivity))
  · obtain ⟨P, D, D0, h⟩ := deU hb hx hc hs hl ha hm ho hsie k m M N
    obtain ⟨C, hC⟩ := hC P
    refine ⟨C * D, fun x g hg => (h (w x) (hw x).1 (hw x).2.1 (hw x).2.2 g hg).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC x).2 D0) (Real.exp_pos _).le

end GeneralLinearForms.Proofs₂.UniformDecayBound
