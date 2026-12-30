import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.ApproximateIdentity.Iteration

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : SmoothVectors₃.AllRightTranslationProperties → InvariantBumpExists → NormalisedApproximateUnits := by
  intro rt adB k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hCS v hv ε hε
  have := hμ
  have R := rt k f.n
  set N : ℕ := (Finset.univ : Finset ι).toList.length with hN
  set δ : ℝ := ε / (N + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have hcont := (hCS.2 v hv).2.2.1
  have hW : IsOpen {x : GL (Fin f.n) (EE k) | ‖RightTranslationOperator₂ (jE x) v - v‖ < δ} :=
    isOpen_lt (hcont.sub continuous_const).norm continuous_const
  have h1 : (1 : GL (Fin f.n) (EE k)) ∈ {x : GL (Fin f.n) (EE k) | ‖RightTranslationOperator₂ (jE x) v - v‖ < δ} := by
    show ‖RightTranslationOperator₂ (jE 1) v - v‖ < δ
    rw [map_one, R.mul.1]; simpa using δ0
  have key : ∀ i : ι, ∃ β : Mx f.n 𝕜 → ℝ, IsSymmetricBumpKernel β ∧ IsNormalisedKernel μ (fun x : GL (Fin f.n) 𝕜 => (β x.val : ℂ)) ∧
      ∀ x : GL (Fin f.n) 𝕜, ((β x.val : ℝ) : ℂ) ≠ 0 → ∀ g, ‖v (g * jA A i x) - v g‖ ≤ δ := by
    intro i
    obtain ⟨β0, hk, -, hs⟩ := adB 𝕜 f.n ((A.infinitePlaceEmbedding₃ i) ⁻¹' {x | ‖RightTranslationOperator₂ (jE x) v - v‖ < δ}) (hW.preimage (continuous_placeInclusion₃ A i))
      (by rw [Set.mem_preimage, map_one]; exact h1)
    obtain ⟨β, hk', hn, hP⟩ := norm_ex μ β0 hk
    refine ⟨β, hk', hP, fun x hx g => ?_⟩
    have hx' : ‖RightTranslationOperator₂ (jE (A.infinitePlaceEmbedding₃ i x)) v - v‖ < δ := hs x (hn _ (ofReal_ne_zero.1 hx))
    have := (RightTranslationOperator₂ (jE (A.infinitePlaceEmbedding₃ i x)) v - v).norm_coe_le_norm g
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, R.app] at this
    exact this.trans hx'.le
  choose β hk hP hs using key
  refine ⟨β, hk, fun w g => ?_, fun g => ?_⟩
  · obtain ⟨W, e, h⟩ := fold_bd A (fun i x => (β i x.val : ℂ)) hP (Finset.univ : Finset ι).toList w
    have e' : archKernelOperatorProd μ A β w = W := e.symm
    rw [e']; exact (W.norm_coe_le_norm g).trans h
  · obtain ⟨W, e, h⟩ := exists_foldr_cJ_norm_sub_le A (fun i x => (β i x.val : ℂ)) hP v δ δ0.le
      (fun i g => S3 A i (hP i) v δ (hs i) g) (Finset.univ : Finset ι).toList
    have e' : archKernelOperatorProd μ A β v = W := e.symm
    rw [e']
    have h2 := (W - v).norm_coe_le_norm g
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at h2
    refine h2.trans (h.trans ?_)
    rw [← hN, hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
