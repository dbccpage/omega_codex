import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ConjugateShiftFormula

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → FunctionalCoefficientsSmooth → WhittakerMellinHolomorphic → CapelliFirstRowExpansion → MellinIntegrationByParts → FirstRowFieldsOnWhittakerFunction → UpperBlockRestrictionSmooth → WhittakerMellinRecursions := by
  intro hch hrp hmcv hrowE hmib he h00 𝕜 _ _ _ μ l z hμ hl
  obtain ⟨S, q, q₀, hrow⟩ := hrowE 𝕜 l
  set A1 : ℕ → FormalWordCombination (1 + l) := fun j => wordCombination₂ (dd 𝕜) z S fun w => (2 * Real.pi * I * cc (1 : 𝕜)) * q j ⟨0, hl⟩ w with hA1
  set A2 : ℕ → FormalWordCombination (1 + l) := fun j => wordCombination₂ (dd 𝕜) z S fun w => conj (2 * Real.pi * I * cc (-1 : 𝕜)) * conj (q j ⟨0, hl⟩ w) with hA2
  set S' : Finset (List (WordLetter (1 + l))) := (Finset.range (l + 1)).biUnion fun j => wordSupport (A1 j) ∪ wordSupport (A2 j) with hS'
  have s1 : ∀ j ∈ Finset.range (l + 1), wordSupport (A1 j) ⊆ S' := fun j hj w hw =>
    Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_union_left _ hw⟩
  have s2 : ∀ j ∈ Finset.range (l + 1), wordSupport (A2 j) ⊆ S' := fun j hj w hw =>
    Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_union_right _ hw⟩
  refine ⟨S', fun j => cf (A1 j), fun j => cf (A2 j), ?_⟩
  intro X _ _ R 𝒱 𝔑 ℓ p p' kL kR hS
  obtain ⟨σ₀, h1, -⟩ := hmcv 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hμ hl hS
  have hf := (hrp 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hS.toSmoothVectorSpace hS.ct).1
  have hi : ∀ v ∈ 𝒱, ∀ (i : ℤ) (s : ℂ), σ₀ < s.re → IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t :=
    fun v hv i s hs => (h1 v hv i).2 s hs
  refine ⟨σ₀, fun v hv ξ hξ => ⟨?_, ?_⟩⟩
  · rw [line1 hS hf hi hch hμ hmib he h00 hl hrow hv ξ hξ]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mellin_wordCombination_eq hS hf hv S S' (fun w => q j ⟨0, hl⟩ w) _ (s1 j hj)]
  · rw [line2 hS hf hi hch hμ hmib he h00 hl hrow hv ξ hξ]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mellin_wordCombination_eq hS hf hv S S' (fun w => conj (q j ⟨0, hl⟩ w)) _ (s2 j hj)]

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
