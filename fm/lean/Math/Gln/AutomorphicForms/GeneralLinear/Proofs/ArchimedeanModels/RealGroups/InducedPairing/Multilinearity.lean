import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeRules
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InducedSpaceStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.Decomposition

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem k1 : JacquetFunctionals.St_k1 := GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL.main
theorem k1b : JacquetFunctionals.LieDerivativeRules := GeneralLinearForms.Proofs₂.LieDerivativeRules₂.main k1
theorem k1d : JacquetFunctionals.InducedSpaceStability := GeneralLinearForms.Proofs₂.InducedSpaceStability₂.main k1 k1b
theorem k3 : JacquetFunctionals.SmoothNormPolynomialGrowth := GeneralLinearForms.Proofs₂.SmoothTranslationBounds.main k1 k1b k1d (GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.main GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition₂.main)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Fn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := GL (Fin n) 𝕜 → ℂ

theorem zero_mem (L : List CharacterEntry) {f : Fn 𝕜 n} (hf : f ∈ NormalisedPrincipalSeries L) : (0 : Fn 𝕜 n) ∈ NormalisedPrincipalSeries L := by
  have := (k1d 𝕜 n L f f hf hf).1 (-1)
  simpa using this

theorem update_mem_induced {L : ι → List CharacterEntry} {φ : ι → Fn 𝕜 n} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) {ψ : Fn 𝕜 n} (hψ : ψ ∈ NormalisedPrincipalSeries (L i)) :
    ∀ j, Function.update φ i ψ j ∈ NormalisedPrincipalSeries (L j) := by
  intro j
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact hψ
  · rw [Function.update_of_ne h]; exact hφ j

section lin
variable (L : ι → List CharacterEntry) (P : (ι → Fn 𝕜 n) → E)
  (hLin : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) → ∀ (i : ι), ∀ φ' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L i), ∀ a : ℂ, P (Function.update φ i (a • φ i + φ')) = a • P φ + P (Function.update φ i φ'))
include hLin

theorem T_lin {φ : ι → Fn 𝕜 n} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) {ψ ψ' : Fn 𝕜 n} (hψ : ψ ∈ NormalisedPrincipalSeries (L i)) (hψ' : ψ' ∈ NormalisedPrincipalSeries (L i)) (a : ℂ) :
    P (Function.update φ i (a • ψ + ψ')) = a • P (Function.update φ i ψ) + P (Function.update φ i ψ') := by
  have := hLin _ (update_mem_induced hφ i hψ) i ψ' hψ' a
  simpa only [Function.update_idem, Function.update_self] using this

theorem T_zero {φ : ι → Fn 𝕜 n} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) : P (Function.update φ i 0) = 0 := by
  have h0 := zero_mem (L i) (hφ i)
  have := T_lin L P hLin hφ i h0 h0 1
  simpa using this

theorem T_sum {φ : ι → Fn 𝕜 n} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) {α : Type} (s : Finset α) (c : α → ℂ) (ψ : α → Fn 𝕜 n) (hψ : ∀ p, ψ p ∈ NormalisedPrincipalSeries (L i)) :
    (∑ p ∈ s, c p • ψ p) ∈ NormalisedPrincipalSeries (L i) ∧ P (Function.update φ i (∑ p ∈ s, c p • ψ p)) = ∑ p ∈ s, c p • P (Function.update φ i (ψ p)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using zero_mem (L i) (hφ i), by simpa using T_zero L P hLin hφ i⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(k1d 𝕜 n (L i) _ _ (hψ a) ih.1).1 (c a), by rw [T_lin L P hLin hφ i (hψ a) ih.1, ih.2]⟩

end lin

end GeneralLinearForms.Proofs₂.InducedPairingSmoothness
