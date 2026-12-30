import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.SingleKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.FactorizationKernelMean

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RealPlaceWhittakerKernels → StabilityUnderRealConvolution → WhittakerFactorsAlongLowerBlock := by
  intro _ K hC hker hJ k _ _ _ _ A m S a β Φ₀ _ hΦ
  obtain ⟨r, hr⟩ := hΦ.1.mg
  obtain ⟨M, hM, hL⟩ := hΦ.1.lev
  choose ω hω using hΦ.1.cen
  obtain ⟨r', J'⟩ := hJ k A (m + 1) r
  have J : InductionStepProperty A (m + 1) r r' := J'
  have ind : ∀ s : Finset (k →+* ℂ), ∃ (Θ : G k (m + 1) → ℂ) (ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ), GlobalWhittakerConditions A S M a β ω r Θ ∧ co 1 0 Θ 1 ≠ 0 ∧
      ∀ τ ∈ s, ∀ h g, gA A τ g = 1 → co 1 0 Θ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Φ₀, fun _ _ => 0, ⟨hr, hΦ.1.inv, hω, fun u hu => (hΦ.1.sat u hu).1, hΦ.2, hL⟩, hΦ.1.one, fun τ hτ => absurd hτ (Finset.notMem_empty _)⟩
    | insert τ₀ s hs ih =>
      obtain ⟨Θ, ai, hq, h1, hE⟩ := ih
      obtain ⟨κ, a', q1, q2, q3, q4⟩ := stepP K hC hker J hq h1 τ₀
      refine ⟨cJ A τ₀ κ Θ, Function.update ai τ₀ a', q1, q2, fun τ hτ h g hg => ?_⟩
      by_cases e : τ = τ₀
      · subst e; rw [Function.update_self]; exact q3 h g hg
      · have hτs : τ ∈ s := (Finset.mem_insert.1 hτ).resolve_left e
        rw [Function.update_of_ne e, q4, q4, mul_comm (ai τ h), ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
        congr 1
        funext x
        have hgx : gA A τ (g * jA A τ₀ x) = 1 := by rw [map_mul, hg, placeComponent_placeEmbed K.cmp, if_neg e, mul_one]
        rw [mul_assoc, hE τ hτs h _ hgx]; ring
  obtain ⟨Θ, ai, hq, h1, hE⟩ := ind Finset.univ
  exact ⟨M, ω, r, Θ, ai, hM, hq, h1, fun τ h g hg => hE τ (Finset.mem_univ _) h g hg⟩

end GeneralLinearForms.Proofs₂.FactorizationThirdPart
