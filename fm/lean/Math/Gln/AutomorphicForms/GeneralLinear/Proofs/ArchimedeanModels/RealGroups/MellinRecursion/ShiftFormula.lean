import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.IntegrationByParts

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}
variable {ε : 𝕜} {σ₀ : ℝ} {𝒢 : Set (GL (Fin (1 + l)) 𝕜 → ℂ)} (h𝒢 : Gd μ l ε σ₀ 𝒢)
variable {S : Finset (List (WordLetter (1 + l)))} {q : ℕ → Fin l → List (WordLetter (1 + l)) → ℂ} {q₀ : ℕ → List (WordLetter (1 + l)) → ℂ}

theorem e1_re (ξ : CharacterEntry) : ξ.2.re ≤ (ξ + e1 𝕜).2.re := by
  have : (1 / (dd 𝕜 : ℂ)).re = 1 / (dd 𝕜 : ℝ) := by
    rw [show (1 / (dd 𝕜 : ℂ)) = ((1 / (dd 𝕜 : ℝ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  simp only [e1, Prod.snd_add, add_re, this]
  have : (0 : ℝ) ≤ 1 / (dd 𝕜 : ℝ) := by positivity
  linarith

include h𝒢 in
theorem TT (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hμ : μ.IsAddHaarMeasure) (hmib : MellinIntegrationByParts) (he : FirstRowFieldsOnWhittakerFunction) (h00 : UpperBlockRestrictionSmooth) (hl : 0 < l) (hrow : Row 𝕜 l S q q₀)
    {F : GL (Fin (1 + l)) 𝕜 → ℂ} (hF : F ∈ 𝒢) (ξ : CharacterEntry) (hξ : σ₀ < ξ.2.re) (P : ℂ)
    (hP : ∀ g, capelli (MonoidHom.id _) (rA 𝕜 ξ + (l : ℂ) / 2) F g = P * F g) :
    P * UnitsIntegral μ (fun t => F (a1 t) * ch ξ t) = ∑ j ∈ Finset.range (l + 1), (rA 𝕜 ξ + (l : ℂ) / 2) ^ j *
      (2 * Real.pi * I * cc ε * UnitsIntegral μ fun t => (∑ w ∈ S, q j ⟨0, hl⟩ w * wordDerivative w F (a1 t)) * ch (ξ + e1 𝕜) t) := by
  set u := rA 𝕜 ξ + (l : ℂ) / 2 with hu
  have hΛ := lc_mem h𝒢 hrow hF u
  obtain ⟨f1, f2⟩ := first h𝒢 hμ hmib h00 hΛ ξ hξ
  have hK : ∀ j ∈ Finset.range (l + 1), IUc μ fun t => (∑ w ∈ S, q j ⟨0, hl⟩ w * wordDerivative w F (a1 t)) * ch (ξ + e1 𝕜) t := fun j _ =>
    h𝒢.ic _ (linearCombination_mem_stableSpace h𝒢 S _ _ fun w _ => wdk_mem_of_mem h𝒢 hF w) _ (lt_of_lt_of_le hξ (e1_re ξ))
  have hs := unitsIntegral_sum μ (Finset.range (l + 1)) (fun j => u ^ j * (2 * Real.pi * I * cc ε)) _ hK
  have h2 := unitsIntegral_mul_add μ (h𝒢.ic _ hΛ ξ hξ) hs.1 (rA 𝕜 ξ)
  have h3 := unitsIntegral_mul_add μ f1 h2.1 1
  have e : (fun t : 𝕜ˣ => P * (F (a1 t) * ch ξ t)) = fun t => 1 * (elementaryLieDerivative (MonoidHom.id _) i0 i0 (Lc u F) (a1 t) * ch ξ t) +
      (rA 𝕜 ξ * (Lc u F (a1 t) * ch ξ t) + ∑ j ∈ Finset.range (l + 1), u ^ j * (2 * Real.pi * I * cc ε) *
        ((∑ w ∈ S, q j ⟨0, hl⟩ w * wordDerivative w F (a1 t)) * ch (ξ + e1 𝕜) t)) := by
    funext t
    have hp := point h𝒢 he hl hrow hF u P hP t
    have hu2 : u - (l : ℂ) / 2 = rA 𝕜 ξ := by rw [hu]; ring
    rw [← mul_assoc, hp, hu2, add_mul, add_mul, Finset.sum_mul, one_mul, add_assoc, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hch 𝕜).2.2.2.2.1 ξ (e1 𝕜) t, character_basicParameter_eq, cc_mul]
    ring
  rw [← (unitsIntegrable_const_mul μ (h𝒢.ic F hF ξ hξ) P).2, e, h3.2, h2.2, hs.2, f2]
  rw [one_mul, neg_mul, neg_add_cancel_left]
  exact Finset.sum_congr rfl fun j _ => by ring

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
