import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.StableSpace

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}
variable {ε : 𝕜} {σ₀ : ℝ} {𝒢 : Set (GL (Fin (1 + l)) 𝕜 → ℂ)} (h𝒢 : Gd μ l ε σ₀ 𝒢)

def Row (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (S : Finset (List (WordLetter (1 + l)))) (q : ℕ → Fin l → List (WordLetter (1 + l)) → ℂ) (q₀ : ℕ → List (WordLetter (1 + l)) → ℂ) : Prop :=
  ∀ F : GL (Fin (1 + l)) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) F → ∀ u g, (Lc u F g = ∑ j ∈ Finset.range (l + 1), u ^ j * ∑ w ∈ S, q₀ j w * wordDerivative w F g) ∧
    capelli (MonoidHom.id _) u F g = elementaryLieDerivative (MonoidHom.id _) i0 i0 (Lc u F) g + (u - (l : ℂ) / 2) * Lc u F g +
      ∑ b : Fin l, ∑ j ∈ Finset.range (l + 1), u ^ j * elementaryLieDerivative (MonoidHom.id _) i0 (lw b) (fun y => ∑ w ∈ S, q j b w * wordDerivative w F y) g

variable {S : Finset (List (WordLetter (1 + l)))} {q : ℕ → Fin l → List (WordLetter (1 + l)) → ℂ} {q₀ : ℕ → List (WordLetter (1 + l)) → ℂ}

include h𝒢 in
theorem point (he : FirstRowFieldsOnWhittakerFunction) (hl : 0 < l) (hrow : Row 𝕜 l S q q₀) {F : GL (Fin (1 + l)) 𝕜 → ℂ} (hF : F ∈ 𝒢) (u P : ℂ)
    (hP : ∀ g, capelli (MonoidHom.id _) u F g = P * F g) (t : 𝕜ˣ) :
    P * F (a1 t) = elementaryLieDerivative (MonoidHom.id _) i0 i0 (Lc u F) (a1 t) + (u - (l : ℂ) / 2) * Lc u F (a1 t) +
      ∑ j ∈ Finset.range (l + 1), u ^ j * (2 * Real.pi * I * cc (ε * t.val) * ∑ w ∈ S, q j ⟨0, hl⟩ w * wordDerivative w F (a1 t)) := by
  rw [← hP, (hrow F (h𝒢.sm F hF) u (a1 t)).2]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [he 𝕜 l ε _ (h𝒢.ty _ (linearCombination_mem_stableSpace h𝒢 S _ _ fun w _ => wdk_mem_of_mem h𝒢 hF w)) ⟨0, hl⟩ t, if_pos rfl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
    rw [he 𝕜 l ε _ (h𝒢.ty _ (linearCombination_mem_stableSpace h𝒢 S _ _ fun w _ => wdk_mem_of_mem h𝒢 hF w)) b t, if_neg hb', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

include h𝒢 in
theorem lc_mem (hrow : Row 𝕜 l S q q₀) {F : GL (Fin (1 + l)) 𝕜 → ℂ} (hF : F ∈ 𝒢) (u : ℂ) : Lc u F ∈ 𝒢 := by
  have e : Lc u F = fun g => ∑ j ∈ Finset.range (l + 1), u ^ j * (fun g => ∑ w ∈ S, q₀ j w * wordDerivative w F g) g := by
    funext g; exact (hrow F (h𝒢.sm F hF) u g).1
  rw [e]
  exact linearCombination_mem_stableSpace h𝒢 _ _ _ fun j _ => linearCombination_mem_stableSpace h𝒢 S _ _ fun w _ => wdk_mem_of_mem h𝒢 hF w

include h𝒢 in
theorem first (hμ : μ.IsAddHaarMeasure) (hmib : MellinIntegrationByParts) (h00 : UpperBlockRestrictionSmooth) {Λ : GL (Fin (1 + l)) 𝕜 → ℂ} (hΛ : Λ ∈ 𝒢) (ξ : CharacterEntry) (hξ : σ₀ < ξ.2.re) :
    IUc μ (fun t => elementaryLieDerivative (MonoidHom.id _) i0 i0 Λ (a1 t) * ch ξ t) ∧
    UnitsIntegral μ (fun t => elementaryLieDerivative (MonoidHom.id _) i0 i0 Λ (a1 t) * ch ξ t) = -rA 𝕜 ξ * UnitsIntegral μ fun t => Λ (a1 t) * ch ξ t := by
  obtain ⟨s1, s2⟩ := h00 𝕜 l Λ (h𝒢.sm Λ hΛ)
  have hD : (fun g => elementaryLieDerivative (MonoidHom.id _) i0 i0 Λ g) ∈ 𝒢 := by
    have : (fun g => elementaryLieDerivative (MonoidHom.id _) i0 i0 Λ g) = fun g => 1 / (dd 𝕜 : ℂ) * fld (i0, i0, false) Λ g + (-I / (dd 𝕜 : ℂ) * fld (i0, i0, true) Λ g + 0) := by
      funext g; exact complexField_eq_realField_combination i0 i0 Λ g
    rw [this]
    exact h𝒢.ln _ (h𝒢.fl Λ hΛ _) _ (h𝒢.ln _ (h𝒢.fl Λ hΛ _) _ h𝒢.zr _) _
  have e : ∀ h : GL (Fin 1) 𝕜, elementaryLieDerivative (MonoidHom.id _) 0 0 (fun h : GL (Fin 1) 𝕜 => Λ (bl h 1)) h = elementaryLieDerivative (MonoidHom.id _) i0 i0 Λ (bl h 1) := fun h => by
    rw [complexField_eq_realField_combination, complexField_eq_realField_combination, s2, s2]
  have c1 := h𝒢.ic _ hD ξ hξ
  refine ⟨c1, ?_⟩
  have := hmib 𝕜 μ (fun h : GL (Fin 1) 𝕜 => Λ (bl h 1)) ξ hμ s1 (h𝒢.ic Λ hΛ ξ hξ) (by simp only [e]; exact c1)
    (fun b => by simp only [s2]; exact h𝒢.ic _ (h𝒢.fl Λ hΛ _) ξ hξ)
  simp only [e] at this
  exact this

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
